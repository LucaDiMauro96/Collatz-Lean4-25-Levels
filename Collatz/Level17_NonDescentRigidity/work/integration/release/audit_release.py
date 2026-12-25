#!/usr/bin/env python3
"""Static and evidence-based release gates for Level 17.

`static` never claims that Lean accepted the file. `release` additionally
requires a real build log, a matching build metadata hash/status, all public
axiom reports, and /usr/bin/time -v RSS evidence. No Lean command is run here.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import re
import sys
from pathlib import Path

from lean_audit import (
    AuditError,
    audit_certificate_manifest,
    banned_hits,
    imports_and_options,
    public_declarations,
    sanitize_lean,
)

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def load_json(path: Path) -> object:
    return json.loads(path.read_text(encoding="utf-8"))


def static_audit(source_path: Path, assembly_path: Path | None, certificate_path: Path | None) -> dict:
    source_bytes = source_path.read_bytes()
    source = source_bytes.decode("utf-8")
    failures: list[str] = []
    try:
        clean = sanitize_lean(source)
        declarations = public_declarations(source)
    except AuditError as exc:
        return {"pass": False, "failures": [str(exc)], "source_sha256": sha256_bytes(source_bytes)}
    imports, options = imports_and_options(clean)
    if imports != ["Mathlib"]:
        failures.append(f"imports are {imports!r}, expected exactly ['Mathlib']")
    if not re.search(r"(?m)^\s*set_option\s+warningAsError\s+true\s*$", clean):
        failures.append("missing global set_option warningAsError true")
    if re.search(r"(?m)^\s*set_option\s+warningAsError\s+false\s*$", clean):
        failures.append("warningAsError is disabled somewhere")
    hits = banned_hits(clean)
    if hits:
        failures.append(f"forbidden source constructs: {hits}")

    assembly = None
    if assembly_path is not None:
        raw_assembly = load_json(assembly_path)
        if not isinstance(raw_assembly, dict):
            failures.append("assembly manifest is not an object")
        else:
            assembly = raw_assembly
            expected_hash = assembly.get("target_sha256")
            actual_hash = sha256_bytes(source_bytes)
            if expected_hash != actual_hash:
                failures.append(f"source/assembly hash mismatch: {expected_hash} != {actual_hash}")
            expected_names = assembly.get("public_declarations")
            actual_names = [decl.name for decl in declarations]
            if expected_names != actual_names:
                failures.append("public declaration list differs from assembly manifest")

    certificate = None
    if certificate_path is not None:
        certificate = load_json(certificate_path)
        cert_failures = audit_certificate_manifest(certificate)
        failures.extend(cert_failures)
        if isinstance(certificate, dict):
            names = {chunk.get("theorem") for chunk in certificate.get("chunks", [])
                     if isinstance(chunk, dict)}
            public_names = {decl.name for decl in declarations}
            missing = sorted(name for name in names if isinstance(name, str) and name not in public_names)
            if missing:
                failures.append(f"certificate theorem names absent from source: {missing}")

    return {
        "pass": not failures,
        "scope": "STATIC_ONLY_NOT_A_COMPILE",
        "source": str(source_path),
        "source_sha256": sha256_bytes(source_bytes),
        "imports": imports,
        "options": options,
        "banned_hits": hits,
        "public_declaration_count": len(declarations),
        "public_declarations": [decl.name for decl in declarations],
        "certificate_manifest": str(certificate_path) if certificate_path else None,
        "failures": failures,
    }


def parse_axiom_reports(build_log: str) -> dict[str, list[str]]:
    reports: dict[str, list[str]] = {}
    pattern = re.compile(r"'([^\n]*?)' depends on axioms: \[([^\]]*)\]", re.S)
    for match in pattern.finditer(build_log):
        name = match.group(1)
        axioms = [item.strip() for item in match.group(2).replace("\n", " ").split(",")
                  if item.strip()]
        if name in reports and reports[name] != axioms:
            raise AuditError(f"conflicting axiom reports for {name}")
        reports[name] = axioms
    no_axioms = re.compile(r"'([^\n]*?)' does not depend on any axioms")
    for match in no_axioms.finditer(build_log):
        name = match.group(1)
        if name in reports and reports[name] != []:
            raise AuditError(f"conflicting empty axiom report for {name}")
        reports[name] = []
    return reports


def diagnostics(*logs: str) -> list[str]:
    return [line for log in logs for line in log.splitlines()
            if re.search(r"\b(?:error|warning):", line)]


def release_audit(args: argparse.Namespace) -> dict:
    static = static_audit(args.source, args.assembly, args.certificate_manifest)
    failures = list(static["failures"])
    source_hash = static["source_sha256"]
    build_log = args.build_log.read_text(encoding="utf-8") if args.build_log else ""
    time_log = args.time_log.read_text(encoding="utf-8") if args.time_log else ""
    if not args.build_log:
        failures.append("missing real Lean build log")
    if not args.time_log:
        failures.append("missing /usr/bin/time -v resource log")
    if not args.build_meta:
        failures.append("missing matching build metadata")
        meta = {}
    else:
        raw_meta = load_json(args.build_meta)
        meta = raw_meta if isinstance(raw_meta, dict) else {}
        if not meta:
            failures.append("build metadata is not an object")
        if meta.get("source_sha256") != source_hash:
            failures.append("build metadata source hash does not match audited source")
        if meta.get("exit_status") != 0:
            failures.append(f"Lean exit status is {meta.get('exit_status')!r}, not zero")
        if meta.get("lean_invoked") is not True:
            failures.append("build metadata does not record a real Lean invocation")
    found_diagnostics = diagnostics(build_log, time_log)
    if found_diagnostics:
        failures.append(f"build diagnostics: {found_diagnostics}")

    reports: dict[str, list[str]] = {}
    if args.build_log:
        try:
            reports = parse_axiom_reports(build_log)
        except AuditError as exc:
            failures.append(str(exc))
    assembly = load_json(args.assembly) if args.assembly else {}
    expected = assembly.get("public_declarations", []) if isinstance(assembly, dict) else []
    if not args.assembly:
        failures.append("release audit requires an assembly manifest")
    missing = sorted(set(expected) - set(reports))
    unexpected = sorted(set(reports) - set(expected))
    nonstandard = {
        name: [axiom for axiom in axioms if axiom not in ALLOWED_AXIOMS]
        for name, axioms in reports.items()
        if any(axiom not in ALLOWED_AXIOMS for axiom in axioms)
    }
    if missing:
        failures.append(f"missing public axiom reports: {missing}")
    if unexpected:
        failures.append(f"unexpected axiom reports: {unexpected}")
    if nonstandard:
        failures.append(f"nonstandard axioms: {nonstandard}")

    rss_kib = None
    rss_match = re.search(r"Maximum resident set size \(kbytes\):\s*(\d+)", time_log)
    if args.time_log and not rss_match:
        failures.append("resource log has no maximum RSS field")
    if rss_match:
        # Linux /usr/bin/time labels KiB-sized values as kbytes.
        rss_kib = int(rss_match.group(1))
    rss_bytes = rss_kib * 1024 if rss_kib is not None else None
    rss_decimal_pass = rss_bytes < 5_000_000_000 if rss_bytes is not None else None
    rss_gib_pass = rss_bytes < 5 * 1024**3 if rss_bytes is not None else None
    if rss_decimal_pass is False:
        failures.append(f"maximum RSS {rss_bytes} bytes is not below 5 GB (decimal)")

    return {
        "pass": not failures,
        "scope": "REAL_BUILD_AND_RESOURCE_GATE",
        "static": static,
        "build_meta": meta,
        "diagnostics": found_diagnostics,
        "allowed_axioms": sorted(ALLOWED_AXIOMS),
        "axiom_report_count": len(reports),
        "missing_axiom_reports": missing,
        "unexpected_axiom_reports": unexpected,
        "nonstandard_axioms": nonstandard,
        "axiom_reports": dict(sorted(reports.items())),
        "maximum_rss": {
            "kib": rss_kib,
            "bytes": rss_bytes,
            "lt_5GB_decimal": rss_decimal_pass,
            "lt_5GiB": rss_gib_pass,
            "measurement": "Linux /usr/bin/time -v maximum resident set size" if rss_match else "UNMEASURED",
        },
        "failures": failures,
    }


def main() -> None:
    parser = argparse.ArgumentParser()
    sub = parser.add_subparsers(dest="mode", required=True)
    for mode in ("static", "release"):
        p = sub.add_parser(mode)
        p.add_argument("--source", type=Path, required=True)
        p.add_argument("--assembly", type=Path)
        p.add_argument("--certificate-manifest", type=Path)
        p.add_argument("--out", type=Path, required=True)
        if mode == "release":
            p.add_argument("--build-log", type=Path)
            p.add_argument("--time-log", type=Path)
            p.add_argument("--build-meta", type=Path)
    args = parser.parse_args()
    try:
        report = (static_audit(args.source, args.assembly, args.certificate_manifest)
                  if args.mode == "static" else release_audit(args))
    except (OSError, json.JSONDecodeError, AuditError) as exc:
        report = {"pass": False, "failures": [f"audit input error: {exc}"]}
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2, sort_keys=True))
    if not report["pass"]:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
