#!/usr/bin/env python3
"""Assemble Level 17 fragments without invoking Lean or touching project sources.

Example (run by the coordinator from m6):
  python3 assemble.py \
    --component 00_Core=../m3/Core.inc.lean \
    --component 10_Affine=../m1/Affine.inc.lean \
    --component 20_Parity=../m2/Parity.inc.lean \
    --component 30_Consequences=../m7/Consequences.inc.lean \
    --component 40_Certificate=../m4/Certificate.inc.lean \
    --component 50_Audit=../m5/Counterexamples.inc.lean \
    --component 90_Integration=components/90_Integration.inc.lean

Fragments must be namespace/section balanced and must not contain imports or
set_option commands. The sole header owns those commands. #print axioms is
appended only to make the subsequent real Lean build auditable.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path

from lean_audit import AuditError, audit_certificate_manifest, banned_hits, public_declarations, sanitize_lean

HEADER = """import Mathlib

set_option warningAsError true
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1600000
"""


def sha256(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--component", action="append", default=[], metavar="LABEL=PATH")
    parser.add_argument("--output", default="build/CollatzNonDescentRigidity.lean")
    parser.add_argument("--manifest", default="checks/assembly.json")
    parser.add_argument("--certificate-manifest")
    args = parser.parse_args()
    root = Path.cwd()
    output = root / args.output
    manifest_path = root / args.manifest
    if not args.component:
        # Numbered local components are a useful coordinator smoke test.
        for path in sorted((root / "components").glob("[0-9][0-9]_*.inc.lean")):
            args.component.append(f"{path.stem}={path.relative_to(root)}")
    if not args.component:
        raise SystemExit("no components supplied")

    chunks = [HEADER]
    component_report = []
    for item in args.component:
        if "=" not in item:
            raise SystemExit(f"component must be LABEL=PATH: {item}")
        label, raw_path = item.split("=", 1)
        path = (root / raw_path).resolve()
        text = path.read_text(encoding="utf-8")
        clean = sanitize_lean(text)
        if any(line.strip().startswith(("import ", "set_option ")) for line in clean.splitlines()):
            raise SystemExit(f"component-level import/option: {path}")
        hits = banned_hits(clean)
        if hits:
            raise SystemExit(f"forbidden constructs in {path}: {hits}")
        # Validate scopes locally; duplicate names are checked again globally.
        public_declarations(text)
        chunks.append(f"\n/-! ## Integrated component: `{label}` -/\n\n")
        chunks.append(text.rstrip() + "\n")
        component_report.append({
            "label": label,
            "path": raw_path,
            "bytes": len(text.encode("utf-8")),
            "sha256": sha256(text),
        })
    body = "".join(chunks)
    try:
        declarations = public_declarations(body)
    except AuditError as exc:
        raise SystemExit(str(exc)) from exc
    axiom_commands = "".join(f"\n#print axioms {decl.name}\n" for decl in declarations)
    target_text = body + axiom_commands
    output.parent.mkdir(parents=True, exist_ok=True)
    temporary = output.with_name(output.name + ".tmp")
    temporary.write_text(target_text, encoding="utf-8")
    temporary.replace(output)

    report = {
        "target": str(output.relative_to(root)),
        "target_sha256": sha256(target_text),
        "bytes": len(target_text.encode("utf-8")),
        "public_declaration_count": len(declarations),
        "public_declarations": [decl.name for decl in declarations],
        "components": component_report,
        "lean_invoked": False,
        "compile_status": "NOT_RUN_BY_ASSEMBLER",
    }
    if args.certificate_manifest:
        cert_path = root / args.certificate_manifest
        cert = json.loads(cert_path.read_text(encoding="utf-8"))
        failures = audit_certificate_manifest(cert)
        report["certificate_manifest"] = str(cert_path.relative_to(root))
        report["certificate_failures"] = failures
        if failures:
            raise SystemExit("invalid certificate manifest: " + "; ".join(failures))
    manifest_path.parent.mkdir(parents=True, exist_ok=True)
    manifest_path.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
