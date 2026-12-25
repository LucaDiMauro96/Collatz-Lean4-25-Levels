#!/usr/bin/env python3
"""Append the verified BitRunSieve artifacts to the Level 8 checksum manifest."""
from hashlib import sha256
from pathlib import Path

LEVEL = Path(__file__).resolve().parents[2]
MANIFEST = LEVEL / "checks" / "SHA256SUMS"

ARTIFACTS = [
    "CollatzBitRunSieve.lean",
    "VERIFICATION_SIEVE.md",
    "checks/bit_sieve/Axioms.lean",
    "checks/bit_sieve/assembly.log",
    "checks/bit_sieve/assembly.time",
    "checks/bit_sieve/axiom-table.log",
    "checks/bit_sieve/axioms-check.log",
    "checks/bit_sieve/axioms-generate.log",
    "checks/bit_sieve/axioms-summary.json",
    "checks/bit_sieve/axioms.log",
    "checks/bit_sieve/axioms.time",
    "checks/bit_sieve/chunks-build.log",
    "checks/bit_sieve/declarations.json",
    "checks/bit_sieve/idempotence.log",
    "checks/bit_sieve/independent-checks.log",
    "checks/bit_sieve/lake-all-sieve.log",
    "checks/bit_sieve/lake-all-sieve.time",
    "checks/bit_sieve/lake-collatz-sieve.log",
    "checks/bit_sieve/lake-collatz-sieve.time",
    "checks/bit_sieve/ledger-commands.log",
    "checks/bit_sieve/module-direct.log",
    "checks/bit_sieve/module-direct.time",
    "checks/bit_sieve/preexisting-sha256-check.log",
    "checks/bit_sieve/siege-gate.log",
    "checks/bit_sieve/source-audit.log",
    "checks/bit_sieve/source-summary.json",
    "checks/bit_sieve/window-counterexample.log",
    "work/bit_sieve/.ledger.sha256",
    "work/bit_sieve/audit_source.py",
    "work/bit_sieve/check_axioms.py",
    "work/bit_sieve/checks/6-compute.md",
    "work/bit_sieve/checks/6-lean.md",
    "work/bit_sieve/checks/6-model.md",
    "work/bit_sieve/checks/6-proof.md",
    "work/bit_sieve/checks/6-read.md",
    "work/bit_sieve/components/Assembly.lean",
    "work/bit_sieve/components/Chunks.lean",
    "work/bit_sieve/components/WindowCounterexample.lean",
    "work/bit_sieve/generate_axioms.py",
    "work/bit_sieve/independent_checks.py",
    "work/bit_sieve/ledger.md",
    "work/bit_sieve/notes.md",
    "work/bit_sieve/problem.md",
    "work/bit_sieve/proof.md",
    "work/bit_sieve/update_axiom_table.py",
    "work/bit_sieve/update_checksums.py",
]
ARTIFACTS += [
    f"checks/bit_sieve/swarm-m{member}.{suffix}"
    for member in (1, 2, 3, 4, 5, 6, 7)
    for suffix in ("log", "time")
]

text = MANIFEST.read_text()
lines = text.splitlines()
seen = {line.split("  ", 1)[1] for line in lines if "  " in line}
new_lines = []
for relative in sorted(set(ARTIFACTS)):
    if relative in seen:
        continue
    path = LEVEL / relative
    if not path.is_file():
        raise SystemExit(f"missing release artifact: {relative}")
    digest = sha256(path.read_bytes()).hexdigest()
    new_lines.append(f"{digest}  {relative}")
if new_lines:
    lines.extend(new_lines)
temporary = MANIFEST.with_name("SHA256SUMS.tmp")
temporary.write_text("\n".join(lines) + "\n")
temporary.replace(MANIFEST)
print(f"Appended {len(new_lines)} BitRunSieve artifacts; manifest now has {len(lines)} entries")
