#!/usr/bin/env python3
"""Generate the 78 ordinary-decide certificates from the audited direct table."""
import csv
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
rows = list(csv.DictReader((ROOT / ".ultramath/smy1f466l/m8/shell_rebel_counts.tsv").open(), delimiter="\t"))
assert len(rows) == 78
parts = ["\nnamespace CollatzFiniteSupportTruncation\n\n",
         "/-- Cardinality of one shell/Rebel intersection. -/\n",
         "def ShellRebelCount (L k : ℕ) : ℕ :=\n",
         "  (FiniteSupportShell L k ∩ RebelSet k).card\n\n"]
for k in range(1, 13):
    parts.append(f"/-- Exact closed certificates at depth {k}. -/\n")
    for L in range(1, k + 1):
        row = next(r for r in rows if int(r["L"]) == L and int(r["k"]) == k)
        count = int(row["count"])
        parts.append(f"theorem shellRebelCount_{L}_{k} : ShellRebelCount {L} {k} = {count} := by decide\n")
    parts.append("\n")
parts.append("end CollatzFiniteSupportTruncation\n")
out = ROOT / "Collatz/Level20_FiniteSupportTruncation/work/Certificates.inc.lean"
out.write_text("".join(parts))
base = (ROOT / "Collatz/Level20_FiniteSupportTruncation/work/IntegrationCore.lean").read_text()
base = base.replace("set_option autoImplicit false", "set_option autoImplicit false\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0", 1)
(ROOT / "Collatz/Level20_FiniteSupportTruncation/work/IntegrationCertificates.lean").write_text(base + "\n" + "".join(parts))
print(f"wrote {out}: 78 certificates")
