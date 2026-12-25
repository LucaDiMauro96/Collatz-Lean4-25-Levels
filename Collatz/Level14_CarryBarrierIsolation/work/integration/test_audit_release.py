#!/usr/bin/env python3
from pathlib import Path
import json
import tempfile
import unittest

import audit_release as audit

BASE = """import Mathlib
set_option warningAsError true
namespace Audit.Sample
/-- `sorry`, `unsafe`, and `native_decide` in documentation are inert. -/
def answer : Nat := 42
def message : String := "admit opaque unsafe"
@[simp]
theorem answer_eq : answer = 42 := by rfl
@[simp, ext]
theorem apostrophe' (n : Nat) : n = n := by rfl
private theorem hidden : True := by trivial
section Local
protected theorem protected_result : True := by trivial
end Local
end Audit.Sample
"""


class ReleaseAuditTests(unittest.TestCase):
    def setUp(self):
        Path(".scratch").mkdir(exist_ok=True)
        self.tmp = tempfile.TemporaryDirectory(dir=".scratch")
        self.root = Path(self.tmp.name)
        self.source = self.root / "Sample.lean"
        self.out = self.root / "out"

    def tearDown(self):
        self.tmp.cleanup()

    def write(self, text=BASE):
        self.source.write_text(text)

    def test_public_manifest_attributes_and_apostrophe(self):
        self.write()
        summary = audit.source_audit(self.source, "Audit.Sample", self.out)
        self.assertEqual(summary["public_declarations"], 5)
        self.assertEqual(summary["private_declarations"], 1)
        self.assertEqual(summary["apostrophe_declarations"],
                         ["Audit.Sample.apostrophe'"])
        attributed = {row["name"]: row["attributes"]
                      for row in summary["attributed_declarations"]}
        self.assertEqual(attributed["Audit.Sample.answer_eq"], ["simp"])
        self.assertEqual(attributed["Audit.Sample.apostrophe'"], ["simp, ext"])
        report = self.out / "Axioms.lean"
        self.assertIn("#print axioms Audit.Sample.apostrophe'", report.read_text())
        self.assertNotIn("hidden", report.read_text())

    def test_forbidden_constructs_and_release_settings(self):
        bad_insertions = {
            "sorry": "example : True := by sorry\n",
            "admit": "example : True := by admit\n",
            "native_decide": "example : True := by native_decide\n",
            "opaque": "opaque bad : Nat\n",
            "unsafe": "unsafe def bad : Nat := 0\n",
            "partial": "partial def bad : Nat := 0\n",
            "custom_axiom": "axiom bad : False\n",
            "debug.skipKernelTC": "set_option debug.skipKernelTC true\n",
            "debug.skipKernelTC even false": "set_option debug.skipKernelTC false\n",
        }
        for token, insertion in bad_insertions.items():
            with self.subTest(token=token):
                self.write(BASE.replace("namespace Audit.Sample\n",
                                        "namespace Audit.Sample\n" + insertion))
                with self.assertRaisesRegex(ValueError, "forbidden constructs"):
                    audit.source_audit(self.source, "Audit.Sample", self.out)
        self.write(BASE + "import Mathlib.Data.Nat.Basic\n")
        with self.assertRaisesRegex(ValueError, "sole import"):
            audit.source_audit(self.source, "Audit.Sample", self.out)
        self.write(BASE.replace("set_option warningAsError true\n", ""))
        with self.assertRaisesRegex(ValueError, "warningAsError"):
            audit.source_audit(self.source, "Audit.Sample", self.out)
        self.write(BASE + "set_option warningAsError false\n")
        with self.assertRaisesRegex(ValueError, "never overridden"):
            audit.source_audit(self.source, "Audit.Sample", self.out)

    def test_duplicate_and_unparsed_declarations_fail_closed(self):
        self.write(BASE.replace("end Audit.Sample", "theorem answer_eq : True := by trivial\nend Audit.Sample"))
        with self.assertRaisesRegex(ValueError, "duplicate public"):
            audit.source_audit(self.source, "Audit.Sample", self.out)
        self.write(BASE.replace("def answer : Nat := 42", "def 9bad : Nat := 42"))
        with self.assertRaisesRegex(ValueError, "unsupported or unparsed"):
            audit.source_audit(self.source, "Audit.Sample", self.out)

    def test_axiom_log_whitelist_and_apostrophe_coverage(self):
        self.write()
        audit.source_audit(self.source, "Audit.Sample", self.out)
        manifest = json.loads((self.out / "declarations.json").read_text())
        names = [r["name"] for r in manifest["declarations"]]
        log = self.root / "axioms.log"
        log.write_text("\n".join(
            f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
            for name in names))
        summary = audit.check_axiom_log(self.out, log)
        self.assertEqual(summary["reports"], len(names))
        self.assertIn("Audit.Sample.apostrophe'",
                      summary["apostrophe_declarations_checked"])
        log.write_text(log.read_text().replace("propext", "sorryAx", 1))
        with self.assertRaisesRegex(ValueError, "unexpected axioms"):
            audit.check_axiom_log(self.out, log)


if __name__ == "__main__":
    unittest.main(verbosity=2)
