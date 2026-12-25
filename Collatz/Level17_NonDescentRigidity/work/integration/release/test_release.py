#!/usr/bin/env python3
"""Unit tests for m6's Python audits; these tests never invoke Lean."""
from __future__ import annotations

import argparse
import hashlib
import json
import shutil
import unittest
from pathlib import Path

from audit_release import release_audit, static_audit
from lean_audit import AuditError, audit_certificate_manifest, banned_hits, public_declarations, sanitize_lean


class ReleaseAuditTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.root = Path(".scratch/m6-release-tests")
        cls.root.mkdir(parents=True, exist_ok=True)

    @classmethod
    def tearDownClass(cls) -> None:
        shutil.rmtree(cls.root)

    def test_sanitizer_and_banned_constructs(self) -> None:
        text = '/- outer /- sorry -/ still comment -/ def x := "native_decide"\n-- admit\n'
        clean = sanitize_lean(text)
        self.assertNotIn("sorry", clean)
        self.assertNotIn("native_decide", clean)
        self.assertEqual(banned_hits(clean), {})
        self.assertIn("sorry", banned_hits(sanitize_lean("theorem x : True := by sorry"))["sorry"])
        self.assertIn("axiom", banned_hits(sanitize_lean("private axiom x : True"))["custom_axiom"][0])
        with self.assertRaises(AuditError):
            sanitize_lean("/- unterminated")

    def test_public_declarations_and_scopes(self) -> None:
        text = """namespace A
section S
@[simp] theorem f : True := by trivial
private theorem hidden : True := by trivial
end S
namespace B
def x : Nat := 0
end B
end A
"""
        names = [d.name for d in public_declarations(text)]
        self.assertEqual(names, ["A.f", "A.B.x"])
        with self.assertRaises(AuditError):
            public_declarations("namespace A\ndef x : Nat := 0\ndef x : Nat := 1\nend A")

    @staticmethod
    def valid_certificate() -> dict:
        sizes = [256] * 13 + [255] * 3
        start = 3
        chunks = []
        for index, length in enumerate(sizes):
            chunks.append({"start": start, "length": length,
                           "theorem": f"R.finite_chunk_{index:02d}"})
            start += length
        assert start == 4096
        return {"lower": 3, "upper": 4096, "chunks": chunks}

    def test_certificate_coverage(self) -> None:
        cert = self.valid_certificate()
        self.assertEqual(audit_certificate_manifest(cert), [])
        cert["chunks"][0]["length"] = 257
        self.assertTrue(audit_certificate_manifest(cert))
        cert = self.valid_certificate()["chunks"][:-1]
        self.assertTrue(audit_certificate_manifest({"lower": 3, "upper": 4096, "chunks": cert}))

    def make_static_artifact(self):
        source = self.root / "R.lean"
        text = """import Mathlib
set_option warningAsError true
namespace R
theorem f : True := by trivial
theorem g : True := by trivial
end R
#print axioms R.f
#print axioms R.g
"""
        source.write_text(text, encoding="utf-8")
        digest = hashlib.sha256(text.encode()).hexdigest()
        assembly = self.root / "assembly.json"
        assembly.write_text(json.dumps({"target_sha256": digest,
                                        "public_declarations": ["R.f", "R.g"]}), encoding="utf-8")
        return source, assembly, digest

    def test_static_and_mocked_release_pass(self) -> None:
        source, assembly, digest = self.make_static_artifact()
        static = static_audit(source, assembly, None)
        self.assertTrue(static["pass"], static)
        self.assertEqual(static["scope"], "STATIC_ONLY_NOT_A_COMPILE")
        build = self.root / "build.log"
        build.write_text("'R.f' does not depend on any axioms\n"
                         "'R.g' depends on axioms: [propext, Classical.choice, Quot.sound]\n",
                         encoding="utf-8")
        time = self.root / "time.log"
        time.write_text("Maximum resident set size (kbytes): 4000000\nExit status: 0\n",
                        encoding="utf-8")
        meta = self.root / "meta.json"
        meta.write_text(json.dumps({"source_sha256": digest, "lean_invoked": True,
                                    "exit_status": 0}), encoding="utf-8")
        args = argparse.Namespace(source=source, assembly=assembly, certificate_manifest=None,
                                  build_log=build, time_log=time, build_meta=meta)
        report = release_audit(args)
        self.assertTrue(report["pass"], report["failures"])
        self.assertTrue(report["maximum_rss"]["lt_5GB_decimal"])
        self.assertEqual(report["axiom_report_count"], 2)

    def test_release_rejects_bad_axiom_warning_and_rss(self) -> None:
        source, assembly, digest = self.make_static_artifact()
        build = self.root / "bad-build.log"
        build.write_text("R.lean:1:0: warning: synthetic warning\n"
                         "'R.f' does not depend on any axioms\n"
                         "'R.g' depends on axioms: [myAxiom]\n", encoding="utf-8")
        time = self.root / "bad-time.log"
        time.write_text("Maximum resident set size (kbytes): 6000000\n", encoding="utf-8")
        meta = self.root / "bad-meta.json"
        meta.write_text(json.dumps({"source_sha256": digest, "lean_invoked": True,
                                    "exit_status": 0}), encoding="utf-8")
        args = argparse.Namespace(source=source, assembly=assembly, certificate_manifest=None,
                                  build_log=build, time_log=time, build_meta=meta)
        report = release_audit(args)
        self.assertFalse(report["pass"])
        joined = "\n".join(report["failures"])
        self.assertIn("nonstandard axioms", joined)
        self.assertIn("build diagnostics", joined)
        self.assertIn("not below 5 GB", joined)

    def test_missing_build_evidence_is_not_a_pass(self) -> None:
        source, assembly, _ = self.make_static_artifact()
        args = argparse.Namespace(source=source, assembly=assembly, certificate_manifest=None,
                                  build_log=None, time_log=None, build_meta=None)
        report = release_audit(args)
        self.assertFalse(report["pass"])
        self.assertIsNone(report["maximum_rss"]["bytes"])
        self.assertIn("missing real Lean build log", report["failures"])


if __name__ == "__main__":
    unittest.main(verbosity=2)
