#!/usr/bin/env python3
"""Assemble autonomous Level 22 from sealed semantics and checked local fragments."""
from __future__ import annotations

import hashlib
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
LEVEL = HERE.parent
ROOT = LEVEL.parents[1]
LEVEL21 = ROOT / "Collatz/Level21_MinimalCounterexampleBridge/CollatzMinimalBridge.lean"
LEVEL21_SHA256 = "675986d3e3faf5a6dcfb13c79b92f816b2d99b7143151b05a83d23b35f492885"


def read(name: str) -> str:
    return (HERE / name).read_text(encoding="utf-8")


def code_only(text: str) -> str:
    out = []
    i = 0
    block = 0
    string = False
    while i < len(text):
        if block:
            if text.startswith("/-", i):
                out.extend("  ")
                block += 1
                i += 2
            elif text.startswith("-/", i):
                out.extend("  ")
                block -= 1
                i += 2
            else:
                out.append("\n" if text[i] == "\n" else " ")
                i += 1
        elif string:
            if text[i] == "\\" and i + 1 < len(text):
                out.extend("  ")
                i += 2
            else:
                out.append("\n" if text[i] == "\n" else " ")
                string = text[i] != '"'
                i += 1
        elif text.startswith("--", i):
            end = text.find("\n", i)
            if end < 0:
                out.extend(" " * (len(text) - i))
                i = len(text)
            else:
                out.extend(" " * (end - i))
                i = end
        elif text.startswith("/-", i):
            out.extend("  ")
            block = 1
            i += 2
        elif text[i] == '"':
            out.append(" ")
            string = True
            i += 1
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def assemble() -> str:
    sealed = LEVEL21.read_bytes()
    if hashlib.sha256(sealed).hexdigest() != LEVEL21_SHA256:
        raise ValueError("sealed Level 21 source hash changed")
    base = sealed.decode("utf-8").replace("CollatzMinimalBridge", "CollatzContradictionClosure")
    for name in ("IsMinimalCounterexample", "IsRebelWord", "FiniteSupportNonTrapping"):
        base = base.replace(f"def {name}", f"abbrev {name}", 1)
    core = read("IntegrationCore.lean")
    expected_prefix = base + "\n\n" + read("OrbitReachingPrelude.inc.lean")
    if not core.startswith(expected_prefix):
        raise ValueError("IntegrationCore does not start with the sealed semantic base")
    text = (
        core
        + "\n\nnamespace CollatzContradictionClosure\n\n" + read("DirectionB.inc.lean")
        + "\n\nend CollatzContradictionClosure\n"
        + "\n\n" + read("BridgeClosure.inc.lean")
        + "\n\n" + read("FiniteCompatibility.inc.lean")
        + "\n\nnamespace CollatzContradictionClosure\n\n"
        + read("FiniteCertificateExtras.inc.lean")
        + "\n\nend CollatzContradictionClosure\n"
    )
    code = code_only(text)
    if re.findall(r"(?m)^import[ \t]+(\S+)[ \t]*$", code) != ["Mathlib"]:
        raise ValueError("the module must import only Mathlib")
    namespaces = len(re.findall(r"(?m)^namespace CollatzContradictionClosure$", text))
    ends = len(re.findall(r"(?m)^end CollatzContradictionClosure$", text))
    if namespaces != ends:
        raise ValueError(f"unbalanced namespaces: {namespaces} versus {ends}")
    declarations = re.findall(
        r"(?m)^(?:noncomputable[ \t]+)?(?:def|abbrev|theorem)[ \t]+([^\s(:{]+)", code
    )
    duplicates = sorted({name for name in declarations if declarations.count(name) > 1})
    if duplicates:
        raise ValueError(f"duplicate declarations: {duplicates}")
    for forbidden in ("sorry", "admit", "native_decide", "opaque", "unsafe", "partial", "axiom"):
        if re.search(rf"\b{forbidden}\b", code):
            raise ValueError(f"forbidden construct: {forbidden}")
    if "λ" in code or "Fin.univ" in code or "Finset.univ" in code:
        raise ValueError("forbidden variable name or finite-universe enumeration")
    prop_defs = re.findall(r"(?m)^def[ \t]+[^\n]*\bProp\b", code)
    if prop_defs:
        raise ValueError(f"proposition-valued defs: {prop_defs}")
    return text


def main() -> None:
    check = "--check" in sys.argv[1:]
    names = [arg for arg in sys.argv[1:] if arg != "--check"]
    if len(names) != 1:
        raise SystemExit("usage: assemble.py [--check] OUTPUT_RELATIVE_TO_LEVEL22")
    output = (LEVEL / names[0]).resolve()
    output.relative_to(LEVEL)
    expected = assemble()
    if check:
        if not output.exists() or output.read_text(encoding="utf-8") != expected:
            raise SystemExit(f"stale or missing generated file: {output}")
        print(f"OK: {output} is byte-identical to the assembled source")
        return
    output.write_text(expected, encoding="utf-8")
    print(f"wrote {output} ({len(expected.encode('utf-8'))} bytes)")


if __name__ == "__main__":
    main()
