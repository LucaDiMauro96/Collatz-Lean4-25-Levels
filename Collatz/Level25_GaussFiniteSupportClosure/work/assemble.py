#!/usr/bin/env python3
"""Assemble Level 25 from sealed Level 24 semantics and checked local fragments."""
from __future__ import annotations

import hashlib
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
LEVEL = HERE.parent
ROOT = LEVEL.parents[1]
LEVEL24 = ROOT / "Collatz/Level24_CyclotomicGaussEulerAssault/CollatzGaussEulerAssault.lean"
LEVEL24_SHA256 = "63c6b86dab81a5341ec5299915dd2ec71c573d7c384f11dc0cb9f8cc557487bf"
COMPONENTS = (
    "PrefixCoherence.inc.lean",
    "ArithmeticSupport.inc.lean",
    "ParityCongruence.inc.lean",
    "ParityCongruenceCertificates.inc.lean",
    "SuffixEscape.inc.lean",
    "PeriodicRebel.inc.lean",
    "Adversarial25.inc.lean",
    "FiniteSupportDynamic.inc.lean",
    "PublicAPI25.inc.lean",
    "Master25.inc.lean",
)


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
    sealed = LEVEL24.read_bytes()
    if hashlib.sha256(sealed).hexdigest() != LEVEL24_SHA256:
        raise ValueError("sealed Level 24 source hash changed")
    expected_base = sealed.decode("utf-8").replace(
        "CollatzGaussEulerAssault", "CollatzGaussClosure"
    )
    base = read("Level24Base.inc.lean")
    if base != expected_base:
        raise ValueError("Level24Base.inc.lean is stale")
    text = base + "".join("\n\n" + read(name) for name in COMPONENTS)
    code = code_only(text)
    if re.findall(r"(?m)^import[ \t]+(\S+)[ \t]*$", code) != ["Mathlib"]:
        raise ValueError("the module must import only Mathlib")
    namespaces = len(re.findall(r"(?m)^namespace CollatzGaussClosure$", text))
    ends = len(re.findall(r"(?m)^end CollatzGaussClosure$", text))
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
        raise ValueError("forbidden variable name or monolithic enumeration")
    if re.search(r"(?m)^def[ \t]+[^\n]*\bProp\b", code):
        raise ValueError("proposition-valued def found")
    return text


def main() -> None:
    check = "--check" in sys.argv[1:]
    names = [arg for arg in sys.argv[1:] if arg != "--check"]
    if len(names) != 1:
        raise SystemExit("usage: assemble.py [--check] OUTPUT_RELATIVE_TO_LEVEL25")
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
