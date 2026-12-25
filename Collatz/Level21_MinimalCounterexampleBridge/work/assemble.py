#!/usr/bin/env python3
"""Assemble the autonomous Level 21 module from checked local components."""
from __future__ import annotations

import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
LEVEL = HERE.parent
MARKER = "/-!\nDirection D: realized parity-word finsets and natural-number certificates."
REBEL_BLOCK = '''/-- A word is rebel when its odd count wins against its length in the
affine growth comparison.  This is a proposition about the word alone. -/
def IsRebelWord (ω : List Bool) : Prop :=
  2 ^ ω.length ≤ 3 ^ ω.count true

'''


def read(name: str) -> str:
    return (HERE / name).read_text(encoding="utf-8")


def assemble() -> str:
    core = read("IntegrationCore.lean")
    if core.count(MARKER) != 1:
        raise ValueError("the Direction D insertion marker must occur exactly once")
    before_d, from_d = core.split(MARKER)
    nontrapping = read("NonTrapping.inc.lean")
    if nontrapping.count(REBEL_BLOCK) != 1:
        raise ValueError("the duplicate Direction E IsRebelWord block was not found")
    nontrapping = nontrapping.replace(REBEL_BLOCK, "", 1)
    text = (
        before_d
        + "\n\n"
        + read("A_Extra.inc.lean")
        + "\n\n"
        + read("BoundedOdds.inc.lean")
        + "\n\n"
        + MARKER
        + from_d
        + "\n\n"
        + read("D_AllWords.inc.lean")
        + "\n\n"
        + read("D_EmptyPairs.inc.lean")
        + "\n\n"
        + nontrapping
    )
    imports = re.findall(r"(?m)^import[ \t]+\S+[ \t]*$", text)
    if imports != ["import Mathlib"]:
        raise ValueError(f"unexpected imports: {imports}")
    namespaces = len(re.findall(r"(?m)^namespace CollatzMinimalBridge$", text))
    ends = len(re.findall(r"(?m)^end CollatzMinimalBridge$", text))
    if namespaces != ends:
        raise ValueError(f"unbalanced namespaces: {namespaces} versus {ends}")
    declarations = re.findall(
        r"(?m)^(?:noncomputable\s+)?(?:def|theorem)\s+([^\s(:{]+)", text
    )
    duplicates = sorted({name for name in declarations if declarations.count(name) > 1})
    if duplicates:
        raise ValueError(f"duplicate declarations: {duplicates}")
    forbidden = ["sorry", "admit", "native_decide", "opaque", "unsafe", "partial"]
    hits = [word for word in forbidden if re.search(rf"\b{word}\b", text)]
    if hits:
        raise ValueError(f"forbidden constructs: {hits}")
    return text


def main() -> None:
    check = "--check" in sys.argv[1:]
    names = [arg for arg in sys.argv[1:] if arg != "--check"]
    if len(names) != 1:
        raise SystemExit("usage: assemble.py [--check] OUTPUT_RELATIVE_TO_LEVEL21")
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
