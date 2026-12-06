#!/usr/bin/env python3
r"""Regenerate blueprint/lean_decls from every \lean{...} in blueprint/src/*.tex.
LaTeX comments are dropped first, as plasTeX does. `leanblueprint web` writes the same
file in CI; this keeps local checks in sync without leanblueprint installed."""
import re, pathlib
bp = pathlib.Path(__file__).resolve().parent.parent / "blueprint"
names = []
for tex in sorted((bp / "src").rglob("*.tex")):
    if tex.name.startswith("macros_"):
        continue  # macro definitions, e.g. the dummy \lean in macros/print.tex
    text = re.sub(r"(?<!\\)%.*", "", tex.read_text())
    for m in re.finditer(r"\\lean\{([^}]*)\}", text):
        for n in m.group(1).split(","):
            n = n.strip()
            if n and n not in names:
                names.append(n)
(bp / "lean_decls").write_text("".join(n + "\n" for n in names))
print(f"lean_decls: {len(names)} name(s)")
