#!/usr/bin/env python3
"""Append guard entries for whole modules to a guard file, from Lean's own output.

  python3 scripts/guardgen.py Guardrails/Obelisk.lean Obelisk.Readings.Foo Obelisk.Bar ...

The logic lives in `tools/obelisk/guardgen.py`; this path is kept for the command above and for
`scripts/layers.py`, which reads declarations with the same `decls` and `missing`. To let the
tool pick the guard file from the module's layer: python3 -m tools.obelisk guardgen <Module> ...
"""
import pathlib, sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent.parent))
from tools.obelisk.guardgen import DECL, KINDS, LOOSE, MODS, PROVED, decls, missing, main_with_file  # noqa: F401

if __name__ == "__main__":
    sys.exit(main_with_file(sys.argv[1:]))
