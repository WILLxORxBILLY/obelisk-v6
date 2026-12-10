#!/usr/bin/env python3
"""Write the guard entries of whole modules, from Lean's own output.

  python3 scripts/guardgen.py Obelisk.Readings.Foo ObeliskV6.Fusion.Bar ...

Each module has its own guard file, `Guardrails/<the module's path>.lean` in the module's own
package (under `core/` for a module of the core package); it is made if it is not there, and its
import line is added to `Guardrails.lean`. The older call form
`python3 scripts/guardgen.py Guardrails/<Layer>.lean <Module> ...` is still accepted: the guard
file argument is ignored, with a note. For the archive, which keeps one guard file for each
part, from `archive/`: python3 ../scripts/guardgen.py ArchiveGuardrails/<part>.lean <Module> ...

The logic lives in `tools/obelisk/guardgen.py`; this path is kept for the commands above and for
`scripts/layers.py`, which reads declarations with the same `decls` and `missing`.
Same as: python3 -m tools.obelisk guardgen <Module> ...
"""
import pathlib, sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent.parent))
from tools.obelisk.guardgen import DECL, KINDS, LOOSE, MODS, PROVED, decls, missing, main_with_file  # noqa: F401

if __name__ == "__main__":
    sys.exit(main_with_file(sys.argv[1:]))
