#!/usr/bin/env python3
"""Source-level audit of the v6 root (no build needed).

Scans every .lean file under core/Obelisk/, core/ObeliskV6/ (the core package), ObeliskV6/
(the root package), test/ and the archive (archive/ObeliskArchive/), comments and strings
stripped, for
declarations or escape hatches that would let something be called "proved"
without the kernel standing behind it. Exit 0 = clean, 2 = violation.
The kernel-level check is the guard files (core/Guardrails/, Guardrails/, and
archive/ArchiveGuardrails/ for the archive), which fail `lake build` if a guarded result's axiom
footprint or statement changes.
"""
import re, sys, pathlib

REPO = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO))
from tools.obelisk import config
from tools.obelisk.source import strip  # noqa: F401  (also imported from here by layers.py)

ROOTS = [REPO / r for r in config.SOURCE_ROOTS]
FORBIDDEN = {
    "axiom":          r"(?<![\w.])axiom\s",
    "sorry":          r"(?<![\w.])sorry(?![\w])",
    "admit":          r"(?<![\w.])admit(?![\w])",
    "native_decide":  r"native_decide",
    "unsafe":         r"(?<![\w.])unsafe\s",
    "implemented_by": r"implemented_by",
    "extern":         r"@\[\s*extern",
    "debug.skipKernelTC": r"debug\.skipKernelTC",
}

def main() -> int:
    bad = []
    for r in ROOTS:
        # A folder that is missing or empty would be "clean" with nothing read.
        if not any(r.rglob("*.lean")):
            bad.append(f"{r.relative_to(REPO)}/: the folder is missing or holds no .lean file")
    files = sorted(f for r in ROOTS for f in r.rglob("*.lean"))
    for f in files:
        text = strip(f.read_text())
        for ln, line in enumerate(text.splitlines(), 1):
            for name, pat in FORBIDDEN.items():
                if re.search(pat, line):
                    bad.append(f"{f.relative_to(REPO)}:{ln}: {name}: {line.strip()}")
    print(f"audit: scanned {len(files)} files under " + ", ".join(str(r.relative_to(REPO)) + "/" for r in ROOTS))
    for b in bad:
        print("  VIOLATION", b)
    print("audit: CLEAN" if not bad else f"audit: {len(bad)} violation(s)")
    return 0 if not bad else 2

if __name__ == "__main__":
    sys.exit(main())
