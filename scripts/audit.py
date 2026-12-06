#!/usr/bin/env python3
"""Source-level audit of the v6 root (no build needed).

Scans every .lean file under Obelisk/ and ObeliskV6/ (comments and strings stripped) for
declarations or escape hatches that would let something be called "proved"
without the kernel standing behind it. Exit 0 = clean, 2 = violation.
The kernel-level check is Guardrails/, which fails `lake build` if a guarded
result's axiom footprint or statement changes.
"""
import re, sys, pathlib

REPO = pathlib.Path(__file__).resolve().parent.parent
ROOTS = [REPO / "Obelisk", REPO / "ObeliskV6"]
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

def strip(src: str) -> str:
    out, i, depth, n = [], 0, 0, len(src)
    while i < n:
        if src.startswith("/-", i):
            depth += 1; i += 2; continue
        if depth and src.startswith("-/", i):
            depth -= 1; i += 2; continue
        if depth:
            out.append("\n" if src[i] == "\n" else " "); i += 1; continue
        if src.startswith("--", i):
            j = src.find("\n", i); i = n if j < 0 else j; continue
        if src[i] == '"':
            j = i + 1
            while j < n and src[j] != '"':
                j += 2 if src[j] == "\\" else 1
            out.append('""'); i = j + 1; continue
        out.append(src[i]); i += 1
    return "".join(out)

def main() -> int:
    bad = []
    files = sorted(f for r in ROOTS for f in r.rglob("*.lean"))
    for f in files:
        text = strip(f.read_text())
        for ln, line in enumerate(text.splitlines(), 1):
            for name, pat in FORBIDDEN.items():
                if re.search(pat, line):
                    bad.append(f"{f.relative_to(REPO)}:{ln}: {name}: {line.strip()}")
    print(f"audit: scanned {len(files)} files under " + ", ".join(r.name + "/" for r in ROOTS))
    for b in bad:
        print("  VIOLATION", b)
    print("audit: CLEAN" if not bad else f"audit: {len(bad)} violation(s)")
    return 0 if not bad else 2

if __name__ == "__main__":
    sys.exit(main())
