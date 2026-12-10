#!/usr/bin/env python3
"""Compare the guard entries of two trees: the check that a move changed no printed output.

  python3 scripts/compare_guards.py <old tree> [<new tree>]

Each tree is a checkout of this repository (the new one defaults to this one). A guard entry is
the text Lean printed (`/-- info: ... -/`), the command and the name. The guard files of a tree
are read wherever they are under `Guardrails/` and `core/Guardrails/`, so a tree with one guard
file for each layer can be compared with a tree with one for each module, and a tree from before
the core package with one after it. An entry belongs to the
archive when its name is in namespace `ObeliskV1`, `ObeliskV3` or `ObeliskV3M`. Prints the
counts, compares the two multisets of archive entries, and lists every live entry that is only
in one tree. Exit 0 if the archive entries are identical, 2 if not. No build needed.
"""
import collections, pathlib, re, sys

ENTRY = re.compile(r"/--\s*info: (.*?)\s*-/\s*#guard_msgs in\s+(#\w+(?: axioms| equations)?) (\S+)", re.S)
ARCHIVE_NAMESPACES = ("ObeliskV1", "ObeliskV3", "ObeliskV3M")


def entries(tree):
    files = sorted((tree / "core" / "Guardrails").rglob("*.lean")) + \
        sorted((tree / "Guardrails").rglob("*.lean")) + \
        sorted((tree / "archive" / "ArchiveGuardrails").glob("*.lean"))
    out, n_marks = [], 0
    for f in files:
        text = f.read_text()
        got = ENTRY.findall(text)
        n_marks += text.count("#guard_msgs")
        if len(got) != text.count("#guard_msgs"):
            sys.exit(f"{f}: {text.count('#guard_msgs')} `#guard_msgs` but {len(got)} entries read")
        out += [(f.relative_to(tree).parts[0], e) for e in got]
    return out, n_marks


def split(es):
    arch = collections.Counter(e for _, e in es if e[2].split(".")[0] in ARCHIVE_NAMESPACES)
    live = collections.Counter(e for _, e in es if e[2].split(".")[0] not in ARCHIVE_NAMESPACES)
    return arch, live


def main(argv):
    if not argv:
        print(__doc__)
        return 2
    old = pathlib.Path(argv[0]).resolve()
    new = pathlib.Path(argv[1]).resolve() if len(argv) > 1 else pathlib.Path(__file__).resolve().parent.parent
    (eo, no), (en, nn) = entries(old), entries(new)
    ao, lo = split(eo)
    an, ln = split(en)
    in_live_guards = sum(1 for where, e in en if where == "Guardrails")
    in_core_guards = sum(1 for where, e in en if where == "core")
    misplaced = [e for where, e in en
                 if (where == "archive") != (e[2].split(".")[0] in ARCHIVE_NAMESPACES)]
    print(f"entries before: {no} (archive {sum(ao.values())}, live {sum(lo.values())})")
    print(f"entries after:  {nn} (archive {sum(an.values())} in archive/ArchiveGuardrails/, "
          f"live {in_core_guards} in core/Guardrails/ and {in_live_guards} in Guardrails/)")
    print(f"entries in the wrong package after: {len(misplaced)}")
    same = ao == an
    print("archive entries: " + ("IDENTICAL multiset (printed text, command and name)" if same
                                 else "DIFFERENT"))
    for e in sorted((ao - an).elements())[:20]:
        print("  only before:", e[1], e[2])
    for e in sorted((an - ao).elements())[:20]:
        print("  only after: ", e[1], e[2])
    gone, added = sorted((lo - ln).elements()), sorted((ln - lo).elements())
    print(f"live entries: {sum((lo & ln).values())} unchanged, {len(gone)} only before, "
          f"{len(added)} only after")
    for e in gone:
        print("  only before:", e[1], e[2])
    for e in added:
        print("  only after: ", e[1], e[2])
    return 0 if same and not misplaced else 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
