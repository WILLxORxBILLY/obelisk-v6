#!/usr/bin/env python3
"""Write WALL.md: the list of what is proved, generated from Guardrails/ (no build needed).

`lake build` checks every entry of Guardrails/ against Lean's own output. So a statement in
WALL.md is the statement Lean printed, and its axiom list is the list Lean printed. WALL.md adds
nothing; it is the guard files in a form a person can read.

  python3 scripts/wall.py           write WALL.md
  python3 scripts/wall.py --check   exit 2 if WALL.md is out of date

"Not built" does not go here. It goes in OPEN.md.
"""
import pathlib, re, sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from layers import LAYERS, PRIM  # the declared order; `Smoke` is not a result and is left out

REPO = pathlib.Path(__file__).resolve().parent.parent
BLOCK = re.compile(r"/--\ninfo: (.*?)\n-/\n#guard_msgs in\n(#\w+(?: \w+)?) (\S+)\n", re.S)
# Two header forms exist in the guard files: `## Title — `path`` and the older `## `path``.
SECTION = re.compile(r"/-! ## (?:(.*?) — `(.*?)`|`(.*?)`) -/\n")
STANDARD = ["propext", "Classical.choice", "Quot.sound"]
CITED = re.compile(r"ObeliskV6\.(?:Cited\.[\w.]+|Analysis\.Bethe\.NarangPerkins45)")


def read(layer: str):
    """[(title, path, defs, theorems)] for one guard file; theorems = (name, statement, axioms)."""
    f = REPO / "Guardrails" / f"{layer}.lean"
    if not f.exists():
        return []
    text, out = f.read_text(), []
    marks = list(SECTION.finditer(text)) or [None]
    for i, m in enumerate(marks):
        start = m.end() if m else 0
        end = marks[i + 1].start() if m and i + 1 < len(marks) else len(text)
        defs, stmt, axioms, order = [], {}, {}, []
        for msg, cmd, name in BLOCK.findall(text[start:end]):
            if cmd == "#check":
                stmt[name] = msg
                order.append(name) if name not in order else None
            elif cmd == "#print axioms":
                ax = re.search(r"depends on axioms: \[(.*?)\]", msg, re.S)
                axioms[name] = [a.strip() for a in ax.group(1).split(",")] if ax else []
                order.append(name) if name not in order else None
            else:
                defs.append(name)
        title = (m.group(1) or m.group(3)) if m else layer
        path = (m.group(2) or m.group(3)) if m else ""
        out.append((title, path, defs, [(n, stmt.get(n, ""), axioms.get(n)) for n in order]))
    return out


def cited_hypotheses(statement: str):
    """Cited facts inside a binder (bracket depth > 0): hypotheses, not the conclusion."""
    depth, at = 0, {}
    for i, ch in enumerate(statement):
        at[i] = depth
        depth += ch in "([{"
        depth -= ch in ")]}"
    return sorted({m.group(0) for m in CITED.finditer(statement) if at[m.start()] > 0})


PARTS = [
    "The primitives and theorems about them (`Obelisk/`)",
    "Readings: each adds one law, measure or chart and says so (`Obelisk/Readings/`)",
    "The sandwich side (`Sums`, `Cocycles`, `Forms`, `Fusion`, `Tables`, `Cited`, `Bridges`)",
    "The emergent cone and its joins to the sandwich side (`Analysis/Substrate/`)",
    "Other analysis on Mathlib: the Bethe permanent, `FoldBit`, `LogBarrier`",
    "Archive, kept checked: the Lean of obelisk v1 (`Analysis/V1/`)",
    "Archive, kept checked: the Lean of obelisk-v3 (`Analysis/V3/`)",
]


def part(layer: str, path: str, name: str) -> int:
    """Which of PARTS a guarded name belongs to, from its layer, section path and namespace."""
    where = path + " " + name
    if layer == PRIM:
        return 1 if "Readings" in where else 0
    if layer != "Analysis":
        return 2
    if "V1" in where.replace("ObeliskV1", "V1"):
        return 5
    if "V3" in where.replace("ObeliskV3", "V3"):
        return 6
    return 3 if "Substrate" in where else 4


def render():
    body, n_def, n_thm, n_cond, bad = [], 0, 0, 0, []
    by_part = [0] * len(PARTS)
    # Some modules are guarded twice (an older block and a later whole-module block). Every block
    # is checked by the build, but a name is listed and counted here once, at its first entry.
    seen_def, seen_thm, repeats = set(), set(), 0
    for layer in [PRIM] + [name for name, _ in LAYERS]:
        sections = read(layer)
        if not sections:
            continue
        body.append(f"\n## {layer}\n")
        for title, path, defs, thms in sections:
            repeats += len(defs) + len(thms)
            defs = [d for d in dict.fromkeys(defs) if d not in seen_def]
            thms = [t for t in thms if t[0] not in seen_thm]
            seen_def.update(defs)
            seen_thm.update(n for n, _, _ in thms)
            repeats -= len(defs) + len(thms)
            if not defs and not thms:
                continue
            body.append(f"\n### {title}\n")
            if path:
                body.append(f"`{path}`\n")
            if defs:
                n_def += len(defs)
                body.append("Definitions locked: " + ", ".join(f"`{d.split('.')[-1]}`" for d in defs) + ".\n")
            for name, statement, axioms in thms:
                n_thm += 1
                by_part[part(layer, path, name)] += 1
                if axioms is None:
                    bad.append(f"{name}: no `#print axioms` entry")
                    axioms = []
                if not statement:
                    bad.append(f"{name}: no `#check` entry")
                extra = [a for a in axioms if a not in STANDARD]
                if extra:
                    bad.append(f"{name}: axiom outside the standard three: {extra}")
                cited = cited_hypotheses(statement)
                note = "axioms: " + (", ".join(axioms) if axioms else "none")
                if cited and layer != "Cited":
                    n_cond += 1
                    note += "; **takes a cited hypothesis**: " + ", ".join(f"`{c}`" for c in cited)
                body.append(f"- `{name}` ({note})\n\n  ```lean\n  " + statement.replace("\n", "\n  ") + "\n  ```\n")
    head = [
        "# WALL: what is proved\n",
        "Generated by `scripts/wall.py` from `Guardrails/`. Do not edit; run the script.\n",
        "Each statement and each axiom list below is Lean's own output, and `lake build` fails if",
        "either changes. The first part, `Obelisk`, is about the primitives of",
        "`Obelisk/Primitives.lean`. The parts after it build the sandwich side, the emergent cone",
        "and the joins between them, and keep the Lean of earlier versions checked as an archive.",
        "A theorem marked **takes a cited hypothesis** is proved from a fact taken",
        "from a paper (`ObeliskV6/Cited/`); that fact is in its statement and is not proved here.",
        "What is next to build is in `OPEN.md`, not here. The dependency smoke test",
        "(`ObeliskV6/Smoke/`) is not a result and is not listed.\n",
        f"Totals: {n_thm} theorems, {n_def} definitions locked, {n_cond} theorem(s) that take a cited "
        "hypothesis. Allowed axioms: `propext`, `Classical.choice`, `Quot.sound`.\n",
        "Theorems by part. A theorem here is any proved statement, including short helper steps, so",
        "one result is often many entries.\n",
        "| Part | Theorems |",
        "|---|---:|",
        *[f"| {PARTS[i]} | {by_part[i]} |" for i in range(len(PARTS))],
        "",
    ]
    for b in bad:
        print("  VIOLATION", b)
    if repeats and "--check" not in sys.argv:
        print(f"wall: {repeats} guard entries repeat an earlier one; each name is listed and counted once")
    return "\n".join(head) + "".join(body), bool(bad)


if __name__ == "__main__":
    text, bad = render()
    wall = REPO / "WALL.md"
    if "--check" in sys.argv:
        stale = not wall.exists() or wall.read_text() != text
        if stale:
            print("wall: WALL.md is out of date; run python3 scripts/wall.py")
        print("wall: CLEAN" if not (stale or bad) else "wall: FAILED")
        sys.exit(2 if (stale or bad) else 0)
    wall.write_text(text)
    print(f"wall: wrote WALL.md ({len(text.splitlines())} lines)")
    sys.exit(2 if bad else 0)
