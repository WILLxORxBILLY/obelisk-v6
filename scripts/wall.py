#!/usr/bin/env python3
"""Write WALL.md: the list of what is proved, generated from the guard files (no build needed).

The two live packages have one guard file for each module: under `core/Guardrails/` for a
module of the core package, under `Guardrails/` for a module of the root package. They are
listed layer by layer, and within a layer in the order the library's root file
(`core/Obelisk.lean`, `ObeliskV6.lean`) imports the modules.

`lake build` checks every entry of the guard files against Lean's own output. So a statement in
WALL.md is the statement Lean printed, and its axiom list is the list Lean printed. WALL.md adds
nothing; it is the guard files in a form a person can read.

The archive (`archive/`, its own Lake package) is listed apart: the same script writes
`archive/PROVED-archive.md` from `archive/ArchiveGuardrails/`, and counts its theorems apart.
WALL.md shows the archive's two rows in its table, with their counts, and lists none of them.

  python3 scripts/wall.py           write WALL.md and archive/PROVED-archive.md
  python3 scripts/wall.py --check   exit 2 if either is out of date

"Not built" does not go here. It goes in OPEN.md.
"""
import pathlib, re, sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from layers import LAYERS, PRIM  # the declared order; `Smoke` is not a result and is left out
from tools.obelisk import config  # where the archive is (layers.py put the repo root on the path)

REPO = pathlib.Path(__file__).resolve().parent.parent
BLOCK = re.compile(r"/--\ninfo: (.*?)\n-/\n#guard_msgs in\n(#\w+(?: \w+)?) (\S+)\n", re.S)
# Two header forms exist in the guard files: `## Title — `path`` and the older `## `path``.
SECTION = re.compile(r"/-! ## (?:(.*?) — `(.*?)`|`(.*?)`) -/\n")
STANDARD = ["propext", "Classical.choice", "Quot.sound"]
# Registry of genuine external assumptions appearing in theorem binders.
# Plain formal definitions that happen to live under `ObeliskV6.Cited.*` are excluded via
# `FORMAL_DEFS_IN_CITED` so `WALL.md` never miscounts a definition as an external theorem.
FORMAL_DEFS_IN_CITED = {
    "ObeliskV6.Cited.CausalFermion.Lightlike",
    "ObeliskV6.Cited.CausalFermion.Timelike",
    "ObeliskV6.Cited.CausalFermion.lagrangian",
    "ObeliskV6.Cited.Comparison.BChain",
    "ObeliskV6.Cited.Comparison.EqB",
    "ObeliskV6.Cited.Comparison.EqP",
    "ObeliskV6.Cited.Comparison.PChain",
    "ObeliskV6.Cited.Comparison.actB",
    "ObeliskV6.Cited.Comparison.actP",
    "ObeliskV6.Cited.Comparison.bdTail",
    "ObeliskV6.Cited.Comparison.dB",
    "ObeliskV6.Cited.Comparison.dP",
    "ObeliskV6.Cited.Comparison.ev4",
    "ObeliskV6.Cited.Comparison.evalB",
    "ObeliskV6.Cited.Comparison.evalP",
    "ObeliskV6.Cited.Comparison.f4",
    "ObeliskV6.Cited.Comparison.phiP",
    "ObeliskV6.Cited.Comparison.sigP",
    "ObeliskV6.Cited.DijkgraafWitten.IsSubgroup",
    "ObeliskV6.Cited.DijkgraafWitten.TrivialOn",
    "ObeliskV6.Cited.DijkgraafWitten.cgrBeta",
    "ObeliskV6.Cited.FusionExtensions.IsCocycle",
    "ObeliskV6.Cited.FusionExtensions.TYGroupData",
    "ObeliskV6.Cited.FusionTwo.klein",
    "ObeliskV6.Cited.FusionTwo.klein.Nontrivial",
    "ObeliskV6.Cited.JonesIndex.AllowedIndex",
    "ObeliskV6.Cited.JonesIndex.CosineSquares",
    "ObeliskV6.Cited.OkadaTachikawa.LocalAction",
    "ObeliskV6.Cited.OkadaTachikawa.Zop",
    "ObeliskV6.Cited.PointedMorita.CocycleQZ",
    "ObeliskV6.Cited.PointedMorita.TrivialOn",
    "ObeliskV6.Cited.PointedMorita.cob3",
    "ObeliskV6.Cited.PointedMorita.cob4",
    "ObeliskV6.Cited.QuaternionEmbedding.classSign",
    "ObeliskV6.Cited.QuaternionEmbedding.obstruction",
    "ObeliskV6.Cited.QuaternionEmbedding.residueSign",
}

EXTERNAL_KIND = {
    # External conjectures (unproved in the literature)
    "ObeliskV6.Cited.PointedMorita.CentreDetectsMorita": "conjecture",
    # External computer-assisted numerical certificates (not kernel-checked)
    "ObeliskV6.Analysis.Memory.DesignGap.CentralEnvelope": "certificate",
    "ObeliskV6.Analysis.Memory.DesignGap.ExteriorBank": "certificate",
    "ObeliskV6.Analysis.Memory.ReversibleArchitecture.GateClassification": "certificate",
    # External literature facts / hypotheses outside `core/ObeliskV6/Cited/`
    "ObeliskV6.Analysis.Bethe.NarangPerkins45": "cited",
    "ObeliskV6.Analysis.Information.EquilibriumCited.MaxVacuumEntanglement": "cited",
    "ObeliskV6.Analysis.Information.EquilibriumCited.ModularAtTwoPi": "cited",
    "ObeliskV6.Analysis.Information.EquilibriumCited.PointwiseClausius": "cited",
    "ObeliskV6.Analysis.LadderBound.BocksteinExponentTwo": "cited",
    "ObeliskV6.Analysis.LadderBound.QuillenPolynomial": "cited",
    "ObeliskV6.Analysis.LadderBound.SqOneImage": "cited",
    "ObeliskV6.Analysis.LadderBoundDischarge.IntegralExponentTwo": "cited",
    "ObeliskV6.Analysis.LadderBoundDischarge.BocksteinExponentTwoAt": "cited",
    "ObeliskV6.Analysis.Memory.SpiralCited.GeneratorSector": "cited",
    "ObeliskV6.Bridges.MirrorBoundaryCount.MinimalBoundaryClassification": "cited",
    "ObeliskV6.Forms.GodelBridge.RobinsonHard": "cited",
}

EXTERNAL_PAT = re.compile(
    r"ObeliskV6\.(?:"
    r"Cited\.[\w.]+"
    r"|Analysis\.Bethe\.NarangPerkins45"
    r"|Analysis\.Information\.EquilibriumCited\.[\w.]+"
    r"|Analysis\.LadderBound\.(?:BocksteinExponentTwo|QuillenPolynomial|SqOneImage)"
    r"|Analysis\.LadderBoundDischarge\.(?:IntegralExponentTwo|BocksteinExponentTwoAt)"
    r"|Analysis\.Memory\.SpiralCited\.[\w.]+"
    r"|Analysis\.Memory\.DesignGap\.(?:CentralEnvelope|ExteriorBank)"
    r"|Analysis\.Memory\.ReversibleArchitecture\.GateClassification"
    r"|Bridges\.MirrorBoundaryCount\.MinimalBoundaryClassification"
    r"|Forms\.GodelBridge\.RobinsonHard"
    r")"
)

# Unnamed inline certificate hypotheses (e.g. BM-010's peak-value equality `hpeak`).
INLINE_CERT_PATS = [
    (
        re.compile(r"ObeliskV6\.Analysis\.Memory\.BoundaryMemory\.dist\s+\S+\s+\S+\s+\(1\s*/\s*2\)\s*="),
        "ObeliskV6.Analysis.Memory.DesignGap.BM010PeakValue (inline hpeak)",
        "certificate",
    ),
]


def root_order(lib: str):
    """{module: its place among the imports of the library's root file}."""
    f = REPO / config.root_file_of(lib)
    found = re.findall(r"^import (\S+)", f.read_text(), re.M) if f.is_file() else []
    return {m: i for i, m in enumerate(found)}


def guard_files_of(layer: str):
    """The guard files of the modules of one layer (or of the library of the primitives), in the
    order the library's root file imports the modules; a module it does not import comes last."""
    lib = PRIM if layer == PRIM else config.LAYERED_LIB
    order = root_order(lib)
    mods = [config.guarded_module_of(g) for g in config.guard_files(REPO)]
    mods = [m for m in mods if m.split(".")[0] == lib and config.area_of(m) == layer]
    mods.sort(key=lambda m: (order.get(m, len(order)), m))
    return [REPO / config.guard_file_of(m) for m in mods]


def read(layer: str, folder: str = None):
    """[(title, path, defs, theorems)] for one layer; theorems = (name, statement, axioms).
    The live package has one guard file for each module. The archive (`folder` given) has one
    guard file for each part."""
    files = [REPO / folder / f"{layer}.lean"] if folder else guard_files_of(layer)
    return [s for f in files if f.exists() for s in read_file(f, layer)]


def read_file(f: pathlib.Path, layer: str):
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


def _split_top_level(expr: str, sep: str):
    """Split `expr` on `sep` at bracket depth 0 (skipping `:=` when `sep == ':'`)."""
    depth, parts, start, i = 0, [], 0, 0
    while i < len(expr):
        ch = expr[i]
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth = max(0, depth - 1)
        elif depth == 0 and expr.startswith(sep, i):
            if sep == ":" and i + 1 < len(expr) and expr[i + 1] == "=":
                i += 1
                continue
            parts.append(expr[start:i])
            start = i + len(sep)
            i = start
            continue
        i += 1
    parts.append(expr[start:])
    return parts


def _arrow_antecedents(expr: str):
    """Collect every antecedent segment to the left of `→` (including inside balanced parens)."""
    out = []
    parts = _split_top_level(expr, "→")
    for p in parts[:-1]:
        out.append(p)
    # Recurse into balanced parenthesized subexpressions of the final conclusion only if needed
    # for nested implications, e.g. `(H → ...)` inside quantifiers.
    tail = parts[-1]
    i = 0
    while i < len(tail):
        if tail[i] in "([{":
            open_ch = tail[i]
            close_ch = {"(": ")", "[": "]", "{": "}"}[open_ch]
            depth, j = 1, i + 1
            while j < len(tail) and depth > 0:
                if tail[j] == open_ch:
                    depth += 1
                elif tail[j] == close_ch:
                    depth -= 1
                j += 1
            inner = tail[i + 1 : j - 1]
            if "→" in inner:
                out.extend(_arrow_antecedents(inner))
            i = j
        else:
            i += 1
    return out


def hypothesis_segments(statement: str) -> str:
    """Return the structural hypothesis text (binders before top-level `:` plus `→` antecedents)."""
    colon_parts = _split_top_level(statement, ":")
    if len(colon_parts) < 2:
        return statement
    binders = colon_parts[0]
    ret = ":".join(colon_parts[1:])
    segs = [binders] + _arrow_antecedents(ret)
    return "\n".join(segs)


def external_hypotheses(statement: str):
    """External assumptions structurally in hypothesis binders/antecedents, split by kind:
    `(cited, conjectures, certificates)`. Plain formal definitions under `Cited.*` are ignored."""
    hyps = hypothesis_segments(statement)
    cited, conj, cert = set(), set(), set()
    for m in EXTERNAL_PAT.finditer(hyps):
        sym = m.group(0)
        if sym in FORMAL_DEFS_IN_CITED:
            continue
        kind = EXTERNAL_KIND.get(sym, "cited")
        if kind == "conjecture":
            conj.add(sym)
        elif kind == "certificate":
            cert.add(sym)
        else:
            cited.add(sym)
    for pat, label, kind in INLINE_CERT_PATS:
        if pat.search(hyps):
            if kind == "conjecture":
                conj.add(label)
            elif kind == "certificate":
                cert.add(label)
            else:
                cited.add(label)
    return sorted(cited), sorted(conj), sorted(cert)


def cited_hypotheses(statement: str):
    """Backwards-compatible helper: all external binder hypotheses (cited, conjectures, certificates)."""
    c, j, k = external_hypotheses(statement)
    return sorted(set(c) | set(j) | set(k))


PARTS = [
    f"The primitives and theorems about them (`{config.CORE_DIR}/Obelisk/`)",
    f"Readings: each adds one law, measure or chart and says so (`{config.CORE_DIR}/Obelisk/Readings/`)",
    "The sandwich side (`Sums`, `Cocycles`, `Forms`, `Fusion`, `Tables`, `Cited`, `Bridges`)",
    "The emergent cone and its joins to the sandwich side (`Analysis/Substrate/`)",
    "Other analysis on Mathlib: the Bethe permanent, `FoldBit`, `LogBarrier`",
]
ARCHIVE_GUARDS = f"{config.ARCHIVE_DIR}/{config.ARCHIVE_GUARD_LIB}"
ARCHIVE_NAME = pathlib.PurePosixPath(config.ARCHIVE_WALL).name


def part(layer: str, path: str, name: str) -> int:
    """Which of PARTS a guarded name belongs to, from its layer, section path and namespace."""
    where = path + " " + name
    if layer == PRIM:
        return 1 if "Readings" in where else 0
    if layer != "Analysis":
        return 2
    return 3 if "Substrate" in where else 4


def listing(groups, part_of, cited_layer=None):
    """The body and the counts for a run of guard files. `groups` is [(heading, sections)];
    `part_of(heading, path, name)` gives the index a theorem is counted under.
    Returns (body, n_def, n_thm, (n_cited, n_conj, n_cert), {index: count}, bad, repeats)."""
    body, n_def, n_thm, n_cited, n_conj, n_cert, bad = [], 0, 0, 0, 0, 0, []
    by_part = {}
    # Some modules are guarded twice (an older block and a later whole-module block). Every block
    # is checked by the build, but a name is listed and counted here once, at its first entry.
    seen_def, seen_thm, repeats = set(), set(), 0
    for layer, sections in groups:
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
                k = part_of(layer, path, name)
                by_part[k] = by_part.get(k, 0) + 1
                if axioms is None:
                    bad.append(f"{name}: no `#print axioms` entry")
                    axioms = []
                if not statement:
                    bad.append(f"{name}: no `#check` entry")
                extra = [a for a in axioms if a not in STANDARD]
                if extra:
                    bad.append(f"{name}: axiom outside the standard three: {extra}")
                cited, conj, cert = external_hypotheses(statement)
                note = "axioms: " + (", ".join(axioms) if axioms else "none")
                if layer != cited_layer:
                    if cited:
                        n_cited += 1
                        note += "; **takes a cited hypothesis**: " + ", ".join(f"`{c}`" for c in cited)
                    if conj:
                        n_conj += 1
                        note += "; **takes an external conjecture**: " + ", ".join(f"`{c}`" for c in conj)
                    if cert:
                        n_cert += 1
                        note += "; **takes an external certificate**: " + ", ".join(f"`{c}`" for c in cert)
                body.append(f"- `{name}` ({note})\n\n  ```lean\n  " + statement.replace("\n", "\n  ") + "\n  ```\n")
    return body, n_def, n_thm, (n_cited, n_conj, n_cert), by_part, bad, repeats


def render_archive():
    """(text of the archive's list, {part name: theorems}, violations, repeats)."""
    names = [name for name, _ in config.ARCHIVE_PARTS]
    groups = [(name, read(name, ARCHIVE_GUARDS)) for name in names]
    body, n_def, n_thm, n_cond, by_part, bad, repeats = listing(groups, lambda l, p, n: l)
    head = [
        "# The archive: what is proved in the Lean of obelisk v1 and obelisk-v3\n",
        f"Generated by `scripts/wall.py` from `{ARCHIVE_GUARDS}/`. Do not edit; run the script.\n",
        "The archive is its own Lake package (`archive/`, library `ObeliskArchive`), outside the",
        "live build. It is checked by `python3 -m tools.obelisk gate archive`, and in CI weekly and",
        "when it changes. Each statement and each axiom list below is Lean's own output, and",
        "`lake build` in `archive/` fails if either changes. v1 and v3 each have their own",
        f"geometry: nothing here is stated on the invariants of `{config.LOCKED_FILE}`. The live",
        "results are in `WALL.md`.\n",
        f"Totals: {n_thm} theorems, {n_def} definitions locked. Allowed axioms: `propext`, "
        "`Classical.choice`, `Quot.sound`.\n",
        "| Part | Theorems |",
        "|---|---:|",
        *[f"| {about[0].upper() + about[1:]} (`{config.ARCHIVE_LIB}/{name}/`) | {by_part.get(name, 0)} |"
          for name, about in config.ARCHIVE_PARTS],
        "",
    ]
    return "\n".join(head) + "".join(body), by_part, bad, repeats


def render():
    groups = [(layer, read(layer)) for layer in [PRIM] + [name for name, _ in LAYERS]]
    body, n_def, n_thm, (n_cited, n_conj, n_cert), by_part, bad, repeats = listing(groups, part, cited_layer="Cited")
    archive_text, archive_by_part, archive_bad, archive_repeats = render_archive()
    bad, repeats = bad + archive_bad, repeats + archive_repeats
    n_archive = sum(archive_by_part.values())
    head = [
        "# WALL: what is proved\n",
        "Generated by `scripts/wall.py` from the guard files ("
        + " and ".join(f"`{d}/`" for d in config.guard_dirs()) + "). Do not edit; run the script.\n",
        "Each statement and each axiom list below is Lean's own output, and `lake build` fails if",
        "either changes. The first part, `Obelisk`, is about the primitives of",
        f"`{config.LOCKED_FILE}`. The parts after it build the sandwich side, the emergent cone",
        "and the joins between them. `Obelisk` and the layers before `Analysis` are the core",
        f"package (`{config.CORE_DIR}/`), which builds with Lean core alone.",
        "Theorems taking external assumptions in their binders are tagged by kind: **cited hypothesis**",
        f"(a literature fact declared as a `Prop`, never an axiom), **external conjecture**, or",
        "**external certificate** (a computer-assisted bound not checked in the Lean kernel).",
        "Plain formal definitions living under `Cited/` are excluded from those counts.",
        "What is next to build is in `OPEN.md`, not here. The dependency smoke test",
        "(`test/Smoke/`) is not a result and is not listed.\n",
        f"Totals: {n_thm} theorems, {n_def} definitions locked; {n_cited} theorem(s) take a cited "
        f"hypothesis, {n_conj} take an external conjecture, and {n_cert} take an external numerical "
        "certificate. Allowed axioms: `propext`, `Classical.choice`, `Quot.sound`.\n",
        f"The Lean of earlier versions is kept checked as an archive in `{config.ARCHIVE_DIR}/`, its "
        "own Lake package,",
        "checked separately from the live build (weekly, and when it changes). Its "
        f"{n_archive} theorems are",
        f"listed in `{config.ARCHIVE_WALL}` and are not in the totals above.\n",
        "Theorems by part. A theorem here is any proved statement, including short helper steps, so",
        "one result is often many entries.\n",
        "| Part | Theorems |",
        "|---|---:|",
        *[f"| {PARTS[i]} | {by_part.get(i, 0)} |" for i in range(len(PARTS))],
        *[f"| Archive, in `{config.ARCHIVE_DIR}/`, checked separately: {about} "
          f"(`{config.ARCHIVE_DIR}/{config.ARCHIVE_LIB}/{name}/`) | {archive_by_part.get(name, 0)} |"
          for name, about in config.ARCHIVE_PARTS],
        "",
    ]
    for b in bad:
        print("  VIOLATION", b)
    if repeats and "--check" not in sys.argv:
        print(f"wall: {repeats} guard entries repeat an earlier one; each name is listed and counted once")
    return "\n".join(head) + "".join(body), archive_text, bool(bad)


def audit_external():
    """Diagnostic scan for `def <Name> ... : Prop` in external-assumption modules missing from
    `FORMAL_DEFS_IN_CITED` or `EXTERNAL_KIND`."""
    candidates = []
    for folder in (REPO / "core" / "ObeliskV6" / "Cited",):
        if folder.is_dir():
            candidates.extend(sorted(folder.glob("*.lean")))
    for pat in ("*Cited*.lean", "LadderBound*.lean", "DesignGap.lean",
                "ReversibleArchitecture.lean", "MirrorBoundaryCount.lean", "GodelBridge.lean"):
        candidates.extend(sorted((REPO / "core").rglob(pat)))
        candidates.extend(sorted((REPO / "ObeliskV6").rglob(pat)))
    seen = set()
    known = set(FORMAL_DEFS_IN_CITED) | set(EXTERNAL_KIND)
    missing = []
    for f in candidates:
        if f in seen or not f.is_file():
            continue
        seen.add(f)
        rel = f.relative_to(REPO)
        # derive module prefix from path
        parts = list(rel.parts)
        if parts[0] == "core":
            parts = parts[1:]
        mod = ".".join(parts[:-1] + [rel.stem])
        txt = f.read_text()
        ns_stack = []
        for line in txt.splitlines():
            m_ns = re.match(r"^\s*namespace\s+(\S+)", line)
            if m_ns:
                ns_stack.append(m_ns.group(1))
                continue
            m_end = re.match(r"^\s*end\s+(\S+)", line)
            if m_end and ns_stack:
                ns_stack.pop()
                continue
            m_def = re.match(r"^\s*(?:noncomputable\s+)?def\s+([A-Za-z0-9_']+).*:\s*Prop\b", line)
            if m_def:
                name = m_def.group(1)
                fq = f"{ns_stack[-1]}.{name}" if ns_stack else f"{mod}.{name}"
                if not fq.startswith("Obelisk"):
                    fq = f"{mod}.{name}"
                if fq not in known:
                    missing.append((str(rel), fq))
    print(f"wall --audit-external: scanned {len(seen)} file(s), {len(missing)} unregistered Prop def(s)")
    for rel, fq in missing:
        print(f"  {rel}: {fq}")
    return 0


if __name__ == "__main__":
    if "--audit-external" in sys.argv:
        sys.exit(audit_external())
    text, archive_text, bad = render()
    files = [(REPO / "WALL.md", text), (REPO / config.ARCHIVE_WALL, archive_text)]
    if "--check" in sys.argv:
        stale = [f for f, want in files if not f.exists() or f.read_text() != want]
        for f in stale:
            print(f"wall: {f.relative_to(REPO)} is out of date; run python3 scripts/wall.py")
        print("wall: CLEAN" if not (stale or bad) else "wall: FAILED")
        sys.exit(2 if (stale or bad) else 0)
    for f, want in files:
        f.write_text(want)
        print(f"wall: wrote {f.relative_to(REPO)} ({len(want.splitlines())} lines)")
    sys.exit(2 if bad else 0)
