"""Unification and definition-hygiene ratchets for the two live packages.

  python3 -m tools.obelisk unify [--check]   fail on new islands, ungrounded/unlabelled Bridges,
                                             or new duplicate `structure` definitions
  python3 -m tools.obelisk unify --write     write the four shrinking baselines from HEAD

Four build-free ratchets plus two zero-exception header hygiene checks (runs inside `scripts/layers.py` and `gate fast`):
  1. Spine connectivity (`islands.baseline`): every live module of `Obelisk` and `ObeliskV6` must
     lie in the connected component of `Obelisk.Primitives` in the undirected module-import graph,
     unless listed in the shrinking baseline. New orphan modules fail immediately.
  2. Multi-layer grounding in `ObeliskV6.Bridges.*` (`bridges_grounding.baseline`): every join
     module under `Bridges/` must transitively reach `Obelisk.*` (Invariants↔Sandwich join) OR
     transitively reach `>= 2` distinct sandwich layers (`Sums`, `Cocycles`, `Forms`, `Fusion`,
     `Tables`, `Cited`), unless listed in the shrinking baseline. Single-layer sandwich algebra
     belongs in that layer, not in `Bridges/`.
  3. Choice / forcing declaration in `ObeliskV6.Bridges.*` (`bridges_choice.baseline`): every join
     module under `Bridges/` must carry a `/-! ... -/` module header stating whether the join uses
     a choice or is forced, unless listed in the shrinking baseline.
  4. Canonical structures (`dup_structs.baseline`): a `structure <Name>` already defined in a live
     module should be imported (or aliased via `abbrev`), not re-declared as a fresh nominal
     `structure` in another module.
  5. Reading declared-structure header (`AGENTS.md:58`, `README.md:181`, zero exceptions): every
     `Obelisk.Readings.*` module must state in its opening `/-! ... -/` header what declared
     structure it adds (or inherits from an imported reading) beyond `Obelisk/Primitives.lean`.
  6. Draft/meta-claim hygiene (zero exceptions): live module docblocks must not carry contradictory
     or stale sandbox claims (`no guard or WALL`, `irrational rational`, `Checked with Lean 4.36 in
     the standalone core package`).
"""
import collections, pathlib, re

from . import config
from .source import strip

IMPORT = re.compile(r"^\s*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.«»]+)", re.M)
DOCBLOCK = re.compile(r"/-!(.*?)-/", re.S)
STRUCT_DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)*(?:(?:protected|noncomputable)\s+)*structure\s+([A-Za-z0-9_']+)", re.M)
HELPER_DECL = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|partial)\s+)*def\s+(det|tr)\b", re.M)
CHOICE_RE = re.compile(
    r"\b(stated choices?|choices?|chosen|no choices?|without (?:a )?choice|choice-free|"
    r"forced|forces|forcing|dictionary|settles|recovers?|canonical|identifying|bijects?)\b",
    re.I,
)
READING_HEADER_RE = re.compile(
    r"(#\s*Reading:|Reading:|\*\*Reading[:.]\*\*|\*\*This\s+is\s+a\s+reading\.\*\*|"
    r"\*\*Declared\s+structure\s+\(why\s+this\s+is\s+a\s+reading\)\.\*\*|"
    r"\bThis\s+(?:file|module|reading)\s+(?:adds|selects)\b|"
    r"\*\*What\s+this\s+(?:reading\s+)?adds[:.]\*\*|"
    r"(?:^|\.\s+)Adds\s+(?:a|an|the|to|squared|nothing|concrete|linear|ring|signed|second-order|weighted|`2)\b)",
    re.M,
)
DRAFT_META_RE = re.compile(
    r"(no\s+guard\s+or\s+WALL|no\s+guard\s+entry|irrational\s+rational|"
    r"checked\s+with\s+Lean\s+4\.36\s+in\s+the\s+standalone\s+core\s+package)",
    re.I,
)
SANDWICH_LAYERS = {"Sums", "Cocycles", "Forms", "Fusion", "Tables", "Cited"}
GENERIC_STRUCT_CAP = {"Model": 12, "Datum": 6, "Witness": 6, "Config": 4, "State": 6, "Step": 4}
CANONICAL_SINGLETON_STRUCTS = {"M2": "ObeliskV6.Forms.HarmonicQuadruple"}


def scan(repo=None):
    """Return (all_mods, main_comp, islands, ungrounded_bridges, unlabelled_bridges, struct_mods)."""
    repo = pathlib.Path(repo) if repo else config.REPO
    core = repo / config.CORE_DIR
    rel = lambda f: f.relative_to(repo).as_posix()

    mod_files = {}
    for f in sorted((core / config.BASE_LIB).rglob("*.lean")):
        if f.is_file():
            m = config.module_of(rel(f))
            if m != config.BASE_LIB and config.source_of(m) == rel(f):
                mod_files[m] = f
    for folder in (core / config.LAYERED_LIB, repo / config.LAYERED_LIB):
        if not folder.is_dir():
            continue
        for f in sorted(folder.rglob("*.lean")):
            if f.is_file():
                m = config.module_of(rel(f))
                if config.area_of(m) is not None and config.source_of(m) == rel(f):
                    mod_files[m] = f

    all_mods = set(mod_files)
    dir_imports = {m: set() for m in all_mods}
    adj = collections.defaultdict(set)
    unlabelled_bridges = set()
    unlabelled_readings = set()
    draft_meta_hits = []
    struct_mods = collections.defaultdict(set)
    dup_helpers = set()

    for m, f in sorted(mod_files.items()):
        raw = f.read_text(encoding="utf-8")
        cleaned = strip(raw)
        for imp in IMPORT.findall(cleaned):
            if imp in all_mods and imp != m:
                dir_imports[m].add(imp)
                adj[m].add(imp)
                adj[imp].add(m)
        all_docs = DOCBLOCK.findall(raw)
        if m.startswith(f"{config.LAYERED_LIB}.Bridges."):
            docs = "\n".join(b for b in all_docs if "**Carried into v6**" not in b)
            if not docs.strip() or not CHOICE_RE.search(docs):
                unlabelled_bridges.add(m)
        if m.startswith(f"{config.BASE_LIB}.Readings."):
            first_doc = all_docs[0] if all_docs else ""
            if not first_doc.strip() or not READING_HEADER_RE.search(first_doc):
                unlabelled_readings.add(m)
        joined_docs = "\n".join(all_docs)
        hit = DRAFT_META_RE.search(joined_docs)
        if hit:
            draft_meta_hits.append((m, hit.group(0)))
        for sname in STRUCT_DECL.findall(cleaned):
            struct_mods[sname].add(m)
        if m.startswith(f"{config.LAYERED_LIB}.Bridges.") and HELPER_DECL.search(cleaned):
            dup_helpers.add(m)

    memo = {}
    def anc(m):
        if m in memo:
            return memo[m]
        vis = {m}
        memo[m] = vis
        for i in dir_imports[m]:
            vis |= anc(i)
        return vis

    ungrounded_bridges = set()
    for m in sorted(all_mods):
        if not m.startswith(f"{config.LAYERED_LIB}.Bridges."):
            continue
        reached = anc(m)
        reaches_base = any(x.startswith(f"{config.BASE_LIB}.") for x in reached)
        slayers = {config.area_of(x) for x in reached if config.area_of(x) in SANDWICH_LAYERS}
        if not (reaches_base or len(slayers) >= 2):
            ungrounded_bridges.add(m)

    anchor = f"{config.BASE_LIB}.Primitives"
    start = anchor if anchor in all_mods else (min(all_mods) if all_mods else None)
    main_comp = set()
    if start is not None:
        q = [start]
        main_comp.add(start)
        while q:
            x = q.pop()
            for y in adj[x]:
                if y not in main_comp:
                    main_comp.add(y)
                    q.append(y)
    islands = sorted(all_mods - main_comp)
    return (all_mods, main_comp, islands, sorted(ungrounded_bridges),
            sorted(unlabelled_bridges), struct_mods, memo,
            sorted(unlabelled_readings), draft_meta_hits, sorted(dup_helpers))


def _read_set(path):
    if not path.is_file():
        return None
    return {l.strip() for l in path.read_text(encoding="utf-8").splitlines()
            if l.strip() and not l.startswith("#")}


def _read_counts(path):
    if not path.is_file():
        return None
    out = {}
    for l in path.read_text(encoding="utf-8").splitlines():
        if not l.strip() or l.startswith("#"):
            continue
        k, v = l.split("\t", 1)
        out[k] = int(v)
    return out


def write(repo=None):
    repo = pathlib.Path(repo) if repo else config.REPO
    all_mods, main_comp, islands, ungrounded, unlabelled, struct_mods, _, _, _, dup_helpers = scan(repo)

    ib = repo / config.ISLANDS_BASELINE
    ib.parent.mkdir(parents=True, exist_ok=True)
    ib.write_text(
        "# Written by `python3 -m tools.obelisk unify --write`. Shrinking baseline: do not add rows.\n"
        "# Modules outside the connected component of Obelisk.Primitives.\n"
        + "".join(f"{m}\n" for m in islands),
        encoding="utf-8",
    )

    gb = repo / config.BRIDGES_GROUNDING_BASELINE
    gb.write_text(
        "# Written by `python3 -m tools.obelisk unify --write`. Shrinking baseline: do not add rows.\n"
        "# Legacy Bridges modules reaching neither Obelisk.* nor >=2 sandwich layers.\n"
        + "".join(f"{m}\n" for m in ungrounded),
        encoding="utf-8",
    )

    bb = repo / config.BRIDGES_CHOICE_BASELINE
    bb.write_text(
        "# Written by `python3 -m tools.obelisk unify --write`. Shrinking baseline: do not add rows.\n"
        "# Legacy Bridges modules whose /-! ... -/ header does not yet state choice or forcing.\n"
        + "".join(f"{m}\n" for m in unlabelled),
        encoding="utf-8",
    )

    dups = {k: len(v) for k, v in sorted(struct_mods.items()) if len(v) >= 2}
    db = repo / config.DUP_STRUCTS_BASELINE
    db.write_text(
        "# Written by `python3 -m tools.obelisk unify --write`. Shrinking baseline: do not raise counts.\n"
        "# <structure name><tab><distinct modules defining `structure <name>`>\n"
        + "".join(f"{k}\t{n}\n" for k, n in sorted(dups.items())),
        encoding="utf-8",
    )

    hb = repo / config.DUP_HELPERS_BASELINE
    hb.write_text(
        "# Written by `python3 -m tools.obelisk unify --write`. Shrinking baseline: do not add rows.\n"
        "# Legacy Bridges modules defining file-local `def det` or `def tr` helpers.\n"
        + "".join(f"{m}\n" for m in dup_helpers),
        encoding="utf-8",
    )

    print(f"unify: wrote baselines ({len(main_comp)}/{len(all_mods)} on spine, "
          f"{len(islands)} islands, {len(ungrounded)} single-layer Bridges, "
          f"{len(unlabelled)} unlabelled Bridges, {len(dups)} multi-module structure names, "
          f"{len(dup_helpers)} local det/tr Bridges)")
    return 0


def check_into(repo, bad):
    """Append any violations to `bad`; return summary line."""
    repo = pathlib.Path(repo) if repo else config.REPO
    (all_mods, main_comp, islands, ungrounded, unlabelled,
     struct_mods, scan_anc, unlabelled_readings, draft_meta_hits, dup_helpers) = scan(repo)

    ibase = _read_set(repo / config.ISLANDS_BASELINE)
    gbase = _read_set(repo / config.BRIDGES_GROUNDING_BASELINE)
    bbase = _read_set(repo / config.BRIDGES_CHOICE_BASELINE)
    dbase = _read_counts(repo / config.DUP_STRUCTS_BASELINE)
    hbase = _read_set(repo / config.DUP_HELPERS_BASELINE)
    if ibase is None or gbase is None or bbase is None or dbase is None or hbase is None:
        bad.append("unify baselines missing under tools/obelisk/data/; "
                   "run `python3 -m tools.obelisk unify --write`")
        return f"unify: {len(main_comp)}/{len(all_mods)} modules on the main spine (baselines missing)"

    new_islands = [m for m in islands if m not in ibase]
    for m in new_islands:
        bad.append(f"{m} ({config.source_of(m)}): disconnected island (reaches no module on the "
                   f"main spine); import or join a spine module instead of adding an orphan file")

    new_ungrounded = [
        m for m in ungrounded
        if m not in gbase and not any(imp in gbase for imp in scan_anc.get(m, ()))
    ]
    for m in new_ungrounded:
        bad.append(f"{m} ({config.source_of(m)}): Bridges module reaches neither Obelisk.* nor >=2 "
                   f"distinct sandwich layers; single-layer algebra belongs in that layer")

    new_unlabelled = [m for m in unlabelled if m not in bbase]
    for m in new_unlabelled:
        bad.append(f"{m} ({config.source_of(m)}): Bridges module header (`/-! ... -/`) does not "
                   f"state whether the join uses a stated choice or is forced")

    for m in unlabelled_readings:
        bad.append(f"{m} ({config.source_of(m)}): Readings module opening `/-! ... -/` header "
                   f"does not state what structure it adds (or inherits) beyond Obelisk/Primitives.lean")

    for m, phrase in draft_meta_hits:
        bad.append(f"{m} ({config.source_of(m)}): module header contains stale or contradictory "
                   f"draft text ({phrase!r})")

    dup_growth = 0
    for sname, canon_mod in sorted(CANONICAL_SINGLETON_STRUCTS.items()):
        mods = struct_mods.get(sname, set())
        extra = sorted(m for m in mods if m != canon_mod)
        if extra:
            dup_growth += 1
            bad.append(f"structure `{sname}` is locked to `{canon_mod}` alone, "
                       f"but re-declared in {', '.join(extra)}; import `{canon_mod}` or `LocalAlgebra`")
    for sname, mods in sorted(struct_mods.items()):
        if len(mods) < 2:
            continue
        cap = max(dbase.get(sname, 1), GENERIC_STRUCT_CAP.get(sname, 1))
        if len(mods) > cap:
            dup_growth += 1
            sample = ", ".join(sorted(mods)[:6])
            bad.append(f"structure `{sname}` is defined in {len(mods)} modules (baseline cap {cap}: "
                       f"{sample}): import the canonical structure or use `abbrev` instead of "
                       f"copying a new nominal `structure`")

    new_dup_helpers = [m for m in dup_helpers if m not in hbase]
    for m in new_dup_helpers:
        bad.append(f"{m} ({config.source_of(m)}): Bridges module defines file-local `def det` or "
                   f"`def tr` (not in dup_helpers.baseline); import `Forms.HarmonicQuadruple` / "
                   f"`Forms.Traceless` / `Forms.LocalAlgebra` instead")

    return (f"unify: {len(main_comp)}/{len(all_mods)} modules on the main spine "
            f"({len(islands)} legacy islands, {len(new_islands)} new; "
            f"{len(new_ungrounded)} single-layer new Bridges; "
            f"{len(new_unlabelled)} unlabelled new Bridges; "
            f"{dup_growth} duplicate-structure regressions; "
            f"{len(new_dup_helpers)} new local det/tr Bridges)")


def check(repo=None):
    bad = []
    line = check_into(repo, bad)
    print(line)
    for b in bad:
        print("  VIOLATION", b)
    print("unify: CLEAN" if not bad else f"unify: {len(bad)} violation(s)")
    return 0 if not bad else 2


def run(args):
    return write() if "--write" in args else check()
