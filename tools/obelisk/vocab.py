"""Count and enforce retired vocabulary across prose documents and Lean `/-! ... -/` module headers.

  python3 -m tools.obelisk vocab [--verbose]   report counts across prose and Lean headers (exit 0)
  python3 -m tools.obelisk vocab --check       fail if any file exceeds tools/obelisk/data/vocab.baseline
  python3 -m tools.obelisk vocab --write       write tools/obelisk/data/vocab.baseline from HEAD

The word list is the `[[word]]` tables of `ontology/vocabulary.toml` (the controlled vocabulary;
its `[[term]]` tables say which chosen word replaces each retired one):

  [[word]]
  name = "apex"
  pattern = '\\bapex\\b'     # a Python regular expression, matched without regard to case
  scope = "prose"            # "prose": every line outside code fences; "heading": heading lines

Not counted: code fences, inline code (a Lean identifier, a path or a command), lines between
`<!-- vocab: off -->` and `<!-- vocab: on -->`, `**Carried into v6**` provenance banners, and
citation/provenance lines starting with `Source:`, `Sources:`, `Prior work`, or `Provenance`.
"""
import collections, re

from . import config, tomlsub

DEFAULT = [
    {"name": "cone as the subject of a heading", "pattern": r"\bcones?\b", "scope": "heading"},
    {"name": "apex",       "pattern": r"\bapex\b",        "scope": "prose"},
    {"name": "45°",        "pattern": r"45\s*°",          "scope": "prose"},
    {"name": "wall",       "pattern": r"\bwalls?\b",      "scope": "prose"},
    {"name": "interface",  "pattern": r"\binterfaces?\b", "scope": "prose"},
    {"name": "primitives", "pattern": r"\bprimitives?\b", "scope": "prose"},
]

DOCBLOCK = re.compile(r"/-!(.*?)-/", re.S)
PROVENANCE_LINE = re.compile(r"^\s*(?:\*\*)?(?:Sources?|Prior work|Provenance)\b", re.I)


def words():
    f = config.REPO / config.VOCABULARY_FILE
    if f.is_file():
        return tomlsub.load(f).get("word", []), config.VOCABULARY_FILE
    return DEFAULT, "the built-in list"


def prose_lines(text, start_ln=1):
    """(line number, line, is a heading) for each counted line, inline code removed."""
    fenced = off = False
    for offset, line in enumerate(text.splitlines()):
        ln = start_ln + offset
        if line.lstrip().startswith("```"):
            fenced = not fenced
            continue
        m = re.match(r"\s*<!--\s*vocab:\s*(on|off)\s*-->\s*$", line)
        if m:
            off = m.group(1) == "off"
            continue
        if not fenced and not off:
            stripped = re.sub(r"`[^`]*`", " ", line)
            if PROVENANCE_LINE.match(stripped):
                continue
            yield ln, stripped, line.lstrip().startswith("#")


def lean_doc_lines(text):
    """Yield counted prose lines inside `/-! ... -/` module/section docblocks of a Lean file."""
    for m in DOCBLOCK.finditer(text):
        blk = m.group(1)
        if "**Carried into v6**" in blk:
            continue
        start_ln = text[:m.start()].count("\n") + 1
        yield from prose_lines(blk, start_ln=start_ln)


def target_files():
    """Sorted `(rel_path, kind)` pairs: `'prose'` for markdown docs, `'lean'` for live modules."""
    out = {}
    for g in config.PROSE:
        for f in config.REPO.glob(g):
            if f.is_file():
                out[f.relative_to(config.REPO).as_posix()] = "prose"
    core = config.REPO / config.CORE_DIR
    for root in (core / config.BASE_LIB, core / config.LAYERED_LIB, config.REPO / config.LAYERED_LIB):
        if not root.is_dir():
            continue
        for f in root.rglob("*.lean"):
            if f.is_file():
                rel = f.relative_to(config.REPO).as_posix()
                mod = config.module_of(rel)
                if config.source_of(mod) == rel:
                    out[rel] = "lean"
    return sorted(out.items())


def collect():
    wordlist, source = words()
    files = target_files()
    total = {w["name"]: 0 for w in wordlist}
    per_file = {}
    file_counts = collections.Counter()
    n_prose = sum(1 for _, k in files if k == "prose")
    n_lean = sum(1 for _, k in files if k == "lean")
    for rel, kind in files:
        text = (config.REPO / rel).read_text(encoding="utf-8")
        it = prose_lines(text) if kind == "prose" else lean_doc_lines(text)
        for ln, line, heading in it:
            for w in wordlist:
                if w.get("scope", "prose") == "heading" and not heading:
                    continue
                n = len(re.findall(w["pattern"], line, re.I))
                if n:
                    total[w["name"]] += n
                    file_counts[rel] += n
                    per_file.setdefault(rel, {}).setdefault(w["name"], []).append(ln)
    return wordlist, source, n_prose, n_lean, total, per_file, file_counts


def read_baseline():
    f = config.REPO / config.VOCAB_BASELINE
    if not f.is_file():
        return None
    out = {}
    for line in f.read_text(encoding="utf-8").splitlines():
        if not line.strip() or line.startswith("#"):
            continue
        rel, cnt = line.split("\t", 1)
        out[rel] = int(cnt)
    return out


def write():
    _, source, n_prose, n_lean, total, _, file_counts = collect()
    f = config.REPO / config.VOCAB_BASELINE
    f.parent.mkdir(parents=True, exist_ok=True)
    head = (
        "# Written by `python3 -m tools.obelisk vocab --write`. Shrinking baseline: do not raise counts.\n"
        "# <path><tab><retired-word hits allowed>\n"
    )
    rows = "".join(f"{rel}\t{cnt}\n" for rel, cnt in sorted(file_counts.items()) if cnt > 0)
    f.write_text(head + rows, encoding="utf-8")
    print(f"vocab: wrote {config.VOCAB_BASELINE} ({len(file_counts)} files with legacy hits, "
          f"{sum(total.values())} total across {n_prose} prose docs and {n_lean} Lean modules; "
          f"words from {source})")
    return 0


def check(verbose=False):
    base = read_baseline()
    if base is None:
        print(f"vocab: no baseline at {config.VOCAB_BASELINE}; run `python3 -m tools.obelisk vocab --write`")
        return 2
    _, source, n_prose, n_lean, total, per_file, file_counts = collect()
    regressions = []
    for rel, cnt in sorted(file_counts.items()):
        allowed = base.get(rel, 0)
        if cnt > allowed:
            regressions.append((rel, cnt, allowed, per_file.get(rel, {})))
    print(f"vocab: {n_prose} prose docs + {n_lean} Lean module headers, words from {source}: "
          f"{sum(total.values())} legacy hit(s), {len(regressions)} regression(s)")
    if verbose:
        for name, n in total.items():
            if n:
                print(f"  {n:5d}  {name}")
    for rel, cnt, allowed, hits in regressions:
        details = "; ".join(f"{name} at line(s) {', '.join(map(str, lns))}"
                            for name, lns in sorted(hits.items()))
        print(f"  VIOLATION {rel}: {cnt} retired-word hit(s) (baseline {allowed}): {details} "
              f"(see ontology/vocabulary.toml)")
    print("vocab: CLEAN" if not regressions else "vocab: FAILED")
    return 0 if not regressions else 2


def report(verbose=False):
    _, source, n_prose, n_lean, total, per_file, _ = collect()
    print(f"vocab: {n_prose} prose documents + {n_lean} Lean module headers, words from {source}")
    for name, n in total.items():
        print(f"  {n:5d}  {name}")
    if verbose:
        for rel, hits in sorted(per_file.items()):
            for name, lns in hits.items():
                print(f"  {rel}: {name}: lines {', '.join(map(str, lns))}")
    print(f"vocab: {sum(total.values())} use(s) of retired words")
    return 0


def run(args=(), verbose=False):
    if isinstance(args, bool):
        verbose = args
        args = ()
    if "--write" in args:
        return write()
    if "--check" in args:
        return check(verbose=verbose or "--verbose" in args)
    return report(verbose=verbose or "--verbose" in args)
