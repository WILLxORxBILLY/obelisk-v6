"""Write the guard entries of whole modules, from Lean's own output.

  python3 -m tools.obelisk guardgen Obelisk.Readings.Foo ObeliskV6.Fusion.Bar ...

Each module has its own guard file at the mirror path inside its own package
(`config.guard_file_of`): the guard file of `ObeliskV6.Fusion.Bar` is
`core/Guardrails/ObeliskV6/Fusion/Bar.lean`, and the guard file of `ObeliskV6.Analysis.Bar` is
`Guardrails/ObeliskV6/Analysis/Bar.lean`. For each module: `#print` every
`def`/`abbrev`/`structure`/`inductive`/`class`, and `#print axioms` + `#check` every
`theorem`/`lemma`, with names resolved through the module's `namespace` blocks. `private`
declarations are skipped. A definition that already has a `#print equations` entry is left alone.
If the module has no guard file, one is made, importing the module and nothing else. If it has
one, the missing entries are added at its end and the entries already there are not touched. Then
the import block of `Guardrails.lean` is written again from the guard files on disk, sorted, so
the new guard file is built. No file shared between modules is edited apart from that one line.
Needs a built tree (`lake build <modules>` first).

Lean is run on a probe file in a temporary folder made for this run, one probe for each module,
with the imports and options of that module's guard file, so the text recorded is the text the
guard file prints. Every failure is reported, not only the first, and nothing is written unless
every module succeeds.

`scripts/layers.py` reads declarations with the same `decls` and fails the check when one has no
entry, so the generator and the check cannot disagree about what a declaration is.

The archive (`archive/`, its own package) keeps one guard file for each part. For it, from
`archive/`: python3 ../scripts/guardgen.py ArchiveGuardrails/<part>.lean <Module> ...
"""
import json, pathlib, re, subprocess, sys, tempfile

from . import config
from .source import strip

MODS = r"(?:private|protected|noncomputable|partial)"
KINDS = r"theorem|lemma|def|abbrev|structure|inductive|class"
DECL = re.compile(rf"^(?:@\[[^\]]*\]\s*)*((?:{MODS}\s+)*)({KINDS})\s+([^\s(:{{\[]+)")
# A line that starts a declaration of one of KINDS in any layout. One that DECL does not read
# (an indented `theorem`, say) is reported, so no declaration is skipped silently.
LOOSE = re.compile(rf"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:{MODS}|unsafe|scoped|local)\s+)*(?:{KINDS})\b")
PROVED = ("theorem", "lemma")
PROBE_OPTIONS = "set_option pp.funBinderTypes true\nset_option pp.coercions.types true\n"


def decls(path):
    """(found, unread). found: the public declarations of one file as (kind, full name).
    unread: (line number, text) of each line that starts a declaration in a form not read here.
    Not read at all: `instance`, `example`, and anything a macro or `deriving` generates."""
    ns, found, unread = [], [], []
    for ln, line in enumerate(strip(pathlib.Path(path).read_text()).splitlines(), 1):
        m = re.match(r"^namespace\s+(\S+)", line)
        if m: ns.append(m.group(1)); continue
        m = re.match(r"^end\s+(\S+)\s*$", line)
        if m and ns and ns[-1] == m.group(1): ns.pop(); continue
        m = DECL.match(line)
        if not m:
            if LOOSE.match(line): unread.append((ln, line.strip()))
            continue
        if "private" in m.group(1).split():
            continue
        kind, name = m.group(2), m.group(3)
        full = ".".join(ns + [name]) if not name.startswith("_root_.") else name[7:]
        found.append((kind, full))
    return found, unread


def missing(kind, full, text):
    """The guard commands for one declaration that `text` (a guard file) does not hold."""
    held = lambda cmd: f"#guard_msgs in\n{cmd}\n" in text
    if kind in PROVED:
        cmds = [f"#print axioms {full}", f"#check {full}"]
    elif held(f"#print equations {full}"):
        cmds = []
    else:
        cmds = [f"#print {full}"]
    return [c for c in cmds if not held(c)]


# The parts of a guard file. A section header is `/-! ## Title — `path` -/` or the older
# `/-! ## `path` -/`; an entry is the text Lean printed, the command and the name.
SECTION = re.compile(r"/-! ## (?:(.*?) — `(.*?)`|`(.*?)`) -/\n")
ANY_SECTION = re.compile(r"^/-! ##[^\n]*$", re.M)
ENTRY = re.compile(r"/--\s*info: (.*?)\s*-/\s*#guard_msgs in\s+(#\w+(?: axioms| equations)?) (\S+)", re.S)
IMPORT_LINE = re.compile(r"^import (\S+)[^\n]*\n", re.M)
MODULE_DOC = re.compile(r"/-!.*?-/", re.S)


def section_header(mod):
    return f"/-! ## {mod} — `{config.source_of(mod)}` -/"


def preamble_of(text):
    """(imports, context lines) of a guard file: what stands before its first section or entry.
    The context lines are everything there that is not an import or a `/-! ... -/` comment:
    the `set_option` lines that fix how Lean prints."""
    ends = [m.start() for m in (SECTION.search(text), ENTRY.search(text)) if m]
    pre = text[:min(ends)] if ends else text
    imports = IMPORT_LINE.findall(pre)
    rest = MODULE_DOC.sub("", IMPORT_LINE.sub("", pre))
    return imports, [l.rstrip() for l in rest.splitlines() if l.strip()]


def render(mod, sections_text, imports=None, context=None):
    """The text of the guard file of `mod`. `sections_text` is everything after the preamble."""
    imports = [mod] + [i for i in (imports or []) if i != mod]
    context = PROBE_OPTIONS.splitlines() if context is None else context
    out = "\n".join(f"import {i}" for i in imports) + "\n\n"
    out += f"/-! # Guard entries for `{mod}`. See `{config.GUARD_AGGREGATOR}` for the rules. -/\n"
    if context:
        out += "\n" + "\n".join(context) + "\n"
    return out + "\n" + sections_text.strip("\n") + "\n"


AGGREGATOR_DOC = """
/-!
# Guardrails — the one list of results the root stands behind

`lake build` fails if anything registered here changes. Each entry is checked by `#guard_msgs`,
which compares Lean's exact output:

* `#print` of a definition: the definition itself. A theorem about `h` means nothing if `h` moves.
* `#print axioms` of a theorem: its axiom footprint. A new axiom or a `sorry` changes it.
* `#check` of a theorem: its statement, with binder and cast types shown.

Allowed axioms: `propext`, `Classical.choice`, `Quot.sound`, and nothing else.

One guard file for each module, at the mirror path inside the module's own package. The core
package (`core/`, no Mathlib) holds the guard files of its modules: the guard file of
`ObeliskV6.Fusion.Ising` is `core/Guardrails/ObeliskV6/Fusion/Ising.lean`, and `lake build` in
`core/` checks it with no Mathlib present. The guard file of a module of the root package is here:
`Guardrails/ObeliskV6/Analysis/Bethe.lean` for `ObeliskV6.Analysis.Bethe`. The guard module of
`X` is `Guardrails.X` in both packages. A guard file imports its module and nothing else, so Lean
prints a core-only module with core notation, the same with or without Mathlib in the build.
A new module adds a new guard file and one import line here; it edits no other guard file.

The import lines of this file are generated (`python3 -m tools.obelisk guardgen <Module>`, which
`python3 -m tools.obelisk land <Module>` runs): one for each guard file, sorted.

Rules (`scripts/layers.py` checks them):
* no module of `Obelisk` or `ObeliskV6` imports a guard module;
* every module has exactly one guard file, at its mirror path, and that file imports it;
* there is no guard file without a module;
* this file imports every guard file and nothing else;
* every public theorem and definition of a module has its entries in the module's guard file.

`Guardrails/Smoke/` guards the dependency smoke test (`test/Smoke/`), which is not a result.
The guard entries of the archive are in its own package: `archive/ArchiveGuardrails/`.

To add a result: `python3 -m tools.obelisk land <Module>` writes its entries, with the output
Lean prints. Do not put `#print axioms` lists in the modules themselves.
-/
"""


def write_aggregator(repo=None, standard_text=False):
    """Write the import block of Guardrails.lean from the guard files on disk, sorted. What
    follows the imports is kept, unless `standard_text` is set or there is none: then it is
    AGGREGATOR_DOC. True if the file changed."""
    repo = pathlib.Path(repo) if repo else config.REPO
    agg = repo / config.GUARD_AGGREGATOR
    old = agg.read_text() if agg.is_file() else ""
    rest = IMPORT_LINE.sub("", old).strip("\n")
    rest = "\n" + rest + "\n" if rest and not standard_text else AGGREGATOR_DOC
    new = "".join(f"import {config.module_of(g)}\n" for g in config.guard_files(repo)) + rest
    if new != old:
        agg.write_text(new)
    return new != old


def probe(imports, context, cmds, repo):
    """Run Lean on `cmds` after the given imports and option lines. Returns ({index of command:
    [messages]}, failures)."""
    head = "\n".join(f"import {m}" for m in imports) + "\n" + "".join(l + "\n" for l in context)
    first = head.count("\n") + 1
    with tempfile.TemporaryDirectory(prefix="guardgen-") as tmpdir:
        tmp = pathlib.Path(tmpdir) / "probe.lean"
        tmp.write_text(head + "\n".join(cmds) + "\n")
        r = subprocess.run(["lake", "env", "lean", "--json", str(tmp)],
                           capture_output=True, text=True, cwd=str(repo))
    by_index, failures, n_json = {}, [], 0
    for line in r.stdout.splitlines():
        if not line.startswith("{"): continue
        m = json.loads(line)
        n_json += 1
        k = m["pos"]["line"] - first
        if m["severity"] == "error":
            what = cmds[k] if 0 <= k < len(cmds) else "the probe header"
            failures.append(f"ERROR line {m['pos']['line']} ({what}): {m['data']}")
            continue
        if "module system" in m["data"]: continue
        by_index.setdefault(k, []).append(m["data"])
    if not n_json and r.returncode != 0:
        failures.append(f"lean did not run (exit {r.returncode}): {(r.stderr or r.stdout).strip()}")
    return by_index, failures


def entries_text(cmds, by_index):
    """(the entries as text, failures) for commands probed by `probe`."""
    out, failures = [], []
    for k, cmd in enumerate(cmds):
        got = by_index.get(k)
        if not got or len(got) != 1:
            failures.append(f"BAD {cmd}: {got}")
            continue
        out += ["", "/--", "info: " + got[0].rstrip("\n"), "-/", "#guard_msgs in", cmd]
    return "\n".join(out) + "\n", failures


def wanted(mods, text_of, repo):
    """({module: [missing commands]}, failures); `text_of(mod)` is the guard text held for it."""
    cmds, failures = {}, []
    for mod in mods:
        src = config.source_of(mod)
        if not (repo / src).is_file():
            failures.append(f"{src}: no such file for module {mod}")
            continue
        found, unread = decls(repo / src)
        for ln, line in unread:
            failures.append(f"{src}:{ln}: a declaration in a form guardgen does not read: {line}")
        text = text_of(mod)
        cmds[mod] = [cmd for kind, full in found for cmd in missing(kind, full, text)]
    return cmds, failures


def generate_modules(mods, repo=None):
    """Write the missing entries of each module into that module's own guard file (made if it is
    not there), then the import block of the aggregator. Returns the list of failures (empty =
    done); nothing is written when there is one."""
    repo = pathlib.Path(repo) if repo else config.REPO
    mods = list(dict.fromkeys(mods))
    failures = [f"{mod}: not a module of a declared layer, so it has no guard file "
                f"(see LAYERS in tools/obelisk/config.py)"
                for mod in mods if config.guard_file_of(mod) is None]
    if failures:
        return failures
    held = {}
    for mod in mods:
        g = repo / config.guard_file_of(mod)
        held[mod] = g.read_text() if g.is_file() else None
    cmds, failures = wanted(mods, lambda mod: held[mod] or "", repo)
    if failures:
        return failures
    writes = {}
    for mod in mods:
        text = held[mod]
        if text is None:
            imports, context = [mod], PROBE_OPTIONS.splitlines()
        else:
            imports, context = preamble_of(text)
            if mod not in imports:
                failures.append(f"{config.guard_file_of(mod)}: does not import {mod}")
                continue
        if not cmds[mod]:
            if text is None:
                writes[mod] = render(mod, section_header(mod), imports, context)
            continue
        by_index, bad = probe(imports, context, cmds[mod], repo)
        new, bad2 = entries_text(cmds[mod], by_index) if not bad else ("", [])
        failures += bad + bad2
        if bad or bad2:
            continue
        if text is None:
            writes[mod] = render(mod, section_header(mod) + "\n" + new, imports, context)
        else:
            marks = ANY_SECTION.findall(text)
            again = "" if marks and marks[-1] == section_header(mod) else "\n" + section_header(mod) + "\n"
            writes[mod] = text.rstrip("\n") + "\n" + again + new
    if failures:
        return failures
    for mod in mods:
        g = config.guard_file_of(mod)
        if mod in writes:
            (repo / g).parent.mkdir(parents=True, exist_ok=True)
            (repo / g).write_text(writes[mod])
            print(f"{g}: {len(cmds[mod])} entries" + (" (new file)" if held[mod] is None else ""))
        else:
            print(f"{g}: 0 new entries (all already guarded)")
    if write_aggregator(repo):
        print(f"{config.GUARD_AGGREGATOR}: import block written again from the guard files")
    return []


def generate(gfile, mods, repo=None):
    """Append the missing entries for `mods` to the one guard file `gfile`. This is the layout of
    the archive (one guard file for each part). Returns the list of failures (empty = done); the
    guard file is written only when there are none."""
    repo = pathlib.Path(repo) if repo else config.REPO
    gfile = pathlib.Path(gfile)
    try:
        shown = gfile.resolve().relative_to(repo.resolve())
    except ValueError:
        shown = gfile
    text = gfile.read_text()
    by_mod, failures = wanted(mods, lambda mod: text, repo)
    if failures:
        return failures
    cmds = [(mod, cmd) for mod in mods for cmd in by_mod[mod]]
    if not cmds:
        print(f"{shown}: 0 new entries for {len(mods)} modules (all already guarded)")
        return []
    by_index, failures = probe(mods, PROBE_OPTIONS.splitlines(), [c for _, c in cmds], repo)
    if failures:
        return failures
    imports = [l for l in text.splitlines() if l.startswith("import ")]
    new_imports = [f"import {m}" for m in mods if f"import {m}" not in imports]
    if new_imports:
        if not imports:
            return [f"{shown}: no import line to add after; the guard file needs its header first"]
        idx = text.find(imports[-1]) + len(imports[-1])
        text = text[:idx] + "\n" + "\n".join(new_imports) + text[idx:]
    out, cur = [], None
    for k, (mod, cmd) in enumerate(cmds):
        if mod != cur:
            cur = mod
            out += ["", f"/-! ## {mod} — `{mod.replace('.', '/')}.lean` -/"]
        got = by_index.get(k)
        if not got or len(got) != 1:
            failures.append(f"BAD {cmd}: {got}")
            continue
        out += ["", "/--", "info: " + got[0].rstrip("\n"), "-/", "#guard_msgs in", cmd]
    if failures:
        return failures
    gfile.write_text(text.rstrip("\n") + "\n" + "\n".join(out) + "\n")
    print(f"{shown}: {len(cmds)} entries for {len(mods)} modules")
    return []


def report(failures):
    for f in failures:
        print(f, file=sys.stderr)
    if failures:
        print(f"guardgen: {len(failures)} failure(s); nothing written", file=sys.stderr)
    return 2 if failures else 0


def run(mods):
    """Entry for `python3 -m tools.obelisk guardgen`: each module into its own guard file."""
    return report(generate_modules(mods))


def main_with_file(argv):
    """Entry for `scripts/guardgen.py <guard file> <Module> ...`. In the live package each module
    has its own guard file, so a `Guardrails/...` argument is not needed and is ignored. In the
    archive the guard file given is the one written."""
    if len(argv) < 2 and not (argv and not argv[0].endswith(".lean")):
        print("usage: guardgen.py <Module> [<Module> ...]\n"
              "       (from archive/) guardgen.py ArchiveGuardrails/<part>.lean <Module> [...]",
              file=sys.stderr)
        return 2
    cwd = pathlib.Path.cwd()
    if not argv[0].endswith(".lean"):
        return report(generate_modules(argv, repo=cwd))
    if config.GUARD_LIB in pathlib.PurePath(argv[0]).parts[:2]:
        print(f"guardgen: note: {argv[0]} is ignored; each module has its own guard file under "
              f"{' or '.join(d + '/' for d in config.guard_dirs())}, at the mirror of its path")
        return report(generate_modules(argv[1:], repo=cwd))
    return report(generate(argv[0], argv[1:], repo=cwd))
