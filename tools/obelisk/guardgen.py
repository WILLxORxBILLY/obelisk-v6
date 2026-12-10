"""Append guard entries for whole modules to a guard file, from Lean's own output.

  python3 -m tools.obelisk guardgen Obelisk.Readings.Foo ObeliskV6.Fusion.Bar ...

The guard file of each module comes from `config.guard_file_of`. For each module: `#print` every
`def`/`abbrev`/`structure`/`inductive`/`class`, and `#print axioms` + `#check` every
`theorem`/`lemma`, with names resolved through the module's `namespace` blocks. `private`
declarations are skipped. A definition that already has a `#print equations` entry is left alone.
The module's import is added to the guard file if missing, and one section per module is appended
at the end. Existing entries are never touched, so the command can be run for one module without
regenerating the rest. Needs a built tree (`lake build <modules>` first).

Lean is run on a probe file in a temporary folder made for this run, so two runs at the same
time (two worktrees, two bots) never share a file. Every failure is reported, not only the first.

`scripts/layers.py` reads declarations with the same `decls` and fails the check when one has no
entry, so the generator and the check cannot disagree about what a declaration is.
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


def generate(gfile, mods, repo=None):
    """Append the missing entries for `mods` to the guard file `gfile`. Returns the list of
    failures (empty = done); the guard file is written only when there are none."""
    repo = pathlib.Path(repo) if repo else config.REPO
    gfile = pathlib.Path(gfile)
    try:
        shown = gfile.resolve().relative_to(repo.resolve())
    except ValueError:
        shown = gfile
    text = gfile.read_text()
    cmds, failures = [], []
    for mod in mods:
        src = config.source_of(mod)
        if not (repo / src).is_file():
            failures.append(f"{src}: no such file for module {mod}")
            continue
        found, unread = decls(repo / src)
        for ln, line in unread:
            failures.append(f"{src}:{ln}: a declaration in a form guardgen does not read: {line}")
        for kind, full in found:
            cmds += [(mod, cmd) for cmd in missing(kind, full, text)]
    if failures:
        return failures
    if not cmds:
        print(f"{shown}: 0 new entries for {len(mods)} modules (all already guarded)")
        return []
    probe = "\n".join(f"import {m}" for m in mods) + "\n" + PROBE_OPTIONS
    first = probe.count("\n") + 1
    probe += "\n".join(c for _, c in cmds) + "\n"
    with tempfile.TemporaryDirectory(prefix="guardgen-") as tmpdir:
        tmp = pathlib.Path(tmpdir) / "probe.lean"
        tmp.write_text(probe)
        r = subprocess.run(["lake", "env", "lean", "--json", str(tmp)],
                           capture_output=True, text=True, cwd=str(repo))
    by_line, n_json = {}, 0
    for line in r.stdout.splitlines():
        if not line.startswith("{"): continue
        m = json.loads(line)
        n_json += 1
        ln = m["pos"]["line"]
        if m["severity"] == "error":
            k = ln - first
            what = cmds[k][1] if 0 <= k < len(cmds) else "the probe header"
            failures.append(f"ERROR line {ln} ({what}): {m['data']}")
            continue
        if "module system" in m["data"]: continue
        by_line.setdefault(ln, []).append(m["data"])
    if not n_json and r.returncode != 0:
        failures.append(f"lean did not run (exit {r.returncode}): {(r.stderr or r.stdout).strip()}")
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
        got = by_line.get(first + k)
        if not got or len(got) != 1:
            failures.append(f"BAD {cmd}: {got}")
            continue
        out += ["", "/--", "info: " + got[0].rstrip("\n"), "-/", "#guard_msgs in", cmd]
    if failures:
        return failures
    gfile.write_text(text.rstrip("\n") + "\n" + "\n".join(out) + "\n")
    print(f"{shown}: {len(cmds)} entries for {len(mods)} modules")
    return []


def group_by_guard_file(mods):
    """({guard file: [modules]}, failures), in the order the modules were given."""
    groups, failures = {}, []
    for mod in mods:
        g = config.guard_file_of(mod)
        if g is None:
            failures.append(f"{mod}: not a module of a declared layer, so it has no guard file "
                            f"(see LAYERS in tools/obelisk/config.py)")
        else:
            groups.setdefault(g, []).append(mod)
    return groups, failures


def report(failures):
    for f in failures:
        print(f, file=sys.stderr)
    if failures:
        print(f"guardgen: {len(failures)} failure(s); nothing written", file=sys.stderr)
    return 2 if failures else 0


def run(mods):
    """Entry for `python3 -m tools.obelisk guardgen`: each module into its own guard file."""
    groups, failures = group_by_guard_file(mods)
    if not failures:
        for g, ms in groups.items():
            failures += generate(config.REPO / g, ms)
    return report(failures)


def main_with_file(argv):
    """Entry for `scripts/guardgen.py <guard file> <Module> ...` (the guard file is given)."""
    if len(argv) < 2:
        print("usage: guardgen.py Guardrails/<Layer>.lean <Module> [<Module> ...]", file=sys.stderr)
        return 2
    return report(generate(argv[0], argv[1:], repo=pathlib.Path.cwd()))
