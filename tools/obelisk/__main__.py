"""python3 -m tools.obelisk <command>, from the repo root.

  land <Module> [...] [--rebase]   add the import, build, write guard entries and WALL.md, fast gate
  gate fast [<Module> ...]         the quick checks and a build of what changed
  gate full                        everything for the two live packages; ends `check: ALL PASSED`
  gate archive                     build and check the archive package (archive/)
  where [<Module> | <layer> | <words>]   the package, folder and guard file a module belongs in
  guardgen <Module> [...]          write guard entries into each module's own guard file
  packages                         toolchain files, option blocks and shared revisions of the packages
  paths --check | --write          tracked paths that documents and scripts name
  unify [--check | --write]        spine connectivity, Bridges choice headers, canonical structures
  vocab [--check | --write | --verbose]   retired words across prose and Lean module headers
  lowest                           modules in the Mathlib layer that reach no Mathlib (report only)
  closed [<words>] [--json]        the closed routes in OPEN.md; with words, those that hold them all
  closed --check                   fail if a closed route lacks its bold title
  push [--allow-delete <path>] [--dry-run]   push to main only if no file on main is dropped
  names [--check | --write-closure]   frozen names of the core package: check them, or snapshot them
  certs                            list cert.toml files (stub)
  port [--dry-run]                 move files at places that moved into core/ (git mv), add missing root imports
  depgraph [--out <dir>] [--force]   the declaration dependency graph, read from the checked build
  sat                              for each proved theorem, ask Lean whether its hypotheses can be met
"""
import os, sys

from . import certs, closed, config, depgraph, gate, guardgen, land, lowest, names, packages, paths, port, push, sat, unify, vocab, where


def main(argv):
    if not argv or argv[0] in ("-h", "--help", "help"):
        print(__doc__)
        return 0 if argv else 2
    os.environ["PATH"] = os.path.expanduser("~/.elan/bin") + os.pathsep + os.environ.get("PATH", "")
    cmd, rest = argv[0], argv[1:]
    table = {
        "land": lambda: land.run(rest),
        "gate": lambda: gate.run(rest),
        "where": lambda: where.run(rest),
        "guardgen": lambda: guardgen.run(rest) if rest else 2,
        "packages": packages.check,
        "paths": lambda: paths.run(rest),
        "unify": lambda: unify.run(rest),
        "vocab": lambda: vocab.run(rest),
        "lowest": lambda: lowest.run(rest),
        "closed": lambda: closed.run(rest),
        "names": lambda: names.run(rest),
        "certs": lambda: certs.run(rest),
        "port": lambda: port.run(rest),
        "push": lambda: push.run(rest),
        "depgraph": lambda: depgraph.run(rest),
        "sat": lambda: sat.run(rest),
    }
    if cmd not in table:
        print(f"unknown command '{cmd}'\n{__doc__}")
        return 2
    return table[cmd]()


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
