"""The declaration dependency graph of the two live packages, read from the compiled environment.

  python3 -m tools.obelisk depgraph [--out <dir>] [--force]

It builds nothing. It loads the .olean files of the last build and needs that build to be the one
whose full check passed on HEAD (the stamp `push` reads); --force skips that test. It takes the
machine-wide build lock while Lean runs (about half a minute and 7.5 GB at 10 December's size).

Two steps, each runnable on its own:
  1. tools/depgraph/DepGraph.lean, run with `lake env lean --run`, writes one JSON line per
     user-facing declaration: its kind, module, docstring, line, the project declarations its
     statement uses, those only its proof uses, and the outside constants its statement names.
  2. tools/depgraph/analyze.py turns those lines into graph.json (closures, formal joins, layer
     table, shared objects, area flow, the area connection test, a layered module layout) and
     graph.graphml (GraphML, for Gephi, yEd or networkx).
The definitions of every quantity are in the docstring of tools/depgraph/analyze.py.
Output goes to <dir>, by default .lake/depgraph, which git does not track.
"""
import json, os, subprocess, sys

from . import config, machinelock, push

HERE = config.REPO / "tools" / "depgraph"


def run(args):
    force = "--force" in args
    out = config.REPO / ".lake" / "depgraph"
    if "--out" in args:
        out = config.REPO / args[args.index("--out") + 1]
    head = subprocess.run(["git", "rev-parse", "HEAD"], cwd=str(config.REPO), capture_output=True,
                          text=True, check=True).stdout.strip()
    stamp = push.STAMP.read_text().strip() if push.STAMP.is_file() else ""
    if stamp != head and not force:
        print(f"depgraph: the last full check passed on {stamp[:7] or 'nothing'}, not on HEAD {head[:7]}.\n"
              "Run `bash scripts/check.sh` first (or pass --force to read the build as it is).")
        return 1
    out.mkdir(parents=True, exist_ok=True)
    decls = out / "decls.jsonl"
    with machinelock.held("depgraph"):
        with open(decls, "w") as f:
            r = subprocess.run(["lake", "env", "lean", "--run", str(HERE / "DepGraph.lean"),
                                config.BASE_LIB, config.LAYERED_LIB], cwd=str(config.REPO), stdout=f)
    if r.returncode != 0:
        print("depgraph: the extraction failed")
        return r.returncode
    meta = json.dumps({"commit": head[:7], "source": f"the build whose full check passed on {head[:7]}" if stamp == head
                       else f"the build in this worktree, read as it is at {head[:7]}"})
    r = subprocess.run([sys.executable, str(HERE / "analyze.py"), str(decls), str(out / "graph.json"), meta])
    if r.returncode == 0:
        print(f"depgraph: wrote {out / 'graph.json'} and {out / 'graph.graphml'}")
    return r.returncode
