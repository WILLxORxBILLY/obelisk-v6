# depgraph branch: state at the wrap-up, 11 December 2026

**What it is.** `python3 -m tools.obelisk depgraph` writes the declaration dependency graph of the two live
packages. It reads the compiled environment and builds nothing.
- `tools/depgraph/DepGraph.lean`, run with `lake env lean --run`, writes one JSON line per declaration.
  Each line holds the project declarations the statement uses, the ones only the proof uses, the outside
  constants the statement names, and the docstring and line.
- `tools/depgraph/analyze.py` turns those lines into `graph.json` and `graph.graphml`. They hold:
  - the closures and formal joins;
  - the layer table and the shared objects;
  - the area flow and the area connection test;
  - a layered module layout.
- The definitions of every quantity are in the docstring of `analyze.py`.

**What is verified.** The Lean script and `analyze.py` ran on main at 9868344, outside the CLI wrapper:
- 10,693 declarations, 22,536 statement edges and 17,185 proof edges;
- 102 formal joins;
- about 22 s and 7.5 GB.

That output is published as the dependency-graph page.

**What is not verified.** The wrapper `tools/obelisk/depgraph.py` has not completed a run. Its one attempt
waited behind a push for the build lock, then was stopped for the wrap-up. The full check has not been run
on this branch, so nothing is on main.

## Next
1. Run `python3 -m tools.obelisk depgraph` once, with a build whose full check passed on HEAD, and confirm it
   writes `graph.json`.
2. Run `bash scripts/check.sh`, drop the "WIP:" commit message, and push to main with
   `python3 -m tools.obelisk push`.
3. Rerun the graph after the final-pass integration lands, so it counts the final state of main.
