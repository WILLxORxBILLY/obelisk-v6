# BM-009 closure and next target

## Closed target

The balanced common-three-state minimax problem is closed:

    d(3^(-1/4),3^(-1/4),1/2)
      = epsilon_star = 0.004858736615672332400997... .

Every minimizer is the original exact center or its stationary dual, up to
latent permutation and simultaneous signed-preparation/readout reversal.
The new proof combines global gate confinement, two exhaustive coarse image
boxes, and 230 exact rational coordinate bounds that contract both boxes into
the accepted BM-008 strict local regions. There were two passes per region
and no subdivisions. Both new proof stages replay without a solver.

The new global linear stability corollary has an existence constant, not a
numerically evaluated constant.

## Highest-conviction next target

Extend the global minimax result to a closed parameter interval containing
the balanced design and the asymmetric BM-007 stationary branch point,
while preserving the declared design constraint from BM-007 and fixed lambda.
Then determine whether that local design maximum is globally optimal.

The first falsifiable target is a uniform version of the two-region
confinement and strict local certificates on such a parameter interval.
It must retain both identity-skew orientations and must not assume a/b
exchange symmetry. Check whether the original and dual branches remain
simultaneously admissible with equal errors under the exact target transpose
operation; use only the exact symmetry that actually holds.

Before claiming global optimal design, the rest of the allowed a interval
must also be excluded using proved upper bounds for the simulator distance
or exact constructions. A local negative second derivative on the known
branch does not do this. The previously certified asymmetric peak is

    a approximately 0.7603085813364849986,
    b approximately 0.7593630840977072679,
    epsilon approximately 0.004858763021242055814.

A possible cheaper subsidiary target is an explicit stability constant near
the balanced optimum. The local constants can be read from interval inverse
bounds; the global constant additionally needs a certified exterior gap.
Do not confuse its qualitative existence theorem with that numerical task.

## Preserve

- BM-007 and BM-008 remain immutable accepted inputs. Do not re-audit settled
  foundations or modify canon, Lean, engines, or prior checkpoint directories.
- No subagents, physical experiments, lab benchmarks, or dataset fits.
- Bounded mathematics and exact certificate computations remain authorized.
- Never treat a negative finite search as global nonexistence.
- The universal endpoint-pencil inequality remains refuted.
- Preparation capacity and readout bounds are essential; gate-only candidates
  do not settle a full-model minimax question.
- Numerical solvers propose; exact rational or interval checks certify.
- Review is self-review unless an actual independent process is authorized.
- Do not reopen the balanced target just because the next design target is open.

## Reproduction

    python -S -B checks/replay_all.py

See the report, PROOF-AUDIT.md, CHECKPOINT.json, and the computation records.
The replay does not need NumPy, SciPy, mpmath, or an LP solver.
