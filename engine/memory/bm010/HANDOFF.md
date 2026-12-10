# BM-010 handoff

## Completed result

The global design maximum over 0<a,b<=1, ab<=1/sqrt(3), 0<lambda<=1/2
is uniquely attained at the exact BM-007 stationary design:

    a=0.7603085813364849986094160176674760893...
    b=0.7593630840977072679027015900306061956...
    lambda=1/2
    distance=0.0048587630212420558143456038608474777494...

At this design, every minimizing simulator is one of the two exact centers
modulo latent permutations and simultaneous signed-preparation/readout
reversal. The full-domain quantitative design gap is proved. These results
are closed relative to the pinned accepted predecessors and are self-reviewed.

## Exact proof status

- New unequal-strength contact bounds: proved and replayed.
- Global gate/image confinement: two exhaustive regions, replayed.
- Local secant boxes: radius 1/1000 at both asymmetric centers, replayed.
- Global LP cover: two roots, two passes each, 228 exact rational certificates,
  zero subdivisions, no uncovered regions.
- Parametric branch: 60 closed slabs, 59 verified joins, all feasibility
  conditions, all 60 midpoint anchors, and r''<-431/500 throughout.
- Peak match: exact accepted stationary root lies in slab 31's uniqueness box.
- Exterior design exclusion: accepted BM-006 exact bank, pinned.
- Global design gap: coefficient 1/50000 on the entire product boundary;
  stronger coefficient 431/4000 on [.754,.766].
- New proof arithmetic: Python standard-library replay with site packages
  disabled; no optimizer or root solver needed.

The replay command is `python -S -B checks/replay_all_v2.py`.

## What not to infer

The admissible branch is an upper envelope away from the peak. Global equality
with the model distance at every a has not been proved. The very small gain
over balance is 2.6405569723413348573e-8, not a large practical improvement.
No gate-exchange symmetry, universal geometry claim, uncounted shared-memory
model, larger latent dimension, additional gate words, or literature priority
is included in the theorem.

Do not reopen the balanced/global design targets as if still conjectural.
Do not reinterpret the failed multiplier transport as a counterexample:
new asymmetric proposals passed exact certification. Historical stale
balanced labels are explained in PROOF-AUDIT.md; executed mathematics uses
the asymmetric root and separate strengths.

## Next mathematical target, not yet executed

The nearest stronger statement is a parametric rigidity theorem:

    d(a,c/a,1/2)=r(a)/4 throughout [.754,.766],

with all minimizing models classified by the two reconstructed centers.
First discriminator: check whether strict local secant multiplier positivity
persists at the ends and any active-set transitions; a failure would narrow
the proposed interval rather than being masked by the peak theorem. If it
survives, seek parameter-uniform global contact/image/LP certificates.

This is a different objective from the solved global design maximum. It may
reveal where the optimizer structure changes and could reduce the role of
isolated certificates. Broader state-count or gate-word generalizations
remain separate, higher-risk targets. No new work is claimed here.

## Operating constraints

No subagents, no predecessor/canon/Lean/engine edits, no physical experiments,
lab benchmarks or dataset fits. Bounded mathematical proof computations are
authorized. Preserve exact provenance and failed attempts. Save complete
artifacts. Do not substitute numerical nonexistence for universal exclusion.
