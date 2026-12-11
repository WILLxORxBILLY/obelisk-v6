import Obelisk.Readings.Ceiling

/-! **Carried into v6** from obelisk-v5 `Obelisk/Sandwich/Spectator.lean`, branch `claude/project-thread-b0eazd` (v5 PR #70, open). Proofs unchanged; only imports changed, and names that v6 had already defined are taken from v6. Adds a product state-space coupling (`K × V`) to the discrete-time driven system `Sys` of `Readings.Ceiling`: the spectator theorems. -/

/-!
# The spectator lemma: what v5's single-port ceiling is in the sandwich reading

Lean core, no Mathlib. Sandwich theory (5 December 2026), theorem 4.

**Claim.** If the boundary dynamics act as `H_K ⊗ 1` on `K ⊗ V`, with `V` the pairing space, every
port transcript is blind to `V`. One term that acts through a change of pairing makes the
transcripts depend on `V`.

**What is formalized.**
- `spectator_reads`: a system on `K × V` whose step, drive and addition act on the `K` part
  without looking at `V`, and whose reading sees only `K`, gives exactly the readings of the
  `K` system alone, for every drive sequence. It is `Ceiling.intertwined_readings` with
  `T = Prod.fst`.
- `spectator_blind`: hence two states that differ only in `V` give identical transcripts.
- `coupled_sees_pairing`: the converse as a witness. One coupling term `k ↦ k + v` that lets the
  pairing coordinate act on the port part makes one reading differ.

**What is not formalized.** The tensor product. `K × V` with independent evolution is the
abstract form of "the dynamics factor through a map that forgets `V`". For the linear case,
`H_K ⊗ 1` with a reading of the form `ω ⊗ tr` factors the same way, but that step is not in Lean.
The converse here is one witness, not "every pairing-changing term is visible", which is false
in general (a term can cancel on every reachable state).
-/
namespace Obelisk.Sandwich

open Obelisk.Ceiling

/-- The `K` part evolves by `σ`; the pairing part `V` evolves by its own maps; the reading sees
only `K`. This is `H_K ⊗ 1` in the abstract. -/
def spectator {K V U O : Type} (σ : Sys K U O) (stepV : V → V) (injV : U → V)
    (addV : V → V → V) : Sys (K × V) U O where
  step x := (σ.step x.1, stepV x.2)
  inj u := (σ.inj u, injV u)
  add x y := (σ.add x.1 y.1, addV x.2 y.2)
  read x := σ.read x.1

/-- Every transcript of the spectator system is the transcript of the `K` system alone. -/
theorem spectator_reads {K V U O : Type} (σ : Sys K U O) (stepV : V → V) (injV : U → V)
    (addV : V → V → V) (us : List U) (k : K) (v : V) :
    (spectator σ stepV injV addV).read ((spectator σ stepV injV addV).run (k, v) us)
      = σ.read (σ.run k us) :=
  (intertwined_readings (spectator σ stepV injV addV) σ Prod.fst
    (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl) us (k, v)).symm

/-- **Spectator lemma.** States that differ only in the pairing space give identical readings
after every drive sequence. -/
theorem spectator_blind {K V U O : Type} (σ : Sys K U O) (stepV : V → V) (injV : U → V)
    (addV : V → V → V) (us : List U) (k : K) (v v' : V) :
    (spectator σ stepV injV addV).read ((spectator σ stepV injV addV).run (k, v) us)
      = (spectator σ stepV injV addV).read ((spectator σ stepV injV addV).run (k, v') us) := by
  rw [spectator_reads, spectator_reads]

/-- One coupling term: the pairing coordinate `v` feeds the port coordinate, `k ↦ k + v`. -/
def coupled : Sys (Int × Int) Int Int where
  step x := (x.1 + x.2, x.2)
  inj u := (u, 0)
  add x y := (x.1 + y.1, x.2 + y.2)
  read x := x.1

/-- **Converse (witness).** With the coupling, two states equal at the port and different in the
pairing give different readings after one tick. -/
theorem coupled_sees_pairing :
    coupled.read (coupled.run (0, 0) [0]) ≠ coupled.read (coupled.run (0, 1) [0]) := by
  decide

end Obelisk.Sandwich
