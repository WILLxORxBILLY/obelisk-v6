
import Obelisk.Recovery

/-! **Carried into v6** from obelisk-v5 `Obelisk/Bridges/Ceiling.lean` (main `cfbdb4f`). Proofs unchanged; only imports changed, and names that v6 had already defined are taken from v6. Adds a discrete-time driven state-transition system (`Sys`): intertwined systems give identical output readings, and two-node rational port transfer. -/
/-!
# Ceiling statements in Lean core (no Mathlib)

1. `intertwined_readings` : any map `T` from one state space to another that intertwines the
   step, the drive and the addition of states, and through which the reading factors, forces
   identical readings for every finite drive sequence. Isomorphic hosts (a host rebuilt from
   other parts), lumped quotients (folding mirror partners) and pullbacks by a coordinate change
   are all instances. Nothing about linearity, positivity or dimension is used.

2. `two_node_chain` : every two-atom conservative port measure a0/s + a1/(s+lam) is the exact
   port transfer function of a two-node chain with positive masses and conductance (scaled by
   the gain kappa = a0 (a0+a1)^2). Cross-multiplied polynomial identity over the rationals.
-/
namespace Obelisk.Ceiling

open Lean.Grind

/-- A discrete-time system: one tick applies `step` and then adds the injected drive. -/
structure Sys (S U O : Type) where
  step : S → S
  inj : U → S
  add : S → S → S
  read : S → O

/-- State after a finite list of drives, one per tick. -/
def Sys.run {S U O : Type} (σ : Sys S U O) : S → List U → S
  | x, [] => x
  | x, u :: us => σ.run (σ.add (σ.step x) (σ.inj u)) us

/-- Readings after every drive sequence agree whenever `T` intertwines the two systems. -/
theorem intertwined_readings {S S' U O : Type} (σ : Sys S U O) (τ : Sys S' U O) (T : S → S')
    (hstep : ∀ x, T (σ.step x) = τ.step (T x))
    (hinj : ∀ u, T (σ.inj u) = τ.inj u)
    (hadd : ∀ x y, T (σ.add x y) = τ.add (T x) (T y))
    (hread : ∀ x, τ.read (T x) = σ.read x) :
    ∀ (us : List U) (x : S), τ.read (τ.run (T x) us) = σ.read (σ.run x us) := by
  intro us
  induction us with
  | nil => intro x; simp [Sys.run, hread]
  | cons u us ih =>
    intro x
    simp only [Sys.run]
    rw [← hstep, ← hinj, ← hadd]
    exact ih _

/-- Same statement for every prefix: the whole transcript of readings agrees. -/
theorem intertwined_transcripts {S S' U O : Type} (σ : Sys S U O) (τ : Sys S' U O)
    (T : S → S')
    (hstep : ∀ x, T (σ.step x) = τ.step (T x))
    (hinj : ∀ u, T (σ.inj u) = τ.inj u)
    (hadd : ∀ x y, T (σ.add x y) = τ.add (T x) (T y))
    (hread : ∀ x, τ.read (T x) = σ.read x) (x : S) (us : List U) (k : Nat) :
    τ.read (τ.run (T x) (us.take k)) = σ.read (σ.run x (us.take k)) :=
  intertwined_readings σ τ T hstep hinj hadd hread (us.take k) x

/-- Two-node chain: masses `M0, M1`, conductance `C`. Its port impedance at node 0 is
`(s*M1 + C) / det`, `det = (s*M0 + C)*(s*M1 + C) - C*C`. With the stated choice it equals
`(a0/s + a1/(s+lam)) / kappa`; cross-multiplied, no division. -/
theorem two_node_chain (a0 a1 lam s : Rat) :
    let D := a0 + a1
    let M0 := a0 * D
    let M1 := a1 * D
    let C := lam * a0 * a1
    let kappa := a0 * D * D
    let det := (s * M0 + C) * (s * M1 + C) - C * C
    (s * M1 + C) * (s * (s + lam)) * kappa = (a0 * (s + lam) + a1 * s) * det := by
  intro D M0 M1 C kappa det
  simp only [D, M0, M1, C, kappa, det]
  grind

/-- Positivity of the chain parameters. -/
theorem two_node_chain_pos (a0 a1 lam : Rat) (h0 : 0 < a0) (h1 : 0 < a1) (hl : 0 < lam) :
    0 < a0 * (a0 + a1) ∧ 0 < a1 * (a0 + a1) ∧ 0 < lam * a0 * a1 := by
  have hD : 0 < a0 + a1 := by grind
  refine ⟨?_, ?_, ?_⟩
  · exact Rat.mul_pos h0 hD
  · exact Rat.mul_pos h1 hD
  · exact Rat.mul_pos (Rat.mul_pos hl h0) h1

/-- Any intertwined quotient `T : S → S'` recovers the driven reading `x ↦ σ.read (σ.run x us)`
in the sense of `Obelisk.recovery_iff_constant_on_fibres`. -/
theorem intertwined_recovers {S S' U O : Type} (σ : Sys S U O) (τ : Sys S' U O) (T : S → S')
    (hstep : ∀ x, T (σ.step x) = τ.step (T x))
    (hinj : ∀ u, T (σ.inj u) = τ.inj u)
    (hadd : ∀ x y, T (σ.add x y) = τ.add (T x) (T y))
    (hread : ∀ x, τ.read (T x) = σ.read x) (us : List U) :
    ∃ decode : {y // ∃ x, T x = y} → O,
      ∀ x, decode ⟨T x, x, rfl⟩ = σ.read (σ.run x us) := by
  rw [Obelisk.recovery_iff_constant_on_fibres]
  intro x x' hTx
  rw [← intertwined_readings σ τ T hstep hinj hadd hread us x,
      ← intertwined_readings σ τ T hstep hinj hadd hread us x', hTx]

end Obelisk.Ceiling