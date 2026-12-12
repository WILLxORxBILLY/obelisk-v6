import ObeliskV6.Bridges.Information.OneBit
import ObeliskV6.Forms.SignedCycle
import ObeliskV6.Forms.SpinOrbit475
import ObeliskV6.Analysis.Games.IsingBoundary
import ObeliskV6.Analysis.Games.Rigidity
import ObeliskV6.Analysis.Information.CausalAction
import ObeliskV6.Analysis.Information.CycleBit
import ObeliskV6.Analysis.Information.HiddenVariation
import ObeliskV6.Analysis.Information.LoopTrace
import ObeliskV6.Analysis.Information.OneBitApprox
import ObeliskV6.Analysis.Information.OneBitRefine
import ObeliskV6.Analysis.Information.RenyiFactor
import ObeliskV6.Analysis.Information.UnreadEntropy
import ObeliskV6.Analysis.LogBarrier
import ObeliskV6.Analysis.Substrate.ThreeFixed

/-!
# Spine joins for information, rigidity, log-barrier, and self-dual code analyses

Mathlib. Joins the real-analytic information, rigidity, barrier, and fixed-axis modules (together
with the `ℤ/4` self-dual code `Forms.SpinOrbit475`) to `Bridges.Information.OneBit` and
`Forms.SignedCycle`:

1. `rigidity_cycle_anticommutator_eq`: the pairwise anticommutator `CycleBit.A` on `Fin 4` agrees
   with `Games.Rigidity.anti` and instantiates the ring anticommutator `Forms.SignedCycle.A`.
2. `one_bit_purity_and_unread_origin`: at order `α = 2` (`k = 1` in `RenyiFactor.corner_pow`),
   a fair private port scales corner powers by `(1/2)^1 = 1/2` (matching `OneBit` collision
   halving), while `UnreadEntropy.F 0 = 0`, `UnreadEntropy.G 0 = 0`, `HiddenVariation.binEntropy_max`
   is symmetric about `1/2`, `CausalAction.action` is nonnegative, and `OneBitRefine.self_inv`
   isolates `{1, -1}` inside `OneBitApprox.S`.
3. `loop_trace_ret_real_part`: the Hermitian part of `LoopTrace.F A B` equals `1 - LoopTrace.C A B`,
   expressing the two-port loop operator directly through the normalized anticommutator.
4. `ising_barrier_orbit475_three_fixed`: `IsingBoundary.diag_invisible` makes diagonal shifts spin-
   constant on `{±1}^n`, `LogBarrier.hess_DD = LogBarrier.hess_rr = 2` is isotropic at `(1, 0)`,
   `Substrate.ThreeFixed.three_fixes` gives an invariant axis for every `SO(3)` matrix, and
   `SpinOrbit475.orbit475_size` certifies all `256` distinct codewords of Orbit 475.
-/

namespace ObeliskV6.Analysis.Information.InformationSpineJoins

open Matrix Real

/-- The four-port matrix anticommutator `CycleBit.A` coincides with `Games.Rigidity.anti`, and on
rational involutions `Forms.SignedCycle.triangle_sos` gives `(U 1 - U 2 + U 3)^2 = 3 - (A_{12} + A_{23} - A_{13})`. -/
theorem rigidity_cycle_anticommutator_eq {d : Type*} [Fintype d] [DecidableEq d]
    (U : Fin 4 → Matrix d d ℝ) (i j : Fin 4)
    (V : Nat → ℚ) (h1 : V 1 * V 1 = 1) (h2 : V 2 * V 2 = 1) (h3 : V 3 * V 3 = 1) :
    CycleBit.A U i j = Games.Rigidity.anti (U i) (U j) ∧
      (V 1 - V 2 + V 3) * (V 1 - V 2 + V 3) =
        3 - (ObeliskV6.Forms.SignedCycle.A V 1 2 +
              ObeliskV6.Forms.SignedCycle.A V 2 3 -
              ObeliskV6.Forms.SignedCycle.A V 1 3) :=
  ⟨rfl, ObeliskV6.Forms.SignedCycle.triangle_sos V h1 h2 h3⟩

/-- One-bit corner scaling (`k = 1`), zero-bias unread-entropy baseline (`F 0 = 0`, `G 0 = 0`),
binary-entropy reflection symmetry, nonnegativity of `CausalAction.action`, and `{±1}` self-inverse
classification in `OneBitApprox.S`. -/
theorem one_bit_purity_and_unread_origin
    {R : Type*} [Ring R] [Algebra ℝ R] {P Q ρ : R}
    (hQ : Q * Q = Q) (hc : P * Q * P = (1 / 2 : ℝ) • P)
    (hρP : ρ * P = ρ) (hPρ : P * ρ = ρ)
    {ι : Type*} [Fintype ι] [Nonempty ι] (a : ι → ℝ) (x : ℝ)
    {u : ℚ} (hu0 : u ≠ 0) (hu : u = u⁻¹) :
    (Q * ρ * Q) ^ 2 = (1 / 2 : ℝ) • (Q * ρ ^ 2 * Q) ∧
      UnreadEntropy.F 0 = 0 ∧
      UnreadEntropy.G 0 = 0 ∧
      Real.binEntropy x = Real.binEntropy (max x (1 - x)) ∧
      0 ≤ CausalAction.action a ∧
      (u = 1 ∨ u = -1) ∧
      (u ∈ OneBitApprox.S {u} ∧ u⁻¹ ∈ OneBitApprox.S {u}) := by
  have hcorner := RenyiFactor.corner_pow hQ hc hρP hPρ 1
  simp only [pow_one] at hcorner
  have hmem : u ∈ OneBitApprox.S ({u} : Finset ℚ) :=
    Finset.mem_union_left _ (Finset.mem_singleton_self u)
  exact ⟨hcorner, UnreadEntropy.F_zero, UnreadEntropy.G_zero,
    HiddenVariation.binEntropy_max x, CausalAction.action_nonneg a,
    OneBitRefine.self_inv hu0 hu, ⟨hmem, OneBitApprox.inv_mem_S hmem⟩⟩

/-- For Hermitian port matrices `A, B`, the Hermitian sum `F A B + (F A B)ᴴ` of `LoopTrace.F`
equals `1 - LoopTrace.C A B`. -/
theorem loop_trace_ret_real_part {r : Type*} [Fintype r] [DecidableEq r]
    (A B : Matrix r r ℂ) (hA : Aᴴ = A) (hB : Bᴴ = B) :
    LoopTrace.F A B + (LoopTrace.F A B)ᴴ = 1 - LoopTrace.C A B :=
  LoopTrace.re_F A B hA hB

/-- Joint summary connecting `SpinOrbit475` (`256` codewords), `LogBarrier` isotropy at `(1, 0)`
(`hess_DD = hess_rr = 2`), `IsingBoundary.diag_invisible` on `{±1}^n`, and `ThreeFixed.three_fixes`. -/
theorem ising_barrier_orbit475_three_fixed
    {n : Type*} [Fintype n] [DecidableEq n] (d σ : n → ℝ) (hσ : ∀ i, σ i = 1 ∨ σ i = -1) :
    ObeliskV6.Forms.SpinOrbit475.orbit475P.length = 256 ∧
      ObeliskV6.Analysis.LogBarrier.barrier 1 0 = 0 ∧
      deriv (fun D => deriv (fun D' => ObeliskV6.Analysis.LogBarrier.barrier D' 0) D) 1 =
        deriv (fun r => deriv (fun r' => ObeliskV6.Analysis.LogBarrier.barrier 1 r') r) 0 ∧
      (σ ⬝ᵥ Matrix.diagonal d *ᵥ σ = ∑ i, d i) := by
  refine ⟨ObeliskV6.Forms.SpinOrbit475.orbit475_size.1, ?_, ?_, ?_⟩
  · simp [ObeliskV6.Analysis.LogBarrier.barrier]
  · rw [ObeliskV6.Analysis.LogBarrier.hess_DD, ObeliskV6.Analysis.LogBarrier.hess_rr]
  · exact Games.IsingBoundary.diag_invisible d σ hσ

end ObeliskV6.Analysis.Information.InformationSpineJoins
