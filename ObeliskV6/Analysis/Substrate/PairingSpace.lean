import ObeliskV6.Analysis.Substrate.AutDimension
import ObeliskV6.Analysis.Substrate.SpinFactor
import ObeliskV6.Fusion.Ising
import Obelisk.Readings.NonInvertibility

/-!
# The emergent geometry as the operators on the pairing space of a non-invertible line

No new structure on the invariants. This file joins `Substrate/` (the emergent boundary,
`spin3Law`) to the sandwich data (`ObeliskV6.Fusion.Ising`, `Obelisk.Sandwich.ising`).

The picture. Four endpoints `N, N, N, N` of the Ising line can be paired in a space of
dimension `Σ_c (N^c_{NN})² = 2`, one basis vector for each fusion channel of `N ⊗ N = 1 + ψ`.
A point `(a, b, c)` of `Spin3` is read as the real symmetric operator `a·1 + b·σ_z + c·σ_x` on
that space (`pairingOp`).

Proved
- `pairingOp_mul`, `pairingOp_unit`, `pairingOp_trace`, `pairingOp_det`, `pairingOp_surjective`,
  `pairingOp_injective`: under `pairingOp`, `Spin3` is exactly the real symmetric operators on
  the pairing space; the product of the law is the symmetrised operator product, its unit is the
  identity, its trace is half the operator trace and its norm is the determinant.
- `channels_frame`: the two channel projectors are the two idempotents of one meridian plane,
  and lie on the emergent boundary.
- `pairingOp_repair`, `repair_isAut`, `repair_channels`: changing which endpoints go together is
  conjugation by the Ising recoupling matrix; on `Spin3` it is an automorphism of the law that
  carries the channels of one pairing to the idempotents of the meridian at a right angle.
- `ising_fusion_in_law`, `isingElt_norm`, `isingElt_N`: the Ising fusion rules hold in the law
  with `1 ↦ e`, `ψ ↦ σ_z`, `N ↦ √2 · chanOne`; the non-invertible line lies on the boundary.
- `pairingSpace_card`: the size of the pairing space is the count of `Readings.NonInvertibility`.

Taken from the literature, not proved here: that the pairing space of four endpoints has that
dimension, and that the Ising recoupling matrix is `recoupling`.

Next to build: the same for any line with two fusion channels; the swap of the two fields
(`meridianField_swap_eq_mul`) as an operator on the pairing space; the cells as operators.
-/

namespace Obelisk.Substrate

open Matrix ObeliskV6.Fusion.Ising

noncomputable section

/-- A point `(a, b, c)` of `Spin3` as the real symmetric operator `a·1 + b·σ_z + c·σ_x` on the
two-dimensional pairing space, written in the basis of the two fusion channels. -/
def pairingOp (x : Spin3) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![x.1 + x.2.1, x.2.2; x.2.2, x.1 - x.2.1]

theorem pairingOp_transpose (x : Spin3) : (pairingOp x)ᵀ = pairingOp x := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pairingOp]

/-- Every real symmetric operator on the pairing space is a point of `Spin3`, exactly one. -/
theorem pairingOp_surjective (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : Mᵀ = M) :
    ∃ x : Spin3, pairingOp x = M := by
  refine ⟨((M 0 0 + M 1 1) / 2, (M 0 0 - M 1 1) / 2, M 0 1), ?_⟩
  have h10 : M 1 0 = M 0 1 := by
    have h := congrFun (congrFun hM 0) 1
    simpa using h
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pairingOp, h10] <;> ring

theorem pairingOp_injective : Function.Injective pairingOp := by
  intro x y h
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  have h11 := congrFun (congrFun h 1) 1
  simp [pairingOp] at h00 h01 h11
  refine Prod.ext (by linarith) (Prod.ext (by linarith) h01)

/-- **The product of the law is the symmetrised operator product.** -/
theorem pairingOp_mul (x y : Spin3) :
    pairingOp (spin3Law.mul x y) =
      (1 / 2 : ℝ) • (pairingOp x * pairingOp y + pairingOp y * pairingOp x) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pairingOp, spin3Law] <;> ring

theorem pairingOp_unit : pairingOp spin3Law.e = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pairingOp, spin3Law]

/-- The trace of the law is half the operator trace. -/
theorem pairingOp_trace (x : Spin3) : spin3Law.trace x = (pairingOp x).trace / 2 := by
  simp [pairingOp, spin3Law, Matrix.trace, Fin.sum_univ_two]

/-- The norm of the law is the determinant. -/
theorem pairingOp_det (x : Spin3) : spin3Law.norm x = (pairingOp x).det := by
  simp [pairingOp, spin3Law, Matrix.det_fin_two]
  ring

/-! ### The two fusion channels, and the change of pairing -/

/-- The projector onto the channel `1` of `N ⊗ N = 1 + ψ`. -/
def chanOne : Spin3 := (1 / 2, 1 / 2, 0)

/-- The projector onto the channel `ψ`. -/
def chanPsi : Spin3 := (1 / 2, -1 / 2, 0)

theorem pairingOp_chanOne : pairingOp chanOne = !![1, 0; 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pairingOp, chanOne] <;> norm_num

theorem pairingOp_chanPsi : pairingOp chanPsi = !![0, 0; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pairingOp, chanPsi] <;> norm_num

/-- The two channels are idempotents of the law, they annihilate each other, they add up to the
unit, and both lie on the emergent boundary (`norm = 0`). They are the two idempotents of the
meridian plane of `σ_z`. -/
theorem channels_frame :
    spin3Law.mul chanOne chanOne = chanOne ∧ spin3Law.mul chanPsi chanPsi = chanPsi ∧
    spin3Law.mul chanOne chanPsi = 0 ∧ chanOne + chanPsi = spin3Law.e ∧
    spin3Law.norm chanOne = 0 ∧ spin3Law.norm chanPsi = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
      | (refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [spin3Law, chanOne, chanPsi] <;> norm_num)
      | (simp [spin3Law, chanOne, chanPsi] <;> norm_num)

/-- `√(1/2)`. -/
def rootHalf : ℝ := Real.sqrt (1 / 2)

theorem rootHalf_mul_self : rootHalf * rootHalf = 1 / 2 :=
  Real.mul_self_sqrt (by norm_num)

/-- The recoupling matrix of the Ising line `N`: it turns the channel basis of one pairing of
the four endpoints into the channel basis of the other pairing. -/
def recoupling : Matrix (Fin 2) (Fin 2) ℝ :=
  !![rootHalf, rootHalf; rootHalf, -rootHalf]

theorem recoupling_mul_self : recoupling * recoupling = 1 := by
  have h := rootHalf_mul_self
  ext i j
  fin_cases i <;> fin_cases j <;> simp [recoupling, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination 2 * h
  · linear_combination 2 * h

/-- Changing which endpoints go together, on `Spin3`: `(a, b, c) ↦ (a, c, b)`. -/
def repair : Spin3 ≃ₗ[ℝ] Spin3 :=
  (LinearEquiv.refl ℝ ℝ).prodCongr (LinearEquiv.prodComm ℝ ℝ ℝ)

@[simp] theorem repair_apply (x : Spin3) : repair x = (x.1, x.2.2, x.2.1) := rfl

/-- **The change of pairing is conjugation by the recoupling matrix.** -/
theorem pairingOp_repair (x : Spin3) :
    pairingOp (repair x) = recoupling * pairingOp x * recoupling := by
  have h := rootHalf_mul_self
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pairingOp, recoupling, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination (-(2 * x.1 + 2 * x.2.2)) * h
  · linear_combination (-(2 * x.2.1)) * h
  · linear_combination (-(2 * x.2.1)) * h
  · linear_combination (-(2 * x.1 - 2 * x.2.2)) * h

/-- The change of pairing is an automorphism of the law. -/
theorem repair_isAut : IsAut spin3Law repair := by
  refine ⟨fun x y => ?_, ?_⟩
  · refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [spin3Law] <;> ring
  · simp [spin3Law]

/-- It carries the two channels of one pairing to the two idempotents of the meridian at a right
angle to it (the plane of `σ_x`). -/
theorem repair_channels :
    repair chanOne = (1 / 2, 0, 1 / 2) ∧ repair chanPsi = (1 / 2, 0, -1 / 2) := by
  constructor <;> simp [chanOne, chanPsi]

/-! ### The Ising fusion rules inside the law -/

/-- The three Ising lines as elements of the law: `1 ↦ e`, `ψ ↦ σ_z`, `N ↦ √2 · chanOne`
(`√2 / 2 = √(1/2)`). -/
def isingElt : L → Spin3
  | L.one => (1, 0, 0)
  | L.eta => (0, 1, 0)
  | L.N => (rootHalf, rootHalf, 0)

/-- **The Ising fusion rules hold in the law**: the product of two lines is the sum of the lines
in their fusion, with multiplicity. -/
theorem ising_fusion_in_law (x y : L) :
    spin3Law.mul (isingElt x) (isingElt y) =
      (fus x y L.one : ℝ) • isingElt L.one + (fus x y L.eta : ℝ) • isingElt L.eta +
        (fus x y L.N : ℝ) • isingElt L.N := by
  have h := rootHalf_mul_self
  cases x <;> cases y <;> refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp [spin3Law, isingElt, fus] <;> nlinarith [h]

/-- The non-invertible line lies on the emergent boundary; the two invertible lines do not. -/
theorem isingElt_norm :
    spin3Law.norm (isingElt L.N) = 0 ∧ spin3Law.norm (isingElt L.one) = 1 ∧
      spin3Law.norm (isingElt L.eta) = -1 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [spin3Law, isingElt]

/-- The non-invertible line is a multiple of the channel-`1` projector: `2 · √(1/2) = √2`. -/
theorem isingElt_N : isingElt L.N = (2 * rootHalf) • chanOne := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [isingElt, chanOne] <;> ring

/-- The size of the pairing space is the count the sandwich reading gives for the Ising line:
`Σ_c (N^c_{σσ})² = 2`. -/
theorem pairingSpace_card : Fintype.card (Fin 2) = Obelisk.Sandwich.ising.pairingDim 1 := by
  rw [Obelisk.Sandwich.ising_pairingDims.2.1]
  rfl

end

end Obelisk.Substrate
