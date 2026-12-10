import ObeliskV6.Analysis.Substrate.PairingInfinite
import ObeliskV6.Analysis.Substrate.PrimitivesBridge

/-!
# The invariants as operators on the pairing space, for any line with two fusion channels

Follows `PrimitivesBridge`, `PairingSpace`, `PairingMirrors`, `PairingOrder` and
`PairingInfinite`. No new structure
on the invariants. Two joins.

**1. The invariants as operator statements.** `pairingField μ p` is the point `p` of
`Obelisk/Primitives.lean`, sent by `meridianField` into `spin3Law` and then by `pairingOp` to a
real symmetric operator on the two-dimensional pairing space. The chart `μ` (one direction for
each meridian) is the only choice.
- `pairingField_det`, `pairingField_trace`: the determinant is `(1 − h)² − r²`, the trace is
  `2(1 − h)`. `pairingField_apex`: the point `A` is the zero operator.
- For a point below `A` with `r ≥ 0` (`0 ≤ h < 1`, `0 ≤ r`):
  `inInterior_iff_det_pos`, in the interior field exactly when the determinant is positive;
  `onLateralInterface_iff_det_zero`, on the boundary exactly when the determinant is zero;
  `isCell_iff_det_nonpos`, when also `r ≤ 1`, a cell exactly when the determinant is at most zero.
- `pairingField_boundary`, `boundaryProjector_idem`, `boundaryProjector_trace`,
  `boundaryProjector_det`: on the boundary the operator is `2(1 − h)` times a projector of
  trace 1 and determinant 0 (rank one).
- `pairingDir_mul_self`, `pairingDir_trace`: the operator of a meridian direction squares to the
  identity and has trace 0. `pairingField_swap`: the swap of the two fields is left
  multiplication by that operator; `pairingField_swap_jordan`: this is also the symmetrised
  product, because the two operators commute (`pairingDir_commute`).

**2. Any line with two fusion channels.** A line `X` with `X ⊗ X = 1 + Y` and quantum dimension
`d` (the dimension of `Y` is `d² − 1`). `twoChanLine d = d · chanOne`, `twoChanSecond d` is the
operator that is `d² − 1` on the channel `1` and `−1` on the channel `Y`.
- `twoChanLine_sq`: `X ∘ X = e + Y` in the law. `twoChanSecond_mul_line`: `Y ∘ X = (d² − 1) X`.
  `twoChanLine_norm`: `X` lies on the emergent boundary. `twoChanSecond_norm`: the norm of `Y` is
  `−(d² − 1)`. `twoChanLine_mul_self`: `X ∘ X = d X`.
- `twoChanRepair d s`: changing which endpoints go together. `pairingOp_twoChanRepair`: it is
  conjugation by the recoupling matrix `recouplingOf d s`. `twoChanRepair_isAut`: it is an
  automorphism of the law. `twoChanRepair_chanOne`, `twoChanRepair_chanPsi`: it carries the two
  channels to the two idempotents of the meridian with direction `(2/d² − 1, 2s/d²)`.
- `mirrorAxis_eq_repair_conj`: the mirror of the second pairing is the mirror of the first,
  carried over by the change of pairing. So `pairRotation (2/d² − 1) (2s/d²)` is the product of
  the two pairing mirrors of the line.
- The Ising line is `d = 2√(1/2)`, `s = 1`: `twoChanLine_ising`, `twoChanSecond_ising`,
  `recouplingOf_ising`, `twoChanRepair_ising`.
- The family `d = 2cos(π/n)`: `twoChanDim_sq`, `d² = 2 + 2cos(2π/n)`; `twoChanDim_exists_s`, a
  real `s` with `s² = d² − 1` exists for `n ≥ 3`; `twoChanDim_four`, `n = 4` is the Ising line;
  `twoChanAxis_not_rational`, for `n ≥ 5` other than 6 and 10 the cosine `2/d² − 1` of the angle
  between the two mirrors is not the cosine of a rational multiple of `π`
  (from `cos_rational_angle_ne`); `twoChanAxis_not_rational_all`, the same for every `n ≥ 5`
  (from `cos_rational_angle_ne_all`); `twoChanDim_pairRotation_iterate_ne_id`, for every `n ≥ 5`
  no positive number of applications of the product of the two mirrors is the identity
  (from `pairRotation_iterate_ne_id`). So in this family only the Ising line gives a rotation
  of finite order.

Taken from the literature, not proved here: that the pairing space of four endpoints of a line
with two fusion channels has dimension 2; that its recoupling matrix is `recouplingOf d s` with
`s² = d² − 1` (real recoupling data); and that the lines with `d = 2cos(π/n)` exist (the
spin-1/2 line at level `k = n − 2`). The assignment `X ↦ d · chanOne` is a choice: it gives the
rule `X ⊗ X = 1 + Y` and the dimensions. It is not a map of the whole fusion ring of the line.

Next to build: the cells as operators with their two setpoints (the operator of a cell and the
two boundary projectors of its setpoints); the same with complex recoupling data.
-/

namespace Obelisk.Substrate

open Matrix ObeliskV6.Fusion.Ising

noncomputable section

/-! ### 1. The invariants as operators on the pairing space -/

section Invariants

variable {Θ : Type} (μ : MeridianDirections spin3Law Θ)

/-- A point of `Obelisk/Primitives.lean` as a real symmetric operator on the pairing space. -/
def pairingField (p : Obelisk.Pt ℝ Θ) : Matrix (Fin 2) (Fin 2) ℝ :=
  pairingOp (meridianField spin3Law μ p)

/-- The operator of the direction of the meridian `θ`. -/
def pairingDir (θ : Θ) : Matrix (Fin 2) (Fin 2) ℝ := pairingOp (μ.dir θ)

/-- The projector onto the boundary ray of the meridian `θ`. -/
def boundaryProjector (θ : Θ) : Matrix (Fin 2) (Fin 2) ℝ :=
  pairingOp (spectralIdempotent spin3Law (μ.dir θ) 1)

theorem pairingField_eq (p : Obelisk.Pt ℝ Θ) :
    pairingField μ p = (1 - p.h) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + p.r • pairingDir μ p.θ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pairingField, pairingDir, pairingOp, meridianField, spin3Law] <;> ring

theorem pairingField_det (p : Obelisk.Pt ℝ Θ) :
    (pairingField μ p).det = (1 - p.h) ^ 2 - p.r ^ 2 := by
  rw [pairingField, ← pairingOp_det, norm_meridianField]

theorem pairingField_trace (p : Obelisk.Pt ℝ Θ) :
    (pairingField μ p).trace = 2 * (1 - p.h) := by
  have h := pairingOp_trace (meridianField spin3Law μ p)
  rw [trace_meridianField, Obelisk.ThreeOrders.x_eq] at h
  rw [pairingField]
  linarith

/-- The point `A` is the zero operator. -/
theorem pairingField_apex (θ : Θ) : pairingField μ (Obelisk.apex θ) = 0 := by
  rw [pairingField, meridianField_apex]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pairingOp]

/-- **Interior field = positive determinant**, for a point below `A` with `r ≥ 0`. -/
theorem inInterior_iff_det_pos (p : Obelisk.Pt ℝ Θ) (hh0 : 0 ≤ p.h) (hh1 : p.h < 1)
    (hr0 : 0 ≤ p.r) : Obelisk.InInterior p ↔ 0 < (pairingField μ p).det := by
  rw [pairingField_det]
  constructor
  · rintro ⟨_, _, _, hlt⟩
    nlinarith
  · intro h
    refine ⟨hh0, hh1, hr0, ?_⟩
    by_contra hc
    nlinarith

/-- **Boundary = zero determinant**, for a point below `A` with `r ≥ 0`. -/
theorem onLateralInterface_iff_det_zero (p : Obelisk.Pt ℝ Θ) (hh0 : 0 ≤ p.h) (hh1 : p.h < 1)
    (hr0 : 0 ≤ p.r) : Obelisk.OnLateralInterface p ↔ (pairingField μ p).det = 0 := by
  rw [pairingField_det]
  constructor
  · rintro ⟨_, _, hr⟩
    rw [hr]
    ring
  · intro h
    refine ⟨hh0, hh1, ?_⟩
    have hf : (1 - p.h - p.r) * (1 - p.h + p.r) = 0 := by linarith
    rcases mul_eq_zero.mp hf with h1 | h1
    · linarith
    · linarith

/-- **Cell = determinant at most zero**, for a point with `h < 1` and `0 ≤ r ≤ 1`. -/
theorem isCell_iff_det_nonpos (p : Obelisk.Pt ℝ Θ) (hh1 : p.h < 1)
    (hr0 : 0 ≤ p.r) (hr1 : p.r ≤ 1) : Obelisk.IsCell p ↔ (pairingField μ p).det ≤ 0 := by
  rw [pairingField_det, Obelisk.ThreeOrders.cell_iff]
  simp only [Obelisk.ThreeOrders.x_eq, Obelisk.ThreeOrders.y_eq]
  constructor
  · rintro ⟨h1, h2, _⟩
    nlinarith
  · intro h
    refine ⟨by linarith, ?_, hr1⟩
    by_contra hc
    nlinarith

/-- The boundary projector is a projector. -/
theorem boundaryProjector_idem (θ : Θ) :
    boundaryProjector μ θ * boundaryProjector μ θ = boundaryProjector μ θ := by
  have hid := spectral_idempotent spin3Law (μ.dir θ) (μ.trace_zero θ) (μ.unit_form θ) 1
    (by norm_num)
  have h := pairingOp_mul (spectralIdempotent spin3Law (μ.dir θ) 1)
    (spectralIdempotent spin3Law (μ.dir θ) 1)
  rw [hid] at h
  rw [boundaryProjector]
  calc _ = (1 / 2 : ℝ) • (pairingOp (spectralIdempotent spin3Law (μ.dir θ) 1) *
          pairingOp (spectralIdempotent spin3Law (μ.dir θ) 1) +
        pairingOp (spectralIdempotent spin3Law (μ.dir θ) 1) *
          pairingOp (spectralIdempotent spin3Law (μ.dir θ) 1)) := by module
    _ = _ := h.symm

/-- The boundary projector has trace 1. -/
theorem boundaryProjector_trace (θ : Θ) : (boundaryProjector μ θ).trace = 1 := by
  have h := pairingOp_trace (spectralIdempotent spin3Law (μ.dir θ) 1)
  rw [spectral_trace spin3Law (μ.dir θ) (μ.trace_zero θ) 1] at h
  rw [boundaryProjector]
  linarith

/-- The boundary projector has determinant 0: with trace 1, it has rank one. -/
theorem boundaryProjector_det (θ : Θ) : (boundaryProjector μ θ).det = 0 := by
  have hP := boundaryProjector_idem μ θ
  have htr := boundaryProjector_trace μ θ
  have h00 := congrFun (congrFun hP 0) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at h00
  simp only [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply] at htr
  rw [Matrix.det_fin_two]
  have e : boundaryProjector μ θ 1 1 = 1 - boundaryProjector μ θ 0 0 := by linarith
  rw [e]
  linarith

/-- On the boundary the operator is `2(1 − h)` times the boundary projector of its meridian. -/
theorem pairingField_boundary (p : Obelisk.Pt ℝ Θ) (hp : Obelisk.OnLateralInterface p) :
    pairingField μ p = (2 * (1 - p.h)) • boundaryProjector μ p.θ := by
  rw [pairingField, (onLateralInterface_spectral spin3Law μ p hp).1, boundaryProjector]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pairingOp] <;> ring

/-- The operator of a meridian direction squares to the identity. -/
theorem pairingDir_mul_self (θ : Θ) : pairingDir μ θ * pairingDir μ θ = 1 := by
  have hsq := spectral_square spin3Law (μ.dir θ) (μ.trace_zero θ) (μ.unit_form θ)
  have h := pairingOp_mul (μ.dir θ) (μ.dir θ)
  rw [hsq, pairingOp_unit] at h
  rw [pairingDir, h]
  module

/-- The operator of a meridian direction has trace 0. -/
theorem pairingDir_trace (θ : Θ) : (pairingDir μ θ).trace = 0 := by
  have h := pairingOp_trace (μ.dir θ)
  rw [μ.trace_zero θ] at h
  rw [pairingDir]
  linarith

/-- The operator of a point commutes with the operator of its meridian direction. -/
theorem pairingDir_commute (p : Obelisk.Pt ℝ Θ) :
    pairingDir μ p.θ * pairingField μ p = pairingField μ p * pairingDir μ p.θ := by
  rw [pairingField_eq]
  simp [Matrix.mul_add, Matrix.add_mul]

/-- **The swap of the two fields is left multiplication by the meridian's direction.** -/
theorem pairingField_swap (p : Obelisk.Pt ℝ Θ) :
    pairingField μ (Obelisk.swap p) = pairingDir μ p.θ * pairingField μ p := by
  rw [pairingField_eq, pairingField_eq]
  simp only [Obelisk.swap, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, pairingDir_mul_self]
  rw [add_comm]
  congr 1 <;> congr 1 <;> ring

/-- The same swap as the symmetrised (Jordan) product with the direction operator. -/
theorem pairingField_swap_jordan (p : Obelisk.Pt ℝ Θ) :
    pairingField μ (Obelisk.swap p) =
      (1 / 2 : ℝ) • (pairingDir μ p.θ * pairingField μ p + pairingField μ p * pairingDir μ p.θ) := by
  rw [← pairingDir_commute, pairingField_swap]
  module

end Invariants

/-! ### 2. Any line with two fusion channels -/

/-- The line `X` with quantum dimension `d`, as an element of the law: `d · chanOne`. -/
def twoChanLine (d : ℝ) : Spin3 := (d / 2, d / 2, 0)

/-- The second channel `Y` of `X ⊗ X = 1 + Y`: `d² − 1` on the channel `1`, `−1` on the other. -/
def twoChanSecond (d : ℝ) : Spin3 := (d ^ 2 / 2 - 1, d ^ 2 / 2, 0)

theorem twoChanLine_eq (d : ℝ) : twoChanLine d = d • chanOne := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [twoChanLine, chanOne] <;> ring

theorem twoChanSecond_eq (d : ℝ) : twoChanSecond d = (d ^ 2 - 1) • chanOne - chanPsi := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [twoChanSecond, chanOne, chanPsi] <;> ring

theorem pairingOp_twoChanLine (d : ℝ) : pairingOp (twoChanLine d) = !![d, 0; 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pairingOp, twoChanLine]

theorem pairingOp_twoChanSecond (d : ℝ) :
    pairingOp (twoChanSecond d) = !![d ^ 2 - 1, 0; 0, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pairingOp, twoChanSecond] <;> ring

/-- **The fusion rule `X ⊗ X = 1 + Y` holds in the law.** -/
theorem twoChanLine_sq (d : ℝ) :
    spin3Law.mul (twoChanLine d) (twoChanLine d) = spin3Law.e + twoChanSecond d := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [spin3Law, twoChanLine, twoChanSecond] <;> ring

/-- `X ∘ X = d X`: the line is `d` times a projector. -/
theorem twoChanLine_mul_self (d : ℝ) :
    spin3Law.mul (twoChanLine d) (twoChanLine d) = d • twoChanLine d := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [spin3Law, twoChanLine] <;> ring

/-- `Y ∘ X = (d² − 1) X`: the second channel acts on the line by its dimension. -/
theorem twoChanSecond_mul_line (d : ℝ) :
    spin3Law.mul (twoChanSecond d) (twoChanLine d) = (d ^ 2 - 1) • twoChanLine d := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [spin3Law, twoChanLine, twoChanSecond] <;> ring

/-- The line lies on the emergent boundary. -/
theorem twoChanLine_norm (d : ℝ) : spin3Law.norm (twoChanLine d) = 0 := by
  simp [spin3Law, twoChanLine]

/-- The norm of the second channel is minus its dimension. -/
theorem twoChanSecond_norm (d : ℝ) : spin3Law.norm (twoChanSecond d) = -(d ^ 2 - 1) := by
  simp [spin3Law, twoChanSecond]
  ring

/-! #### The change of pairing -/

theorem recouplingOf_eq_axisOp (d s : ℝ) : recouplingOf d s = axisOp (1 / d) (s / d) := rfl

theorem mirrorAxis_involutive (u v : ℝ) (h : u ^ 2 + v ^ 2 = 1) (x : Spin3) :
    mirrorAxis u v (mirrorAxis u v x) = x := by
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;> simp only [mirrorAxis]
  · linear_combination (4 * u ^ 2 * x.2.1) * h
  · linear_combination (4 * u ^ 2 * x.2.2) * h

theorem mirrorAxis_mul (u v : ℝ) (h : u ^ 2 + v ^ 2 = 1) (x y : Spin3) :
    mirrorAxis u v (spin3Law.mul x y) = spin3Law.mul (mirrorAxis u v x) (mirrorAxis u v y) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [mirrorAxis, spin3Law]
  · linear_combination (-(4 * u ^ 2 * (x.2.1 * y.2.1 + x.2.2 * y.2.2))) * h
  · ring
  · ring

/-- A mirror of the plane as a linear map of `Spin3`. -/
def mirrorAxisLin (u v : ℝ) : Spin3 →ₗ[ℝ] Spin3 where
  toFun := mirrorAxis u v
  map_add' x y := by
    refine Prod.ext rfl (Prod.ext ?_ ?_) <;> simp [mirrorAxis] <;> ring
  map_smul' c x := by
    refine Prod.ext rfl (Prod.ext ?_ ?_) <;> simp [mirrorAxis] <;> ring

/-- The axis of the recoupling matrix is a unit vector. -/
theorem recoupling_axis_unit (d s : ℝ) (hd : d ≠ 0) (hs : s ^ 2 = d ^ 2 - 1) :
    (1 / d) ^ 2 + (s / d) ^ 2 = 1 := by
  field_simp
  linarith

/-- Changing which endpoints go together, for a line with quantum dimension `d`
(`s² = d² − 1`): the mirror of `Spin3` that fixes the axis `(1/d, s/d)`. -/
def twoChanRepair (d s : ℝ) (hd : d ≠ 0) (hs : s ^ 2 = d ^ 2 - 1) : Spin3 ≃ₗ[ℝ] Spin3 :=
  LinearEquiv.ofInvolutive (mirrorAxisLin (1 / d) (s / d))
    (mirrorAxis_involutive _ _ (recoupling_axis_unit d s hd hs))

theorem twoChanRepair_apply (d s : ℝ) (hd : d ≠ 0) (hs : s ^ 2 = d ^ 2 - 1) (x : Spin3) :
    twoChanRepair d s hd hs x = mirrorAxis (1 / d) (s / d) x := rfl

/-- **The change of pairing is conjugation by the recoupling matrix.** -/
theorem pairingOp_twoChanRepair (d s : ℝ) (hd : d ≠ 0) (hs : s ^ 2 = d ^ 2 - 1) (x : Spin3) :
    pairingOp (twoChanRepair d s hd hs x) = recouplingOf d s * pairingOp x * recouplingOf d s := by
  rw [twoChanRepair_apply, recouplingOf_eq_axisOp,
    pairingOp_mirrorAxis _ _ (recoupling_axis_unit d s hd hs)]

/-- The change of pairing is an automorphism of the law. -/
theorem twoChanRepair_isAut (d s : ℝ) (hd : d ≠ 0) (hs : s ^ 2 = d ^ 2 - 1) :
    IsAut spin3Law (twoChanRepair d s hd hs) := by
  refine ⟨fun x y => ?_, ?_⟩
  · simp only [twoChanRepair_apply]
    exact mirrorAxis_mul _ _ (recoupling_axis_unit d s hd hs) x y
  · rw [twoChanRepair_apply]
    refine Prod.ext rfl (Prod.ext ?_ ?_) <;> simp [mirrorAxis, spin3Law]

/-- It carries the channel `1` to an idempotent of the meridian with direction
`(2/d² − 1, 2s/d²)`. -/
theorem twoChanRepair_chanOne (d s : ℝ) (hd : d ≠ 0) (hs : s ^ 2 = d ^ 2 - 1) :
    twoChanRepair d s hd hs chanOne =
      (1 / 2, (2 / d ^ 2 - 1) / 2, (2 * s / d ^ 2) / 2) := by
  rw [twoChanRepair_apply]
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;> simp [mirrorAxis, chanOne] <;> field_simp <;> ring

/-- It carries the channel `Y` to the other idempotent of that meridian. -/
theorem twoChanRepair_chanPsi (d s : ℝ) (hd : d ≠ 0) (hs : s ^ 2 = d ^ 2 - 1) :
    twoChanRepair d s hd hs chanPsi =
      (1 / 2, -(2 / d ^ 2 - 1) / 2, -(2 * s / d ^ 2) / 2) := by
  rw [twoChanRepair_apply]
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;> simp [mirrorAxis, chanPsi] <;> field_simp <;> ring

/-- The axis of the second mirror is a unit vector. -/
theorem twoChan_axis_unit (d s : ℝ) (hd : d ≠ 0) (hs : s ^ 2 = d ^ 2 - 1) :
    (2 / d ^ 2 - 1) ^ 2 + (2 * s / d ^ 2) ^ 2 = 1 := by
  field_simp
  linear_combination (4 : ℝ) * hs

/-- **The mirror of the second pairing is the mirror of the first, carried over by the change
of pairing.** -/
theorem mirrorAxis_eq_repair_conj (d s : ℝ) (hd : d ≠ 0) (hs : s ^ 2 = d ^ 2 - 1) (x : Spin3) :
    mirrorAxis (2 / d ^ 2 - 1) (2 * s / d ^ 2) x =
      twoChanRepair d s hd hs (mirrorOne (twoChanRepair d s hd hs x)) := by
  apply pairingOp_injective
  rw [pairingOp_mirrorAxis _ _ (twoChan_axis_unit d s hd hs), pairingOp_twoChanRepair,
    pairingOp_mirrorOne, pairingOp_twoChanRepair, ← recouplingOf_conj d s hd hs]
  simp only [Matrix.mul_assoc]

/-! #### The Ising line -/

theorem two_rootHalf_sq : (2 * rootHalf) ^ 2 = 2 := by
  have h := rootHalf_mul_self
  linear_combination (4 : ℝ) * h

theorem twoChanLine_ising : twoChanLine (2 * rootHalf) = isingElt L.N := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [twoChanLine, isingElt]

theorem twoChanSecond_ising : twoChanSecond (2 * rootHalf) = isingElt L.eta := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [twoChanSecond, isingElt, two_rootHalf_sq]

theorem inv_two_rootHalf : 1 / (2 * rootHalf) = rootHalf := by
  have h := rootHalf_mul_self
  have hne : rootHalf ≠ 0 := by
    intro h0
    rw [h0] at h
    norm_num at h
  field_simp
  linarith

theorem recouplingOf_ising : recouplingOf (2 * rootHalf) 1 = recoupling := by
  have h := inv_two_rootHalf
  ext i j
  fin_cases i <;> fin_cases j <;> simp [recouplingOf, recoupling] <;> simpa using h

theorem twoChanRepair_ising (hd : (2 * rootHalf) ≠ 0) (hs : (1 : ℝ) ^ 2 = (2 * rootHalf) ^ 2 - 1)
    (x : Spin3) : twoChanRepair (2 * rootHalf) 1 hd hs x = repair x := by
  apply pairingOp_injective
  rw [pairingOp_twoChanRepair, pairingOp_repair, recouplingOf_ising]

/-! #### The family `d = 2cos(π/n)` -/

/-- The quantum dimension `2cos(π/n)`. -/
def twoChanDim (n : ℕ) : ℝ := 2 * Real.cos (Real.pi / n)

theorem twoChanDim_sq (n : ℕ) : twoChanDim n ^ 2 = 2 + 2 * Real.cos (2 * Real.pi / n) := by
  have e : 2 * Real.pi / n = 2 * (Real.pi / n) := by ring
  rw [e, Real.cos_two_mul, twoChanDim]
  ring

theorem twoChanDim_pos (n : ℕ) (hn : 3 ≤ n) : 0 < twoChanDim n := by
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0 : ℝ) < n := by linarith
  have h1 : Real.pi / n < Real.pi / 2 := by
    rw [div_lt_div_iff₀ hpos (by norm_num)]
    nlinarith [Real.pi_pos]
  have h0 : -(Real.pi / 2) < Real.pi / n := by
    have : 0 < Real.pi / n := div_pos Real.pi_pos hpos
    linarith [Real.pi_pos]
  have := Real.cos_pos_of_mem_Ioo ⟨h0, h1⟩
  rw [twoChanDim]
  linarith

/-- For `n ≥ 3` the second channel has dimension at least 0: a real `s` with `s² = d² − 1`. -/
theorem twoChanDim_exists_s (n : ℕ) (hn : 3 ≤ n) :
    ∃ s : ℝ, 0 ≤ s ∧ s ^ 2 = twoChanDim n ^ 2 - 1 := by
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0 : ℝ) < n := by linarith
  have hang : 2 * Real.pi / n ≤ 2 * Real.pi / 3 := by
    rw [div_le_div_iff₀ hpos (by norm_num)]
    nlinarith [Real.pi_pos]
  have h3 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    have e : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [e, Real.cos_pi_sub, Real.cos_pi_div_three]
    norm_num
  have hc : -1 / 2 ≤ Real.cos (2 * Real.pi / n) := by
    have h := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity : (0 : ℝ) ≤ 2 * Real.pi / n)
      (by nlinarith [Real.pi_pos] : 2 * Real.pi / 3 ≤ Real.pi) hang
    linarith
  have hnn : 0 ≤ twoChanDim n ^ 2 - 1 := by
    rw [twoChanDim_sq]
    linarith
  exact ⟨Real.sqrt (twoChanDim n ^ 2 - 1), Real.sqrt_nonneg _, Real.sq_sqrt hnn⟩

/-- `n = 4` is the Ising line: `d² = 2`. -/
theorem twoChanDim_four : twoChanDim 4 ^ 2 = 2 := by
  rw [twoChanDim_sq]
  have e : 2 * Real.pi / ((4 : ℕ) : ℝ) = Real.pi / 2 := by
    push_cast
    ring
  rw [e, Real.cos_pi_div_two]
  ring

/-- The cosine of the angle between the two mirrors, in terms of `c = cos(2π/n)`. -/
theorem twoChanAxis_cos (n : ℕ) (hn : 3 ≤ n) :
    (2 / twoChanDim n ^ 2 - 1) * (1 + Real.cos (2 * Real.pi / n)) =
      -Real.cos (2 * Real.pi / n) := by
  have hd := twoChanDim_pos n hn
  have hsq := twoChanDim_sq n
  have hne : twoChanDim n ^ 2 ≠ 0 := by positivity
  have e : 1 + Real.cos (2 * Real.pi / n) = twoChanDim n ^ 2 / 2 := by linarith
  rw [e]
  field_simp
  linarith

/-- **In the family `d = 2cos(π/n)`, for `n ≥ 5` other than 6 and 10, the angle between the two
pairing mirrors is not a rational multiple of `π`.** -/
theorem twoChanAxis_not_rational (n : ℕ) (hn : 5 ≤ n) (h6 : n ≠ 6) (h10 : n ≠ 10) (a b : ℕ)
    (hb : 0 < b) : 2 / twoChanDim n ^ 2 - 1 ≠ Real.cos (Real.pi * a / b) := by
  intro h
  have hax := twoChanAxis_cos n (by omega)
  rw [h] at hax
  exact cos_rational_angle_ne n hn h6 h10 a b hb (by linarith)

/-- The same for every `n ≥ 5`, with the levels 6 and 10 of `PairingInfinite`. -/
theorem twoChanAxis_not_rational_all (n : ℕ) (hn : 5 ≤ n) (a b : ℕ) (hb : 0 < b) :
    2 / twoChanDim n ^ 2 - 1 ≠ Real.cos (Real.pi * a / b) := by
  intro h
  have hax := twoChanAxis_cos n (by omega)
  rw [h] at hax
  exact cos_rational_angle_ne_all n hn a b hb (by linarith)

/-- **In the family `d = 2cos(π/n)`, for every `n ≥ 5`, no positive number of applications of
the product of the two pairing mirrors is the identity.** -/
theorem twoChanDim_pairRotation_iterate_ne_id (n : ℕ) (hn : 5 ≤ n) (s : ℝ)
    (hs : s ^ 2 = twoChanDim n ^ 2 - 1) (k : ℕ) (hk : 0 < k) :
    (pairRotation (2 / twoChanDim n ^ 2 - 1) (2 * s / twoChanDim n ^ 2))^[k] ≠ id :=
  pairRotation_iterate_ne_id n hn (twoChanDim n) s (twoChanDim_sq n) hs k hk

end

end Obelisk.Substrate
