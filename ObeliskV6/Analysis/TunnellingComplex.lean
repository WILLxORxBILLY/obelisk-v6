import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import ObeliskV6.Bridges.PortTransport
import ObeliskV6.Bridges.SelfDualHolonomy
import ObeliskV6.Bridges.LosslessHolonomy

/-!
# Complex transfers: lossless exactly when the holonomy keeps an exterior form

Mathlib. **Reading:** a one-dimensional scatterer with a complex transfer matrix
`W = !![a, b; c, d] ∈ SL(2, ℂ)` acting on the pair (right-moving, left-moving) of wave amplitudes,
`(1, r) = W (t, 0)`: unit incoming wave from the left, reflected `r`, transmitted `t`. This adds a
scattering model, which the invariants do not give; it is the complex counterpart of
`Analysis.TunnellingHolonomy` (the real slice) and lets the self-dual `SL(2, ℂ)` holonomy of
`Bridges.SelfDualHolonomy` (and its `ℚ(i)` lossless core `Bridges.LosslessHolonomy`) act on
scattering.

**Lossless is keeping the current form.** The current (flux) is the Hermitian form `J = Z =
diag(1, −1)`; on the Hermitian forms it is an **exterior** form (`det J = −1`, `J_det`). The
scatterer is lossless when `W` keeps it, `W† J W = J`. With `det W = 1` this holds exactly when
`d = ā`, `b = c̄` and `|a|² − |c|² = 1` (`lossless_iff`, matrix form `lossless_matrix_iff`):
`W ∈ SU(1,1)`. Then (`transmission`) `T = 1/|a|²`, `R = |c|²/|a|²`, `R + T = 1`, and
`1/T = (1 + cosh d)/2` with `cosh d = tr(W W†)/2` (`inv_trans_cosh`, matrix form
`inv_trans_cosh_matrix`): `tr(W W†)/2 = ⟨ω, W ω W†⟩/det ω` for `ω = I/2`, so `d` is the distance
`W` moves `ω` in the hyperbolic space of forms. `W` fixes the exterior form `J`, so it moves `ω`
inside the plane `J^⊥`; the real slice of `Analysis.TunnellingHolonomy` is that plane.

**The boundary: a lossless holonomy has real trace** (`trace_real`, and `lossless_trace_real` for
`J`). If `W ∈ SL(2, ℂ)` keeps any invertible Hermitian form `K`, `W† K W = K`, then
`W† = K W⁻¹ K⁻¹`, so `conj(tr W) = tr W⁻¹ = tr W`. A holonomy with non-real trace (loxodromic)
keeps no such form: it has no lossless reading, only one with gain or loss.

**`PortTransport` with complex ports (`Port ℂ`).** Around `PortTransport.squareHol a b c d`, the
holonomy matrix `portMat (squareHol a b c d)` has determinant `1` (`portMat_square_det`) and trace
`−(x + 1/x)`, `x` the cross-ratio of its four ports (`PortTransport.square_trace`, over any
field). That is real exactly when `x` is real or `|x| = 1` (`square_trace_real_iff`), so keeping
any invertible form forces `x.im = 0 ∨ |x|² = 1` (`square_lossless_real`):
* real `x`: hyperbolic, the tunnelling loop of `Analysis.TunnellingHolonomy.square_rapidity`
  (`2|log x|`);
* `|x| = 1`: `x + 1/x = 2 Re x` with `|Re x| ≤ 1` (`square_unit`): elliptic or parabolic, the
  interior or its edge: the square transmits;
* otherwise loxodromic: no lossless reading.
The triangle of complex ports (`PortTransport.triangleHol`) has trace `0` and square `−1`
(`triangle_complex`, the complex counterpart of `Analysis.TunnellingHolonomy.triangle_trace`):
always elliptic.

**Embedding `Bridges.SelfDualHolonomy` and `Bridges.LosslessHolonomy` into `ℂ`.** Under `gqToC`
and `mcToC`, every `SelfDualHolonomy` transport matrix over `ℚ(i)` maps to `SL(2, ℂ)`
(`selfDual_transport_det`), the Lorentz action `g Q g†` maps to `g Q gᴴ` (`mcToC_lorentz`), the
current form `Hermitian.Zc` maps to `J` (`mcToC_Zc`), and `LosslessHolonomy.Keeps W Zc` maps to
`Wᴴ J W = J` (`selfDual_keeps_Zc_lossless`).

**What is known and what is added.** Lossless transfer matrices in `SU(1,1)`, keeping the current
`diag(1, −1)`, and their action on the unit disc: Monzón, Sánchez-Soto et al., Opt. Commun. (1999);
Sánchez-Soto, Monzón, Barriuso, Cariñena, Phys. Rep. (2012). That an element of `SL(2, ℂ)` keeping
a Hermitian form has real trace is standard (the real forms `SU(2)`, `SU(1,1)` of `SL(2, ℂ)`).
Added here, the reading: lossless as keeping an exterior form of the Hermitian forms, the sorting
of the complex square of `PortTransport` by its cross-ratio into tunnelling (`x` real),
transmitting (`|x| = 1`) and not lossless, and the embedding from `SelfDualHolonomy` /
`LosslessHolonomy`.
-/

namespace ObeliskV6.Analysis.TunnellingComplex

open Complex ComplexConjugate
open scoped Matrix

noncomputable section

/-- **Lossless:** with `det W = 1`, `W† J W = J` (`J = diag(1, −1)`) exactly when `W ∈ SU(1,1)`:
`d = ā`, `b = c̄`, `|a|² − |c|² = 1`. -/
theorem lossless_iff {a b c d : ℂ} (hdet : a * d - b * c = 1) :
    (conj a * a - conj c * c = 1 ∧ conj a * b - conj c * d = 0 ∧
        conj b * a - conj d * c = 0 ∧ conj b * b - conj d * d = -1) ↔
      (d = conj a ∧ b = conj c ∧ conj a * a - conj c * c = 1) := by
  constructor
  · rintro ⟨h11, h12, -, -⟩
    refine ⟨?_, ?_, h11⟩
    · linear_combination conj a * hdet - d * h11 + c * h12
    · linear_combination -b * h11 + a * h12 + conj c * hdet
  · rintro ⟨hd, hb, h11⟩
    subst hd hb
    simp only [conj_conj] at *
    refine ⟨h11, by ring, by ring, ?_⟩
    linear_combination -h11

/-- The current (flux) Hermitian form `J = diag(1, −1)`, an exterior form (`det J = −1`). -/
def J : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

theorem J_det : J.det = -1 := by
  simp [J, Matrix.det_fin_two_of]

/-- **Matrix form of `lossless_iff`:** with `det W = 1`, `W† J W = J` (`J = diag(1, −1)`)
exactly when `W ∈ SU(1,1)`. -/
theorem lossless_matrix_iff (W : Matrix (Fin 2) (Fin 2) ℂ) (hdet : W.det = 1) :
    Wᴴ * J * W = J ↔
      W 1 1 = conj (W 0 0) ∧ W 0 1 = conj (W 1 0) ∧
        conj (W 0 0) * W 0 0 - conj (W 1 0) * W 1 0 = 1 := by
  have hdet' : W 0 0 * W 1 1 - W 0 1 * W 1 0 = 1 := by
    simpa [Matrix.det_fin_two] using hdet
  rw [← lossless_iff hdet']
  constructor
  · intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h
    have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 0) h
    have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 1) h
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, ← starRingEnd_apply] at h00 h01 h10 h11
    simp [J] at h00 h01 h10 h11
    refine ⟨?_, ?_, ?_, ?_⟩
    · linear_combination h00
    · linear_combination h01
    · linear_combination h10
    · linear_combination h11
  · rintro ⟨h00, h01, h10, h11⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, ← starRingEnd_apply] <;>
      simp [J]
    · linear_combination h00
    · linear_combination h01
    · linear_combination h10
    · linear_combination h11

/-- **The transmission of a lossless transfer:** from `(1, r) = W (t, 0)`,
`|t|² |a|² = 1` and `|r|² + |t|² = 1`. -/
theorem transmission {a c t r : ℂ} (h11 : normSq a - normSq c = 1) (ht : 1 = a * t)
    (hr : r = c * t) : normSq t * normSq a = 1 ∧ normSq r + normSq t = 1 := by
  have h1 : normSq t * normSq a = 1 := by
    have := congrArg normSq ht
    rw [map_one, map_mul] at this; linarith
  refine ⟨h1, ?_⟩
  rw [hr, map_mul]
  linear_combination normSq t * (-h11) + h1

/-- **`1/T = (1 + cosh d)/2`, `cosh d = tr(W W†)/2`** for `W ∈ SU(1,1)`:
`|a|² = (1 + (|a|² + |b|² + |c|² + |d|²)/2)/2`. -/
theorem inv_trans_cosh {a c : ℂ} (h11 : normSq a - normSq c = 1) :
    normSq a = (1 + (normSq a + normSq (conj c) + normSq c + normSq (conj a)) / 2) / 2 := by
  rw [normSq_conj, normSq_conj]; linarith

/-- **Matrix form of `inv_trans_cosh`:** `|a|² = (1 + tr(W W†)/2)/2` for
`W = !![a, conj c; c, conj a] ∈ SU(1,1)`. -/
theorem inv_trans_cosh_matrix {a c : ℂ} (h11 : normSq a - normSq c = 1) :
    let W : Matrix (Fin 2) (Fin 2) ℂ := !![a, conj c; c, conj a]
    (normSq a : ℂ) = (1 + (W * Wᴴ).trace / 2) / 2 := by
  intro W
  have htr : (W * Wᴴ).trace =
      ((normSq a + normSq (conj c) + normSq c + normSq (conj a) : ℝ) : ℂ) := by
    rw [Matrix.trace_fin_two, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp only [Matrix.conjTranspose_apply, ← starRingEnd_apply]
    simp [W, mul_conj]
    rw [mul_comm (conj c) c, mul_comm (conj a) a, mul_conj, mul_conj]
    ring
  rw [htr]
  have hsc := congrArg (fun r : ℝ => (r : ℂ)) (inv_trans_cosh h11)
  push_cast at hsc ⊢
  exact hsc

/-- **A holonomy keeping an invertible Hermitian form has real trace.** -/
theorem trace_real (W K : Matrix (Fin 2) (Fin 2) ℂ) (hdet : W.det = 1) (hK : IsUnit K.det)
    (hkeep : Wᴴ * K * W = K) : conj W.trace = W.trace := by
  have hW : IsUnit W.det := by rw [hdet]; exact isUnit_one
  have hWinv : W * W⁻¹ = 1 := Matrix.mul_nonsing_inv W hW
  have hKinv : K * K⁻¹ = 1 := Matrix.mul_nonsing_inv K hK
  have h1 : Wᴴ * K = K * W⁻¹ := by
    calc Wᴴ * K = Wᴴ * K * (W * W⁻¹) := by rw [hWinv, Matrix.mul_one]
      _ = (Wᴴ * K * W) * W⁻¹ := by simp only [Matrix.mul_assoc]
      _ = K * W⁻¹ := by rw [hkeep]
  have h2 : Wᴴ = K * W⁻¹ * K⁻¹ := by
    calc Wᴴ = Wᴴ * K * K⁻¹ := by rw [Matrix.mul_assoc, hKinv, Matrix.mul_one]
      _ = K * W⁻¹ * K⁻¹ := by rw [h1]
  have h3 : Wᴴ.trace = W⁻¹.trace := by
    rw [h2, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul K hK, Matrix.mul_one]
  have h4 : W⁻¹.trace = W.trace := by
    rw [Matrix.inv_def, hdet, Ring.inverse_one, one_smul, Matrix.adjugate_fin_two]
    simp [Matrix.trace_fin_two]; ring
  calc conj W.trace = star W.trace := rfl
    _ = Wᴴ.trace := (Matrix.trace_conjTranspose W).symm
    _ = W⁻¹.trace := h3
    _ = W.trace := h4

/-- **A lossless transfer matrix (`W† J W = J`, `det W = 1`) has real trace.** -/
theorem lossless_trace_real (W : Matrix (Fin 2) (Fin 2) ℂ) (hdet : W.det = 1)
    (hkeep : Wᴴ * J * W = J) : conj W.trace = W.trace :=
  trace_real W J hdet (by rw [J_det]; exact isUnit_one.neg) hkeep

/-- **The complex square's trace is real exactly when its cross-ratio is real or unimodular.** -/
theorem square_trace_real_iff {x : ℂ} (hx : x ≠ 0) :
    (x + x⁻¹).im = 0 ↔ x.im = 0 ∨ normSq x = 1 := by
  have hn : 0 < normSq x := normSq_pos.mpr hx
  rw [add_im, inv_im]
  constructor
  · intro h
    have hn0 : normSq x ≠ 0 := hn.ne'
    have h1 : (x.im + -x.im / normSq x) * normSq x = 0 := by rw [h, zero_mul]
    have h2 : x.im * (normSq x - 1) = 0 := by
      calc x.im * (normSq x - 1) = x.im * normSq x + (-x.im / normSq x) * normSq x := by
            rw [div_mul_cancel₀ _ hn0]; ring
        _ = (x.im + -x.im / normSq x) * normSq x := by ring
        _ = 0 := h1
    rcases mul_eq_zero.mp h2 with h' | h'
    · exact Or.inl h'
    · exact Or.inr (by linarith)
  · rintro (h | h)
    · rw [h]; simp
    · rw [h]; simp

/-- **A unimodular square transmits:** `x + 1/x = 2 Re x` with `|Re x| ≤ 1`, so
`det Q_H = 1 − (tr H/2)² ≥ 0`: the interior or its edge. -/
theorem square_unit {x : ℂ} (h : normSq x = 1) :
    x + x⁻¹ = 2 * (x.re : ℂ) ∧ 0 ≤ 1 - x.re ^ 2 := by
  have hinv : x⁻¹ = conj x := by
    rw [inv_def, h]; simp
  refine ⟨?_, ?_⟩
  · rw [hinv, add_conj]; push_cast; ring
  · rw [normSq_apply] at h; rw [sq]; linarith [mul_self_nonneg x.im]

/-! ## `PortTransport` with complex ports -/

open Obelisk.ExteriorField ObeliskV6.Bridges.PortTransport

/-- Matrix of a map of complex ports in the standard basis `(1, 0)`, `(0, 1)`. -/
def portMat (f : Port ℂ → Port ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(f ⟨1, 0⟩).u, (f ⟨0, 1⟩).u; (f ⟨1, 0⟩).v, (f ⟨0, 1⟩).v]

private theorem portMat_00 (f : Port ℂ → Port ℂ) : portMat f 0 0 = (f ⟨1, 0⟩).u := rfl
private theorem portMat_01 (f : Port ℂ → Port ℂ) : portMat f 0 1 = (f ⟨0, 1⟩).u := rfl
private theorem portMat_10 (f : Port ℂ → Port ℂ) : portMat f 1 0 = (f ⟨1, 0⟩).v := rfl
private theorem portMat_11 (f : Port ℂ → Port ℂ) : portMat f 1 1 = (f ⟨0, 1⟩).v := rfl

/-- Linearity of a map of complex ports. -/
def PortLin (f : Port ℂ → Port ℂ) : Prop :=
  ∀ v : Port ℂ, f v = ⟨portMat f 0 0 * v.u + portMat f 0 1 * v.v,
    portMat f 1 0 * v.u + portMat f 1 1 * v.v⟩

theorem portMat_trace (f : Port ℂ → Port ℂ) : (portMat f).trace = trace2 f := by
  simp [portMat, trace2, bracket, Matrix.trace_fin_two]

theorem transport_portLin (x s y : Port ℂ) : PortLin (transport x s y) := by
  intro v
  cases x; cases s; cases y; cases v
  simp only [portMat_00, portMat_01, portMat_10, portMat_11,
    transport, addP, smulP, bracket, Port.mk.injEq]
  constructor <;> grind

theorem portMat_comp {f g : Port ℂ → Port ℂ} (hf : PortLin f) (hg : PortLin g) :
    portMat (fun v => f (g v)) = portMat f * portMat g ∧ PortLin (fun v => f (g v)) := by
  have hfg : ∀ v : Port ℂ,
      f (g v) = ⟨(portMat f * portMat g) 0 0 * v.u + (portMat f * portMat g) 0 1 * v.v,
        (portMat f * portMat g) 1 0 * v.u + (portMat f * portMat g) 1 1 * v.v⟩ := by
    intro v
    rw [hf (g v), hg v]
    simp only [Port.mk.injEq, Matrix.mul_apply, Fin.sum_univ_two]
    constructor <;> ring
  have hm : portMat (fun v => f (g v)) = portMat f * portMat g := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [portMat, hfg]
  refine ⟨hm, ?_⟩
  intro v
  rw [hm]
  exact hfg v

theorem portMat_transport_det (x s y : Port ℂ) (hx : bracket x s ≠ 0) (hy : bracket y s ≠ 0) :
    (portMat (transport x s y)).det = 1 := by
  rw [portMat, Matrix.det_fin_two_of]
  have hb := transport_bracket x s y hx hy ⟨1, 0⟩ ⟨0, 1⟩
  simpa [bracket, mul_comm] using hb

theorem portMat_square_det (a b c d : Port ℂ) (hab : bracket a b ≠ 0) (hbc : bracket b c ≠ 0)
    (hcd : bracket c d ≠ 0) (hda : bracket d a ≠ 0) :
    (portMat (squareHol a b c d)).det = 1 := by
  have hba : bracket b a ≠ 0 := fun h => hab (by rw [bracket_swap a b] at h; exact neg_eq_zero.mp h)
  have hcb : bracket c b ≠ 0 := fun h => hbc (by rw [bracket_swap b c] at h; exact neg_eq_zero.mp h)
  have hdc : bracket d c ≠ 0 := fun h => hcd (by rw [bracket_swap c d] at h; exact neg_eq_zero.mp h)
  have had : bracket a d ≠ 0 := fun h => hda (by rw [bracket_swap d a] at h; exact neg_eq_zero.mp h)
  have h1 := transport_portLin a b c
  have h2 := transport_portLin b c d
  have h3 := transport_portLin c d a
  have h4 := transport_portLin d a b
  have c12 := portMat_comp h2 h1
  have c123 := portMat_comp h3 c12.2
  have c1234 := portMat_comp h4 c123.2
  have hm : portMat (squareHol a b c d) =
      portMat (transport d a b) * portMat (transport c d a) *
        portMat (transport b c d) * portMat (transport a b c) := by
    change portMat (fun v =>
      transport d a b (transport c d a (transport b c d (transport a b c v)))) = _
    rw [c1234.1, c123.1, c12.1]
    simp only [Matrix.mul_assoc]
  rw [hm, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul,
    portMat_transport_det d a b hda hba,
    portMat_transport_det c d a hcd had,
    portMat_transport_det b c d hbc hdc,
    portMat_transport_det a b c hab hcb]
  norm_num

/-- **A square of complex ports that keeps an invertible form has real trace**, so its
cross-ratio `x = [a,b][c,d]/([a,d][b,c])` is real (tunnelling) or unimodular (transmitting). -/
theorem square_lossless_real (a b c d : Port ℂ) (hab : bracket a b ≠ 0) (hbc : bracket b c ≠ 0)
    (hcd : bracket c d ≠ 0) (hda : bracket d a ≠ 0) (K : Matrix (Fin 2) (Fin 2) ℂ)
    (hK : IsUnit K.det)
    (hkeep : (portMat (squareHol a b c d))ᴴ * K * portMat (squareHol a b c d) = K) :
    let x := bracket a b * bracket c d / (bracket a d * bracket b c)
    x.im = 0 ∨ normSq x = 1 := by
  intro x
  have had : bracket a d ≠ 0 := fun h => hda (by rw [bracket_swap d a] at h; exact neg_eq_zero.mp h)
  have hP : bracket a b * bracket c d ≠ 0 := mul_ne_zero hab hcd
  have hQ : bracket a d * bracket b c ≠ 0 := mul_ne_zero had hbc
  have hx : x ≠ 0 := div_ne_zero hP hQ
  have hdet := portMat_square_det a b c d hab hbc hcd hda
  have hreal := trace_real _ K hdet hK hkeep
  rw [portMat_trace] at hreal
  have hsq := square_trace a b c d hab hbc hcd hda
  have htr : trace2 (squareHol a b c d) = -(x + x⁻¹) := by
    have hx' : x * (bracket a d * bracket b c) = bracket a b * bracket c d :=
      div_mul_cancel₀ _ hQ
    have hxi : x⁻¹ * (bracket a b * bracket c d) = bracket a d * bracket b c := by
      rw [← hx', ← mul_assoc, inv_mul_cancel₀ hx, one_mul]
    have hPQ : bracket a b * bracket c d * (bracket a d * bracket b c) ≠ 0 :=
      mul_ne_zero hP hQ
    apply mul_right_cancel₀ hPQ
    rw [hsq]
    linear_combination (bracket a b * bracket c d) * hx' + (bracket a d * bracket b c) * hxi
  rw [htr] at hreal
  have him : (-(x + x⁻¹)).im = 0 := conj_eq_iff_im.mp hreal
  have him' : (x + x⁻¹).im = 0 := by
    rw [neg_im] at him
    exact neg_eq_zero.mp him
  exact (square_trace_real_iff hx).mp him'

/-- **A triangle of complex ports has trace `0` and square `−1`:** always elliptic. -/
theorem triangle_complex (a b c : Port ℂ) (hab : bracket a b ≠ 0) (hbc : bracket b c ≠ 0)
    (hca : bracket c a ≠ 0) :
    trace2 (triangleHol a b c) = 0 ∧ (portMat (triangleHol a b c)).trace = 0 ∧
      portMat (triangleHol a b c) ^ 2 = -1 := by
  have hba : bracket b a ≠ 0 := fun h => hab (by rw [bracket_swap a b] at h; exact neg_eq_zero.mp h)
  have hcb : bracket c b ≠ 0 := fun h => hbc (by rw [bracket_swap b c] at h; exact neg_eq_zero.mp h)
  have hac : bracket a c ≠ 0 := fun h => hca (by rw [bracket_swap c a] at h; exact neg_eq_zero.mp h)
  have htr : trace2 (triangleHol a b c) = 0 := by
    cases a; cases b; cases c
    simp only [bracket] at *
    simp only [trace2, triangleHol, transport, addP, smulP, bracket]
    field_simp
    ring
  have hlin : PortLin (triangleHol a b c) := by
    have h1 := transport_portLin a b c
    have h2 := transport_portLin b c a
    have h3 := transport_portLin c a b
    have c12 := portMat_comp h2 h1
    exact (portMat_comp h3 c12.2).2
  have hsq_mat : portMat (triangleHol a b c) ^ 2 = -1 := by
    rw [sq, ← (portMat_comp hlin hlin).1]
    have hfun : (fun v => triangleHol a b c (triangleHol a b c v)) = negP :=
      funext fun v => triangle_sq a b c hab hbc hca v
    rw [hfun]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [portMat, negP]
  exact ⟨htr, by rw [portMat_trace, htr], hsq_mat⟩

/-! ## Embedding `SelfDualHolonomy` and `LosslessHolonomy` into `ℂ` -/

/-- Embedding the Gaussian rationals `ℚ(i)` into `ℂ`. -/
def gqToC (z : ObeliskV6.Forms.Gauss.GQ) : ℂ := ⟨z.re, z.im⟩

/-- Embedding `2 × 2` matrices over `ℚ(i)` into `Matrix (Fin 2) (Fin 2) ℂ`. -/
def mcToC (M : ObeliskV6.Forms.Hermitian.MC) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![gqToC M.a, gqToC M.b; gqToC M.c, gqToC M.d]

theorem gqToC_add (a b : ObeliskV6.Forms.Gauss.GQ) :
    gqToC (a + b) = gqToC a + gqToC b := by
  apply Complex.ext <;> simp [gqToC]

theorem gqToC_sub (a b : ObeliskV6.Forms.Gauss.GQ) :
    gqToC (a - b) = gqToC a - gqToC b := by
  apply Complex.ext <;> simp [gqToC]

theorem gqToC_neg (a : ObeliskV6.Forms.Gauss.GQ) :
    gqToC (-a) = -gqToC a := by
  apply Complex.ext <;> simp [gqToC]

theorem gqToC_mul (a b : ObeliskV6.Forms.Gauss.GQ) :
    gqToC (a * b) = gqToC a * gqToC b := by
  apply Complex.ext <;> simp [gqToC]

theorem gqToC_one : gqToC 1 = 1 := by
  apply Complex.ext <;> simp [gqToC]

theorem gqToC_zero : gqToC 0 = 0 := by
  apply Complex.ext <;> simp [gqToC]

theorem gqToC_conj (a : ObeliskV6.Forms.Gauss.GQ) :
    gqToC (ObeliskV6.Forms.Gauss.GQ.conj a) = conj (gqToC a) := by
  apply Complex.ext <;> simp [gqToC]

theorem gqToC_normSq (a : ObeliskV6.Forms.Gauss.GQ) :
    normSq (gqToC a) = (ObeliskV6.Forms.Gauss.GQ.normSq a : ℝ) := by
  simp [gqToC, normSq_apply, ObeliskV6.Forms.Gauss.GQ.normSq]

theorem mcToC_mul (A B : ObeliskV6.Forms.Hermitian.MC) :
    mcToC (A.mul B) = mcToC A * mcToC B := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mcToC, ObeliskV6.Forms.HarmonicQuadruple.M2.mul, Matrix.mul_apply, Fin.sum_univ_two,
      gqToC_add, gqToC_mul]

theorem mcToC_dagger (A : ObeliskV6.Forms.Hermitian.MC) :
    mcToC (ObeliskV6.Bridges.LorentzCone.dagger A) = (mcToC A)ᴴ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mcToC, ObeliskV6.Bridges.LorentzCone.dagger, Matrix.conjTranspose_apply,
      ← starRingEnd_apply, gqToC_conj]

theorem mcToC_det (A : ObeliskV6.Forms.Hermitian.MC) :
    (mcToC A).det = gqToC (ObeliskV6.Forms.Hermitian.detM A) := by
  simp [mcToC, ObeliskV6.Forms.Hermitian.detM, Matrix.det_fin_two_of, gqToC_sub, gqToC_mul]

theorem mcToC_trace (A : ObeliskV6.Forms.Hermitian.MC) :
    (mcToC A).trace = gqToC (ObeliskV6.Bridges.LosslessHolonomy.trM A) := by
  simp [mcToC, ObeliskV6.Bridges.LosslessHolonomy.trM, Matrix.trace_fin_two, gqToC_add]

theorem mcToC_lorentz (g Q : ObeliskV6.Forms.Hermitian.MC) :
    mcToC (ObeliskV6.Bridges.LorentzCone.lorentz g Q) = mcToC g * mcToC Q * (mcToC g)ᴴ := by
  simp [ObeliskV6.Bridges.LorentzCone.lorentz, mcToC_mul, mcToC_dagger]

theorem mcToC_Zc : mcToC ObeliskV6.Forms.Hermitian.Zc = J := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mcToC, ObeliskV6.Forms.Hermitian.Zc, J, gqToC_one, gqToC_zero, gqToC_neg]

/-- **Every `SelfDualHolonomy` transport over `ℚ(i)` embeds into `SL(2, ℂ)`.** -/
theorem selfDual_transport_det (x s y : ObeliskV6.Bridges.SelfDualHolonomy.P)
    (hx : bracket x s ≠ 0) (hy : bracket y s ≠ 0) :
    (mcToC (ObeliskV6.Bridges.SelfDualHolonomy.mat (transport x s y))).det = 1 := by
  rw [mcToC_det, ObeliskV6.Bridges.SelfDualHolonomy.det_transport x s y hx hy, gqToC_one]

/-- **A `LosslessHolonomy` transfer over `ℚ(i)` keeping `Zc` embeds into `SU(1,1)` and has
real trace.** -/
theorem selfDual_keeps_Zc_lossless (W : ObeliskV6.Forms.Hermitian.MC)
    (hdet : ObeliskV6.Forms.Hermitian.detM W = 1)
    (hkeep : ObeliskV6.Bridges.LosslessHolonomy.Keeps W ObeliskV6.Forms.Hermitian.Zc) :
    (mcToC W).det = 1 ∧ (mcToC W)ᴴ * J * (mcToC W) = J ∧
      conj (mcToC W).trace = (mcToC W).trace := by
  have hd : (mcToC W).det = 1 := by rw [mcToC_det, hdet, gqToC_one]
  have hk : (mcToC W)ᴴ * J * (mcToC W) = J := by
    rw [← mcToC_dagger, ← mcToC_Zc, Matrix.mul_assoc, ← mcToC_mul, ← mcToC_mul]
    exact congrArg mcToC hkeep
  exact ⟨hd, hk, lossless_trace_real (mcToC W) hd hk⟩

end

end ObeliskV6.Analysis.TunnellingComplex
