import Mathlib
import ObeliskV6.Analysis.Information.HilbertTriangle
import ObeliskV6.Analysis.Information.FormEntropy

/-!
# Which quantities see the scale, and the entropy of a cell from its purity

Mathlib. On `HilbertDisk` (positive forms `tI + xX + zZ`).

**1. The scale.** Rescaling a form, `A ↦ cA` with `c > 0`, is the freedom the response of
`Bridges.DualityResponse` leaves open (the conformal factor) and the freedom the generator equation
leaves open (`Bridges.Information.ResponseScale.scale_invariant`). Proved:
* `lam_scale`: both boundary parameters of the pencil scale by `c`: `λ±(cA, B) = c λ±(A, B)`.
* `hilbert_scale`: the Hilbert distance is **invariant**: `hilbert (cA) B = hilbert A B`
  (and in the second slot, `hilbert_scale_right`). So are all cross-ratios and every entropy of a
  normalised state. None of these can fix the scale.
* `dmax_scale`: the max-relative entropy is **not** invariant: `D_max(cA ‖ B) = log c + D_max(A ‖ B)`;
  `hmax_scale`: the largest removable multiple of `B` scales, `λ₋(cA, B) = c λ₋(A, B)`. These carry
  the scale, and they stop carrying it exactly when the trace is fixed (`trace_fixes_scale`: forms of
  trace one (`t = ½`) are rescaled only by `c = 1`). So in this setting **the scale is fixed by one
  operational normalisation, the trace**, and by nothing that is projective.

**2. A cell's entropy from its purity.** A `2 × 2` density matrix with purity `p` has spectrum
`(1 ± r)/2` with `r² = 2p − 1` (`FormEntropy`), so its entropy is `FormEntropy.shannon r`:
`purity_half_entropy`: purity `½` gives `log 2` (one bit), `purity_one_entropy`: purity `1`
gives `0`. With `Bridges.Information.AreaLaw` (one cell of a two-cell joint fixed direction has purity
`1` for the 9 product Lagrangians and `½` for the 6 entangled ones) this is the cell's entropy:
`0` or one bit.
-/

namespace ObeliskV6.Analysis.Information.ScaleAndArea

open Real ObeliskV6.Analysis.Information.HilbertDisk

noncomputable section

/-- `cA`. -/
def scale (c : ℝ) (A : F) : F := ⟨c * A.t, c * A.x, c * A.z⟩

theorem scale_interior {c : ℝ} (hc : 0 < c) {A : F} (hA : A.Interior) : (scale c A).Interior := by
  obtain ⟨ht, hd⟩ := hA
  refine ⟨mul_pos hc ht, ?_⟩
  simp only [F.det, scale] at hd ⊢
  nlinarith [mul_pos hc hc]

theorem lor_scale (c : ℝ) (A B : F) : lor (scale c A) B = c * lor A B := by
  simp only [lor, scale]; ring

theorem det_scale (c : ℝ) (A : F) : (scale c A).det = c ^ 2 * A.det := by
  simp only [F.det, scale]; ring

theorem disc_scale (c : ℝ) (A B : F) : disc (scale c A) B = c ^ 2 * disc A B := by
  simp only [disc, lor_scale, det_scale]; ring

theorem sqrt_disc_scale {c : ℝ} (hc : 0 < c) (A B : F) :
    √(disc (scale c A) B) = c * √(disc A B) := by
  rw [disc_scale, Real.sqrt_mul (by positivity), Real.sqrt_sq hc.le]

/-- Both boundary parameters scale by `c`. -/
theorem lam_scale {c : ℝ} (hc : 0 < c) (A B : F) :
    lamHi (scale c A) B = c * lamHi A B ∧ lamLo (scale c A) B = c * lamLo A B := by
  unfold lamHi lamLo
  rw [lor_scale, sqrt_disc_scale hc]
  constructor <;> ring

/-- **The Hilbert distance does not see the scale.** -/
theorem hilbert_scale {c : ℝ} (hc : 0 < c) {A B : F} (hA : A.Interior) (hB : B.Interior) :
    hilbert (scale c A) B = hilbert A B := by
  unfold hilbert
  rw [(lam_scale hc A B).1, (lam_scale hc A B).2, mul_div_mul_left _ _ hc.ne']

theorem hilbert_scale_right {c : ℝ} (hc : 0 < c) {A B : F} (hA : A.Interior) (hB : B.Interior) :
    hilbert A (scale c B) = hilbert A B := by
  rw [HilbertDisk.hilbert_symm hA (scale_interior hc hB), hilbert_scale hc hB hA,
    HilbertDisk.hilbert_symm hB hA]

/-- **`D_max` sees the scale:** `D_max(cA ‖ B) = log c + D_max(A ‖ B)`. -/
theorem dmax_scale {c : ℝ} (hc : 0 < c) {A B : F} (hA : A.Interior) (hB : B.Interior) :
    dmax (scale c A) B = Real.log c + dmax A B := by
  unfold dmax
  rw [(lam_scale hc A B).1, Real.log_mul hc.ne' (lamHi_pos hA hB).ne']

/-- The largest removable multiple of `B` scales by `c`. -/
theorem hmax_scale {c : ℝ} (hc : 0 < c) (A B : F) : lamLo (scale c A) B = c * lamLo A B :=
  (lam_scale hc A B).2

/-- **Fixing the trace fixes the scale.** -/
theorem trace_fixes_scale {c : ℝ} (A : F) (hA : A.t = 1 / 2) (hcA : (scale c A).t = 1 / 2) : c = 1 := by
  simp only [scale] at hcA; rw [hA] at hcA; linarith

/-! ## A cell's entropy from its purity -/

/-- Purity `½`: spectrum `(½, ½)`, entropy `log 2`. -/
theorem purity_half_entropy {r : ℝ} (hr : (1 + r ^ 2) / 2 = 1 / 2) :
    FormEntropy.shannon r = Real.log 2 := by
  have : r = 0 := by nlinarith [sq_nonneg r]
  subst this
  simp [FormEntropy.shannon]

/-- Purity `1`: a pure state, entropy `0`. -/
theorem purity_one_entropy {r : ℝ} (h0 : 0 ≤ r) (hr : (1 + r ^ 2) / 2 = 1) :
    FormEntropy.shannon r = 0 := by
  have : r = 1 := by nlinarith [sq_nonneg (r - 1)]
  subst this
  simp [FormEntropy.shannon]

end

end ObeliskV6.Analysis.Information.ScaleAndArea
