import Mathlib
import ObeliskV6.Analysis.Information.HilbertTriangle
import ObeliskV6.Analysis.Information.FormEntropy

/-!
# Three directions: the information quantities on the ball, and what the angle adds

Mathlib. The Hermitian forms `tI + xX + yY + zZ` of `Forms.Hermitian` (`det = t² − x² − y² − z²`),
taken over `ℝ`; a state is `ρ = ½(I + xX + yY + zZ)` with Bloch vector `v = (x, y, z)`,
`r² = x² + y² + z² ≤ 1` (`Bridges.HermitianBoundary`). The real slice `y = 0` is the disk of
`HilbertDisk`, `FormEntropy` and `BoundaryEntropy`.

Proved:
* **The lift, once** (`det4_state`, `lor4_omega`, `factor_through_r`): a state's determinant and
  its pairing with `ω = ½I` depend only on `r`, and equal those of the slice state `(r, 0, 0)`. Every
  quantity built from the spectrum or from `ω` therefore holds on the ball verbatim: the spectrum
  `(1 ± r)/2`, entropy as a function of `det`, the boundary as an equality of entropies, the fold's
  cost on `h_max = 1 − r`, and the distance from the centre. `hilbert4_omega`: the distance from `ω`
  on the ball is the slice distance, `log((2 − h_max)/h_max)`.
* **What the third direction adds: the angle.** The distance between two states is
  `hilb (⟨ρ,ρ'⟩) (det ρ) (det ρ')` (`hilb`, the pencil formula of `HilbertDisk`, `hilbert_eq_hilb`),
  and `ratio_states`: with `R = exp(hilbert)`,
  `R + R⁻¹ + 2 = 4(1 − v·v')² / ((1 − r²)(1 − r'²))`, `v·v' = r r' cos θ`: it depends on the two
  radii and the angle `θ` between the two Bloch vectors on the sphere, and on nothing else.
* **Readings are points of the sphere.** A reading (a basis) is a unit vector `n`; the state read
  in it gives `((1 ± v·n)/2)`, of entropy `readEnt v n = FormEntropy.shannon (v·n)`.
  `readEnt_ge`: `readEnt v n ≥ FormEntropy.shannon r` (the state's own spectral entropy), with
  equality exactly when `(v·n)² = r²` (`readEnt_eq_iff`): the minimum is at the state's own ports
  (`n = ±v/r`), and at angle `θ` the reading gives `shannon (r cos θ)`.
-/

namespace ObeliskV6.Analysis.Information.BlochBall

open Real

noncomputable section

/-- A real Hermitian 2 × 2 form `tI + xX + yY + zZ` (real coordinates). -/
structure H4 where
  t : ℝ
  x : ℝ
  y : ℝ
  z : ℝ

def det4 (Q : H4) : ℝ := Q.t ^ 2 - Q.x ^ 2 - Q.y ^ 2 - Q.z ^ 2

def lor4 (A B : H4) : ℝ := A.t * B.t - A.x * B.x - A.y * B.y - A.z * B.z

/-- The pencil formula: `log((L + √(L² − dA dB))/(L − √(L² − dA dB)))`. -/
def hilb (L dA dB : ℝ) : ℝ := Real.log ((L + √(L ^ 2 - dA * dB)) / (L - √(L ^ 2 - dA * dB)))

/-- `HilbertDisk.hilbert` is the pencil formula in the pairing and the two determinants. -/
theorem hilbert_eq_hilb (A B : HilbertDisk.F) (hB : B.Interior) :
    HilbertDisk.hilbert A B = hilb (HilbertDisk.lor A B) A.det B.det := by
  unfold HilbertDisk.hilbert HilbertDisk.lamHi HilbertDisk.lamLo HilbertDisk.disc hilb
  rw [div_div_div_cancel_right₀ hB.2.ne']

/-- The distance on the ball. -/
def hilbert4 (A B : H4) : ℝ := hilb (lor4 A B) (det4 A) (det4 B)

def state4 (x y z : ℝ) : H4 := ⟨1 / 2, x / 2, y / 2, z / 2⟩

def omega4 : H4 := ⟨1 / 2, 0, 0, 0⟩

theorem det4_state (x y z r : ℝ) (hr : r ^ 2 = x ^ 2 + y ^ 2 + z ^ 2) :
    det4 (state4 x y z) = (1 - r ^ 2) / 4 := by
  unfold det4 state4; rw [hr]; ring

theorem lor4_omega (x y z : ℝ) : lor4 (state4 x y z) omega4 = 1 / 4 := by
  unfold lor4 state4 omega4; ring

/-- **The lift:** determinant and pairing with `ω` factor through `r`, equal to the slice's. -/
theorem factor_through_r (x y z r : ℝ) (hr : r ^ 2 = x ^ 2 + y ^ 2 + z ^ 2) :
    det4 (state4 x y z) = (HilbertDisk.state r 0).det ∧
      lor4 (state4 x y z) omega4 = HilbertDisk.lor (HilbertDisk.state r 0) HilbertDisk.omega ∧
      det4 omega4 = HilbertDisk.omega.det := by
  refine ⟨?_, ?_, ?_⟩
  · rw [det4_state x y z r hr]; simp [HilbertDisk.state, HilbertDisk.F.det]; ring
  · rw [lor4_omega]; simp [HilbertDisk.lor, HilbertDisk.state, HilbertDisk.omega]; ring
  · simp [det4, omega4, HilbertDisk.omega, HilbertDisk.F.det]

/-- **The distance from the centre on the ball is the slice distance, `log((2 − h)/h)`.** -/
theorem hilbert4_omega {x y z r : ℝ} (hr : r ^ 2 = x ^ 2 + y ^ 2 + z ^ 2) (h0 : 0 ≤ r)
    (h1 : r < 1) :
    hilbert4 (state4 x y z) omega4 = Real.log ((2 - (1 - r)) / (1 - r)) := by
  obtain ⟨e1, e2, e3⟩ := factor_through_r x y z r hr
  unfold hilbert4
  rw [e1, e2, e3, ← hilbert_eq_hilb _ _ HilbertDisk.omega_interior]
  exact (HilbertDisk.hilbert_state_omega (x := r) (z := 0) (by ring) h0 h1).1

/-- For `L > √(L² − dA dB)`, `exp(hilb) + exp(−hilb) + 2 = 4L²/(dA dB)`. -/
theorem hilb_ratio {L dA dB : ℝ} (hA : 0 < dA) (hB : 0 < dB) (hL : 0 < L)
    (hd : dA * dB ≤ L ^ 2) :
    Real.exp (hilb L dA dB) + Real.exp (-hilb L dA dB) + 2 = 4 * L ^ 2 / (dA * dB) := by
  set q := √(L ^ 2 - dA * dB)
  have hq : q ^ 2 = L ^ 2 - dA * dB := Real.sq_sqrt (by linarith)
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hqL : q < L := by
    rw [Real.sqrt_lt' hL]; nlinarith [mul_pos hA hB]
  have hm : 0 < L - q := by linarith
  have hp : 0 < L + q := by linarith
  unfold hilb
  rw [Real.exp_neg, Real.exp_log (div_pos hp hm), inv_div]
  have hprod : (L + q) * (L - q) = dA * dB := by nlinarith [hq]
  rw [div_add_div _ _ hm.ne' hp.ne', div_add' _ _ _ (mul_pos hm hp).ne',
    div_eq_div_iff (mul_pos hm hp).ne' (mul_pos hA hB).ne']
  rw [show (L - q) * (L + q) = dA * dB by rw [mul_comm]; exact hprod]
  linear_combination (2 * dA * dB) * hq

/-- **Two states: the distance depends on the two radii and the angle between them.** -/
theorem ratio_states (v v' : H4) (hv : v.t = 1 / 2) (hv' : v'.t = 1 / 2)
    (r r' : ℝ) (hr : r ^ 2 = (2 * v.x) ^ 2 + (2 * v.y) ^ 2 + (2 * v.z) ^ 2)
    (hr' : r' ^ 2 = (2 * v'.x) ^ 2 + (2 * v'.y) ^ 2 + (2 * v'.z) ^ 2)
    (h1 : r ^ 2 < 1) (h1' : r' ^ 2 < 1)
    (hL : 0 < lor4 v v') (hd : det4 v * det4 v' ≤ lor4 v v' ^ 2) :
    Real.exp (hilbert4 v v') + Real.exp (-hilbert4 v v') + 2 =
      4 * (1 - 4 * (v.x * v'.x + v.y * v'.y + v.z * v'.z)) ^ 2 / ((1 - r ^ 2) * (1 - r' ^ 2)) := by
  have dv : det4 v = (1 - r ^ 2) / 4 := by unfold det4; rw [hv, hr]; ring
  have dv' : det4 v' = (1 - r' ^ 2) / 4 := by unfold det4; rw [hv', hr']; ring
  have lv : lor4 v v' = (1 - 4 * (v.x * v'.x + v.y * v'.y + v.z * v'.z)) / 4 := by
    unfold lor4; rw [hv, hv']; ring
  unfold hilbert4
  rw [hilb_ratio (by rw [dv]; linarith) (by rw [dv']; linarith) hL hd, dv, dv', lv]
  have a : 0 < 1 - r ^ 2 := by linarith
  have b : 0 < 1 - r' ^ 2 := by linarith
  field_simp

/-! ## Readings are points of the sphere -/

/-- The entropy of the state with Bloch vector `v` read in the basis of the unit vector `n`. -/
def readEnt (v n : ℝ × ℝ × ℝ) : ℝ :=
  FormEntropy.shannon (v.1 * n.1 + v.2.1 * n.2.1 + v.2.2 * n.2.2)

theorem shannon_neg (m : ℝ) : FormEntropy.shannon (-m) = FormEntropy.shannon m := by
  unfold FormEntropy.shannon
  rw [← binEntropy_one_sub]; congr 1; ring

theorem dot_sq_le (v n : ℝ × ℝ × ℝ) (r : ℝ)
    (hr : r ^ 2 = v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2) (hn : n.1 ^ 2 + n.2.1 ^ 2 + n.2.2 ^ 2 = 1) :
    (v.1 * n.1 + v.2.1 * n.2.1 + v.2.2 * n.2.2) ^ 2 ≤ r ^ 2 := by
  rw [hr]
  nlinarith [sq_nonneg (v.1 * n.2.1 - v.2.1 * n.1), sq_nonneg (v.1 * n.2.2 - v.2.2 * n.1),
    sq_nonneg (v.2.1 * n.2.2 - v.2.2 * n.2.1)]

/-- **A reading never has less entropy than the state's own spectrum.** -/
theorem readEnt_ge (v n : ℝ × ℝ × ℝ) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1)
    (hr : r ^ 2 = v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2) (hn : n.1 ^ 2 + n.2.1 ^ 2 + n.2.2 ^ 2 = 1) :
    FormEntropy.shannon r ≤ readEnt v n := by
  set d := v.1 * n.1 + v.2.1 * n.2.1 + v.2.2 * n.2.2
  have hd := dot_sq_le v n r hr hn
  have habs : |d| ≤ r := by
    rw [← Real.sqrt_sq h0, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hd
  have hmem : |d| ∈ Set.Icc (0 : ℝ) 1 := ⟨abs_nonneg _, habs.trans h1⟩
  have key := FormEntropy.shannon_strictAnti.antitoneOn hmem ⟨h0, h1⟩ habs
  unfold readEnt
  rcases abs_cases d with ⟨e, _⟩ | ⟨e, _⟩
  · rw [e] at key; exact key
  · rw [e, shannon_neg] at key; exact key

/-- Equality exactly at the state's own ports. -/
theorem readEnt_eq_iff (v n : ℝ × ℝ × ℝ) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1)
    (hr : r ^ 2 = v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2) (hn : n.1 ^ 2 + n.2.1 ^ 2 + n.2.2 ^ 2 = 1) :
    readEnt v n = FormEntropy.shannon r ↔
      (v.1 * n.1 + v.2.1 * n.2.1 + v.2.2 * n.2.2) ^ 2 = r ^ 2 := by
  set d := v.1 * n.1 + v.2.1 * n.2.1 + v.2.2 * n.2.2
  have hd := dot_sq_le v n r hr hn
  have habs : |d| ≤ r := by
    rw [← Real.sqrt_sq h0, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hd
  have hmem : |d| ∈ Set.Icc (0 : ℝ) 1 := ⟨abs_nonneg _, habs.trans h1⟩
  have hsh : readEnt v n = FormEntropy.shannon |d| := by
    unfold readEnt
    rcases abs_cases d with ⟨e, _⟩ | ⟨e, _⟩
    · rw [e]
    · rw [e, shannon_neg]
  rw [hsh]
  constructor
  · intro h
    have := FormEntropy.shannon_strictAnti.injOn hmem ⟨h0, h1⟩ h
    rw [← sq_abs, this]
  · intro h
    have : |d| = r := by
      rw [← Real.sqrt_sq h0, ← Real.sqrt_sq_eq_abs, h]
    rw [this]

end

end ObeliskV6.Analysis.Information.BlochBall
