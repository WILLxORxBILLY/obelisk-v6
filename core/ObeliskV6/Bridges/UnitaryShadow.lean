import ObeliskV6.Forms.Gauss
import Obelisk.Readings.Dynamics.Divisible

/-!
# Join: an interior element looks like an ordinary process only when read at its complex ports

Lean core only, over the Gaussian rationals (`Forms.Gauss`). Continues `Bridges.FlowShadow` and
`Bridges.ReadingShadow` into the complex case of `Forms.ComplexChange`: over `ℂ` an interior
element has two ports, exchanged by conjugation.

**The flow.** A Hermitian traceless `H = [[w, z], [z̄, −w]]` with `w² + |z|² = 1` (so `H² = I`),
read in an orthonormal basis, flows by the unitary `U = c·I − i s·H` with `c² + s² = 1`
(`c = cos θ`, `s = sin θ`; rational points of the circle are enough). Its shadow is the table of
squared moduli `|U_{jk}|²` (doubly stochastic, no normalisation needed; `U_unitary`).

**Proved.**
* `shadow_entries`: `|U₀₀|² = |U₁₁|² = c² + s² w²` and `|U₀₁|² = |U₁₀|² = s² (1 − w²)`, so the shadow
  is `sym2 μ` with `μ = c² − s² + 2 s² w²` (`shadow_is_sym2`).
* `ports`: `H` fixes `P = (z, 1 − w)` (eigenvalue `1`) and `Q = (z, −1 − w)` (eigenvalue `−1`).
  `cross_ratio`: the complex cross-ratio of the reading `e₀, e₁` with the ports is the **real**
  number `χ = −(1 − w)/(1 + w) ≤ 0`, and `w = (1 + χ)/(1 − χ)` (`w_of_chi`). So `w² =
  ((1 + χ)/(1 − χ))²`, the quantity `PortCrossRatio.crossInv` measures.
* `eigen_reading_divisible`: when the reading is the ports (`w² = 1`, `z = 0`) the shadow is the
  identity at every time, and the process is divisible.
* `off_eigen_indivisible`: for every other reading (`w² < 1`) two points of the flow have **no**
  stochastic divider: the quarter turn `(0, 1)` to the half turn `(−1, 0)` when `w ≠ 0`, and
  `(3/5, 4/5)` to the quarter turn when `w = 0`.
* `real_reading_is_harmonic`: a real reading of a real interior element (`w = 0`, `χ = −1`) gives
  `μ = c² − s²`, the rotation shadow of `Bridges.FlowShadow`, which collapses at the eighth turn.
So the interior is an ordinary (divisible) process exactly in the one reading the reals do not
have: its own pair of conjugate ports. In every real reading it is harmonic to them, and
indivisible.

**Prior work.** As for `Bridges.ReadingShadow`: indivisibility of unistochastic shadows is Barandes'
(arXiv:2302.10778, arXiv:2309.03085); the identification of the one divisible reading as the
interior's conjugate ports is this module's.
-/

namespace ObeliskV6.Bridges.UnitaryShadow

open Obelisk Obelisk.Readings.Dynamics
open ObeliskV6.Forms.Gauss
open ObeliskV6.Forms.Gauss.GQ

/-- `U₀₀ = c − i s w`. -/
def u00 (c s w : Rat) : GQ := ⟨c, -(s * w)⟩
/-- `U₀₁ = −i s z`. -/
def u01 (s : Rat) (z : GQ) : GQ := ⟨s * z.im, -(s * z.re)⟩
/-- `U₁₀ = −i s z̄`. -/
def u10 (s : Rat) (z : GQ) : GQ := ⟨-(s * z.im), -(s * z.re)⟩
/-- `U₁₁ = c + i s w`. -/
def u11 (c s w : Rat) : GQ := ⟨c, s * w⟩

/-- The flow point `U = c I − i s H` is unitary when `c² + s² = 1` and `w² + |z|² = 1`:
`U U† = I`, entry by entry. -/
theorem U_unitary (c s w : Rat) (z : GQ) (hc : c * c + s * s = 1)
    (hz : w * w + normSq z = 1) :
    u00 c s w * conj (u00 c s w) + u01 s z * conj (u01 s z) = 1 ∧
    u00 c s w * conj (u10 s z) + u01 s z * conj (u11 c s w) = 0 ∧
    u10 s z * conj (u10 s z) + u11 c s w * conj (u11 c s w) = 1 := by
  simp only [normSq] at hz
  refine ⟨?_, ?_, ?_⟩ <;> ext <;> simp [u00, u01, u10, u11] <;> grind

/-- **The squared moduli.** -/
theorem shadow_entries (c s w : Rat) (z : GQ) (hz : w * w + normSq z = 1) :
    normSq (u00 c s w) = c * c + s * s * (w * w) ∧
    normSq (u11 c s w) = c * c + s * s * (w * w) ∧
    normSq (u01 s z) = s * s * (1 - w * w) ∧
    normSq (u10 s z) = s * s * (1 - w * w) := by
  simp only [normSq] at hz ⊢
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [u00, u01, u10, u11] <;> grind

/-- The shadow of the flow point, as a table. -/
def shadow (c s w : Rat) (z : GQ) : ChanceTable := fun i j =>
  if i = j then (if i = 0 then normSq (u00 c s w) else normSq (u11 c s w))
  else (if i = 0 then normSq (u01 s z) else normSq (u10 s z))

private theorem two_cases (i : Nat) (hi : i < 2) : i = 0 ∨ i = 1 := by omega

/-- **The shadow is `sym2 μ`, `μ = c² − s² + 2 s² w²`.** -/
theorem shadow_is_sym2 (c s w : Rat) (z : GQ) (hc : c * c + s * s = 1)
    (hz : w * w + normSq z = 1) :
    TEq 2 (shadow c s w z) (sym2 (c * c - s * s + 2 * (s * s) * (w * w))) := by
  obtain ⟨e00, e11, e01, e10⟩ := shadow_entries c s w z hz
  intro i k hi hk
  rcases two_cases i hi with rfl | rfl <;> rcases two_cases k hk with rfl | rfl <;>
    simp [shadow, sym2, e00, e11, e01, e10] <;> grind

/-! ## The ports and the cross-ratio -/

/-- `H v` for `H = [[w, z], [z̄, −w]]`. -/
def happ (w : Rat) (z : GQ) (v : GQ × GQ) : GQ × GQ :=
  (ofRat w * v.1 + z * v.2, conj z * v.1 - ofRat w * v.2)

/-- **The ports**: `H P = P`, `H Q = −Q`, for `P = (z, 1 − w)`, `Q = (z, −1 − w)`. -/
theorem ports (w : Rat) (z : GQ) (hz : w * w + normSq z = 1) :
    happ w z (z, ofRat (1 - w)) = (z, ofRat (1 - w)) ∧
    happ w z (z, ofRat (-1 - w)) = (-z, -ofRat (-1 - w)) := by
  simp only [normSq] at hz
  constructor <;> simp only [happ, Prod.mk.injEq] <;> refine ⟨?_, ?_⟩ <;> ext <;>
    simp [ofRat] <;> grind

/-- The bracket `[P, Q] = P₁Q₂ − P₂Q₁` over `ℚ(i)`. -/
def brk (P Q : GQ × GQ) : GQ := P.1 * Q.2 - P.2 * Q.1

/-- **The cross-ratio of the reading with the ports is real**: `χ = −(1 − w)/(1 + w)`. -/
theorem cross_ratio (w : Rat) (z : GQ) (hz0 : z ≠ 0) (hw : 1 + w ≠ 0) :
    brk (1, 0) (z, ofRat (1 - w)) * brk (0, 1) (z, ofRat (-1 - w)) =
      ofRat (-(1 - w) / (1 + w)) * (brk (1, 0) (z, ofRat (-1 - w)) * brk (0, 1) (z, ofRat (1 - w))) := by
  have hw' : (1 + w) * (1 + w)⁻¹ = 1 := Rat.mul_inv_cancel _ hw
  simp only [brk]
  ext <;> simp [ofRat, Rat.div_def] <;> grind

/-- `w = (1 + χ)/(1 − χ)` for `χ = −(1 − w)/(1 + w)`. -/
theorem w_of_chi (w : Rat) (hw : 1 + w ≠ 0) :
    (1 + (-(1 - w) / (1 + w))) = w * (1 - (-(1 - w) / (1 + w))) := by
  have hw' : (1 + w) * (1 + w)⁻¹ = 1 := Rat.mul_inv_cancel _ hw
  simp only [Rat.div_def]
  grind

/-! ## Divisible exactly at the ports -/

/-- The shadow process sampled at three flow points. -/
def proc (c₁ s₁ c₂ s₂ w : Rat) (z : GQ) : Nat → ChanceTable
  | 0 => idT
  | 1 => shadow c₁ s₁ w z
  | _ => shadow c₂ s₂ w z

/-- **Read at the ports, the shadow is the identity at every time.** -/
theorem eigen_reading_divisible (c s w : Rat) (hc : c * c + s * s = 1) (hw : w * w = 1) :
    TEq 2 (shadow c s w 0) idT := by
  have hz : w * w + normSq (0 : GQ) = 1 := by simp [normSq]; grind
  intro i k hi hk
  have h := shadow_is_sym2 c s w 0 hc hz i k hi hk
  rw [h]
  rcases two_cases i hi with rfl | rfl <;> rcases two_cases k hk with rfl | rfl <;>
    simp [sym2, idT] <;> grind

/-- **Read anywhere else, the shadow is indivisible.** -/
theorem off_eigen_indivisible (w : Rat) (z : GQ) (hz : w * w + normSq z = 1) (hw : w * w < 1) :
    ∃ c₁ s₁ c₂ s₂ : Rat, c₁ * c₁ + s₁ * s₁ = 1 ∧ c₂ * c₂ + s₂ * s₂ = 1 ∧
      ¬ DividesFrom 2 (shadow c₁ s₁ w z) (shadow c₂ s₂ w z) := by
  by_cases h0 : w = 0
  · refine ⟨3/5, 4/5, 0, 1, by decide +kernel, by decide +kernel, ?_⟩
    rw [divides_congr' (shadow_is_sym2 _ _ _ _ (by decide +kernel) hz)
      (shadow_is_sym2 _ _ _ _ (by decide +kernel) hz), sym2_divides_iff]
    rintro ⟨k, hlo, hhi, hk⟩
    subst h0
    grind
  · refine ⟨0, 1, -1, 0, by decide +kernel, by decide +kernel, ?_⟩
    rw [divides_congr' (shadow_is_sym2 _ _ _ _ (by decide +kernel) hz)
      (shadow_is_sym2 _ _ _ _ (by decide +kernel) hz), sym2_divides_iff]
    rintro ⟨k, hlo, hhi, hk⟩
    -- `1 = k (2w² − 1)` with `0 < w² < 1` and `|k| ≤ 1` is impossible
    have hw2 : 0 < w * w := by
      by_cases hp : 0 < w
      · exact Rat.mul_pos hp hp
      · have hn : 0 < -w := by grind
        have := Rat.mul_pos hn hn; grind
    have hm : k * (2 * (w * w) - 1) = 1 := by grind
    have b1 : 0 ≤ (1 - k) * (1 + (2 * (w * w) - 1)) := Rat.mul_nonneg (by grind) (by grind)
    by_cases hk1 : 1 + k = 0
    · have : k = -1 := by grind
      subst this; grind
    · have b2 : 0 < (1 + k) * (1 - (2 * (w * w) - 1)) := Rat.mul_pos (by grind) (by grind)
      grind
where
  divides_congr' {A A' B B' : ChanceTable} (hA : TEq 2 A A') (hB : TEq 2 B B') :
      DividesFrom 2 A B ↔ DividesFrom 2 A' B' := by
    constructor
    · rintro ⟨K, hK, hJ⟩
      refine ⟨K, hK, fun i k hi hk => ?_⟩
      rw [← hB i k hi hk, hJ i k hi hk]
      unfold tmul
      exact Obelisk.Readings.CellPermanent.sumTo_congr 2 _ _ (fun j hj => by rw [hA j k hj hk])
    · rintro ⟨K, hK, hJ⟩
      refine ⟨K, hK, fun i k hi hk => ?_⟩
      rw [hB i k hi hk, hJ i k hi hk]
      unfold tmul
      exact Obelisk.Readings.CellPermanent.sumTo_congr 2 _ _ (fun j hj => by rw [hA j k hj hk])

/-- **A real reading of a real interior element is harmonic to its ports** (`w = 0`, `χ = −1`), and
its shadow is the rotation shadow `sym2 (c² − s²)`. -/
theorem real_reading_is_harmonic (c s : Rat) (z : GQ) (hc : c * c + s * s = 1)
    (hz : normSq z = 1) :
    -(1 - (0 : Rat)) / (1 + 0) = -1 ∧ TEq 2 (shadow c s 0 z) (sym2 (c * c - s * s)) := by
  refine ⟨by decide +kernel, ?_⟩
  intro i k hi hk
  rw [shadow_is_sym2 c s 0 z hc (by grind) i k hi hk]
  congr 1; grind

end ObeliskV6.Bridges.UnitaryShadow
