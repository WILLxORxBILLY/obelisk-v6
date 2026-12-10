import Obelisk.BaseNorm
import Obelisk.Geometry

/-!
# The measure-or-guess game: the boundary is where measuring has no value

Lean core only, over `ℚ`. Reading: it adds a payoff (a decision problem at each point) to the
primitives. Uses plus, minus, times, order and one division (the replicator step).

In one meridian a point is `(D, v)`: depth `D = 1 − h` below `A` and horizontal coordinate `v`
(`|v| = r`), as in `Obelisk.BaseNorm`. At each point a player either *guesses*, receiving `|D|`, or
*measures*, receiving the base norm `max(|D|, k |v|)` of the point. The value of measuring is the
difference.

Matrix chart (the reason for the names, not used in the proofs): with a 2×2 Hermitian `M` of
eigenvalues `D + w` and `D − w`, guessing without looking pays `|Tr M| / 2 = |D|` and the best
measurement pays half the trace norm, `Tr |M| / 2 = max(|D|, |w|)` (Helstrom).
`half_trace_norm` proves that eigenvalue identity; with `w = k v` the measure payoff is the base
norm.

* `value_nonneg`, `value_zero_iff`: measuring is worth something exactly when `k |v| > |D|`.
* `value_zero_iff_inK`: below `A` (`D ≥ 0`), measuring is worth nothing exactly on the convex cone
  `K` of `Obelisk.BaseNorm`.
* `value_outside`: off the convex cone, the value of measuring is `k |v| − D`.
* `value_point`, `value_exterior_eq_departure`, `value_zero_iff_boundary`, `value_zero_in_cone`:
  at slope 1 and at a point `p`, the value is zero on the closed region `C`; at an exterior site
  it is the departure `r + h − 1`, so among exterior sites it is zero exactly on the boundary.
* `step`, `step_rest_iff`: the replicator step on two strategies with payoffs `a, b > 0` leaves a
  mixed population `0 < s < 1` unchanged exactly when `a = b`.
* `rest_iff_boundary` (**the boundary as a rest set**): at an exterior site, a population of
  measurers and guessers is at rest at one (equivalently every) mix exactly when the site is on
  the boundary.
-/
namespace Obelisk.Games
open Obelisk Obelisk.BaseNorm

/-- What guessing pays at `(D, v)`. -/
noncomputable def guessPay (D : Rat) : Rat := absA D

/-- What measuring pays at `(D, v)`: the base norm. -/
noncomputable def measurePay (k D v : Rat) : Rat := baseNorm k D v

/-- The value of measuring. -/
noncomputable def value (k D v : Rat) : Rat := measurePay k D v - guessPay D

/-- Half the trace norm of a matrix with eigenvalues `D ± w` is `max(|D|, |w|)`. -/
theorem half_trace_norm (D w : Rat) : absA (D + w) + absA (D - w) = 2 * maxA (absA D) (absA w) := by
  simp only [absA, maxA]
  split <;> split <;> split <;> split <;> grind

theorem value_nonneg (k D v : Rat) : 0 ≤ value k D v := by
  simp only [value, measurePay, guessPay, baseNorm, maxA]; split <;> grind

theorem value_zero_iff (k D v : Rat) : value k D v = 0 ↔ k * absA v ≤ absA D := by
  simp only [value, measurePay, guessPay, baseNorm, maxA]; split <;> grind

theorem value_outside (k D v : Rat) (h : absA D ≤ k * absA v) :
    value k D v = k * absA v - absA D := by
  simp only [value, measurePay, guessPay, baseNorm, maxA, h, ↓reduceIte]

/-- Below `A`, measuring is worth nothing exactly on the convex cone `K`. -/
theorem value_zero_iff_inK (m k : Rat) (hm : 0 < m) (hk : 0 < k) (inv : m * k = 1) (D v : Rat)
    (hD : 0 ≤ D) : value k D v = 0 ↔ InK m D v := by
  rw [value_zero_iff]
  have hDa : absA D = D := by simp only [absA, hD, ↓reduceIte]
  rw [hDa, mul_absA k v (Std.le_of_lt hk), absA_le_iff]
  simp only [InK]
  have km (a : Rat) : m * (k * a) = a := by
    have : m * (k * a) = (m * k) * a := by grind
    rw [this, inv]; grind
  constructor
  · intro ⟨h1, h2⟩
    have t1 := Rat.mul_le_mul_of_nonneg_left h1 (Std.le_of_lt hm)
    have t2 := Rat.mul_le_mul_of_nonneg_left h2 (Std.le_of_lt hm)
    rw [km] at t1
    have : m * -(k * v) = -v := by have := km v; grind
    rw [this] at t2
    constructor <;> grind
  · intro ⟨h1, h2⟩
    have hk' := Std.le_of_lt hk
    have t1 := Rat.mul_le_mul_of_nonneg_left h2 hk'
    have t2 := Rat.mul_le_mul_of_nonneg_left h1 hk'
    have e : k * (m * D) = D := by
      have : k * (m * D) = (m * k) * D := by grind
      rw [this, inv]; grind
    have e2 : k * -(m * D) = -D := by grind
    rw [e] at t1; rw [e2] at t2
    constructor <;> grind

/-! ## At a point, slope 1 -/

section Point
variable {Θ : Type}

/-- The value of measuring at a point, at slope 1: `D = 1 − h`, `v = r`. -/
noncomputable def valueAt (p : Pt Rat Θ) : Rat := value 1 (1 - p.h) p.r

theorem exterior_r_nonneg (p : Pt Rat Θ) (hp : IsExteriorSite p) : 0 ≤ p.r := by
  obtain ⟨_, h1, h2⟩ := hp; grind

theorem value_exterior_eq_departure (p : Pt Rat Θ) (hp : IsExteriorSite p) :
    valueAt p = departure p := by
  have hr := exterior_r_nonneg p hp
  obtain ⟨h0, h1, h2⟩ := hp
  have hD : absA (1 - p.h) = 1 - p.h := by simp only [absA]; split <;> grind
  have hv : absA p.r = p.r := by simp only [absA, hr, ↓reduceIte]
  simp only [valueAt]
  rw [value_outside 1 _ _ (by rw [hD, hv]; grind), hD, hv]
  simp only [departure]; grind

theorem value_zero_iff_boundary (p : Pt Rat Θ) (hp : IsExteriorSite p) :
    valueAt p = 0 ↔ OnLateralInterface p := by
  rw [value_exterior_eq_departure p hp]
  obtain ⟨h0, h1, h2⟩ := hp
  simp only [departure, OnLateralInterface]
  constructor
  · intro h; exact ⟨h0, h1, by grind⟩
  · intro ⟨_, _, h⟩; grind

theorem value_zero_in_cone (p : Pt Rat Θ) (hp : InCone p) : valueAt p = 0 := by
  obtain ⟨h0, h1, h2, h3⟩ := hp
  rw [valueAt, value_zero_iff]
  simp only [absA]; split <;> split <;> grind

end Point

/-! ## The replicator on {measure, guess} -/

/-- One replicator step on two strategies: the share `s` of the first strategy, with payoffs
`a` (first) and `b` (second), becomes `s a / (s a + (1 − s) b)`. -/
def step (s a b : Rat) : Rat := s * a / (s * a + (1 - s) * b)

theorem step_rest_iff (s a b : Rat) (hs0 : 0 < s) (hs1 : s < 1) (ha : 0 < a) (hb : 0 < b) :
    step s a b = s ↔ a = b := by
  have hpos : 0 < s * a + (1 - s) * b := by
    have := Rat.mul_pos hs0 ha
    have := Rat.mul_pos (show 0 < 1 - s by grind) hb
    grind
  have hne : s * a + (1 - s) * b ≠ 0 := by grind
  simp only [step]
  constructor
  · intro h
    have e := Rat.div_mul_cancel (a := s * a) hne
    rw [h] at e
    -- s * (s a + (1 − s) b) = s a, so (1 − s) s (a − b) = 0
    have e2 : s * ((1 - s) * (a - b)) = 0 := by grind
    have hs : s ≠ 0 := by grind
    have h1s : 1 - s ≠ 0 := by grind
    rcases Rat.mul_eq_zero.1 e2 with h | h
    · exact absurd h hs
    · rcases Rat.mul_eq_zero.1 h with h | h
      · exact absurd h h1s
      · grind
  · intro h
    subst h
    have : s * a + (1 - s) * a = a := by grind
    rw [this, Rat.mul_div_cancel (by grind)]

/-- **The boundary as a rest set.** At an exterior site, with the measurers' share `0 < s < 1`, the
population of measurers and guessers is at rest exactly when the site is on the boundary. -/
theorem rest_iff_boundary {Θ : Type} (p : Pt Rat Θ) (hp : IsExteriorSite p)
    (s : Rat) (hs0 : 0 < s) (hs1 : s < 1) :
    step s (measurePay 1 (1 - p.h) p.r) (guessPay (1 - p.h)) = s ↔ OnLateralInterface p := by
  have hg : guessPay (1 - p.h) = 1 - p.h := by
    obtain ⟨_, h1, _⟩ := hp; simp only [guessPay, absA]; split <;> grind
  have hgpos : 0 < guessPay (1 - p.h) := by obtain ⟨_, h1, _⟩ := hp; rw [hg]; grind
  have hv := value_nonneg 1 (1 - p.h) p.r
  have hmpos : 0 < measurePay 1 (1 - p.h) p.r := by simp only [value] at hv; grind
  rw [step_rest_iff s _ _ hs0 hs1 hmpos hgpos, ← value_zero_iff_boundary p hp]
  simp only [valueAt, value]; grind

end Obelisk.Games
