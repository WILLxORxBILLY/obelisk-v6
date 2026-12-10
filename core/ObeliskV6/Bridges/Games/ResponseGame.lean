import ObeliskV6.Bridges.Information.OneBit
import Obelisk.Readings.Games.Cubic
import Obelisk.Readings.Games.MeasureGuess

/-!
# Games — the one-bit theorem as a game of responses

Lean core only, over `ℚ`. Join: the one-bit theorem (`ObeliskV6.Bridges.Information.OneBit`) with
the games of `Obelisk.Readings.Games`. Reading: it adds a payoff.

**The response game.** With the two ports at `{0, ∞}` and the probe at `1`, a response is a nonzero
multiplier `u` (`1`: leave the probe; `−1`: harmonic conjugation). The environment draws a response
from a symmetric law `μ`. A responder that answers `s` is paid when it matches the draw: its payoff
is `μ.w s`, the same against every population. So the replicator on responses is Bayes' rule
(`Obelisk.Readings.Games.Bayes`) and stability is a comparison of weights.

**1. Stability.** `free_ess_iff`: in a two-response game whose payoffs ignore the population,
`⟨A, A, B, B⟩`, the population all on the first response is evolutionarily stable exactly when
`B < A`. So:
* `harmonic_ess` (**below one bit**): if `μ` is symmetric, `C > ½`, and leaving the probe is not a
  majority, harmonic conjugation is stable against every other response, and
  `harmonic_unique`: no other response is stable against it. It is the unique evolutionarily
  stable response.
* `sharp_not_ess` (**at the sharp witness**): for `½δ₂ + ½δ_{1/2}` (`C = ½`) harmonic conjugation is
  paid `0` and is not stable against `2`, and `sharp_no_strict`: `2` and `1/2` tie, so neither is
  stable against the other: at one bit there is no strict stable response.

**2. The barrier as a valley.** For two responses, a population with share `s` on leaving the probe
has collision probability `s² + (1 − s)² = ½ + 2(s − ½)²` (`pop_collision`): at least `½`, equal
exactly at the even mix. So every path from all-identity to all-harmonic crosses one bit
(`path_crosses`, by the intermediate value of a share). It is a valley in collision, not in
fitness: `odds_step`: a replicator step multiplies the odds `s/(1 − s)` by `a/b`, so with
harmonic paid more (`a < b`) the odds fall at every step (`step_down`) and `crossing_time`: after
`n` steps with `n (b − a) ≥ a · z₀` the population is past one bit (odds `< 1`) from any start with
odds `z₀`. **Selection alone crosses the barrier from every mixed start; it cannot leave the pure
identity state** (`pure_rest`: `s = 1` is a rest point), so drift is needed only to seed the
harmonic response.

**3. Join to the cubic.** Payoffs that ignore the population give the commutator case
(`free_commutator`: `p = q`, the third rest point on the pole). Add a reward `λ` for matching
another responder (`coordGame`): then `p = δ + λ`, `q = δ − λ` with `δ = 2m − 1` for the two-point law
`m δ₁ + (1 − m) δ₋₁` (`coord_pq`), and `coord_tau`: `λ² (p + q)² = (2C − 1)(p − q)²`, that is
`τ = ((χ + 1)/(χ − 1))² = (2C − 1)/λ²`. **One bit is the harmonic point of the family**
(`one_bit_harmonic`: at `C = ½`, `p = −q`, cross-ratio `−1`); the interior rest point is at
`1 − m`, unstable (`κ = 2λ > 0`, coordination).

**4. Kelly** is in `ObeliskV6.Analysis.Games.MajorityKelly`.

Exact certificate: `engine/games/response_game.py`.
-/
namespace ObeliskV6.Bridges.Games.ResponseGame
open ObeliskV6.Bridges.Information.OneBit
open Obelisk.Games

/-! ## 1. Stability -/

/-- A game whose payoffs ignore the population: `A` for the first response, `B` for the second. -/
def freeGame (A B : Rat) : TwoPort := ⟨A, A, B, B⟩

theorem pay_free (A B q r : Rat) : pay (freeGame A B) q r = q * A + (1 - q) * B := by
  simp only [pay, freeGame]; grind

/-- **Stability in a population-free game is a comparison of weights.** -/
theorem free_ess_iff (A B : Rat) : IsESS (freeGame A B) 1 ↔ B < A := by
  constructor
  · intro ⟨_, h⟩
    have h0 : InUnit 0 := ⟨by decide, by decide⟩
    obtain ⟨h1, h2⟩ := h 0 h0 (by decide)
    rw [pay_free, pay_free] at h1
    apply Classical.byContradiction
    intro hn
    have hBA : B = A := by grind
    have := h2 (by rw [pay_free, pay_free]; grind)
    rw [pay_free, pay_free] at this
    grind
  · intro hBA
    refine ⟨⟨by decide, by decide⟩, fun q ⟨hq0, hq1⟩ hq => ?_⟩
    have hlt : q < 1 := by grind
    rw [pay_free, pay_free, pay_free, pay_free]
    have : 0 < (1 - q) * (A - B) := Rat.mul_pos (by grind) (by grind)
    constructor
    · grind
    · intro h; grind

theorem w_le_compl (μ : Law) {a b : Rat} (hab : a ≠ b) : μ.w a + μ.w b ≤ 1 := by
  by_cases ha : a ∈ μ.atoms
  · by_cases hb : b ∈ μ.atoms
    · have := two_le μ.atoms μ.w μ.nodup μ.nonneg ha hb hab
      rw [μ.total] at this; exact this
    · rw [μ.support b hb]
      have := le_lsum μ.atoms μ.w μ.nonneg ha
      rw [μ.total] at this; grind
  · rw [μ.support a ha]
    by_cases hb : b ∈ μ.atoms
    · have := le_lsum μ.atoms μ.w μ.nonneg hb
      rw [μ.total] at this; grind
    · rw [μ.support b hb]; grind

/-- **Below one bit harmonic conjugation is stable against every other response.** -/
theorem harmonic_ess (μ : Law) (hsym : μ.Symmetric) (hC : 1 / 2 < μ.C) (hid : μ.w 1 ≤ 1 / 2)
    (t : Rat) (ht : t ≠ -1) : IsESS (freeGame (μ.w (-1)) (μ.w t)) 1 := by
  have hm := one_bit μ hsym hC hid
  have := w_le_compl μ (a := -1) (b := t) (fun e => ht e.symm)
  rw [free_ess_iff]; grind

/-- **And no other response is stable against it.** -/
theorem harmonic_unique (μ : Law) (hsym : μ.Symmetric) (hC : 1 / 2 < μ.C) (hid : μ.w 1 ≤ 1 / 2)
    (s : Rat) (hs : s ≠ -1) : ¬ IsESS (freeGame (μ.w s) (μ.w (-1))) 1 := by
  have hm := one_bit μ hsym hC hid
  have := w_le_compl μ (a := -1) (b := s) (fun e => hs e.symm)
  rw [free_ess_iff]; grind

/-- **At the sharp witness harmonic conjugation is not stable.** -/
theorem sharp_not_ess : ¬ IsESS (freeGame (sharp.w (-1)) (sharp.w 2)) 1 := by
  rw [free_ess_iff]
  show ¬ sharpW 2 < sharpW (-1)
  unfold sharpW; decide +kernel

/-- **And there is no strict stable response**: `2` and `1/2` tie. -/
theorem sharp_no_strict :
    ¬ IsESS (freeGame (sharp.w 2) (sharp.w (1 / 2))) 1 ∧
      ¬ IsESS (freeGame (sharp.w (1 / 2)) (sharp.w 2)) 1 := by
  rw [free_ess_iff, free_ess_iff]
  show ¬ sharpW (1 / 2) < sharpW 2 ∧ ¬ sharpW 2 < sharpW (1 / 2)
  unfold sharpW; decide +kernel

/-! ## 2. The barrier as a valley -/

theorem neg_mul_pos' {x y : Rat} (hx : x < 0) (hy : 0 < y) : x * y < 0 := by
  have := Rat.mul_pos (show 0 < -x by grind) hy; grind

theorem pow_nonneg' (x : Rat) (h : 0 ≤ x) (n : Nat) : 0 ≤ x ^ n := by
  induction n with
  | zero => rw [Rat.pow_zero]; decide
  | succ n ih => rw [Rat.pow_succ]; exact Rat.mul_nonneg ih h

/-- The collision probability of a population with share `s` on the first of two responses. -/
def popC (s : Rat) : Rat := s * s + (1 - s) * (1 - s)

theorem pop_collision (s : Rat) : popC s = 1 / 2 + 2 * ((s - 1 / 2) * (s - 1 / 2)) := by
  simp only [popC]; grind

theorem pop_collision_ge (s : Rat) : 1 / 2 ≤ popC s := by
  rw [pop_collision]
  have : 0 ≤ (s - 1 / 2) * (s - 1 / 2) := by
    by_cases h : 0 ≤ s - 1 / 2
    · exact Rat.mul_nonneg h h
    · have h' : 0 ≤ -(s - 1 / 2) := by grind
      have := Rat.mul_nonneg h' h'
      grind
  grind

/-- Every path of shares from `1` to `0` passes the even mix, where the population is at one bit:
for a step from `s ≥ ½` to `s' ≤ ½` some convex combination is the even mix. -/
theorem path_crosses (s s' : Rat) (h1 : 1 / 2 ≤ s) (h2 : s' ≤ 1 / 2) :
    ∃ t : Rat, 0 ≤ t ∧ t ≤ 1 ∧ popC ((1 - t) * s + t * s') = 1 / 2 := by
  by_cases he : s = s'
  · subst he
    exact ⟨0, by decide, by decide, by rw [pop_collision]; have : s = 1 / 2 := by grind
                                       subst this; grind⟩
  · have hd : s - s' ≠ 0 := by grind
    refine ⟨(s - 1 / 2) / (s - s'), ?_, ?_, ?_⟩
    · have hpos : 0 < s - s' := by grind
      have := Rat.div_mul_cancel (a := s - 1 / 2) hd
      apply Classical.byContradiction; intro hn
      have : (s - 1 / 2) / (s - s') * (s - s') < 0 :=
        neg_mul_pos' (by grind) hpos
      grind
    · have hpos : 0 < s - s' := by grind
      have := Rat.div_mul_cancel (a := s - 1 / 2) hd
      apply Classical.byContradiction; intro hn
      have := Rat.mul_lt_mul_of_pos_right (show 1 < (s - 1 / 2) / (s - s') by grind) hpos
      grind
    · have e := Rat.div_mul_cancel (a := s - 1 / 2) hd
      have hmix : (1 - (s - 1 / 2) / (s - s')) * s + (s - 1 / 2) / (s - s') * s' = 1 / 2 := by
        generalize (s - 1 / 2) / (s - s') = t at *
        grind
      rw [hmix, pop_collision]; grind

/-- A replicator step multiplies the odds by `a / b`: `s'(1 − s)·b = s(1 − s')·a`. -/
theorem odds_step (s a b : Rat) (h0 : 0 < s) (h1 : s < 1) (ha : 0 < a) (hb : 0 < b) :
    step s a b * (1 - s) * b = s * (1 - step s a b) * a := by
  have hpos : 0 < s * a + (1 - s) * b := by
    have := Rat.mul_pos h0 ha; have := Rat.mul_pos (show 0 < 1 - s by grind) hb; grind
  have hne : s * a + (1 - s) * b ≠ 0 := by grind
  have e := Rat.div_mul_cancel (a := s * a) hne
  simp only [step] at *
  generalize s * a / (s * a + (1 - s) * b) = t at *
  grind

/-- With the second response paid more, every step lowers the share of the first. -/
theorem step_down (s a b : Rat) (h0 : 0 < s) (h1 : s < 1) (ha : 0 < a) (hab : a < b) :
    0 < step s a b ∧ step s a b < s := by
  have hb : 0 < b := by grind
  have hpos : 0 < s * a + (1 - s) * b := by
    have := Rat.mul_pos h0 ha; have := Rat.mul_pos (show 0 < 1 - s by grind) hb; grind
  have hne : s * a + (1 - s) * b ≠ 0 := by grind
  have e := Rat.div_mul_cancel (a := s * a) hne
  simp only [step] at *
  generalize s * a / (s * a + (1 - s) * b) = t at *
  have hsa : 0 < s * a := Rat.mul_pos h0 ha
  constructor
  · apply Classical.byContradiction; intro hn
    have : t * (s * a + (1 - s) * b) ≤ 0 :=
      by have := Rat.mul_le_mul_of_nonneg_right (show t ≤ 0 by grind) (Std.le_of_lt hpos); grind
    grind
  · apply Classical.byContradiction; intro hn
    have := Rat.mul_le_mul_of_nonneg_right (show s ≤ t by grind) (Std.le_of_lt hpos)
    have : 0 < s * ((1 - s) * (b - a)) := Rat.mul_pos h0 (Rat.mul_pos (by grind) (by grind))
    grind

/-- The pure identity population is a rest point: selection cannot leave it. -/
theorem pure_rest (a b : Rat) (ha : 0 < a) : step 1 a b = 1 := by
  simp only [step]
  have : (1 : Rat) * a + (1 - 1) * b = a := by grind
  rw [this, Rat.div_def]
  have := Rat.mul_inv_cancel a (by grind)
  grind

/-- `(a/b)ⁿ ≤ a / (a + n (b − a))`. -/
theorem ratio_pow_le (a b : Rat) (ha : 0 < a) (hab : a < b) (n : Nat) :
    (a / b) ^ (n + 1) * (a + (n + 1) * (b - a)) ≤ a := by
  have hb : 0 < b := by grind
  have hbne : b ≠ 0 := by grind
  have hr : a / b * b = a := Rat.div_mul_cancel hbne
  have hr0 : 0 ≤ a / b := by
    apply Classical.byContradiction; intro h
    have := neg_mul_pos' (show a / b < 0 by grind) hb; grind
  induction n with
  | zero =>
    simp only [Rat.pow_succ, Rat.pow_zero]; push_cast; grind
  | succ n ih =>
    rw [Rat.pow_succ]
    generalize hR : (a / b) ^ (n + 1) = R at ih
    generalize hr' : a / b = r at hr hr0
    have hR0 : 0 ≤ R := by
      rw [← hR]; exact pow_nonneg' _ (by rw [hr']; exact hr0) _
    -- R (a + (n+1)d) ≤ a  ⇒  R r (a + (n+2)d) ≤ a
    push_cast at ih ⊢
    have key : r * (a + ((n : Rat) + 1 + 1) * (b - a)) ≤ a + ((n : Rat) + 1) * (b - a) := by
      have : r * (a + ((n : Rat) + 1 + 1) * (b - a)) * b = a * (a + ((n : Rat) + 1 + 1) * (b - a)) := by
        rw [show r * (a + ((n : Rat) + 1 + 1) * (b - a)) * b = r * b * (a + ((n : Rat) + 1 + 1) * (b - a)) by grind, hr]
      have hn0 : (0 : Rat) ≤ n := by exact_mod_cast Nat.zero_le n
      have hsq : 0 ≤ ((n : Rat) + 1) * ((b - a) * (b - a)) := Rat.mul_nonneg (by grind) (Rat.mul_nonneg (by grind) (by grind))
      apply Classical.byContradiction; intro hn
      have := Rat.mul_lt_mul_of_pos_right (show a + ((n : Rat) + 1) * (b - a) < r * (a + ((n : Rat) + 1 + 1) * (b - a)) by grind) hb
      grind
    have := Rat.mul_le_mul_of_nonneg_left key hR0
    grind

/-- **The crossing time.** Odds `z₀` multiplied by `(a/b)^(n+1)` fall below `1` once
`(n + 1)(b − a) ≥ a · z₀`. -/
theorem crossing_time (a b z0 : Rat) (ha : 0 < a) (hab : a < b) (hz : 0 ≤ z0) (n : Nat)
    (hn : a * z0 ≤ (n + 1) * (b - a)) : z0 * (a / b) ^ (n + 1) < 1 := by
  have h := ratio_pow_le a b ha hab n
  have hden : 0 < a + (n + 1) * (b - a) := by
    have : (0 : Rat) ≤ n := by exact_mod_cast Nat.zero_le n
    have : 0 ≤ ((n : Rat) + 1) * (b - a) := Rat.mul_nonneg (by grind) (by grind)
    grind
  have hab0 : 0 ≤ a / b := by
    have hb : 0 < b := by grind
    have hr : a / b * b = a := Rat.div_mul_cancel (by grind)
    apply Classical.byContradiction; intro h'
    have := neg_mul_pos' (show a / b < 0 by grind) hb; grind
  have hR0 := pow_nonneg' (a / b) hab0 (n + 1)
  generalize (a / b) ^ (n + 1) = R at h hR0 ⊢
  -- z0 R (a + (n+1)d) ≤ z0 a ≤ a (z0) ... compare with a + (n+1) d > a z0
  have h2 : z0 * R * (a + (n + 1) * (b - a)) ≤ z0 * a := by
    have := Rat.mul_le_mul_of_nonneg_left h hz; grind
  apply Classical.byContradiction; intro hn'
  have h3 : a + (n + 1) * (b - a) ≤ z0 * R * (a + (n + 1) * (b - a)) := by
    have := Rat.mul_le_mul_of_nonneg_right (show 1 ≤ z0 * R by grind) (Std.le_of_lt hden); grind
  grind

/-! ## 3. Join to the cubic -/

/-- Payoffs that ignore the population: the commutator case `p = q`. -/
theorem free_commutator (A B : Rat) : gp (freeGame A B) = gq (freeGame A B) := by
  simp only [gp, gq, freeGame]

/-- The two-point law `m δ₁ + (1 − m) δ₋₁` with a reward `λ` for matching another responder. -/
def coordGame (m l : Rat) : TwoPort := ⟨m + l, m, 1 - m, 1 - m + l⟩

theorem coord_pq (m l : Rat) :
    gp (coordGame m l) = (2 * m - 1) + l ∧ gq (coordGame m l) = (2 * m - 1) - l := by
  simp only [gp, gq, coordGame]; constructor <;> grind

/-- **`τ = (2C − 1)/λ²`**, written without division. -/
theorem coord_tau (m l : Rat) :
    l * l * ((gp (coordGame m l) + gq (coordGame m l)) * (gp (coordGame m l) + gq (coordGame m l))) =
      (2 * popC m - 1) * ((gp (coordGame m l) - gq (coordGame m l)) * (gp (coordGame m l) - gq (coordGame m l))) := by
  simp only [gp, gq, coordGame, popC]; grind

/-- **One bit is the harmonic point**: at `C = ½` the cross-ratio `p/q` is `−1`. -/
theorem one_bit_harmonic (m l : Rat) (hC : popC m = 1 / 2) :
    gp (coordGame m l) = -gq (coordGame m l) := by
  rw [pop_collision] at hC
  have hsq : (m - 1 / 2) * (m - 1 / 2) = 0 := by grind
  have hm : m - 1 / 2 = 0 := by
    rcases Rat.mul_eq_zero.1 hsq with h | h <;> exact h
  simp only [gp, gq, coordGame]; grind

end ObeliskV6.Bridges.Games.ResponseGame
