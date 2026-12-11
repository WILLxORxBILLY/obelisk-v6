import Mathlib
import ObeliskV6.Analysis.Memory.CommonMemorySuff

/-!
# Every word passes alone, yet the pair needs four states

Mathlib, over `ℝ`. Branch-gaps item 78. The gates are `A = a·diag(1, −1)` and
`B = b·[[0, 1], [1, 0]]` on the mean point `(x, z)`, damped reflections whose axes meet at `45°`
(the `gateU a`, `gateV b` of `CommonMemory`).

**Proved.**
* `word_type`: **four kinds of word.** Every finite word in `A` and `B` is `aⁱ bʲ · g`, with `i`, `j`
  the numbers of letters `A` and `B` and `g` one of the eight symmetries of the square. So a word
  is, up to its strength, the identity, the half-turn, a reflection, or a quarter-turn.
* `AB_turn`: `AB` is the quarter-turn of strength `ab`. `Readings.Dynamics.MemoryCost` proves that
  the quarter-turn of strength `r` alone has a three-state model exactly when `3 r² ≤ 1`
  (`three_states_iff`), so the composite word passes alone exactly when `ab ≤ 1/√3`.
* `pair_needs_four`: wherever `a, b ≤ 1` and `a⁻² + b⁻² < 4`, no common three-state model holds the
  diamond, by the sharp boundary `CommonMemorySuff.common_memory_iff`. `boundary_needs_four`: on the
  curve `ab = 1/√3` with `a, b < 1` this is always the case, since there
  `a⁻² + b⁻² − 4 = (3a² − 1)(a² − 1)/a² < 0`. `three_quarters_needs_four`: at `a = b = 3/4`,
  where `ab = 9/16 < 1/√3`, the pair needs four states (`a⁻² + b⁻² = 32/9`). The package certified
  this point with a 1,246-box search over 73 quadratic inequalities; here it follows from the sharp
  boundary in one line. `region_needs_four`: the same for all `3/4 ≤ a, b ≤ 1`, which contains
  BM-003's whole separation region `a, b ≥ 3/4, ab ≤ 1/√3`; BM-003's exact rational interior cover
  is not needed.
-/

namespace ObeliskV6.Analysis.Memory.PairNeedsFour

open Matrix ObeliskV6.Analysis.Memory.CommonMemorySuff

/-- The two reflections of the square, unscaled. -/
def S0 : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 0, -1]
def S1 : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 1, 0]

/-- The eight symmetries of the square. -/
def D4 : List (Matrix (Fin 2) (Fin 2) ℤ) :=
  [!![1, 0; 0, 1], !![-1, 0; 0, -1], !![1, 0; 0, -1], !![-1, 0; 0, 1],
   !![0, 1; 1, 0], !![0, -1; -1, 0], !![0, 1; -1, 0], !![0, -1; 1, 0]]

theorem D4_closed : ∀ g ∈ D4, g * S0 ∈ D4 ∧ g * S1 ∈ D4 := by decide

/-- A word: `true` is the letter `A`, `false` the letter `B`, applied left to right. -/
def gateOf (a b : ℝ) : Bool → Matrix (Fin 2) (Fin 2) ℝ
  | true => a • (S0.map (Int.cast : ℤ → ℝ))
  | false => b • (S1.map (Int.cast : ℤ → ℝ))

def word (a b : ℝ) (w : List Bool) : Matrix (Fin 2) (Fin 2) ℝ :=
  w.foldl (fun M c => M * gateOf a b c) 1

theorem map_mul_cast (g h : Matrix (Fin 2) (Fin 2) ℤ) :
    (g * h).map (Int.cast : ℤ → ℝ) = g.map (Int.cast : ℤ → ℝ) * h.map (Int.cast : ℤ → ℝ) :=
  by ext i j; simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- **Four kinds of word.** -/
theorem word_type (a b : ℝ) (w : List Bool) :
    ∃ g ∈ D4, word a b w =
      (a ^ (w.count true) * b ^ (w.count false)) • g.map (Int.cast : ℤ → ℝ) := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨!![1, 0; 0, 1], by decide, by
      simp only [word, List.foldl_nil, List.count_nil, pow_zero, mul_one, one_smul]
      ext i j; fin_cases i <;> fin_cases j <;> simp⟩
  | append_singleton w c ih =>
    obtain ⟨g, hg, e⟩ := ih
    have hw : word a b (w ++ [c]) = word a b w * gateOf a b c := by
      simp [word, List.foldl_append]
    cases c
    · refine ⟨g * S1, (D4_closed g hg).2, ?_⟩
      rw [hw, e, gateOf, map_mul_cast, smul_mul_smul_comm]
      simp only [List.count_append, List.count_singleton]
      congr 1; simp; ring
    · refine ⟨g * S0, (D4_closed g hg).1, ?_⟩
      rw [hw, e, gateOf, map_mul_cast, smul_mul_smul_comm]
      simp only [List.count_append, List.count_singleton]
      congr 1; simp; ring

/-- `AB` is the quarter-turn of strength `ab`. -/
theorem AB_turn (a b : ℝ) :
    word a b [true, false] = (a * b) • !![(0 : ℝ), 1; -1, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [word, gateOf, S0, S1, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

/-- **The pair needs four states** wherever `a⁻² + b⁻² < 4`. -/
theorem pair_needs_four (a b l : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) (hb : 0 < b) (hb1 : b ≤ 1)
    (hl : 0 ≤ l) (hl1 : l ≤ 1 / 2) (h4 : 1 / a ^ 2 + 1 / b ^ 2 < 4) : ¬ CommonModel a b l :=
  fun h => absurd ((common_memory_iff a b l ha ha1 hb hb1 hl hl1).1 h) (not_le.2 h4)

/-- On the curve `ab = 1/√3` with `a, b < 1`, the pair needs four states. -/
theorem boundary_needs_four (a b l : ℝ) (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hb1 : b < 1)
    (hab : a * b = 1 / Real.sqrt 3) (hl : 0 ≤ l) (hl1 : l ≤ 1 / 2) : ¬ CommonModel a b l := by
  apply pair_needs_four a b l ha ha1.le hb hb1.le hl hl1
  have h3 : 3 * (a ^ 2 * b ^ 2) = 1 := by
    have : (a * b) ^ 2 = 1 / 3 := by
      rw [hab, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith
  have hb2 : 1 / b ^ 2 = 3 * a ^ 2 := by
    field_simp; linarith
  have ha2 : 1 < 3 * a ^ 2 := by nlinarith [mul_pos ha hb]
  have ha3 : a ^ 2 < 1 := by nlinarith
  rw [hb2, div_add' _ _ _ (by positivity), div_lt_iff₀ (by positivity)]
  nlinarith [mul_pos (sub_pos.2 ha2) (sub_pos.2 ha3)]

/-- At `a = b = 3/4` the composite passes alone (`ab = 9/16 ≤ 1/√3`) and the pair needs four. -/
theorem three_quarters_needs_four (l : ℝ) (hl : 0 ≤ l) (hl1 : l ≤ 1 / 2) :
    3 * ((3 / 4 : ℝ) * (3 / 4)) ^ 2 ≤ 1 ∧ ¬ CommonModel (3 / 4) (3 / 4) l :=
  ⟨by norm_num, pair_needs_four _ _ l (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl hl1
    (by norm_num)⟩

/-- **BM-003's region**: for `3/4 ≤ a, b ≤ 1` the pair needs four states, since there
`a⁻² + b⁻² ≤ 32/9 < 4`. (BM-003 certified this region with an exact rational interior cover; here it
follows from the sharp boundary.) -/
theorem region_needs_four (a b l : ℝ) (ha : 3 / 4 ≤ a) (ha1 : a ≤ 1) (hb : 3 / 4 ≤ b) (hb1 : b ≤ 1)
    (hl : 0 ≤ l) (hl1 : l ≤ 1 / 2) : ¬ CommonModel a b l := by
  apply pair_needs_four a b l (by linarith) ha1 (by linarith) hb1 hl hl1
  have h1 : 1 / a ^ 2 ≤ 16 / 9 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have h2 : 1 / b ^ 2 ≤ 16 / 9 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  linarith

end ObeliskV6.Analysis.Memory.PairNeedsFour
