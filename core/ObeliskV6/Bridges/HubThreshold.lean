import ObeliskV6.Forms.PathTrace
import ObeliskV6.Forms.GodelBridge
import ObeliskV6.Bridges.Information.MemoryLadder

/-!
# Join: the three-state hub threshold with return asymmetry, against the `m = 4` ladder

Lean core only, over `ℚ`. Joins `Forms.PathTrace` (BM-015: for two gates with a common hub of
escape `s`, `𝓘 = s² + κ(κ + sT)/δ`, `κ` the return asymmetry) to `Bridges.Information.MemoryLadder`
(BM-004: `𝓘(aS₀, bS₁) = 4a²b²/(a² + b²)`), and through it to
`Analysis.Information.MemoryIndex.three_states_iff` (Mathlib: with the preparation diamond at
`λ ≤ ½`, a common three-state model of `aS₀, bS₁` exists exactly when `𝓘 ≤ 1`).

**1. The `k = 3` threshold with return asymmetry.** In the hub class, `𝓘 = s² + κ(κ + sT)/δ`
(`PathTrace.scalar_form`), equal to `s²` exactly when `κ = 0` or `κ = −sT`; for `δ < 0` its ceiling is
`s²(1 + T²/(4|δ|))`, attained exactly at `κ = −sT/2` (`PathTrace.ceiling`). `hub_threshold`: read as a
threshold, a hub pair with escape `s ≤ 1` and `δ < 0` has `𝓘 ≤ 1 + T²/(4|δ|)`, and `𝓘 ≤ 1` whenever
`κ(κ + sT) ≥ 0`; with `κ = 0` this is `𝓘 = s² ≤ 1`.

**2. At `m = 4`, equal damping and rational hub thresholds.** `m4_equal`: `𝓘(aS₀, aS₁) = 2a²`
(`AB` is the quarter-turn of strength `a²`). So `three_states_iff` reads: a common three-state model
exists exactly when `2a² ≤ 1`, i.e. `a ≤ 1/√2`, which is `a₃(4) = cos(π/3)/cos(π/4)` of the polygon
thresholds (`MemoryPolygon`). Over `ℚ`, `s² = 2a²` has **no** nonzero solution because `√2 ∉ ℚ`
(`m4_kappa_zero_rat_obstruction`), so equal damping cannot be matched by a rational `κ = 0` hub
escape `s`. For any nonnegative `s`, `hub_sq_le_one` gives `s² ≤ 1 ↔ s ≤ 1`, and for unequal
damping on a Pythagorean pair `a² + b² = c²` (`m4_kappa_zero_pythagorean`, witnessed at
`a = 3/10, b = 4/10, c = 5/10, s = 12/25`), the `κ = 0` hub class realises `s² = 𝓘(aS₀, bS₁)`
rationally with `𝓘 ≤ 1 ↔ s ≤ 1`.

**3. What carries the bound.** `PathTrace.witnesses`: hub pairs with zero hub holding (`s = 1`)
and `κ ≠ 0` reach `𝓘 = 809/800 > 1`, and the ceiling `9/8`. So the gate algebra of the hub class
alone does not give `𝓘 ≤ 1`; at `m = 4` the bound of `three_states_iff` comes from the preparation
diamond (`λ ≤ ½`), which excludes the `κ ≠ 0` room above `1`. (`m4_room`: `2a²` with `a² ≤ 1/2` is at
most `1`, while the hub class holds `𝓘 = 9/8`.)
-/
namespace ObeliskV6.Bridges.HubThreshold

open ObeliskV6.Bridges.Information.MemoryInvariant
open ObeliskV6.Bridges.Information.MemoryLadder (S0 S1 bm004_inv)

/-- **`𝓘(aS₀, aS₁) = 2a²`** at equal damping (`a ≠ 0`). -/
theorem m4_equal (a : Rat) (ha : a ≠ 0) : inv (shift a 0 S0) (shift a 0 S1) = 2 * (a * a) := by
  rw [bm004_inv]
  have : a * a ≠ 0 := by intro z; apply ha; rcases Rat.mul_eq_zero.mp z with e | e <;> exact e
  grind

/-- **Nonnegative rational square threshold:** for `s ≥ 0`, `s² ≤ 1 ↔ s ≤ 1`. -/
theorem hub_sq_le_one (s : Rat) (hs : 0 ≤ s) : s * s ≤ 1 ↔ s ≤ 1 := by
  constructor
  · intro h1
    refine Classical.byContradiction fun hn => ?_
    have : 1 < s * s := by
      have := Rat.mul_pos (show 0 < s - 1 by grind) (show 0 < s + 1 by grind); grind
    grind
  · intro h1
    have h0 := Rat.mul_nonneg hs (show 0 ≤ 1 - s by grind)
    have e : s * (1 - s) = s - s * s := by grind
    grind

/-- **Rational obstruction at equal damping (`κ = 0`):** over `ℚ`, `s² = 2a²` forces `a = 0` and
`s = 0`, because `√2 ∉ ℚ`. -/
theorem m4_kappa_zero_rat_obstruction (a s : Rat) (h : s * s = 2 * (a * a)) : a = 0 ∧ s = 0 := by
  have ha : a = 0 := Classical.byContradiction fun hne => by
    have haa : a * a ≠ 0 := fun z => by rcases Rat.mul_eq_zero.mp z with e | e <;> exact hne e
    have hq : (s / a) * (s / a) = (1 : Rat) * 2 := by grind
    exact ObeliskV6.Forms.GodelBridge.rat_classes.1 ⟨s / a, hq.symm⟩
  refine ⟨ha, ?_⟩
  rw [ha] at h
  have : s * s = 0 := by grind
  rcases Rat.mul_eq_zero.mp this with e | e <;> exact e

/-- **With `κ = 0` on any positive Pythagorean pair `a² + b² = c²`, the hub escape `s = 2ab/c` is
rational, satisfies `s² = 𝓘(aS₀, bS₁)`, and the three-state threshold `𝓘 ≤ 1` is `s ≤ 1`.** -/
theorem m4_kappa_zero_pythagorean (a b c : Rat) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hpy : a * a + b * b = c * c) :
    let s := 2 * a * b / c
    0 ≤ s ∧ s * s = inv (shift a 0 S0) (shift b 0 S1) ∧
      (inv (shift a 0 S0) (shift b 0 S1) ≤ 1 ↔ s ≤ 1) := by
  intro s
  have hc0 : c ≠ 0 := by grind
  have hcc : c * c ≠ 0 := fun z => by rcases Rat.mul_eq_zero.mp z with e | e <;> exact hc0 e
  have hs0 : 0 ≤ s := by
    have hnum : 0 ≤ 2 * a * b := by
      have h2a : 0 ≤ 2 * a := by grind
      exact Rat.mul_nonneg h2a (Rat.le_of_lt hb)
    have hinv : 0 ≤ 1 / c := by
      refine Classical.byContradiction fun hn => ?_
      have hneg : 0 < -(1 / c) := by grind
      have hpos := Rat.mul_pos hc hneg
      have : c * -(1 / c) = -1 := by grind
      grind
    have he : s = (2 * a * b) * (1 / c) := by grind
    rw [he]
    exact Rat.mul_nonneg hnum hinv
  have hsq : s * s = inv (shift a 0 S0) (shift b 0 S1) := by
    rw [bm004_inv, hpy]
    grind
  exact ⟨hs0, hsq, by rw [← hsq]; exact hub_sq_le_one s hs0⟩

/-- Nonzero rational witness for `m4_kappa_zero_pythagorean`: `a = 3/10, b = 4/10, c = 5/10, s = 12/25`. -/
theorem m4_kappa_zero_witness :
    (3 / 10 : Rat) * (3 / 10) + (4 / 10) * (4 / 10) = (5 / 10) * (5 / 10) ∧
      (12 / 25 : Rat) * (12 / 25) = inv (shift (3 / 10) 0 S0) (shift (4 / 10) 0 S1) ∧
      inv (shift (3 / 10) 0 S0) (shift (4 / 10) 0 S1) ≤ 1 := by
  rw [bm004_inv]
  grind

/-- **The `k = 3` threshold with return asymmetry.** For `δ < 0` and `s ≤ 1` (with `s ≥ 0`),
`𝓘 = s² + κ(κ + sT)/δ ≤ 1 + T²/(4|δ|)`; and if `κ(κ + sT) ≥ 0` (in particular `κ = 0`), `𝓘 ≤ 1`. -/
theorem hub_threshold (s T δ κ I : Rat) (hs : 0 ≤ s) (hs1 : s ≤ 1) (hδ : δ < 0)
    (hI : I = s * s + κ * (κ + s * T) / δ) :
    I ≤ 1 + T * T / (4 * -δ) ∧ (0 ≤ κ * (κ + s * T) → I ≤ 1) := by
  obtain ⟨_, hc, _⟩ := ObeliskV6.Forms.PathTrace.ceiling s T δ κ I hδ hI
  have ss : s * s ≤ 1 := by
    have h0 := Rat.mul_nonneg hs (show 0 ≤ 1 - s by grind)
    have e : s * (1 - s) = s - s * s := by grind
    grind
  have h4 : 0 < 4 * -δ := by grind
  refine ⟨?_, fun hk => ?_⟩
  · -- `s²(1 + T²/(4|δ|)) ≤ 1 + T²/(4|δ|)`
    have hq : 0 ≤ T * T / (4 * -δ) := by
      have hT := ObeliskV6.Forms.PathTrace.sq_nn T
      have hi : 0 < 1 / (4 * -δ) := by
        refine Classical.byContradiction fun hn => ?_
        have h0 : 4 * -δ ≠ 0 := by grind
        have e1 : 4 * -δ * (1 / (4 * -δ)) = 1 := by grind
        have := Rat.mul_nonneg (Rat.le_of_lt h4) (show 0 ≤ -(1 / (4 * -δ)) by grind)
        have e2 : 4 * -δ * -(1 / (4 * -δ)) = -(4 * -δ * (1 / (4 * -δ))) := by grind
        grind
      have e : T * T / (4 * -δ) = T * T * (1 / (4 * -δ)) := by grind
      rw [e]; exact Rat.mul_nonneg hT (Rat.le_of_lt hi)
    have : s * s * (T * T) / (4 * -δ) = s * s * (T * T / (4 * -δ)) := by grind
    have := Rat.mul_le_mul_of_nonneg_right ss hq
    grind
  · -- `κ(κ + sT)/δ ≤ 0`
    have : κ * (κ + s * T) / δ ≤ 0 := by
      have e : κ * (κ + s * T) / δ * δ = κ * (κ + s * T) := by grind
      refine Classical.byContradiction fun hn => ?_
      have := Rat.mul_pos (show 0 < κ * (κ + s * T) / δ by grind) (show 0 < -δ by grind)
      grind
    grind

/-- **The room the preparations remove.** At `m = 4` with `a² ≤ 1/2` the ladder gives `𝓘 = 2a² ≤ 1`,
while the hub class (zero hub holding, `κ ≠ 0`) holds `𝓘 = 9/8`. -/
theorem m4_room (a : Rat) (ha : a ≠ 0) (h : a * a ≤ 1 / 2) :
    inv (shift a 0 S0) (shift a 0 S1) ≤ 1 ∧ ObeliskV6.Forms.PathTrace.Iw (1 / 2) = 9 / 8 := by
  refine ⟨by rw [m4_equal a ha]; grind, (ObeliskV6.Forms.PathTrace.witnesses).2.2⟩

end ObeliskV6.Bridges.HubThreshold
