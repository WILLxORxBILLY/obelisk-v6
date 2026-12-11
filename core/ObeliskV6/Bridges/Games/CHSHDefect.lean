import ObeliskV6.Bridges.Games.CHSH

/-!
# Join: the CHSH equality over `ℚ` is empty, and the optimum with Bob unnormalised

Lean core only. Joins `ObeliskV6.Bridges.Games.CHSH` (the correlation sum of four rational
vectors, and `optimum_anticommute`) to the integer fact that no square is twice a square.

**The stated choice:** Bob's two vectors are left unnormalised, each of square `2`, while Alice's
stay of square `1`. The CHSH expression on `Φ⁺` is twice the correlation sum
(`chsh_expect`, from `bell_correlation`), so expression `±8` is correlation-sum square `16`.

**Proved.**
* `two_dvd_sq`, `no_sqrt2`: in `ℤ`, if `2` divides `a²` then `2` divides `a`, and `a² = 2b²`
  forces `b = 0` (descent on the absolute value).
* `rat_sq_ne_eight`: no rational squares to `8`. Clearing the denominator gives
  `num² = 2 · (2 · den)²`.
* `optimum_hyp_empty`: the hypothesis `S² = 8` of `CHSH.optimum_anticommute` never holds. `S` is a
  rational for every four rational vectors, unit length or not. The unit-length assumptions are
  not what empties the hypothesis.
* `optimum_unnormalised`: if Alice's vectors have square `1`, Bob's have square `2`, and the
  correlation-sum square is `16`, then `v₀·v₁ = 0` and `u₀·u₁ = 0`.
* `chsh_expect`: the expectation of `C(R(u₀), R(u₁), R(v₀), R(v₁))` on `Φ⁺` is twice the
  correlation sum.
* `optimum_at_eight`: that expectation equaling `8` or `−8` forces the same two dots to vanish.
* `derivation_attains`: Alice `(0, 1)`, `(1, 0)` and Bob `(1, 1)`, `(−1, 1)` meet the hypotheses
  and the conclusion, and the expectation there is `8`. The equality case is not empty.

Not built here: the same forcing for vectors in `ℤ[√2]` with every vector of square `1`.
-/
namespace ObeliskV6.Bridges.Games.CHSHDefect

open ObeliskV6.Bridges.Games.CHSH
open ObeliskV6.Bridges.Games.TwoCells

/-! ## No rational squares to 8 -/

/-- If `2` divides `a²` then `2` divides `a`. -/
theorem two_dvd_sq (a : Int) (h : 2 ∣ a * a) : 2 ∣ a := by
  have e : a = a % 2 + 2 * (a / 2) := by omega
  have hr : a % 2 = 0 ∨ a % 2 = 1 := by omega
  obtain ⟨m, hm⟩ := h
  generalize a % 2 = r at e hr
  generalize a / 2 = k at e
  subst e
  rcases hr with rfl | rfl
  · exact ⟨k, by omega⟩
  · exfalso
    have : (1 + 2 * k) * (1 + 2 * k) = 2 * (2 * k * k + k) + 1 := by grind
    omega

/-- `a² = 2b²` forces `b = 0`. -/
theorem no_sqrt2 (a b : Int) (h : a * a = 2 * (b * b)) : b = 0 := by
  obtain ⟨a', ha⟩ := two_dvd_sq a ⟨b * b, h⟩
  subst ha
  have h2 : b * b = 2 * (a' * a') := by grind
  obtain ⟨b', hb'⟩ := two_dvd_sq b ⟨a' * a', h2⟩
  subst hb'
  have h3 : a' * a' = 2 * (b' * b') := by grind
  by_cases z : b' = 0
  · subst z
    omega
  · exact absurd (no_sqrt2 a' b' h3) z
termination_by b.natAbs
decreasing_by
  have e : b.natAbs = 2 * b'.natAbs := by rw [hb', Int.natAbs_mul]; rfl
  have : 0 < b'.natAbs := Int.natAbs_pos.mpr z
  omega

/-- No rational squares to `8`. -/
theorem rat_sq_ne_eight (q : Rat) : q * q ≠ 8 := by
  intro h
  have hself : q = (q.num : Rat) / (q.den : Rat) := by
    rw [← Rat.mkRat_eq_div, Rat.mkRat_self]
  have hd : (q.den : Rat) ≠ 0 := by
    have := q.den_nz
    intro e
    apply this
    exact_mod_cast e
  rw [hself] at h
  have hR : (q.num : Rat) * q.num = 8 * ((q.den : Rat) * q.den) := by grind
  have hZ : q.num * q.num = 8 * ((q.den : Int) * q.den) := by
    apply Rat.intCast_inj.mp
    rw [Rat.intCast_mul, Rat.intCast_mul, Rat.intCast_mul, Rat.intCast_natCast]
    have : ((8 : Int) : Rat) = 8 := rfl
    rw [this]
    exact hR
  have h2 : q.num * q.num = 2 * ((2 * (q.den : Int)) * (2 * (q.den : Int))) := by grind
  have hz := no_sqrt2 _ _ h2
  have := q.den_nz
  omega

/-- **`optimum_anticommute` has no instance.** Its hypothesis asks a rational square to be `8`. -/
theorem optimum_hyp_empty (u0 u1 v0 v1 : Rat × Rat) :
    (dot u0 (v0.1 + v1.1, v0.2 + v1.2) + dot u1 (v0.1 - v1.1, v0.2 - v1.2)) *
        (dot u0 (v0.1 + v1.1, v0.2 + v1.2) + dot u1 (v0.1 - v1.1, v0.2 - v1.2)) ≠
      8 :=
  rat_sq_ne_eight _

/-! ## The expectation is twice the correlation sum -/

theorem R_add (u v : Rat × Rat) : add2 (R u) (R v) = R (u.1 + v.1, u.2 + v.2) := by
  funext i k
  cases i <;> cases k <;> simp [R, add2] <;> grind

theorem R_sub (u v : Rat × Rat) : sub2 (R u) (R v) = R (u.1 - v.1, u.2 - v.2) := by
  funext i k
  cases i <;> cases k <;> simp [R, sub2] <;> grind

theorem expect_add (ψ : Bool × Bool → Rat) (A B : M4 Rat) :
    expect ψ (add4 A B) = expect ψ A + expect ψ B := by
  simp only [expect, add4, sumB]
  grind

/-- **On `Φ⁺`, `⟨C(R(u₀), R(u₁), R(v₀), R(v₁))⟩ = 2(u₀·(v₀+v₁) + u₁·(v₀−v₁))`.** -/
theorem chsh_expect (u0 u1 v0 v1 : Rat × Rat) :
    expect phi (C (R u0) (R u1) (R v0) (R v1)) =
      2 * (dot u0 (v0.1 + v1.1, v0.2 + v1.2) + dot u1 (v0.1 - v1.1, v0.2 - v1.2)) := by
  simp only [C]
  rw [R_add v0 v1, R_sub v0 v1, expect_add, bell_correlation, bell_correlation]
  grind

/-! ## Equality at square 16, with Bob of square 2 -/

private theorem nn_add_zero {x y : Rat} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x + y = 0) :
    x = 0 ∧ y = 0 := by
  have hxle : x ≤ 0 := by
    have hle : x + 0 ≤ x + y := Rat.add_le_add_left.mpr hy
    simpa [h, Rat.add_zero] using hle
  refine ⟨Rat.le_antisymm hxle hx, ?_⟩
  have hyle : y ≤ 0 := by
    have hle : 0 + y ≤ x + y := Rat.add_le_add_right.mpr hx
    simpa [h, Rat.zero_add] using hle
  exact Rat.le_antisymm hyle hy

/-- **Value square `16` forces both pairs orthogonal**, when Bob's vectors have square `2`. -/
theorem optimum_unnormalised (u0 u1 v0 v1 : Rat × Rat) (hu0 : dot u0 u0 = 1) (hu1 : dot u1 u1 = 1)
    (hv0 : dot v0 v0 = 2) (hv1 : dot v1 v1 = 2)
    (heq : (dot u0 (v0.1 + v1.1, v0.2 + v1.2) + dot u1 (v0.1 - v1.1, v0.2 - v1.2)) *
        (dot u0 (v0.1 + v1.1, v0.2 + v1.2) + dot u1 (v0.1 - v1.1, v0.2 - v1.2)) = 16) :
    dot v0 v1 = 0 ∧ dot u0 u1 = 0 := by
  generalize hs : ((v0.1 + v1.1, v0.2 + v1.2) : Rat × Rat) = s at heq
  generalize hd : ((v0.1 - v1.1, v0.2 - v1.2) : Rat × Rat) = d at heq
  have cs1 : dot u0 s * dot u0 s + crs u0 s * crs u0 s = dot s s := by
    have : dot u0 s * dot u0 s + crs u0 s * crs u0 s = dot u0 u0 * dot s s := by
      simp only [dot, crs]; grind
    rw [this, hu0]; grind
  have cs2 : dot u1 d * dot u1 d + crs u1 d * crs u1 d = dot d d := by
    have : dot u1 d * dot u1 d + crs u1 d * crs u1 d = dot u1 u1 * dot d d := by
      simp only [dot, crs]; grind
    rw [this, hu1]; grind
  have sd : dot s s + dot d d = 8 := by subst hs hd; simp only [dot] at *; grind
  have sdo : dot s d = 0 := by subst hs hd; simp only [dot] at *; grind
  have q1 : 0 ≤ crs u0 s * crs u0 s := msn _
  have q2 : 0 ≤ crs u1 d * crs u1 d := msn _
  have q3 : 0 ≤ (dot u0 s - dot u1 d) * (dot u0 s - dot u1 d) := msn _
  have slack : (dot u0 s + dot u1 d) * (dot u0 s + dot u1 d) +
      (dot u0 s - dot u1 d) * (dot u0 s - dot u1 d) +
      2 * (crs u0 s * crs u0 s + crs u1 d * crs u1 d) = 2 * (dot s s + dot d d) := by
    grind
  rw [sd, heq] at slack
  have hz : (dot u0 s - dot u1 d) * (dot u0 s - dot u1 d) +
      2 * (crs u0 s * crs u0 s + crs u1 d * crs u1 d) = 0 := by
    grind
  have hrest : 0 ≤ 2 * (crs u0 s * crs u0 s + crs u1 d * crs u1 d) :=
    Rat.mul_nonneg (Rat.intCast_nonneg.mpr (by decide)) (Rat.add_nonneg q1 q2)
  have hz3 := (nn_add_zero q3 hrest hz).1
  have hpair : crs u0 s * crs u0 s + crs u1 d * crs u1 d = 0 := by
    have hmul : 2 * (crs u0 s * crs u0 s + crs u1 d * crs u1 d) = 0 := (nn_add_zero q3 hrest hz).2
    have h2 : (2 : Rat) ≠ 0 := by
      intro h
      exact absurd (Rat.intCast_inj.mp h) (by decide : (2 : Int) ≠ 0)
    exact (Rat.mul_eq_zero.mp hmul).resolve_left h2
  have z1 : crs u0 s * crs u0 s = 0 := (nn_add_zero q1 q2 hpair).1
  have z2 : crs u1 d * crs u1 d = 0 := (nn_add_zero q1 q2 hpair).2
  have c1 : crs u0 s = 0 := by rcases Rat.mul_eq_zero.mp z1 with h | h <;> exact h
  have c2 : crs u1 d = 0 := by rcases Rat.mul_eq_zero.mp z2 with h | h <;> exact h
  have e3 : dot u0 s = dot u1 d := by
    have : dot u0 s - dot u1 d = 0 := by rcases Rat.mul_eq_zero.mp hz3 with h | h <;> exact h
    grind
  have ss : dot s s = 4 := by grind
  have dd : dot d d = 4 := by grind
  constructor
  · subst hs hd; simp only [dot] at *; grind
  · have k1 : u0.1 * dot s s = dot u0 s * s.1 ∧ u0.2 * dot s s = dot u0 s * s.2 := by
      simp only [dot, crs] at *; constructor <;> grind
    have k2 : u1.1 * dot d d = dot u1 d * d.1 ∧ u1.2 * dot d d = dot u1 d * d.2 := by
      simp only [dot, crs] at *; constructor <;> grind
    have key : dot u0 u1 * (dot s s * dot d d) = dot u0 s * dot u1 d * dot s d := by
      simp only [dot] at *; grind
    rw [sdo, ss, dd] at key
    grind

/-- **Expression `±8` forces the two dots to vanish.** -/
theorem optimum_at_eight (u0 u1 v0 v1 : Rat × Rat) (hu0 : dot u0 u0 = 1) (hu1 : dot u1 u1 = 1)
    (hv0 : dot v0 v0 = 2) (hv1 : dot v1 v1 = 2)
    (hv : expect phi (C (R u0) (R u1) (R v0) (R v1)) = 8 ∨
      expect phi (C (R u0) (R u1) (R v0) (R v1)) = -8) :
    dot v0 v1 = 0 ∧ dot u0 u1 = 0 := by
  have hE := chsh_expect u0 u1 v0 v1
  have hsq : (dot u0 (v0.1 + v1.1, v0.2 + v1.2) + dot u1 (v0.1 - v1.1, v0.2 - v1.2)) *
      (dot u0 (v0.1 + v1.1, v0.2 + v1.2) + dot u1 (v0.1 - v1.1, v0.2 - v1.2)) = 16 := by
    rcases hv with hv | hv
    · grind
    · grind
  exact optimum_unnormalised u0 u1 v0 v1 hu0 hu1 hv0 hv1 hsq

/-- **The derivation's settings attain expression `8`, with both dots zero.** -/
theorem derivation_attains :
    dot (0, 1) (0, 1) = 1 ∧ dot (1, 0) (1, 0) = 1 ∧
      dot (1, 1) (1, 1) = 2 ∧ dot ((-1 : Rat), 1) ((-1 : Rat), 1) = 2 ∧
      expect phi (C (R (0, 1)) (R (1, 0)) (R (1, 1)) (R (-1, 1))) = 8 ∧
      dot (1, 1) ((-1 : Rat), 1) = 0 ∧ dot (0, 1) (1, 0) = 0 := by
  have hE : expect phi (C (R (0, 1)) (R (1, 0)) (R (1, 1)) (R (-1, 1))) = 8 := by
    rw [chsh_expect]; simp [dot]; grind
  simp [dot, hE]; grind

end ObeliskV6.Bridges.Games.CHSHDefect
