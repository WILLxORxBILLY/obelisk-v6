import ObeliskV6.Forms.HarmonicQuadruple
import ObeliskV6.Forms.BinaryForm

/-!
# Forms — the depth of the diagonal: how many steps a change needs to come back

Lean core only. `ObeliskV6.Forms.Diagonal`: a change of directions defeats every self-description
exactly when it moves every direction. `ObeliskV6.Forms.DiagonalPairs`: `J` does so on one
direction and is consistent on the pair `{d, J d}`, because `J` comes back after two steps. Here
the number of steps is the subject.

For a rational `2 × 2` change `g` with trace `t` and determinant `δ`, Cayley–Hamilton gives
`gⁿ = Uₙ g − δ Uₙ₋₁ I` with `U₀ = 0`, `U₁ = 1`, `Uₙ₊₂ = t Uₙ₊₁ − δ Uₙ` (`pow_formula`). So for
`g` not a multiple of the identity, `gⁿ` returns every direction exactly when `Uₙ(t, δ) = 0`
(`pow_scalar_iff`).

* `moves_all_of_disc`: when `t² < 4δ`, `g` moves every rational direction.
* **Depths 2, 3, 4 and 6 occur over `ℚ`** (`depth_two`, `depth_three`, `depth_four`,
  `depth_six`): for each there is a rational change every power of which below `n` moves every
  direction and whose `n`-th power returns every direction. `J` is depth 2.
* **Depth 5 does not** (`no_depth_five`): no rational change that is not a multiple of the
  identity has `g⁵` a multiple of the identity. `4U₅ = (2t² − 3δ)² − 5δ²`, and `5` is not a
  rational square (`no_sqrt5`, descent).

Reading. A change that defeats every self-description of one direction leaves in place the set of
the `n` directions of each of its orbits; over `ℚ` that `n`, when finite, is `2`, `3`, `4` or `6`
and never `5`. That finite orders of `PGL(2, ℚ)` are exactly `1, 2, 3, 4, 6` is classical (the
crystallographic restriction; e.g. Beauville, *Finite subgroups of PGL₂(K)*, Contemp. Math. 522,
2010); this module proves the four realisations and the exclusion of `5` in core Lean.
-/
namespace ObeliskV6.Forms.DiagonalDepth

open ObeliskV6.Forms.HarmonicQuadruple (M2)

abbrev Mat := M2 Rat

def tr (g : Mat) : Rat := g.a + g.d
def det (g : Mat) : Rat := g.a * g.d - g.b * g.c

def pow (g : Mat) : Nat → Mat
  | 0 => M2.one
  | n + 1 => M2.mul (pow g n) g

/-- The coefficient sequence: `U₀ = 0`, `U₁ = 1`, `Uₙ₊₂ = t Uₙ₊₁ − δ Uₙ`. -/
def U (t δ : Rat) : Nat → Rat
  | 0 => 0
  | 1 => 1
  | n + 2 => t * U t δ (n + 1) - δ * U t δ n

/-- A multiple of the identity: it returns every direction. -/
def IsScalar (g : Mat) : Prop := g.b = 0 ∧ g.c = 0 ∧ g.a = g.d

/-- **Cayley–Hamilton, iterated.** `gⁿ⁺¹ = Uₙ₊₁ g − δ Uₙ I`. -/
theorem pow_formula (g : Mat) (n : Nat) :
    pow g (n + 1) = ⟨U (tr g) (det g) (n + 1) * g.a - det g * U (tr g) (det g) n,
      U (tr g) (det g) (n + 1) * g.b, U (tr g) (det g) (n + 1) * g.c,
      U (tr g) (det g) (n + 1) * g.d - det g * U (tr g) (det g) n⟩ := by
  induction n with
  | zero =>
    simp only [pow, U, M2.mul, M2.one, M2.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind
  | succ k ih =>
    rw [pow, ih]
    simp only [U, M2.mul, tr, det, M2.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- **For `g` not a multiple of the identity, `gⁿ` returns every direction exactly when
`Uₙ = 0`.** -/
theorem pow_scalar_iff (g : Mat) (hg : ¬ IsScalar g) (n : Nat) :
    IsScalar (pow g (n + 1)) ↔ U (tr g) (det g) (n + 1) = 0 := by
  rw [pow_formula]
  simp only [IsScalar]
  constructor
  · rintro ⟨hb, hc, had⟩
    refine Classical.byContradiction fun hu => hg ⟨?_, ?_, ?_⟩
    · rcases Rat.mul_eq_zero.mp hb with h | h
      · exact absurd h hu
      · exact h
    · rcases Rat.mul_eq_zero.mp hc with h | h
      · exact absurd h hu
      · exact h
    · have : U (tr g) (det g) (n + 1) * (g.a - g.d) = 0 := by grind
      rcases Rat.mul_eq_zero.mp this with h | h
      · exact absurd h hu
      · grind
  · intro h
    rw [h]
    refine ⟨?_, ?_, ?_⟩ <;> grind

/-! ## Moving every direction -/

/-- `g` leaves the direction `[u : w]` in place: `(u, w) ∧ g(u, w) = 0`. -/
def Fixes (g : Mat) (u w : Rat) : Prop :=
  u * (g.c * u + g.d * w) - w * (g.a * u + g.b * w) = 0

theorem sq_nonneg' (x : Rat) : 0 ≤ x * x := ObeliskV6.Forms.BinaryForm.sq_nn x

/-- **With `t² < 4δ`, `g` moves every rational direction.** -/
theorem moves_all_of_disc (g : Mat) (h : tr g * tr g < 4 * det g) (u w : Rat)
    (hf : Fixes g u w) : u = 0 ∧ w = 0 := by
  simp only [Fixes, tr, det] at *
  have hc : g.c ≠ 0 := by
    intro hc; rw [hc] at h
    have := sq_nonneg' (g.a - g.d); grind
  -- `4c · F = (2cu + (d − a)w)² + (4δ − t²) w²`
  have key : 4 * g.c * (u * (g.c * u + g.d * w) - w * (g.a * u + g.b * w)) =
      (2 * g.c * u + (g.d - g.a) * w) * (2 * g.c * u + (g.d - g.a) * w) +
        (4 * (g.a * g.d - g.b * g.c) - (g.a + g.d) * (g.a + g.d)) * (w * w) := by grind
  rw [hf] at key
  have s1 := sq_nonneg' (2 * g.c * u + (g.d - g.a) * w)
  have s2 := sq_nonneg' w
  have hw : w * w = 0 := by
    have hpos : 0 < 4 * (g.a * g.d - g.b * g.c) - (g.a + g.d) * (g.a + g.d) := by grind
    refine Classical.byContradiction fun hne => ?_
    have : 0 < w * w := by grind
    have : 0 < (4 * (g.a * g.d - g.b * g.c) - (g.a + g.d) * (g.a + g.d)) * (w * w) :=
      Rat.mul_pos hpos this
    grind
  have w0 : w = 0 := by rcases Rat.mul_eq_zero.mp hw with e | e <;> exact e
  subst w0
  have : (2 * g.c * u) * (2 * g.c * u) = 0 := by grind
  have : 2 * g.c * u = 0 := by rcases Rat.mul_eq_zero.mp this with e | e <;> exact e
  refine ⟨?_, rfl⟩
  rcases Rat.mul_eq_zero.mp this with e | e
  · rcases Rat.mul_eq_zero.mp e with e | e
    · exact absurd e (by decide)
    · exact absurd e hc
  · exact e

/-- `g` moves every nonzero rational direction. -/
def MovesAll (g : Mat) : Prop := ∀ u w : Rat, Fixes g u w → u = 0 ∧ w = 0

/-- **Depth `n`:** every power of `g` below `n` moves every direction, and `gⁿ` returns every
direction. -/
def Depth (g : Mat) (n : Nat) : Prop :=
  (∀ k, 0 < k → k < n → MovesAll (pow g k)) ∧ IsScalar (pow g n)

theorem movesAll_of (g : Mat) (h : tr g * tr g < 4 * det g) : MovesAll g :=
  moves_all_of_disc g h

def R2 : Mat := ⟨0, -1, 1, 0⟩
def R3 : Mat := ⟨0, -1, 1, -1⟩
def R4 : Mat := ⟨1, -1, 1, 1⟩
def R6 : Mat := ⟨1, -1, 1, 2⟩

/-- `J` (the quarter turn `R2`) has depth 2. -/
theorem depth_two : Depth R2 2 := by
  refine ⟨fun k h1 h2 => ?_, ?_⟩
  · have : k = 1 := by omega
    subst this
    exact movesAll_of _ (by simp only [pow, R2, M2.mul, M2.one, tr, det]; grind)
  · simp only [IsScalar, pow, R2, M2.mul, M2.one]; refine ⟨?_, ?_, ?_⟩ <;> grind

theorem depth_three : Depth R3 3 := by
  refine ⟨fun k h1 h2 => ?_, ?_⟩
  · have : k = 1 ∨ k = 2 := by omega
    rcases this with rfl | rfl <;>
      exact movesAll_of _ (by simp only [pow, R3, M2.mul, M2.one, tr, det]; grind)
  · simp only [IsScalar, pow, R3, M2.mul, M2.one]; refine ⟨?_, ?_, ?_⟩ <;> grind

theorem depth_four : Depth R4 4 := by
  refine ⟨fun k h1 h2 => ?_, ?_⟩
  · have : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases this with rfl | rfl | rfl <;>
      exact movesAll_of _ (by simp only [pow, R4, M2.mul, M2.one, tr, det]; grind)
  · simp only [IsScalar, pow, R4, M2.mul, M2.one]; refine ⟨?_, ?_, ?_⟩ <;> grind

theorem depth_six : Depth R6 6 := by
  refine ⟨fun k h1 h2 => ?_, ?_⟩
  · have : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;>
      exact movesAll_of _ (by simp only [pow, R6, M2.mul, M2.one, tr, det]; grind)
  · simp only [IsScalar, pow, R6, M2.mul, M2.one]; refine ⟨?_, ?_, ?_⟩ <;> grind

/-! ## No depth five -/

theorem five_dvd_sq (a : Int) (h : 5 ∣ a * a) : 5 ∣ a := by
  have e : a = a % 5 + 5 * (a / 5) := by omega
  have hr : a % 5 = 0 ∨ a % 5 = 1 ∨ a % 5 = 2 ∨ a % 5 = 3 ∨ a % 5 = 4 := by omega
  obtain ⟨m, hm⟩ := h
  generalize a % 5 = r at e hr
  generalize a / 5 = k at e
  subst e
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact ⟨k, by omega⟩
  · exfalso
    have : (1 + 5 * k) * (1 + 5 * k) = 5 * (5 * k * k + 2 * k) + 1 := by grind
    omega
  · exfalso
    have : (2 + 5 * k) * (2 + 5 * k) = 5 * (5 * k * k + 4 * k) + 4 := by grind
    omega
  · exfalso
    have : (3 + 5 * k) * (3 + 5 * k) = 5 * (5 * k * k + 6 * k + 1) + 4 := by grind
    omega
  · exfalso
    have : (4 + 5 * k) * (4 + 5 * k) = 5 * (5 * k * k + 8 * k + 3) + 1 := by grind
    omega

/-- `a² = 5b²` has only the zero solution in integers (descent). -/
theorem no_sqrt5_int (a b : Int) (h : a * a = 5 * (b * b)) : b = 0 := by
  obtain ⟨a', ha⟩ := five_dvd_sq a ⟨b * b, h⟩
  subst ha
  have h2 : b * b = 5 * (a' * a') := by grind
  obtain ⟨b', hb'⟩ := five_dvd_sq b ⟨a' * a', h2⟩
  subst hb'
  have h3 : a' * a' = 5 * (b' * b') := by grind
  by_cases z : b' = 0
  · subst z; simp
  · exact absurd (no_sqrt5_int a' b' h3) z
termination_by b.natAbs
decreasing_by
  have e : b.natAbs = 5 * b'.natAbs := by rw [hb', Int.natAbs_mul]; rfl
  have : 0 < b'.natAbs := Int.natAbs_pos.mpr z
  omega

/-- **`5` is not the square of a rational.** -/
theorem no_sqrt5 (q : Rat) : q * q ≠ 5 := by
  intro hq2
  have hself : q = (q.num : Rat) / (q.den : Rat) := by
    rw [← Rat.mkRat_eq_div, Rat.mkRat_self]
  have hd : (q.den : Rat) ≠ 0 := by
    have := q.den_nz
    intro e; apply this; exact_mod_cast e
  rw [hself] at hq2
  have hR : (q.num : Rat) * q.num = 5 * ((q.den : Rat) * q.den) := by grind
  have hZ : q.num * q.num = 5 * ((q.den : Int) * q.den) := by
    apply Rat.intCast_inj.mp
    rw [Rat.intCast_mul, Rat.intCast_mul, Rat.intCast_mul, Rat.intCast_natCast]
    have : ((5 : Int) : Rat) = 5 := rfl
    rw [this]; exact hR
  have := no_sqrt5_int _ _ hZ
  have := q.den_nz
  omega

theorem U_five (t δ : Rat) : 4 * U t δ 5 = (2 * (t * t) - 3 * δ) * (2 * (t * t) - 3 * δ) - 5 * (δ * δ) := by
  simp only [U]; grind

/-- **No rational change has depth five**: if `g` is invertible and not a multiple of the
identity, `g⁵` is not a multiple of the identity. -/
theorem no_depth_five (g : Mat) (hdet : det g ≠ 0) (hg : ¬ IsScalar g) : ¬ IsScalar (pow g 5) := by
  rw [pow_scalar_iff g hg 4]
  intro h
  have e := U_five (tr g) (det g)
  rw [h] at e
  apply no_sqrt5 ((2 * (tr g * tr g) - 3 * det g) / det g)
  have : (2 * (tr g * tr g) - 3 * det g) * (2 * (tr g * tr g) - 3 * det g) = 5 * (det g * det g) := by
    grind
  grind

/-- A change that moves every direction is not a multiple of the identity. -/
theorem not_scalar_of_movesAll (g : Mat) (h : MovesAll g) : ¬ IsScalar g := by
  rintro ⟨hb, hc, had⟩
  have := h 1 0 (by simp only [Fixes]; rw [hb, hc]; grind)
  exact absurd this.1 (by decide)

/-- **So no rational change has depth five.** -/
theorem not_depth_five (g : Mat) (hdet : det g ≠ 0) : ¬ Depth g 5 := by
  rintro ⟨hm, hs⟩
  have e1 : pow g 1 = g := by
    cases g; simp only [pow, M2.mul, M2.one, M2.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind
  have := hm 1 (by decide) (by decide)
  rw [e1] at this
  exact no_depth_five g hdet (not_scalar_of_movesAll g this) hs

end ObeliskV6.Forms.DiagonalDepth
