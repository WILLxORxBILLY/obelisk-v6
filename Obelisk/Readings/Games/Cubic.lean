import Obelisk.SharedPorts
import Obelisk.Readings.Games.TwoPort

/-!
# The cubic of a game: three rest points, one pole, and the cross-ratio they carry

Lean core only, over `ℚ`. Reading: it adds a payoff. Plus, minus, times and order on the ports of
`Obelisk.ExteriorField`; no distance, angle or measure.

A two-port game `(a, b, c, d)` has `p = a − c` (what the first port gains over the second against
the first) and `q = b − d` (against the second). In homogeneous coordinates `[x : y]` (the mix
`s = x / (x + y)`) its replicator moves the point by the cubic `C = x y (p x + q y)` divided by the
linear form `L = x + y`, a section of the line's tangent bundle with three zeros and one pole.

**1. The cubic.**
* `rest_cubic`: the replicator rate at the mix `s` is `C(s, 1 − s)`; `cubic_zero_iff`: its zeros
  are the two ports `[0 : 1]`, `[1 : 0]` and the third point `[q : −p]`.
* `disc_square`: the discriminant of `C` is `(p q)²`, a square: the rest points are always real,
  and rational. `third_cases`: the third rest point is the first port when `p = 0`, the second when
  `q = 0` (a repeated rest point; with both, `C = 0` and everything rests), and it sits on the pole
  `x + y = 0` exactly when `p = q`, that is `a − b − c + d = 0`, the commutator case of
  `ObeliskV6.Bridges.Games.Commutator`. Otherwise the three are distinct.
* `interior_iff_linked`: the third rest point is a mix (`0 < s* < 1`) exactly when `p q < 0`,
  exactly when the agent of the two ports and the agent `{rest point, pole}` are linked
  (`Obelisk.SharedPorts.Linked`: their pairs interleave).

**2. Projective classification.** `forms_one_class`: every cubic with three distinct rest points
(`p q ≠ 0`) is carried by a diagonal change of coordinates to `x y (x + y)` times a *positive*
scalar; the change `v ↦ −v` multiplies a cubic by `−1`. So as forms all such games are alike, and
not even a sign is left: the brief's "the sign of the scalar is the only thing left" is false for
the form. What the form forgets is the pole. **With the pole the four points carry a cross-ratio**
(`game_cross_ratio`): `χ(port₁, port₂; rest, pole) = p / q = (a − c)/(b − d)`. Exchanging the ports
inverts it (`cross_portSwap`). So up to projective changes that keep ports, rest point and pole,
two-port games form a one-parameter family `χ` (up to `χ ↔ 1/χ`) with a sign: they are not all
alike, already with three rest points, because the mean payoff's denominator supplies the fourth
point. Interior rest points are the negative `χ`.

**3. Stability.** `rate_at_rest`: near the third rest point `s*` the rate is `κ (s − s*)` times
`s (1 − s)`, with `κ = p − q = [ (p, q), (1, 1) ]`, the bracket of the third root's linear form with
the pole's (`kappa_bracket`). The interior rest point is stable exactly when `κ < 0`: `p < 0 < q`
(meeting the other port pays: hawk–dove, `portShare`) and unstable when `q < 0 < p` (coordination).
`kappa_parts`: with the table `i I + j J + x X + z Z` (`ObeliskV6.Bridges.Games.Commutator`),
`κ = 2 (i − x)`: the zero-sum part `j` and the part `z` never decide stability; the port-exchange
even, common-interest parts `I` and `X` do. `hessian`: the Hessian of `C` is
`−4 (p² x² + p q x y + q² y²)`, of discriminant `−3 p² q²` (`hessian_disc`): for three distinct
rest points it is definite, an interior element, for every game; and scaling `C` by `λ` scales it
by `λ²` (`hessian_scale`). **The Hessian does not decide the class**; the bracket with the pole does.

**4. Relative entropy.** `kl_rate_identity`: along the replicator, `ṡ (s − s*) / (s (1 − s)) =
κ (s − s*)²`, the rate of `D(s* ‖ s)` (proved with logarithms in
`ObeliskV6.Analysis.Games.CubicEntropy`). It is conserved only when `κ = 0`.

**5. Four rest points.** The pole already gives the first cross-ratio. A game whose advantage is
quadratic in the mix (a three-player game, or a three-port game read along one edge, whose
advantage there has degree two) has a quartic `x y Q(x, y)` and up to four rest points; their own
cross-ratio is then a second modulus, independent of the pole, and the games of that kind are the
first whose rest points alone are not all alike.

Exact certificate: `engine/games/cubic.py`.
-/
namespace Obelisk.Games
open Obelisk.ExteriorField Obelisk.SharedPorts

/-- The cubic `x y (p x + q y)`. -/
def cubicC (p q x y : Rat) : Rat := x * y * (p * x + q * y)

def gp (G : TwoPort) : Rat := G.a - G.c
def gq (G : TwoPort) : Rat := G.b - G.d

/-! ## 1. The cubic -/

theorem rest_cubic (G : TwoPort) (s : Rat) :
    s * (1 - s) * (s * G.a + (1 - s) * G.b - s * G.c - (1 - s) * G.d) =
      cubicC (gp G) (gq G) s (1 - s) := by
  simp only [cubicC, gp, gq]; grind

theorem cubic_zero_iff (p q x y : Rat) :
    cubicC p q x y = 0 ↔ x = 0 ∨ y = 0 ∨ p * x + q * y = 0 := by
  simp only [cubicC]
  constructor
  · intro h
    rcases Rat.mul_eq_zero.1 h with h1 | h1
    · rcases Rat.mul_eq_zero.1 h1 with h2 | h2
      · exact Or.inl h2
      · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h1)
  · rintro (h | h | h) <;> simp only [h] <;> grind

/-- The discriminant of `A x³ + B x² y + C x y² + D y³`. -/
def disc3 (A B C D : Rat) : Rat :=
  B * B * C * C - 4 * A * C * C * C - 4 * B * B * B * D - 27 * A * A * D * D + 18 * A * B * C * D

theorem disc_square (p q : Rat) : disc3 0 p q 0 = (p * q) * (p * q) := by
  simp only [disc3]; grind

def bracketQ (u v : Rat × Rat) : Rat := u.1 * v.2 - u.2 * v.1

/-- Where the third rest point `[q : −p]` sits. -/
theorem third_cases (p q : Rat) :
    (bracketQ (q, -p) (1, 0) = 0 ↔ p = 0) ∧ (bracketQ (q, -p) (0, 1) = 0 ↔ q = 0) ∧
      (bracketQ (q, -p) (1, -1) = 0 ↔ p = q) := by
  simp only [bracketQ]; refine ⟨?_, ?_, ?_⟩ <;> constructor <;> intro h <;> grind

/-- The agent of the two ports, and the agent of the third rest point and the pole. -/
def portsAgent : Excitation Rat := ⟨⟨1, 0⟩, ⟨0, 1⟩⟩
def restPoleAgent (p q : Rat) : Excitation Rat := ⟨⟨q, -p⟩, ⟨1, -1⟩⟩

theorem resultant_game (p q : Rat) : resultant portsAgent (restPoleAgent p q) = p * q := by
  simp only [resultant, form, bracket, portsAgent, restPoleAgent]; grind

/-- **The third rest point is a mix exactly when the two agents are linked.** -/
theorem interior_iff_linked (p q : Rat) (hp : p ≠ 0) (_hq : q ≠ 0) (hpq : p ≠ q) :
    (0 < q / (q - p) ∧ q / (q - p) < 1) ↔ Linked portsAgent (restPoleAgent p q) := by
  simp only [Linked, resultant_game]
  have hd : q - p ≠ 0 := by intro h; apply hpq; grind
  constructor
  · intro ⟨h0, h1⟩
    by_cases hqp : 0 < q - p
    · have e1 := Rat.div_mul_cancel (a := q) hd
      have t0 : 0 < q := by
        have := Rat.mul_pos h0 hqp; rw [e1] at this; exact this
      have t1 : q / (q - p) * (q - p) < 1 * (q - p) := by
        have := Rat.mul_lt_mul_of_pos_right h1 hqp; exact this
      rw [e1] at t1
      have hp0 : p < 0 := by grind
      have := Rat.mul_pos t0 (show 0 < -p by grind)
      grind
    · have hneg : 0 < -(q - p) := by grind
      have e1 := Rat.div_mul_cancel (a := q) hd
      have t0 : q / (q - p) * -(q - p) > 0 := Rat.mul_pos h0 hneg
      have t1 : q / (q - p) * -(q - p) < 1 * -(q - p) := Rat.mul_lt_mul_of_pos_right h1 hneg
      have e2 : q / (q - p) * -(q - p) = -q := by
        have : q / (q - p) * -(q - p) = -(q / (q - p) * (q - p)) := by grind
        rw [this, e1]
      rw [e2] at t0 t1
      have := Rat.mul_pos (show 0 < -q by grind) (show 0 < p by grind)
      grind
  · intro hl
    have hsplit : (p < 0 ∧ 0 < q) ∨ (0 < p ∧ q < 0) := by
      by_cases h1 : p < 0
      · left; refine ⟨h1, ?_⟩
        apply Classical.byContradiction; intro h2
        have : 0 ≤ (-p) * (-q) := Rat.mul_nonneg (by grind) (by grind)
        grind
      · right
        have hp0 : 0 < p := by grind
        refine ⟨hp0, ?_⟩
        apply Classical.byContradiction; intro h2
        have : 0 ≤ p * q := Rat.mul_nonneg (by grind) (by grind)
        grind
    rcases hsplit with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hqp : 0 < q - p := by grind
      have e1 := Rat.div_mul_cancel (a := q) hd
      constructor
      · apply Classical.byContradiction; intro h
        have : q / (q - p) * (q - p) ≤ 0 := by
          have := Rat.mul_le_mul_of_nonneg_right (show q / (q - p) ≤ 0 by grind) (Std.le_of_lt hqp)
          grind
        grind
      · apply Classical.byContradiction; intro h
        have := Rat.mul_le_mul_of_nonneg_right (show 1 ≤ q / (q - p) by grind) (Std.le_of_lt hqp)
        grind
    · have hneg : 0 < -(q - p) := by grind
      have e1 := Rat.div_mul_cancel (a := q) hd
      have e2 : q / (q - p) * -(q - p) = -q := by
        have : q / (q - p) * -(q - p) = -(q / (q - p) * (q - p)) := by grind
        rw [this, e1]
      constructor
      · apply Classical.byContradiction; intro h
        have := Rat.mul_le_mul_of_nonneg_right (show q / (q - p) ≤ 0 by grind) (Std.le_of_lt hneg)
        grind
      · apply Classical.byContradiction; intro h
        have := Rat.mul_le_mul_of_nonneg_right (show 1 ≤ q / (q - p) by grind) (Std.le_of_lt hneg)
        grind

/-! ## 2. Projective classification -/

/-- **As forms, every cubic with three distinct rest points is `x y (x + y)` times a positive
scalar**, after a diagonal change of coordinates. -/
theorem forms_one_class (p q : Rat) (hp : p ≠ 0) (hq : q ≠ 0) :
    ∃ u v k : Rat, 0 < k ∧ ∀ x y, cubicC p q (u * x) (v * y) = k * cubicC 1 1 x y := by
  have hpq : p * q ≠ 0 := by
    intro h; rcases Rat.mul_eq_zero.1 h with h | h
    · exact hp h
    · exact hq h
  -- u = q, v = p: `C(q x, p y) = (p q)² x y (x + y)`
  refine ⟨q, p, (p * q) * (p * q), ?_, ?_⟩
  · by_cases h : 0 < p * q
    · exact Rat.mul_pos h h
    · have h' : 0 < -(p * q) := by grind
      have := Rat.mul_pos h' h'
      have e : -(p * q) * -(p * q) = (p * q) * (p * q) := by grind
      rw [e] at this; exact this
  · intro x y; simp only [cubicC]; grind

/-- The change `v ↦ −v` multiplies a cubic by `−1`. -/
theorem cubic_neg (p q x y : Rat) : cubicC p q (-x) (-y) = -cubicC p q x y := by
  simp only [cubicC]; grind

/-- **With the pole, the four points carry a cross-ratio**: `[P₁, r][P₂, π] / ([P₁, π][P₂, r]) = p / q`
for the ports `P₁ = [1 : 0]`, `P₂ = [0 : 1]`, the rest point `r = [q : −p]` and the pole `π = [1 : −1]`.
Stated without division: numerator `= p`, denominator `= q`. -/
theorem game_cross_ratio (p q : Rat) :
    bracketQ (1, 0) (q, -p) * bracketQ (0, 1) (1, -1) = p ∧
      bracketQ (1, 0) (1, -1) * bracketQ (0, 1) (q, -p) = q := by
  simp only [bracketQ]; constructor <;> grind

/-- Exchanging the ports sends `(p, q)` to `(−q, −p)`: the cross-ratio is inverted. -/
theorem cross_portSwap (G : TwoPort) : gp (portSwap G) = -gq G ∧ gq (portSwap G) = -gp G := by
  simp only [gp, gq, portSwap]; constructor <;> grind

/-! ## 3. Stability -/

theorem kappa_bracket (p q : Rat) : bracketQ (p, q) (1, 1) = p - q := by
  simp only [bracketQ]; grind

/-- Near the third rest point the rate is `s (1 − s) κ (s − s*)`. -/
theorem rate_at_rest (p q s sstar : Rat) (hrest : q + (p - q) * sstar = 0) :
    cubicC p q s (1 - s) = s * (1 - s) * ((p - q) * (s - sstar)) := by
  simp only [cubicC]; grind

/-- With the table `i I + j J + x X + z Z`, `κ = 2 (i − x)`. -/
theorem kappa_parts (i j x z : Rat) :
    let G : TwoPort := ⟨i + z, j + x, x - j, i - z⟩
    gp G - gq G = 2 * (i - x) := by
  intro G; simp only [G, gp, gq]; grind

/-- The Hessian `C_xx C_yy − C_xy²` of the cubic. -/
def hess (p q x y : Rat) : Rat := (2 * p * y) * (2 * q * x) - (2 * p * x + 2 * q * y) * (2 * p * x + 2 * q * y)

theorem hessian (p q x y : Rat) : hess p q x y = -4 * (p * p * (x * x) + p * q * (x * y) + q * q * (y * y)) := by
  simp only [hess]; grind

/-- Its discriminant `(pq)² − 4 p² q² = −3 p² q²`: definite whenever `p q ≠ 0`. -/
theorem hessian_disc (p q : Rat) : (p * q) * (p * q) - 4 * (p * p) * (q * q) = -3 * ((p * q) * (p * q)) := by
  grind

/-- Scaling the game by `λ` scales the Hessian by `λ²`: it cannot see the sign. -/
theorem hessian_scale (l p q x y : Rat) : hess (l * p) (l * q) x y = (l * l) * hess p q x y := by
  simp only [hess]; grind

/-! ## 4. Relative entropy -/

/-- The rate of `D(s* ‖ s)`, `ṡ (s − s*) / (s (1 − s))`, is `κ (s − s*)²`. -/
theorem kl_rate_identity (p q s sstar : Rat) (hrest : q + (p - q) * sstar = 0) :
    cubicC p q s (1 - s) * (s - sstar) = s * (1 - s) * ((p - q) * ((s - sstar) * (s - sstar))) := by
  rw [rate_at_rest p q s sstar hrest]; grind

end Obelisk.Games
