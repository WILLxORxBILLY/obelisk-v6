import ObeliskV6.Forms.HarmonicQuadruple
import ObeliskV6.Forms.SharedPort
import Obelisk.Readings.Games.Tables

/-!
# Games — payoffs read from the cross-ratio of two agents' ports

Lean core only, over `ℚ`. Join: the games on agents (`Obelisk.Readings.Games`) with the projective
line of `ObeliskV6.Forms.HarmonicQuadruple` (points `[u : v]`, the bracket `[p, q] = p₁ q₂ − p₂ q₁`,
projective maps as 2 × 2 matrices). No distance, angle or measure.

Two agents `A = {a, b}`, `B = {c, d}` with no shared port have four ports and one number, the
cross-ratio `χ(a, b; c, d) = [a,c][b,d] / ([a,d][b,c])`, written here through its numerator
`crossNum` and denominator `crossDen`.

* `bracket_apply`: a projective map `g` multiplies every bracket by `det g`. So
  `crossNum` and `crossDen` both scale by `(det g)²` (`crossNum_apply`, `crossDen_apply`), and
  `crossRatio_apply`: **the cross-ratio, and every payoff that is a function of it, is unchanged by
  every projective change.**
* `crossNum_swap`, `crossDen_swap`: exchanging the two agents leaves both unchanged, so a payoff
  `f(χ)` pays both agents the same: **cross-ratio payoffs are common-interest games**
  (`crossTable_commonInterest`), hence exact potential games with themselves as potential and no
  zero-sum or cyclic part (`crossTable_zeroSum_iff`: zero-sum only when the payoff is zero).
* `crossNum_flip`: reading one agent the other way round exchanges numerator and denominator,
  `χ ↦ 1/χ`.
* `shared_port_degenerate`: if the agents share a port, the cross-ratio degenerates (numerator or
  denominator vanishes).
* `portElement`, `portElement_fixes`, `portElement_sq`: the traceless matrix with ports `c, d` (it
  fixes `c` and `d` and squares to `[c,d]²·1`, an exterior element).
  `portElement_zero_infty`, `portElement_one_negOne`: for the harmonic quadruple its two agents are
  `−Z` and `−2X`, the two dualities.
* `harmonic_iff` (**the harmonic case**): `bracket (B a) b = crossNum + crossDen`, so the agent
  `B = {c, d}` sends `A`'s port `a` to `A`'s other port `b` exactly when `χ = −1`. In the harmonic
  case each agent's exchange of its two ports is carried out by the other agent, and only there
  is the ordered cross-ratio already unchanged by that exchange (`χ = 1/χ` with `χ ≠ 1`).
* **Join with `Forms.SharedPort`.** `portTraceless c d` is the same agent as a traceless element
  (`portTraceless_matrix`); it is exterior when `[c, d] ≠ 0` (`portTraceless_exterior`), its ports
  are `c` and `d` (`portTraceless_port`), and `agents_share_one`: two agents `{c, d}`, `{c, e}` with
  `d ≠ c` and `d ≠ e` share exactly one port in the sense of `Forms.SharedPort`, so
  (`shares_one_iff`) their commutator is a nonzero boundary element. The incidence the games read
  is the commutator's.
-/
namespace ObeliskV6.Bridges.Games.CrossRatio
open ObeliskV6.Forms.HarmonicQuadruple

abbrev Pt := Rat × Rat

theorem bracket_apply (g : M2 Rat) (p q : Pt) :
    bracket (apply g p) (apply g q) = det g * bracket p q := by
  simp only [bracket, apply, det]; grind

/-- The numerator `[a,c][b,d]` of the cross-ratio. -/
def crossNum (a b c d : Pt) : Rat := bracket a c * bracket b d

/-- The denominator `[a,d][b,c]` of the cross-ratio. -/
def crossDen (a b c d : Pt) : Rat := bracket a d * bracket b c

/-- The cross-ratio of the ports `a, b` of one agent and `c, d` of another. -/
def crossRatio (a b c d : Pt) : Rat := crossNum a b c d / crossDen a b c d

theorem crossNum_apply (g : M2 Rat) (a b c d : Pt) :
    crossNum (apply g a) (apply g b) (apply g c) (apply g d) = det g * det g * crossNum a b c d := by
  simp only [crossNum, bracket_apply]; grind

theorem crossDen_apply (g : M2 Rat) (a b c d : Pt) :
    crossDen (apply g a) (apply g b) (apply g c) (apply g d) = det g * det g * crossDen a b c d := by
  simp only [crossDen, bracket_apply]; grind

theorem div_scale (k x y : Rat) (hk : k ≠ 0) (hy : y ≠ 0) : (k * x) / (k * y) = x / y := by
  have hky : k * y ≠ 0 := by
    intro h
    rcases Rat.mul_eq_zero.1 h with h | h
    · exact hk h
    · exact hy h
  have h1 := Rat.mul_inv_cancel _ hy
  have h2 := Rat.mul_inv_cancel _ hky
  have h3 := Rat.mul_inv_cancel _ hk
  rw [Rat.div_def, Rat.div_def]
  generalize (k * y)⁻¹ = u at *
  generalize y⁻¹ = w at *
  generalize k⁻¹ = z at *
  have : u = z * w := by
    have e : u = u * (k * y) * (z * w) := by grind
    rw [e]; grind
  rw [this]; grind

/-- **Projective invariance.** -/
theorem crossRatio_apply (g : M2 Rat) (hg : det g ≠ 0) (a b c d : Pt) (hden : crossDen a b c d ≠ 0) :
    crossRatio (apply g a) (apply g b) (apply g c) (apply g d) = crossRatio a b c d := by
  simp only [crossRatio, crossNum_apply, crossDen_apply]
  have : det g * det g ≠ 0 := by
    intro h
    rcases Rat.mul_eq_zero.1 h with h | h <;> exact hg h
  exact div_scale _ _ _ this hden

/-- Every payoff that is a function of the cross-ratio is unchanged by every projective change. -/
theorem payoff_invariant (f : Rat → Rat) (g : M2 Rat) (hg : det g ≠ 0) (a b c d : Pt)
    (hden : crossDen a b c d ≠ 0) :
    f (crossRatio (apply g a) (apply g b) (apply g c) (apply g d)) = f (crossRatio a b c d) := by
  rw [crossRatio_apply g hg a b c d hden]

theorem crossNum_swap (a b c d : Pt) : crossNum c d a b = crossNum a b c d := by
  simp only [crossNum, bracket]; grind

theorem crossDen_swap (a b c d : Pt) : crossDen c d a b = crossDen a b c d := by
  simp only [crossDen, bracket]; grind

theorem crossRatio_swap (a b c d : Pt) : crossRatio c d a b = crossRatio a b c d := by
  simp only [crossRatio, crossNum_swap, crossDen_swap]

/-- Reading one agent the other way round exchanges numerator and denominator. -/
theorem crossNum_flip (a b c d : Pt) :
    crossNum b a c d = crossDen a b c d ∧ crossDen b a c d = crossNum a b c d := by
  simp only [crossNum, crossDen]; constructor <;> grind

/-- A shared port makes the cross-ratio degenerate. -/
theorem shared_port_degenerate (a b c d : Pt) (h : bracket a c = 0 ∨ bracket b d = 0 ∨
    bracket a d = 0 ∨ bracket b c = 0) : crossNum a b c d = 0 ∨ crossDen a b c d = 0 := by
  simp only [crossNum, crossDen]
  rcases h with h | h | h | h <;> simp only [h] <;> grind

/-! ## Cross-ratio payoffs are common-interest games -/

/-- A population of agents with ports `a i, b i`; agent `i` receives `f(χ(i; j))` against `j`. -/
def crossTable (f : Rat → Rat) (a b : Nat → Pt) : Obelisk.Games.Table Nat Rat :=
  fun i j => f (crossRatio (a i) (b i) (a j) (b j))

theorem crossTable_commonInterest (f : Rat → Rat) (a b : Nat → Pt) :
    Obelisk.Games.CommonInterest (crossTable f a b) := by
  intro i j; simp only [crossTable, crossRatio_swap]

/-- Such a table is zero-sum only when it is zero: no zero-sum part, hence no cyclic part. -/
theorem crossTable_zeroSum_iff (f : Rat → Rat) (a b : Nat → Pt) :
    Obelisk.Games.ZeroSum (crossTable f a b) ↔ ∀ i j, crossTable f a b i j = 0 := by
  have hc := crossTable_commonInterest f a b
  constructor
  · intro hz i j; have := hz i j; rw [hc j i] at this; grind
  · intro h0 i j; rw [h0 i j, h0 j i]; grind

/-! ## The harmonic case: each agent exchanges the other's ports -/

/-- The traceless matrix whose ports are `c` and `d`: `v ↦ c [d, v] + d [c, v]`. -/
def portElement (c d : Pt) : M2 Rat :=
  ⟨-(c.1 * d.2 + d.1 * c.2), 2 * c.1 * d.1, -(2 * c.2 * d.2), c.2 * d.1 + d.2 * c.1⟩

theorem portElement_apply (c d v : Pt) :
    apply (portElement c d) v =
      (c.1 * bracket d v + d.1 * bracket c v, c.2 * bracket d v + d.2 * bracket c v) := by
  simp only [apply, portElement, bracket, Prod.mk.injEq]; constructor <;> grind

/-- It fixes its two ports. -/
theorem portElement_fixes (c d : Pt) :
    Same (apply (portElement c d) c) c ∧ Same (apply (portElement c d) d) d := by
  simp only [Same, apply, portElement]; constructor <;> grind

/-- It squares to `[c, d]² · 1`: an exterior element when `c ≠ d`. -/
theorem portElement_sq (c d : Pt) :
    (portElement c d).mul (portElement c d) =
      ⟨bracket c d * bracket c d, 0, 0, bracket c d * bracket c d⟩ := by
  simp only [M2.mul, portElement, bracket, M2.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- The agent with ports `0, ∞` is `−Z`. -/
theorem portElement_zero_infty : portElement zero infty = ⟨-1, 0, 0, 1⟩ := by
  simp only [portElement, zero, infty, M2.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- The agent with ports `1, −1` is `−2X`. -/
theorem portElement_one_negOne : portElement one (pt (-1)) = ⟨0, -2, -2, 0⟩ := by
  simp only [portElement, one, pt, M2.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- **Harmonic.** `[B a, b] = crossNum + crossDen`: the agent with ports `c, d` sends `a` to `b`
exactly when the cross-ratio is `−1`. -/
theorem harmonic_iff (a b c d : Pt) :
    bracket (apply (portElement c d) a) b = crossNum a b c d + crossDen a b c d := by
  rw [portElement_apply]; simp only [bracket, crossNum, crossDen]; grind

theorem harmonic_sends_iff (a b c d : Pt) :
    Same (apply (portElement c d) a) b ↔ crossNum a b c d = -crossDen a b c d := by
  have := harmonic_iff a b c d
  simp only [Same, bracket] at *
  constructor <;> intro h <;> grind

/-- The relation is mutual: `B` exchanges `A`'s ports exactly when `A` exchanges `B`'s. -/
theorem harmonic_mutual (a b c d : Pt) :
    Same (apply (portElement c d) a) b ↔ Same (apply (portElement a b) c) d := by
  rw [harmonic_sends_iff, harmonic_sends_iff, crossNum_swap, crossDen_swap]

/-- The harmonic quadruple is a harmonic pair of agents. -/
theorem dualities_harmonic :
    Same (apply (portElement zero infty) one) (pt (-1)) ∧
      Same (apply (portElement one (pt (-1))) zero) infty := by
  simp only [Same, apply, portElement, zero, infty, one, pt]; constructor <;> grind

/-! ## The same agent as a traceless element -/

open ObeliskV6.Forms.Traceless ObeliskV6.Forms.SharedPort in
/-- The agent with ports `c, d` as a traceless element. -/
def portTraceless (c d : Pt) : ObeliskV6.Forms.Traceless.Traceless :=
  ⟨-(c.1 * d.2 + d.1 * c.2), 2 * c.1 * d.1, -(2 * c.2 * d.2)⟩

open ObeliskV6.Forms.Traceless in
theorem portTraceless_matrix (c d : Pt) : (portTraceless c d).matrix = portElement c d := by
  simp only [Traceless.matrix, portTraceless, portElement, M2.mk.injEq]
  grind

open ObeliskV6.Forms.Traceless in
theorem portTraceless_sq (c d : Pt) : (portTraceless c d).sq = bracket c d * bracket c d := by
  simp only [Traceless.sq, portTraceless, bracket]; grind

open ObeliskV6.Forms.Traceless in
theorem portTraceless_fix (c d v : Pt) :
    (portTraceless c d).fixPoly v.1 v.2 = -(2 * (bracket c v * bracket d v)) := by
  simp only [Traceless.fixPoly, portTraceless, bracket]; grind

theorem mul_self_pos'' (x : Rat) (hx : x ≠ 0) : 0 < x * x := by
  by_cases h : 0 < x
  · exact Rat.mul_pos h h
  · have h' : 0 < -x := by grind
    have := Rat.mul_pos h' h'
    have e : -x * -x = x * x := by grind
    rw [e] at this; exact this

open ObeliskV6.Forms.SharedPort in
theorem portTraceless_exterior (c d : Pt) (h : bracket c d ≠ 0) : Exterior (portTraceless c d) := by
  simp only [Exterior]; rw [portTraceless_sq]; exact mul_self_pos'' _ h

open ObeliskV6.Forms.SharedPort in
/-- The ports of the agent `{c, d}` are `c` and `d`. -/
theorem portTraceless_port (c d : Pt) (hc : c.1 ≠ 0 ∨ c.2 ≠ 0) (hd : d.1 ≠ 0 ∨ d.2 ≠ 0) :
    Port (portTraceless c d) c.1 c.2 ∧ Port (portTraceless c d) d.1 d.2 := by
  refine ⟨⟨hc, ?_⟩, ⟨hd, ?_⟩⟩ <;> rw [portTraceless_fix] <;> simp only [bracket] <;> grind

open ObeliskV6.Forms.SharedPort in
/-- **Two agents with exactly one port in common share exactly one port**, in the sense of
`Forms.SharedPort`; so their commutator is a nonzero element of square zero. -/
theorem agents_share_one (c d e : Pt) (hc : c.1 ≠ 0 ∨ c.2 ≠ 0) (hd : d.1 ≠ 0 ∨ d.2 ≠ 0)
    (hcd : bracket c d ≠ 0) (hde : bracket d e ≠ 0) :
    SharesOne (portTraceless c d) (portTraceless c e) ∧
      ObeliskV6.Forms.Traceless.Traceless.comm (portTraceless c d) (portTraceless c e) ≠
        ObeliskV6.Forms.Traceless.Traceless.zero ∧
      (ObeliskV6.Forms.Traceless.Traceless.comm (portTraceless c d) (portTraceless c e)).sq = 0 := by
  have hs : SharesOne (portTraceless c d) (portTraceless c e) := by
    refine ⟨⟨c.1, c.2, (portTraceless_port c d hc hd).1, ?_⟩, ⟨d.1, d.2, (portTraceless_port c d hc hd).2, ?_⟩⟩
    · refine ⟨hc, ?_⟩; rw [portTraceless_fix]; simp only [bracket]; grind
    · rw [portTraceless_fix]
      intro h
      have h2 : bracket c d * bracket e d = 0 := by simp only [bracket] at *; grind
      rcases Rat.mul_eq_zero.1 h2 with h3 | h3
      · exact hcd h3
      · apply hde; simp only [bracket] at *; grind
  exact ⟨hs, (shares_one_iff _ _ (portTraceless_exterior c d hcd)).1 hs⟩

end ObeliskV6.Bridges.Games.CrossRatio
