import Obelisk.Geometry

/-!
# Two-port games: the evolutionarily stable set follows the swap

Lean core only, over `ℚ`. Reading: it adds a payoff to the primitives. Uses plus, minus, times
and order.

A *two-port game* is a symmetric game on the two ports, radial and vertical: `a` is what radial
receives against radial, `b` radial against vertical, `c` vertical against radial, `d` vertical
against vertical. A mixed strategy is the share `s ∈ [0, 1]` of radial, and `pay G q s` is what
`q` receives against `s`. `IsESS` is Maynard Smith's evolutionary stability: no `q ≠ s` does
better against `s`, and one that does equally well does strictly worse against itself than `s`
does against it.

The swap `Φ` of the two fields exchanges the ports: `portSwap` sends `(a, b, c, d)` to
`(d, c, b, a)`, and the share `s` to `1 − s`.

* `pay_portSwap`, `ess_portSwap` (**covariance**): `s` is stable in the swapped game exactly when
  `1 − s` is stable in the game. The stable set of the swapped game is the swap of the stable set.
* `ess_symm`, `unique_ess_half`: in a game the swap fixes, the stable set is closed under
  `s ↦ 1 − s`; a unique stable share is `1/2`.
* `portShare`, `share_ess_iff`: the port-sharing game with arm `δ > 0` on both ports (probing the
  port the other did not probe pays twice the arm, probing the same port pays the arm) has exactly
  one stable share, `s = 1/2`.
* `cell_ess_iff` (**at a cell**): the radial arm and the vertical arm of a point both equal its
  departure (`Obelisk.Geometry`), so at every exterior cell off the boundary the port-sharing game
  of the two arms has stable set exactly `{1/2}`. Nothing is imposed: the half-and-half mix is the
  swap's fixed point.

Exact certificate: `engine/games/two_port_ess.py` checks the closed-form stable set and the
covariance on all 2401 games with integer payoffs in `−3..3`, with the unswapped null control.
-/
namespace Obelisk.Games

/-- A symmetric game on the two ports. -/
structure TwoPort where
  a : Rat
  b : Rat
  c : Rat
  d : Rat

/-- What the share `q` of radial receives against the share `s`. -/
def pay (G : TwoPort) (q s : Rat) : Rat :=
  q * s * G.a + q * (1 - s) * G.b + (1 - q) * s * G.c + (1 - q) * (1 - s) * G.d

def InUnit (s : Rat) : Prop := 0 ≤ s ∧ s ≤ 1

/-- Evolutionary stability (Maynard Smith). -/
def IsESS (G : TwoPort) (s : Rat) : Prop :=
  InUnit s ∧ ∀ q, InUnit q → q ≠ s →
    pay G q s ≤ pay G s s ∧ (pay G q s = pay G s s → pay G q q < pay G s q)

/-- The swap of the two fields exchanges the ports. -/
def portSwap (G : TwoPort) : TwoPort := ⟨G.d, G.c, G.b, G.a⟩

theorem portSwap_portSwap (G : TwoPort) : portSwap (portSwap G) = G := rfl

theorem pay_portSwap (G : TwoPort) (q s : Rat) :
    pay (portSwap G) q s = pay G (1 - q) (1 - s) := by
  simp only [pay, portSwap]; grind

theorem ess_portSwap_of (G : TwoPort) (s : Rat) (h : IsESS G s) : IsESS (portSwap G) (1 - s) := by
  obtain ⟨⟨hs0, hs1⟩, h⟩ := h
  refine ⟨⟨by grind, by grind⟩, fun q hq hne => ?_⟩
  obtain ⟨hq0, hq1⟩ := hq
  have hq' : InUnit (1 - q) := ⟨by grind, by grind⟩
  have hne' : 1 - q ≠ s := by intro e; apply hne; grind
  have e1 : (1 : Rat) - (1 - s) = s := by grind
  simp only [pay_portSwap, e1]
  exact h (1 - q) hq' hne'

/-- **Covariance.** The stable set of the swapped game is the swap of the stable set. -/
theorem ess_portSwap (G : TwoPort) (s : Rat) : IsESS (portSwap G) s ↔ IsESS G (1 - s) := by
  constructor
  · intro h
    have := ess_portSwap_of (portSwap G) s h
    rwa [portSwap_portSwap] at this
  · intro h
    have := ess_portSwap_of G (1 - s) h
    have e : (1 : Rat) - (1 - s) = s := by grind
    rwa [e] at this

/-- In a game the swap fixes, the stable set is closed under `s ↦ 1 − s`. -/
theorem ess_symm (G : TwoPort) (hG : portSwap G = G) (s : Rat) : IsESS G s ↔ IsESS G (1 - s) := by
  have := ess_portSwap G s
  rwa [hG] at this

/-- In a game the swap fixes, a unique stable share is one half. -/
theorem unique_ess_half (G : TwoPort) (hG : portSwap G = G) (s : Rat) (hs : IsESS G s)
    (huniq : ∀ t, IsESS G t → t = s) : s + s = 1 := by
  have := huniq (1 - s) ((ess_symm G hG s).1 hs)
  grind

/-! ## The port-sharing game -/

/-- Probing the same port pays the arm `δ`; probing the other port pays `2 δ`. -/
def portShare (δ : Rat) : TwoPort := ⟨δ, 2 * δ, 2 * δ, δ⟩

theorem portShare_fixed (δ : Rat) : portSwap (portShare δ) = portShare δ := rfl

theorem pay_share (δ q s : Rat) : pay (portShare δ) q s = δ * (1 + q + s - 2 * q * s) := by
  simp only [pay, portShare]; grind

theorem mul_self_pos' (x : Rat) (hx : x ≠ 0) : 0 < x * x := by
  by_cases h : 0 < x
  · exact Rat.mul_pos h h
  · have h' : 0 < -x := by grind
    have := Rat.mul_pos h' h'
    have e : -x * -x = x * x := by grind
    rw [e] at this; exact this

/-- **The port-sharing game has exactly one stable share, one half.** -/
theorem share_ess_iff (δ : Rat) (hδ : 0 < δ) (s : Rat) : IsESS (portShare δ) s ↔ s + s = 1 := by
  constructor
  · intro ⟨⟨hs0, hs1⟩, h⟩
    apply Classical.byContradiction
    intro hne
    obtain ⟨q, hq, hq0, hq1⟩ : ∃ q : Rat, q + q = 1 ∧ 0 ≤ q ∧ q ≤ 1 :=
      ⟨1 / 2, by grind, by grind, by grind⟩
    have hqs : q ≠ s := by intro e; apply hne; rw [← e]; exact hq
    have h1 := (h q ⟨hq0, hq1⟩ hqs).1
    rw [pay_share, pay_share] at h1
    -- pay q s − pay s s = δ (q − s)(1 − 2 s) = 2 δ (q − s)², which is positive
    have e : δ * (1 + q + s - 2 * q * s) - δ * (1 + s + s - 2 * s * s) =
        δ * ((q - s) * (1 - 2 * s)) := by grind
    have e2 : (q - s) * (1 - 2 * s) = (q - s) * ((q - s) + (q - s)) := by
      have : (1 : Rat) - 2 * s = (q - s) + (q - s) := by grind
      rw [this]
    have hpos : 0 < (q - s) * (q - s) := mul_self_pos' (q - s) (by intro e; apply hqs; grind)
    have hpos2 : 0 < δ * ((q - s) * (q - s)) := Rat.mul_pos hδ hpos
    have e3 : δ * ((q - s) * ((q - s) + (q - s))) =
        δ * ((q - s) * (q - s)) + δ * ((q - s) * (q - s)) := by grind
    rw [e2, e3] at e
    grind
  · intro hs
    have hs0 : 0 ≤ s := by grind
    have hs1 : s ≤ 1 := by grind
    refine ⟨⟨hs0, hs1⟩, fun q _ hqs => ?_⟩
    rw [pay_share, pay_share, pay_share, pay_share]
    have e1 : δ * (1 + q + s - 2 * q * s) - δ * (1 + s + s - 2 * s * s) =
        δ * ((q - s) * (1 - 2 * s)) := by grind
    have z : (1 : Rat) - 2 * s = 0 := by grind
    rw [z] at e1
    have e2 : δ * (1 + s + q - 2 * s * q) - δ * (1 + q + q - 2 * q * q) =
        δ * ((s - q) * (1 - 2 * q)) := by grind
    have e3 : (s - q) * (1 - 2 * q) = (s - q) * ((s - q) + (s - q)) := by
      have : (1 : Rat) - 2 * q = (s - q) + (s - q) := by grind
      rw [this]
    have hpos : 0 < (s - q) * (s - q) := mul_self_pos' (s - q) (by intro e; apply hqs; grind)
    have hpos2 : 0 < δ * ((s - q) * (s - q)) := Rat.mul_pos hδ hpos
    have e4 : δ * ((s - q) * ((s - q) + (s - q))) =
        δ * ((s - q) * (s - q)) + δ * ((s - q) * (s - q)) := by grind
    rw [e3, e4] at e2
    constructor
    · grind
    · intro _; grind

/-! ## At a cell -/

/-- **At every exterior cell off the boundary**, the port-sharing game of the radial arm and the
vertical arm (which are equal) has stable set exactly `{1/2}`. -/
theorem cell_ess_iff {Θ : Type} (p : Pt Rat Θ) (hp : InStrictExterior p) (s : Rat) :
    radialArm p = verticalArm p ∧ (IsESS (portShare (radialArm p)) s ↔ s + s = 1) := by
  have hr := radialArm_eq_departure p
  have hv := verticalArm_eq_departure p
  have hd : 0 < departure p := by
    obtain ⟨_, _, h2, _⟩ := hp; simp only [departure]; grind
  refine ⟨by rw [hr, hv], ?_⟩
  rw [hr]
  exact share_ess_iff (departure p) hd s

end Obelisk.Games
