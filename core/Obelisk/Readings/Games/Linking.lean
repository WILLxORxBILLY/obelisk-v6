import Obelisk.SharedPorts
import Obelisk.Readings.Games.TwoPort
import Obelisk.Readings.Games.Congestion

/-!
# The game read from shared, linked and unlinked

Lean core only, over `ℚ`. Reading: it adds a payoff. Uses the resultant of
`Obelisk.SharedPorts` (plus, minus, times and order); no distance, angle or measure.

Two agents (excitations) are in exactly one of three contacts (`contact`): they *share* a port
(resultant `0`), they are *linked* (resultant `< 0`: their port pairs interleave), or they are
*unlinked* (resultant `> 0`). A payoff read from the contact alone is a function `f` of it.

* `contact_symm`: the contact is the same from either side. So `contactTable_commonInterest`:
  every game read from the contact is a common-interest game, an exact potential game, and
  `contactTable_zeroSum_iff`: it has no zero-sum part, hence no cyclic part, unless it is zero.
* `contact_self`: an agent shares its ports with itself.
* `swapFixed_ess_iff`: in a two-strategy game the swap fixes, `⟨s, t, t, s⟩`, the half-and-half
  mix is stable exactly when meeting the other strategy pays more than meeting oneself, `s < t`.
  `pair_contact_ess_iff`: so a population of two agents `E`, `F` playing the contact game rests
  stably at half and half exactly when `f(contact E F) > f(shared)`: linked agents coexist when
  linking pays more than sharing, unlinked agents when being unlinked does.
* `orientation_free_field`: a payoff that depends only on which agents meet, not on which port
  each uses, adds the same amount to both ports of an agent, so the congestion replicator field
  is unchanged (`Obelisk.Readings.Games.Congestion.rep`). **Linking does not change which graphs
  rest**: the half-and-half mix still rests exactly on the regular graphs and breaks along every
  cycle.
-/
namespace Obelisk.Games
open Obelisk.ExteriorField Obelisk.SharedPorts

/-- The three contacts of two agents. -/
inductive Contact where
  | shared
  | linked
  | unlinked
  deriving DecidableEq, Repr

/-- The contact of two agents, read from the resultant. -/
def contact (E F : Excitation Rat) : Contact :=
  if resultant E F = 0 then .shared else if resultant E F < 0 then .linked else .unlinked

theorem contact_symm (E F : Excitation Rat) : contact F E = contact E F := by
  simp only [contact, resultant_symm]

theorem contact_shared_iff (E F : Excitation Rat) : contact E F = .shared ↔ Shares E F := by
  rw [shares_iff]; simp only [contact]
  by_cases h0 : resultant E F = 0
  · simp only [h0, ↓reduceIte]
  · simp only [h0, ↓reduceIte, iff_false]
    split <;> simp

theorem contact_linked_iff (E F : Excitation Rat) : contact E F = .linked ↔ Linked E F := by
  unfold contact Linked
  by_cases h0 : resultant E F = 0
  · rw [ite_eq_left h0]
    constructor
    · intro h; cases h
    · intro h; grind
  · rw [ite_eq_right h0]
    by_cases h1 : resultant E F < 0
    · rw [ite_eq_left h1]; exact ⟨fun _ => h1, fun _ => rfl⟩
    · rw [ite_eq_right h1]
      constructor
      · intro h; cases h
      · intro h; exact absurd h h1

theorem contact_self (E : Excitation Rat) : contact E E = .shared := by
  simp only [contact, resultant, form, bracket]
  have : (E.p.u * E.p.v - E.p.v * E.p.u) * (E.q.u * E.p.v - E.q.v * E.p.u) *
      ((E.p.u * E.q.v - E.p.v * E.q.u) * (E.q.u * E.q.v - E.q.v * E.q.u)) = 0 := by grind
  simp only [this, ↓reduceIte]

/-- A population of agents `pop i`; agent `i` receives `f(contact)` against agent `j`. -/
def contactTable (f : Contact → Rat) (pop : Nat → Excitation Rat) : Table Nat Rat :=
  fun i j => f (contact (pop i) (pop j))

theorem contactTable_commonInterest (f : Contact → Rat) (pop : Nat → Excitation Rat) :
    CommonInterest (contactTable f pop) := by
  intro i j; simp only [contactTable, contact_symm]

theorem contactTable_zeroSum_iff (f : Contact → Rat) (pop : Nat → Excitation Rat) :
    ZeroSum (contactTable f pop) ↔ ∀ i j, contactTable f pop i j = 0 := by
  have hc := contactTable_commonInterest f pop
  constructor
  · intro hz i j; have := hz i j; rw [hc j i] at this; grind
  · intro h0 i j; rw [h0 i j, h0 j i]; grind

/-! ## Two agents: when do they coexist -/

theorem pay_swapFixed (s t q r : Rat) :
    pay ⟨s, t, t, s⟩ q r - pay ⟨s, t, t, s⟩ r r = (q - r) * ((r + r - 1) * (s - t)) := by
  simp only [pay]; grind

/-- **Half and half is stable exactly when meeting the other pays more than meeting oneself.** -/
theorem swapFixed_ess_iff (s t h : Rat) (hh : h + h = 1) : IsESS ⟨s, t, t, s⟩ h ↔ s < t := by
  have hh0 : 0 ≤ h := by grind
  have hh1 : h ≤ 1 := by grind
  constructor
  · intro ⟨_, hst⟩
    apply Classical.byContradiction
    intro hlt
    -- take q = 0: it does as well against h, and no worse against itself
    have h0 : InUnit 0 := ⟨by decide, by decide⟩
    have hne : (0 : Rat) ≠ h := by intro e; rw [← e] at hh; grind
    obtain ⟨_, h2⟩ := hst 0 h0 hne
    have e1 := pay_swapFixed s t 0 h
    have e2 := pay_swapFixed s t h 0
    have hz : h + h - 1 = 0 := by grind
    rw [hz] at e1
    have := h2 (by grind)
    -- pay 0 0 − pay h 0 = h (1 − 2·0)(s − t)·(−1) ... from e2 with roles exchanged
    have e3 : pay ⟨s, t, t, s⟩ h 0 - pay ⟨s, t, t, s⟩ 0 0 = (h - 0) * ((0 + 0 - 1) * (s - t)) := e2
    have hpos : 0 ≤ h * (s - t) := Rat.mul_nonneg hh0 (by grind)
    grind
  · intro hst
    refine ⟨⟨hh0, hh1⟩, fun q _ hne => ?_⟩
    have e1 := pay_swapFixed s t q h
    have hz : h + h - 1 = 0 := by grind
    rw [hz] at e1
    have e2 := pay_swapFixed s t h q
    -- pay h q − pay q q = (h − q)(2q − 1)(s − t) = 2 (h − q)² (t − s)
    have e3 : (h - q) * ((q + q - 1) * (s - t)) = ((h - q) * (h - q)) * ((t - s) + (t - s)) := by
      have : q + q - 1 = -((h - q) + (h - q)) := by grind
      rw [this]; grind
    have hsq : 0 < (h - q) * (h - q) := mul_self_pos' (h - q) (by intro e; apply hne; grind)
    have hpos : 0 < ((h - q) * (h - q)) * ((t - s) + (t - s)) := Rat.mul_pos hsq (by grind)
    constructor
    · grind
    · intro _; grind

/-- **Two agents coexist at half and half exactly when their contact pays more than sharing.** -/
theorem pair_contact_ess_iff (f : Contact → Rat) (E F : Excitation Rat) (h : Rat) (hh : h + h = 1) :
    IsESS ⟨f (contact E E), f (contact E F), f (contact F E), f (contact F F)⟩ h ↔
      f .shared < f (contact E F) := by
  rw [contact_self, contact_self, contact_symm]
  exact swapFixed_ess_iff _ _ h hh

/-! ## Linking and congestion -/

/-- **A payoff that does not depend on which port an agent uses leaves the congestion field
unchanged.** `κ i` is what agent `i` receives from its contacts with the others. -/
theorem orientation_free_field {P : Type} [DecidableEq P] (m : Nat) (a b : Nat → P)
    (κ : Nat → Rat) (x : Nat → Rat) (i : Nat) :
    x i * (1 - x i) * ((ecost m a b x i (b i) - κ i) - (ecost m a b x i (a i) - κ i)) =
      rep m a b x i := by
  simp only [rep]; grind

end Obelisk.Games
