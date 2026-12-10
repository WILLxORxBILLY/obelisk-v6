import Obelisk.ExteriorField
import Obelisk.Primitives

/-!
# The four distinctions as four ports

Lean core only. Uses plus, minus, times and order; no distance, angle, measure, square root or
step in time. Follows `Obelisk.ExteriorField` (ports, the bracket, excitations).

**What is put in.** Four ports are named: `is = (0, 1)`, `isNot = (1, 0)`, `both = (1, 1)`,
`neither = (1, −1)`. Three of the names are a choice of frame; the fourth is then forced (2).

**What follows.**
1. `exchIs`, `exchBoth`: two exchanges. `exchIs` exchanges `is` and `isNot` and fixes the
   directions `both` and `neither`; `exchBoth` exchanges `both` and `neither` and fixes the
   directions `is` and `isNot`. Each is its own inverse and reverses every bracket
   (`bracket_exchIs`, `bracket_exchBoth`).
2. `fourth_forced`: a rescaling that fixes `is` and `isNot` and exchanges `both` with a direction
   `c` has `c = both` or `c = neither`. `four_harmonic`, `harmonic_iff`: the four ports are a
   harmonic quadruple, and `neither` is the only direction that completes `is, isNot, both` to
   one.
3. `exch_anticommute`, `quarter_twice`: as maps of directions the two exchanges commute; as maps
   of pairs they differ by the sign, and their composite applied twice is the sign.
4. `form_isPair`, `form_bothPair`: the excitation with ports `is, isNot` has form `−u v`; the one
   with ports `both, neither` has form `v² − u²`.
5. `unit`, `unit_from_both`, `unit_has_no_port`: the sum of the squared brackets with `is` and
   `isNot` is `u² + v²`; the same sum with `both` and `neither` is twice that. It vanishes at no
   direction: it is in the interior field and is not an excitation.
6. `depth`, `radiusSq`, `norm_eq_depth`, `beyond_boundary`: against that unit an excitation has
   a depth `a + c` and a squared radius `(a − c)² + h²`, its norm is the difference
   `depth² − radiusSq`, and so `depth² ≤ radiusSq` always.
7. `exteriorSite_of_excitation`, `onInterface_iff_coincide`: the join with
   `Obelisk/Primitives.lean`. A point of the locked file at depth `1 − h` and radius `r`, with
   `2(1 − h)` the depth and `4r²` the squared radius of an excitation, is an exterior site; it
   is on the boundary `Γ₀` exactly when the two ports of the excitation coincide.

The chart in 7 is stated as two equations in the hypotheses. No map from excitations to points
is defined, because the radius of an excitation is a square root of `radiusSq`. In 6 and 7 the
factors `2` and `4` only clear the halves: the depth below `A` is `(a + c) / 2`.

*Reading (not proved):* the two exchanges are the two pairings of the four distinctions,
`is ↔ is not` and `both ↔ neither`; 3 is the relation `X Z = −Z X` of the two pairing mirrors
(`ObeliskV6.Analysis.Substrate.PairingMirrors`); the factor `2` in 5 is the squared dimension of
the Ising line.
-/
namespace Obelisk.Distinctions

open Lean.Grind Obelisk.ExteriorField

section Ports
variable {α : Type} [CommRing α]

/-- The port `is`, `(0, 1)`. -/
def is : Port α := ⟨0, 1⟩
/-- The port `is not`, `(1, 0)`. -/
def isNot : Port α := ⟨1, 0⟩
/-- The port `both`, `(1, 1)`. -/
def both : Port α := ⟨1, 1⟩
/-- The port `neither`, `(1, −1)`. -/
def neither : Port α := ⟨1, -1⟩

/-- The exchange of `is` and `isNot`. -/
def exchIs (p : Port α) : Port α := ⟨p.v, p.u⟩
/-- The exchange of `both` and `neither`. -/
def exchBoth (p : Port α) : Port α := ⟨p.u, -p.v⟩
/-- The same direction with the opposite sign. -/
def opp (p : Port α) : Port α := ⟨-p.u, -p.v⟩
/-- One exchange after the other. -/
def quarter (p : Port α) : Port α := exchIs (exchBoth p)

theorem exchIs_is : exchIs (is : Port α) = isNot := rfl
theorem exchIs_isNot : exchIs (isNot : Port α) = is := rfl
theorem exchIs_both : exchIs (both : Port α) = both := rfl
/-- `exchIs` fixes the direction `neither`. -/
theorem exchIs_neither : Coincide (exchIs (neither : Port α)) neither := by
  simp only [Coincide, bracket, exchIs, neither]; grind

theorem exchBoth_both : exchBoth (both : Port α) = neither := rfl
theorem exchBoth_neither : exchBoth (neither : Port α) = both := by
  simp only [exchBoth, neither, both, Port.mk.injEq]; grind
/-- `exchBoth` fixes the direction `is`. -/
theorem exchBoth_is : Coincide (exchBoth (is : Port α)) is := by
  simp only [Coincide, bracket, exchBoth, is]; grind
/-- `exchBoth` fixes the direction `isNot`. -/
theorem exchBoth_isNot : Coincide (exchBoth (isNot : Port α)) isNot := by
  simp only [Coincide, bracket, exchBoth, isNot]; grind

omit [CommRing α] in
/-- `exchIs` is its own inverse. -/
theorem exchIs_twice (p : Port α) : exchIs (exchIs p) = p := rfl
/-- `exchBoth` is its own inverse. -/
theorem exchBoth_twice (p : Port α) : exchBoth (exchBoth p) = p := by
  cases p; simp only [exchBoth, Port.mk.injEq]; grind

/-- `exchIs` reverses every bracket. -/
theorem bracket_exchIs (p q : Port α) : bracket (exchIs p) (exchIs q) = -bracket p q := by
  simp only [bracket, exchIs]; grind
/-- `exchBoth` reverses every bracket. -/
theorem bracket_exchBoth (p q : Port α) : bracket (exchBoth p) (exchBoth q) = -bracket p q := by
  simp only [bracket, exchBoth]; grind

/-- The opposite sign is the same direction. -/
theorem opp_coincide (p : Port α) : Coincide (opp p) p := by
  simp only [Coincide, bracket, opp]; grind

/-- The two exchanges in the two orders differ by the sign. -/
theorem exch_anticommute (p : Port α) : exchIs (exchBoth p) = opp (exchBoth (exchIs p)) := by
  cases p; simp only [exchIs, exchBoth, opp, Port.mk.injEq]; grind

/-- One exchange after the other, twice, is the sign. -/
theorem quarter_twice (p : Port α) : quarter (quarter p) = opp p := by
  cases p; simp only [quarter, exchIs, exchBoth, opp]

/-- Two pairs of ports are harmonic: `[p r][q s] + [p s][q r] = 0`. -/
def Harmonic (p q r s : Port α) : Prop :=
  bracket p r * bracket q s + bracket p s * bracket q r = 0

/-- The four distinctions are a harmonic quadruple. -/
theorem four_harmonic : Harmonic (is : Port α) isNot both neither := by
  simp only [Harmonic, bracket, is, isNot, both, neither]; grind

/-- `neither` is the only direction that completes `is, isNot, both` to a harmonic quadruple. -/
theorem harmonic_iff (c : Port α) : Harmonic is isNot both c ↔ Coincide c neither := by
  simp only [Harmonic, Coincide, bracket, is, isNot, both, neither]; grind

/-- The excitation with ports `is` and `isNot`. -/
def isPair : Excitation α := ⟨is, isNot⟩
/-- The excitation with ports `both` and `neither`. -/
def bothPair : Excitation α := ⟨both, neither⟩

/-- The form of `isPair` is `−u v`. -/
theorem form_isPair (w : Port α) : form (isPair : Excitation α) w = -(w.u * w.v) := by
  simp only [form, bracket, isPair, is, isNot]; grind
/-- The form of `bothPair` is `v² − u²`. -/
theorem form_bothPair (w : Port α) :
    form (bothPair : Excitation α) w = w.v * w.v - w.u * w.u := by
  simp only [form, bracket, bothPair, both, neither]; grind

/-- The unit: the sum of the squared brackets with `is` and `isNot`. -/
def unit (w : Port α) : α := bracket is w * bracket is w + bracket isNot w * bracket isNot w

/-- The unit is `u² + v²`. -/
theorem unit_eq (w : Port α) : unit w = w.u * w.u + w.v * w.v := by
  simp only [unit, bracket, is, isNot]; grind

/-- The same sum taken with `both` and `neither` is twice the unit. -/
theorem unit_from_both (w : Port α) :
    bracket both w * bracket both w + bracket neither w * bracket neither w = 2 * unit w := by
  simp only [unit, bracket, is, isNot, both, neither]; grind

/-- Twice the depth of an excitation below `A`: `a + c`. -/
def depth (E : Excitation α) : α := a E + c E

/-- Four times the squared radius of an excitation: `(a − c)² + h²`. -/
def radiusSq (E : Excitation α) : α := (a E - c E) * (a E - c E) + h E * h E

/-- The depth is the sum of the products of the brackets with `is` and with `isNot`. -/
theorem depth_eq (E : Excitation α) :
    depth E = bracket is E.p * bracket is E.q + bracket isNot E.p * bracket isNot E.q := by
  simp only [depth, a, c, bracket, is, isNot]; grind

/-- The norm of an excitation is `depth² − radiusSq`. -/
theorem norm_eq_depth (E : Excitation α) : norm E = depth E * depth E - radiusSq E := by
  simp only [norm, depth, radiusSq]; grind

end Ports

section Order
variable {α : Type}
  [CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]

/-- A rescaling that fixes `is` and `isNot` and exchanges `both` with a direction `c` has
`c = both` or `c = neither`. -/
theorem fourth_forced (k : α) (c : Port α) (hc : IsDirection c)
    (sendsBoth : Coincide (⟨1, k⟩ : Port α) c)
    (sendsBack : Coincide (⟨c.u, k * c.v⟩ : Port α) both) :
    Coincide c both ∨ Coincide c neither := by
  simp only [Coincide, bracket, IsDirection, both, neither] at *
  have e : (k - 1) * ((k + 1) * c.u) = 0 := by grind
  rcases mul_eq_zero e with h1 | h1
  · left; grind
  · rcases mul_eq_zero h1 with h2 | h2
    · right; grind
    · grind

/-- The unit vanishes at no direction: it is not an excitation. -/
theorem unit_has_no_port (w : Port α) (hw : IsDirection w) : unit w ≠ 0 := by
  have key := interior_has_no_port (1 : α) 0 1 w hw (by grind)
  rw [unit_eq]; intro zero; apply key; grind

/-- An excitation lies at or beyond the boundary: `depth² ≤ radiusSq`. -/
theorem beyond_boundary (E : Excitation α) : depth E * depth E ≤ radiusSq E := by
  have := norm_nonpos E; rw [norm_eq_depth] at this; grind

variable {Θ : Type}

/-- A point of the locked file whose depth and radius are those of an excitation is an exterior
site. -/
theorem exteriorSite_of_excitation (E : Excitation α) (P : Pt α Θ)
    (hD : 2 * (1 - P.h) = depth E) (hr : 4 * (P.r * P.r) = radiusSq E)
    (h0 : 0 ≤ P.h) (h1 : P.h < 1) (r0 : 0 ≤ P.r) : IsExteriorSite P := by
  refine ⟨h0, h1, ?_⟩
  have nn := beyond_boundary E
  rw [← hD, ← hr] at nn
  apply Classical.byContradiction; intro lt
  have d1 : 0 < (1 - P.h) - P.r := by grind
  have d2 : 0 < (1 - P.h) + P.r := by grind
  have := OrderedRing.mul_pos d1 d2
  grind

/-- Such a point is on the boundary exactly when the two ports of the excitation coincide. -/
theorem onInterface_iff_coincide (E : Excitation α) (P : Pt α Θ)
    (hD : 2 * (1 - P.h) = depth E) (hr : 4 * (P.r * P.r) = radiusSq E)
    (h0 : 0 ≤ P.h) (h1 : P.h < 1) (r0 : 0 ≤ P.r) :
    OnLateralInterface P ↔ Coincide E.p E.q := by
  rw [← norm_eq_zero_iff, norm_eq_depth, ← hD, ← hr]
  simp only [OnLateralInterface]
  constructor
  · rintro ⟨_, _, e⟩; rw [e]; grind
  · intro zero
    refine ⟨h0, h1, ?_⟩
    have e : ((1 - P.h) - P.r) * ((1 - P.h) + P.r) = 0 := by grind
    rcases mul_eq_zero e with h2 | h2 <;> grind

end Order

section Inhabitance

/-- Non-vacuity witness for the join: ports `(1/2, 1/4)` and `(1, 2)` over the rationals. -/
def sampleExcitation : Excitation Rat := ⟨⟨1 / 2, 1 / 4⟩, ⟨1, 2⟩⟩

/-- The point `(r, h) = (5/8, 1/2)` of the locked file. -/
def samplePoint : Pt Rat Unit := ⟨5 / 8, (), 1 / 2⟩

/-- The chart of the join is met by a cell: the sample excitation has the depth and radius of
the sample point, and that point is a cell. -/
theorem sample_cell :
    2 * (1 - samplePoint.h) = depth sampleExcitation ∧
    4 * (samplePoint.r * samplePoint.r) = radiusSq sampleExcitation ∧
    IsCell samplePoint := by
  simp only [depth, radiusSq, a, c, h, sampleExcitation, samplePoint, IsCell, IsExteriorSite,
    TwoSetpointAdmissible, InCone, radialSetpoint, verticalSetpoint]
  grind

end Inhabitance

end Obelisk.Distinctions
