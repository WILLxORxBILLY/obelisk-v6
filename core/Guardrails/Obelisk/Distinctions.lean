import Obelisk.Distinctions

/-! # Guard entries for `Obelisk.Distinctions`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## Obelisk.Distinctions — `Obelisk/Distinctions.lean` -/

/--
info: def Obelisk.Distinctions.is : {α : Type} → [Lean.Grind.CommRing α] → Obelisk.ExteriorField.Port α :=
fun {α : Type} [Lean.Grind.CommRing α] => { u := 0, v := 1 }
-/
#guard_msgs in
#print Obelisk.Distinctions.is

/--
info: def Obelisk.Distinctions.isNot : {α : Type} → [Lean.Grind.CommRing α] → Obelisk.ExteriorField.Port α :=
fun {α : Type} [Lean.Grind.CommRing α] => { u := 1, v := 0 }
-/
#guard_msgs in
#print Obelisk.Distinctions.isNot

/--
info: def Obelisk.Distinctions.both : {α : Type} → [Lean.Grind.CommRing α] → Obelisk.ExteriorField.Port α :=
fun {α : Type} [Lean.Grind.CommRing α] => { u := 1, v := 1 }
-/
#guard_msgs in
#print Obelisk.Distinctions.both

/--
info: def Obelisk.Distinctions.neither : {α : Type} → [Lean.Grind.CommRing α] → Obelisk.ExteriorField.Port α :=
fun {α : Type} [Lean.Grind.CommRing α] => { u := 1, v := -1 }
-/
#guard_msgs in
#print Obelisk.Distinctions.neither

/--
info: def Obelisk.Distinctions.exchIs : {α : Type} → Obelisk.ExteriorField.Port α → Obelisk.ExteriorField.Port α :=
fun {α : Type} (p : Obelisk.ExteriorField.Port α) => { u := p.v, v := p.u }
-/
#guard_msgs in
#print Obelisk.Distinctions.exchIs

/--
info: def Obelisk.Distinctions.exchBoth : {α : Type} →
  [Lean.Grind.CommRing α] → Obelisk.ExteriorField.Port α → Obelisk.ExteriorField.Port α :=
fun {α : Type} [Lean.Grind.CommRing α] (p : Obelisk.ExteriorField.Port α) => { u := p.u, v := -p.v }
-/
#guard_msgs in
#print Obelisk.Distinctions.exchBoth

/--
info: def Obelisk.Distinctions.opp : {α : Type} →
  [Lean.Grind.CommRing α] → Obelisk.ExteriorField.Port α → Obelisk.ExteriorField.Port α :=
fun {α : Type} [Lean.Grind.CommRing α] (p : Obelisk.ExteriorField.Port α) => { u := -p.u, v := -p.v }
-/
#guard_msgs in
#print Obelisk.Distinctions.opp

/--
info: def Obelisk.Distinctions.quarter : {α : Type} →
  [Lean.Grind.CommRing α] → Obelisk.ExteriorField.Port α → Obelisk.ExteriorField.Port α :=
fun {α : Type} [Lean.Grind.CommRing α] (p : Obelisk.ExteriorField.Port α) =>
  Obelisk.Distinctions.exchIs (Obelisk.Distinctions.exchBoth p)
-/
#guard_msgs in
#print Obelisk.Distinctions.quarter

/--
info: 'Obelisk.Distinctions.exchIs_is' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.Distinctions.exchIs_is

/--
info: Obelisk.Distinctions.exchIs_is {α : Type} [Lean.Grind.CommRing α] :
  Obelisk.Distinctions.exchIs Obelisk.Distinctions.is = Obelisk.Distinctions.isNot
-/
#guard_msgs in
#check Obelisk.Distinctions.exchIs_is

/--
info: 'Obelisk.Distinctions.exchIs_isNot' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.Distinctions.exchIs_isNot

/--
info: Obelisk.Distinctions.exchIs_isNot {α : Type} [Lean.Grind.CommRing α] :
  Obelisk.Distinctions.exchIs Obelisk.Distinctions.isNot = Obelisk.Distinctions.is
-/
#guard_msgs in
#check Obelisk.Distinctions.exchIs_isNot

/--
info: 'Obelisk.Distinctions.exchIs_both' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.Distinctions.exchIs_both

/--
info: Obelisk.Distinctions.exchIs_both {α : Type} [Lean.Grind.CommRing α] :
  Obelisk.Distinctions.exchIs Obelisk.Distinctions.both = Obelisk.Distinctions.both
-/
#guard_msgs in
#check Obelisk.Distinctions.exchIs_both

/--
info: 'Obelisk.Distinctions.exchIs_neither' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Distinctions.exchIs_neither

/--
info: Obelisk.Distinctions.exchIs_neither {α : Type} [Lean.Grind.CommRing α] :
  Obelisk.ExteriorField.Coincide (Obelisk.Distinctions.exchIs Obelisk.Distinctions.neither) Obelisk.Distinctions.neither
-/
#guard_msgs in
#check Obelisk.Distinctions.exchIs_neither

/--
info: 'Obelisk.Distinctions.exchBoth_both' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.Distinctions.exchBoth_both

/--
info: Obelisk.Distinctions.exchBoth_both {α : Type} [Lean.Grind.CommRing α] :
  Obelisk.Distinctions.exchBoth Obelisk.Distinctions.both = Obelisk.Distinctions.neither
-/
#guard_msgs in
#check Obelisk.Distinctions.exchBoth_both

/--
info: 'Obelisk.Distinctions.exchBoth_neither' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Distinctions.exchBoth_neither

/--
info: Obelisk.Distinctions.exchBoth_neither {α : Type} [Lean.Grind.CommRing α] :
  Obelisk.Distinctions.exchBoth Obelisk.Distinctions.neither = Obelisk.Distinctions.both
-/
#guard_msgs in
#check Obelisk.Distinctions.exchBoth_neither

/--
info: 'Obelisk.Distinctions.exchBoth_is' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Distinctions.exchBoth_is

/--
info: Obelisk.Distinctions.exchBoth_is {α : Type} [Lean.Grind.CommRing α] :
  Obelisk.ExteriorField.Coincide (Obelisk.Distinctions.exchBoth Obelisk.Distinctions.is) Obelisk.Distinctions.is
-/
#guard_msgs in
#check Obelisk.Distinctions.exchBoth_is

/--
info: 'Obelisk.Distinctions.exchBoth_isNot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Distinctions.exchBoth_isNot

/--
info: Obelisk.Distinctions.exchBoth_isNot {α : Type} [Lean.Grind.CommRing α] :
  Obelisk.ExteriorField.Coincide (Obelisk.Distinctions.exchBoth Obelisk.Distinctions.isNot) Obelisk.Distinctions.isNot
-/
#guard_msgs in
#check Obelisk.Distinctions.exchBoth_isNot

/--
info: 'Obelisk.Distinctions.exchIs_twice' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.Distinctions.exchIs_twice

/--
info: Obelisk.Distinctions.exchIs_twice {α : Type} (p : Obelisk.ExteriorField.Port α) :
  Obelisk.Distinctions.exchIs (Obelisk.Distinctions.exchIs p) = p
-/
#guard_msgs in
#check Obelisk.Distinctions.exchIs_twice

/--
info: 'Obelisk.Distinctions.exchBoth_twice' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Distinctions.exchBoth_twice

/--
info: Obelisk.Distinctions.exchBoth_twice {α : Type} [Lean.Grind.CommRing α] (p : Obelisk.ExteriorField.Port α) :
  Obelisk.Distinctions.exchBoth (Obelisk.Distinctions.exchBoth p) = p
-/
#guard_msgs in
#check Obelisk.Distinctions.exchBoth_twice

/--
info: 'Obelisk.Distinctions.bracket_exchIs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Distinctions.bracket_exchIs

/--
info: Obelisk.Distinctions.bracket_exchIs {α : Type} [Lean.Grind.CommRing α] (p q : Obelisk.ExteriorField.Port α) :
  Obelisk.ExteriorField.bracket (Obelisk.Distinctions.exchIs p) (Obelisk.Distinctions.exchIs q) =
    -Obelisk.ExteriorField.bracket p q
-/
#guard_msgs in
#check Obelisk.Distinctions.bracket_exchIs

/--
info: 'Obelisk.Distinctions.bracket_exchBoth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Distinctions.bracket_exchBoth

/--
info: Obelisk.Distinctions.bracket_exchBoth {α : Type} [Lean.Grind.CommRing α] (p q : Obelisk.ExteriorField.Port α) :
  Obelisk.ExteriorField.bracket (Obelisk.Distinctions.exchBoth p) (Obelisk.Distinctions.exchBoth q) =
    -Obelisk.ExteriorField.bracket p q
-/
#guard_msgs in
#check Obelisk.Distinctions.bracket_exchBoth

/--
info: 'Obelisk.Distinctions.opp_coincide' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Distinctions.opp_coincide

/--
info: Obelisk.Distinctions.opp_coincide {α : Type} [Lean.Grind.CommRing α] (p : Obelisk.ExteriorField.Port α) :
  Obelisk.ExteriorField.Coincide (Obelisk.Distinctions.opp p) p
-/
#guard_msgs in
#check Obelisk.Distinctions.opp_coincide

/--
info: 'Obelisk.Distinctions.exch_anticommute' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Distinctions.exch_anticommute

/--
info: Obelisk.Distinctions.exch_anticommute {α : Type} [Lean.Grind.CommRing α] (p : Obelisk.ExteriorField.Port α) :
  Obelisk.Distinctions.exchIs (Obelisk.Distinctions.exchBoth p) =
    Obelisk.Distinctions.opp (Obelisk.Distinctions.exchBoth (Obelisk.Distinctions.exchIs p))
-/
#guard_msgs in
#check Obelisk.Distinctions.exch_anticommute

/--
info: 'Obelisk.Distinctions.quarter_twice' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Obelisk.Distinctions.quarter_twice

/--
info: Obelisk.Distinctions.quarter_twice {α : Type} [Lean.Grind.CommRing α] (p : Obelisk.ExteriorField.Port α) :
  Obelisk.Distinctions.quarter (Obelisk.Distinctions.quarter p) = Obelisk.Distinctions.opp p
-/
#guard_msgs in
#check Obelisk.Distinctions.quarter_twice

/--
info: def Obelisk.Distinctions.Harmonic : {α : Type} →
  [Lean.Grind.CommRing α] →
    Obelisk.ExteriorField.Port α →
      Obelisk.ExteriorField.Port α → Obelisk.ExteriorField.Port α → Obelisk.ExteriorField.Port α → Prop :=
fun {α : Type} [Lean.Grind.CommRing α] (p q r s : Obelisk.ExteriorField.Port α) =>
  Obelisk.ExteriorField.bracket p r * Obelisk.ExteriorField.bracket q s +
      Obelisk.ExteriorField.bracket p s * Obelisk.ExteriorField.bracket q r =
    0
-/
#guard_msgs in
#print Obelisk.Distinctions.Harmonic

/--
info: 'Obelisk.Distinctions.four_harmonic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Distinctions.four_harmonic

/--
info: Obelisk.Distinctions.four_harmonic {α : Type} [Lean.Grind.CommRing α] :
  Obelisk.Distinctions.Harmonic Obelisk.Distinctions.is Obelisk.Distinctions.isNot Obelisk.Distinctions.both
    Obelisk.Distinctions.neither
-/
#guard_msgs in
#check Obelisk.Distinctions.four_harmonic

/--
info: 'Obelisk.Distinctions.harmonic_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Distinctions.harmonic_iff

/--
info: Obelisk.Distinctions.harmonic_iff {α : Type} [Lean.Grind.CommRing α] (c : Obelisk.ExteriorField.Port α) :
  Obelisk.Distinctions.Harmonic Obelisk.Distinctions.is Obelisk.Distinctions.isNot Obelisk.Distinctions.both c ↔
    Obelisk.ExteriorField.Coincide c Obelisk.Distinctions.neither
-/
#guard_msgs in
#check Obelisk.Distinctions.harmonic_iff

/--
info: def Obelisk.Distinctions.isPair : {α : Type} → [Lean.Grind.CommRing α] → Obelisk.ExteriorField.Excitation α :=
fun {α : Type} [Lean.Grind.CommRing α] => { p := Obelisk.Distinctions.is, q := Obelisk.Distinctions.isNot }
-/
#guard_msgs in
#print Obelisk.Distinctions.isPair

/--
info: def Obelisk.Distinctions.bothPair : {α : Type} → [Lean.Grind.CommRing α] → Obelisk.ExteriorField.Excitation α :=
fun {α : Type} [Lean.Grind.CommRing α] => { p := Obelisk.Distinctions.both, q := Obelisk.Distinctions.neither }
-/
#guard_msgs in
#print Obelisk.Distinctions.bothPair

/--
info: 'Obelisk.Distinctions.form_isPair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Distinctions.form_isPair

/--
info: Obelisk.Distinctions.form_isPair {α : Type} [Lean.Grind.CommRing α] (w : Obelisk.ExteriorField.Port α) :
  Obelisk.ExteriorField.form Obelisk.Distinctions.isPair w = -(w.u * w.v)
-/
#guard_msgs in
#check Obelisk.Distinctions.form_isPair

/--
info: 'Obelisk.Distinctions.form_bothPair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Distinctions.form_bothPair

/--
info: Obelisk.Distinctions.form_bothPair {α : Type} [Lean.Grind.CommRing α] (w : Obelisk.ExteriorField.Port α) :
  Obelisk.ExteriorField.form Obelisk.Distinctions.bothPair w = w.v * w.v - w.u * w.u
-/
#guard_msgs in
#check Obelisk.Distinctions.form_bothPair

/--
info: def Obelisk.Distinctions.unit : {α : Type} → [Lean.Grind.CommRing α] → Obelisk.ExteriorField.Port α → α :=
fun {α : Type} [Lean.Grind.CommRing α] (w : Obelisk.ExteriorField.Port α) =>
  Obelisk.ExteriorField.bracket Obelisk.Distinctions.is w * Obelisk.ExteriorField.bracket Obelisk.Distinctions.is w +
    Obelisk.ExteriorField.bracket Obelisk.Distinctions.isNot w *
      Obelisk.ExteriorField.bracket Obelisk.Distinctions.isNot w
-/
#guard_msgs in
#print Obelisk.Distinctions.unit

/--
info: 'Obelisk.Distinctions.unit_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Distinctions.unit_eq

/--
info: Obelisk.Distinctions.unit_eq {α : Type} [Lean.Grind.CommRing α] (w : Obelisk.ExteriorField.Port α) :
  Obelisk.Distinctions.unit w = w.u * w.u + w.v * w.v
-/
#guard_msgs in
#check Obelisk.Distinctions.unit_eq

/--
info: 'Obelisk.Distinctions.unit_from_both' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Distinctions.unit_from_both

/--
info: Obelisk.Distinctions.unit_from_both {α : Type} [Lean.Grind.CommRing α] (w : Obelisk.ExteriorField.Port α) :
  Obelisk.ExteriorField.bracket Obelisk.Distinctions.both w *
        Obelisk.ExteriorField.bracket Obelisk.Distinctions.both w +
      Obelisk.ExteriorField.bracket Obelisk.Distinctions.neither w *
        Obelisk.ExteriorField.bracket Obelisk.Distinctions.neither w =
    2 * Obelisk.Distinctions.unit w
-/
#guard_msgs in
#check Obelisk.Distinctions.unit_from_both

/--
info: def Obelisk.Distinctions.depth : {α : Type} → [Lean.Grind.CommRing α] → Obelisk.ExteriorField.Excitation α → α :=
fun {α : Type} [Lean.Grind.CommRing α] (E : Obelisk.ExteriorField.Excitation α) =>
  Obelisk.ExteriorField.a E + Obelisk.ExteriorField.c E
-/
#guard_msgs in
#print Obelisk.Distinctions.depth

/--
info: def Obelisk.Distinctions.radiusSq : {α : Type} → [Lean.Grind.CommRing α] → Obelisk.ExteriorField.Excitation α → α :=
fun {α : Type} [Lean.Grind.CommRing α] (E : Obelisk.ExteriorField.Excitation α) =>
  (Obelisk.ExteriorField.a E - Obelisk.ExteriorField.c E) * (Obelisk.ExteriorField.a E - Obelisk.ExteriorField.c E) +
    Obelisk.ExteriorField.h E * Obelisk.ExteriorField.h E
-/
#guard_msgs in
#print Obelisk.Distinctions.radiusSq

/--
info: 'Obelisk.Distinctions.depth_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Distinctions.depth_eq

/--
info: Obelisk.Distinctions.depth_eq {α : Type} [Lean.Grind.CommRing α] (E : Obelisk.ExteriorField.Excitation α) :
  Obelisk.Distinctions.depth E =
    Obelisk.ExteriorField.bracket Obelisk.Distinctions.is E.p *
        Obelisk.ExteriorField.bracket Obelisk.Distinctions.is E.q +
      Obelisk.ExteriorField.bracket Obelisk.Distinctions.isNot E.p *
        Obelisk.ExteriorField.bracket Obelisk.Distinctions.isNot E.q
-/
#guard_msgs in
#check Obelisk.Distinctions.depth_eq

/--
info: 'Obelisk.Distinctions.norm_eq_depth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Distinctions.norm_eq_depth

/--
info: Obelisk.Distinctions.norm_eq_depth {α : Type} [Lean.Grind.CommRing α] (E : Obelisk.ExteriorField.Excitation α) :
  Obelisk.ExteriorField.norm E =
    Obelisk.Distinctions.depth E * Obelisk.Distinctions.depth E - Obelisk.Distinctions.radiusSq E
-/
#guard_msgs in
#check Obelisk.Distinctions.norm_eq_depth

/--
info: 'Obelisk.Distinctions.fourth_forced' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Distinctions.fourth_forced

/--
info: Obelisk.Distinctions.fourth_forced {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (k : α) (c : Obelisk.ExteriorField.Port α)
  (hc : Obelisk.ExteriorField.IsDirection c) (sendsBoth : Obelisk.ExteriorField.Coincide { u := 1, v := k } c)
  (sendsBack : Obelisk.ExteriorField.Coincide { u := c.u, v := k * c.v } Obelisk.Distinctions.both) :
  Obelisk.ExteriorField.Coincide c Obelisk.Distinctions.both ∨
    Obelisk.ExteriorField.Coincide c Obelisk.Distinctions.neither
-/
#guard_msgs in
#check Obelisk.Distinctions.fourth_forced

/--
info: 'Obelisk.Distinctions.unit_has_no_port' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Distinctions.unit_has_no_port

/--
info: Obelisk.Distinctions.unit_has_no_port {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (w : Obelisk.ExteriorField.Port α)
  (hw : Obelisk.ExteriorField.IsDirection w) : Obelisk.Distinctions.unit w ≠ 0
-/
#guard_msgs in
#check Obelisk.Distinctions.unit_has_no_port

/--
info: 'Obelisk.Distinctions.beyond_boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Distinctions.beyond_boundary

/--
info: Obelisk.Distinctions.beyond_boundary {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (E : Obelisk.ExteriorField.Excitation α) :
  Obelisk.Distinctions.depth E * Obelisk.Distinctions.depth E ≤ Obelisk.Distinctions.radiusSq E
-/
#guard_msgs in
#check Obelisk.Distinctions.beyond_boundary

/--
info: 'Obelisk.Distinctions.exteriorSite_of_excitation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Distinctions.exteriorSite_of_excitation

/--
info: Obelisk.Distinctions.exteriorSite_of_excitation {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] {Θ : Type} (E : Obelisk.ExteriorField.Excitation α)
  (P : Obelisk.Pt α Θ) (hD : 2 * (1 - P.h) = Obelisk.Distinctions.depth E)
  (hr : 4 * (P.r * P.r) = Obelisk.Distinctions.radiusSq E) (h0 : 0 ≤ P.h) (h1 : P.h < 1) (r0 : 0 ≤ P.r) :
  Obelisk.IsExteriorSite P
-/
#guard_msgs in
#check Obelisk.Distinctions.exteriorSite_of_excitation

/--
info: 'Obelisk.Distinctions.onInterface_iff_coincide' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Distinctions.onInterface_iff_coincide

/--
info: Obelisk.Distinctions.onInterface_iff_coincide {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] {Θ : Type} (E : Obelisk.ExteriorField.Excitation α)
  (P : Obelisk.Pt α Θ) (hD : 2 * (1 - P.h) = Obelisk.Distinctions.depth E)
  (hr : 4 * (P.r * P.r) = Obelisk.Distinctions.radiusSq E) (h0 : 0 ≤ P.h) (h1 : P.h < 1) (r0 : 0 ≤ P.r) :
  Obelisk.OnLateralInterface P ↔ Obelisk.ExteriorField.Coincide E.p E.q
-/
#guard_msgs in
#check Obelisk.Distinctions.onInterface_iff_coincide

/--
info: def Obelisk.Distinctions.sampleExcitation : Obelisk.ExteriorField.Excitation Rat :=
{ p := { u := 1 / 2, v := 1 / 4 }, q := { u := 1, v := 2 } }
-/
#guard_msgs in
#print Obelisk.Distinctions.sampleExcitation

/--
info: def Obelisk.Distinctions.samplePoint : Obelisk.Pt Rat Unit :=
{ r := 5 / 8, θ := (), h := 1 / 2 }
-/
#guard_msgs in
#print Obelisk.Distinctions.samplePoint

/--
info: 'Obelisk.Distinctions.sample_cell' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Distinctions.sample_cell

/--
info: Obelisk.Distinctions.sample_cell :
  2 * (1 - Obelisk.Distinctions.samplePoint.h) = Obelisk.Distinctions.depth Obelisk.Distinctions.sampleExcitation ∧
    4 * (Obelisk.Distinctions.samplePoint.r * Obelisk.Distinctions.samplePoint.r) =
        Obelisk.Distinctions.radiusSq Obelisk.Distinctions.sampleExcitation ∧
      Obelisk.IsCell Obelisk.Distinctions.samplePoint
-/
#guard_msgs in
#check Obelisk.Distinctions.sample_cell
