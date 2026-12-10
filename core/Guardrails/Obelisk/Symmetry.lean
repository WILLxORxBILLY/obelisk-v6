import Obelisk.Symmetry

/-! # Guard entries for `Obelisk.Symmetry`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## Symmetries of the primitives: any relabelling of θ, and the swap — `Obelisk/Symmetry.lean` -/

/--
info: def Obelisk.relabel : {α Θ : Type} → (Θ → Θ) → Obelisk.Pt α Θ → Obelisk.Pt α Θ :=
fun {α Θ : Type} (g : Θ → Θ) (p : Obelisk.Pt α Θ) => { r := p.r, θ := g p.θ, h := p.h }
-/
#guard_msgs in
#print Obelisk.relabel

/--
info: 'Obelisk.relabel_id' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.relabel_id

/--
info: Obelisk.relabel_id {α Θ : Type} (p : Obelisk.Pt α Θ) : Obelisk.relabel id p = p
-/
#guard_msgs in
#check Obelisk.relabel_id

/--
info: 'Obelisk.relabel_comp' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.relabel_comp

/--
info: Obelisk.relabel_comp {α Θ : Type} (g g' : Θ → Θ) (p : Obelisk.Pt α Θ) :
  Obelisk.relabel g (Obelisk.relabel g' p) = Obelisk.relabel (g ∘ g') p
-/
#guard_msgs in
#check Obelisk.relabel_comp

/--
info: 'Obelisk.relabel_inCone' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.relabel_inCone

/--
info: Obelisk.relabel_inCone {α Θ : Type} [Lean.Grind.CommRing α] [LE α] (g : Θ → Θ) (p : Obelisk.Pt α Θ) :
  Obelisk.InCone (Obelisk.relabel g p) ↔ Obelisk.InCone p
-/
#guard_msgs in
#check Obelisk.relabel_inCone

/--
info: 'Obelisk.relabel_inInterior' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.relabel_inInterior

/--
info: Obelisk.relabel_inInterior {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] (g : Θ → Θ) (p : Obelisk.Pt α Θ) :
  Obelisk.InInterior (Obelisk.relabel g p) ↔ Obelisk.InInterior p
-/
#guard_msgs in
#check Obelisk.relabel_inInterior

/--
info: 'Obelisk.relabel_onInterface' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.relabel_onInterface

/--
info: Obelisk.relabel_onInterface {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] (g : Θ → Θ) (p : Obelisk.Pt α Θ) :
  Obelisk.OnLateralInterface (Obelisk.relabel g p) ↔ Obelisk.OnLateralInterface p
-/
#guard_msgs in
#check Obelisk.relabel_onInterface

/--
info: 'Obelisk.relabel_isExteriorSite' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.relabel_isExteriorSite

/--
info: Obelisk.relabel_isExteriorSite {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] (g : Θ → Θ) (p : Obelisk.Pt α Θ) :
  Obelisk.IsExteriorSite (Obelisk.relabel g p) ↔ Obelisk.IsExteriorSite p
-/
#guard_msgs in
#check Obelisk.relabel_isExteriorSite

/--
info: 'Obelisk.relabel_radialSetpoint' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.relabel_radialSetpoint

/--
info: Obelisk.relabel_radialSetpoint {α Θ : Type} [Lean.Grind.CommRing α] (g : Θ → Θ) (p : Obelisk.Pt α Θ) :
  Obelisk.radialSetpoint (Obelisk.relabel g p) = Obelisk.relabel g (Obelisk.radialSetpoint p)
-/
#guard_msgs in
#check Obelisk.relabel_radialSetpoint

/--
info: 'Obelisk.relabel_verticalSetpoint' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.relabel_verticalSetpoint

/--
info: Obelisk.relabel_verticalSetpoint {α Θ : Type} [Lean.Grind.CommRing α] (g : Θ → Θ) (p : Obelisk.Pt α Θ) :
  Obelisk.verticalSetpoint (Obelisk.relabel g p) = Obelisk.relabel g (Obelisk.verticalSetpoint p)
-/
#guard_msgs in
#check Obelisk.relabel_verticalSetpoint

/--
info: 'Obelisk.relabel_isCell' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.relabel_isCell

/--
info: Obelisk.relabel_isCell {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] (g : Θ → Θ) (p : Obelisk.Pt α Θ) :
  Obelisk.IsCell (Obelisk.relabel g p) ↔ Obelisk.IsCell p
-/
#guard_msgs in
#check Obelisk.relabel_isCell

/--
info: 'Obelisk.relabel_apex' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.relabel_apex

/--
info: Obelisk.relabel_apex {α Θ : Type} [Lean.Grind.CommRing α] (g : Θ → Θ) (θ : Θ) :
  Obelisk.relabel g (Obelisk.apex θ) = Obelisk.apex (g θ)
-/
#guard_msgs in
#check Obelisk.relabel_apex

/--
info: 'Obelisk.swap_relabel' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.swap_relabel

/--
info: Obelisk.swap_relabel {α Θ : Type} [Lean.Grind.CommRing α] (g : Θ → Θ) (p : Obelisk.Pt α Θ) :
  Obelisk.swap (Obelisk.relabel g p) = Obelisk.relabel g (Obelisk.swap p)
-/
#guard_msgs in
#check Obelisk.swap_relabel
