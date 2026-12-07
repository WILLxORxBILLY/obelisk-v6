import Obelisk.Primitives
import Obelisk.Geometry
import Obelisk.ThreeOrders
import Obelisk.ImpliedBoundary
import Obelisk.Apex
import Obelisk.Symmetry
import Obelisk.DomainBoundary
import Obelisk.Contraction
import Obelisk.Pairs
import Obelisk.EndpointKernel
import Obelisk.BandInversion
import Obelisk.SwapFields
import Obelisk.SlopeFamily
import Obelisk.SlopeOne
import Obelisk.BaseNorm
import Obelisk.ScaleGauge
import Obelisk.Plaquette
import Obelisk.Readings.Distance
import Obelisk.Readings.Locality
import Obelisk.Readings.CellTouching
import Obelisk.Readings.ScaleCone
import Obelisk.Readings.CellPermanent
import Obelisk.Readings.CellRadical
import Obelisk.Readings.PermanentCone
import Obelisk.Readings.MatrixChart
import Obelisk.Readings.Block

/-! # Guardrails for the library `Obelisk`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## The locked primitives — `Obelisk/Primitives.lean` -/

/--
info: structure Obelisk.Pt (α Θ : Type) : Type
number of parameters: 2
fields:
  Obelisk.Pt.r : α
  Obelisk.Pt.θ : Θ
  Obelisk.Pt.h : α
constructor:
  Obelisk.Pt.mk {α Θ : Type} (r : α) (θ : Θ) (h : α) : Obelisk.Pt α Θ
-/
#guard_msgs in
#print Obelisk.Pt

/--
info: def Obelisk.apex : {α Θ : Type} → [Lean.Grind.CommRing α] → Θ → Obelisk.Pt α Θ :=
fun {α Θ : Type} [Lean.Grind.CommRing α] (θ : Θ) => { r := 0, θ := θ, h := 1 }
-/
#guard_msgs in
#print Obelisk.apex

/--
info: def Obelisk.InCone : {α Θ : Type} → [Lean.Grind.CommRing α] → [LE α] → Obelisk.Pt α Θ → Prop :=
fun {α Θ : Type} [Lean.Grind.CommRing α] [LE α] (p : Obelisk.Pt α Θ) => 0 ≤ p.h ∧ p.h ≤ 1 ∧ 0 ≤ p.r ∧ p.r ≤ 1 - p.h
-/
#guard_msgs in
#print Obelisk.InCone

/--
info: def Obelisk.InInterior : {α Θ : Type} → [Lean.Grind.CommRing α] → [LE α] → [LT α] → Obelisk.Pt α Θ → Prop :=
fun {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] (p : Obelisk.Pt α Θ) =>
  0 ≤ p.h ∧ p.h < 1 ∧ 0 ≤ p.r ∧ p.r < 1 - p.h
-/
#guard_msgs in
#print Obelisk.InInterior

/--
info: def Obelisk.InStrictInterior : {α Θ : Type} → [Lean.Grind.CommRing α] → [LE α] → [LT α] → Obelisk.Pt α Θ → Prop :=
fun {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] (p : Obelisk.Pt α Θ) =>
  0 ≤ p.h ∧ p.h < 1 ∧ 0 < p.r ∧ p.r < 1 - p.h
-/
#guard_msgs in
#print Obelisk.InStrictInterior

/--
info: def Obelisk.OnLateralInterface : {α Θ : Type} → [Lean.Grind.CommRing α] → [LE α] → [LT α] → Obelisk.Pt α Θ → Prop :=
fun {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] (p : Obelisk.Pt α Θ) => 0 ≤ p.h ∧ p.h < 1 ∧ p.r = 1 - p.h
-/
#guard_msgs in
#print Obelisk.OnLateralInterface

/--
info: def Obelisk.IsExteriorSite : {α Θ : Type} → [Lean.Grind.CommRing α] → [LE α] → [LT α] → Obelisk.Pt α Θ → Prop :=
fun {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] (p : Obelisk.Pt α Θ) => 0 ≤ p.h ∧ p.h < 1 ∧ 1 - p.h ≤ p.r
-/
#guard_msgs in
#print Obelisk.IsExteriorSite

/--
info: def Obelisk.radialSetpoint : {α Θ : Type} → [Lean.Grind.CommRing α] → Obelisk.Pt α Θ → Obelisk.Pt α Θ :=
fun {α Θ : Type} [Lean.Grind.CommRing α] (p : Obelisk.Pt α Θ) => { r := 1 - p.h, θ := p.θ, h := p.h }
-/
#guard_msgs in
#print Obelisk.radialSetpoint

/--
info: def Obelisk.verticalSetpoint : {α Θ : Type} → [Lean.Grind.CommRing α] → Obelisk.Pt α Θ → Obelisk.Pt α Θ :=
fun {α Θ : Type} [Lean.Grind.CommRing α] (p : Obelisk.Pt α Θ) => { r := p.r, θ := p.θ, h := 1 - p.r }
-/
#guard_msgs in
#print Obelisk.verticalSetpoint

/--
info: def Obelisk.TwoSetpointAdmissible : {α Θ : Type} → [Lean.Grind.CommRing α] → [LE α] → Obelisk.Pt α Θ → Prop :=
fun {α Θ : Type} [Lean.Grind.CommRing α] [LE α] (p : Obelisk.Pt α Θ) =>
  Obelisk.InCone (Obelisk.radialSetpoint p) ∧ Obelisk.InCone (Obelisk.verticalSetpoint p)
-/
#guard_msgs in
#print Obelisk.TwoSetpointAdmissible

/--
info: def Obelisk.IsCell : {α Θ : Type} → [Lean.Grind.CommRing α] → [LE α] → [LT α] → Obelisk.Pt α Θ → Prop :=
fun {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] (p : Obelisk.Pt α Θ) =>
  Obelisk.IsExteriorSite p ∧ Obelisk.TwoSetpointAdmissible p
-/
#guard_msgs in
#print Obelisk.IsCell

/--
info: def Obelisk.sampleCell : Obelisk.Pt Rat Unit :=
{ r := 3 / 4, θ := (), h := 1 / 2 }
-/
#guard_msgs in
#print Obelisk.sampleCell

/--
info: def Obelisk.sampleInterfacePt : Obelisk.Pt Rat Unit :=
{ r := 1 / 2, θ := (), h := 1 / 2 }
-/
#guard_msgs in
#print Obelisk.sampleInterfacePt

/--
info: def Obelisk.sampleInteriorPt : Obelisk.Pt Rat Unit :=
{ r := 1 / 2, θ := (), h := 1 / 4 }
-/
#guard_msgs in
#print Obelisk.sampleInteriorPt

/--
info: 'Obelisk.isCell_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.isCell_nonempty

/--
info: Obelisk.isCell_nonempty : ∃ (p : Obelisk.Pt Rat Unit), Obelisk.IsCell p
-/
#guard_msgs in
#check Obelisk.isCell_nonempty

/--
info: 'Obelisk.lateralInterface_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.lateralInterface_nonempty

/--
info: Obelisk.lateralInterface_nonempty : ∃ (p : Obelisk.Pt Rat Unit), Obelisk.OnLateralInterface p
-/
#guard_msgs in
#check Obelisk.lateralInterface_nonempty

/--
info: 'Obelisk.strictInterior_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.strictInterior_nonempty

/--
info: Obelisk.strictInterior_nonempty : ∃ (p : Obelisk.Pt Rat Unit), Obelisk.InStrictInterior p
-/
#guard_msgs in
#check Obelisk.strictInterior_nonempty

/-! ## Geometry derived from the primitives — `Obelisk/Geometry.lean` -/

/--
info: def Obelisk.InCellDomain : {α Θ : Type} → [Lean.Grind.CommRing α] → [LE α] → [LT α] → Obelisk.Pt α Θ → Prop :=
fun {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] (p : Obelisk.Pt α Θ) =>
  0 ≤ p.h ∧ p.h < 1 ∧ 1 - p.h ≤ p.r ∧ p.r ≤ 1
-/
#guard_msgs in
#print Obelisk.InCellDomain

/--
info: def Obelisk.InStrictExterior : {α Θ : Type} → [Lean.Grind.CommRing α] → [LE α] → [LT α] → Obelisk.Pt α Θ → Prop :=
fun {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] (p : Obelisk.Pt α Θ) =>
  0 ≤ p.h ∧ p.h < 1 ∧ 1 - p.h < p.r ∧ p.r ≤ 1
-/
#guard_msgs in
#print Obelisk.InStrictExterior

/--
info: def Obelisk.swap : {α Θ : Type} → [Lean.Grind.CommRing α] → Obelisk.Pt α Θ → Obelisk.Pt α Θ :=
fun {α Θ : Type} [Lean.Grind.CommRing α] (p : Obelisk.Pt α Θ) => { r := 1 - p.h, θ := p.θ, h := 1 - p.r }
-/
#guard_msgs in
#print Obelisk.swap

/--
info: def Obelisk.departure : {α Θ : Type} → [Lean.Grind.CommRing α] → Obelisk.Pt α Θ → α :=
fun {α Θ : Type} [Lean.Grind.CommRing α] (p : Obelisk.Pt α Θ) => p.r + p.h - 1
-/
#guard_msgs in
#print Obelisk.departure

/--
info: def Obelisk.radialArm : {α Θ : Type} → [Lean.Grind.CommRing α] → Obelisk.Pt α Θ → α :=
fun {α Θ : Type} [Lean.Grind.CommRing α] (p : Obelisk.Pt α Θ) => p.r - (Obelisk.radialSetpoint p).r
-/
#guard_msgs in
#print Obelisk.radialArm

/--
info: def Obelisk.verticalArm : {α Θ : Type} → [Lean.Grind.CommRing α] → Obelisk.Pt α Θ → α :=
fun {α Θ : Type} [Lean.Grind.CommRing α] (p : Obelisk.Pt α Θ) => p.h - (Obelisk.verticalSetpoint p).h
-/
#guard_msgs in
#print Obelisk.verticalArm

/--
info: 'Obelisk.radialArm_eq_departure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.radialArm_eq_departure

/--
info: Obelisk.radialArm_eq_departure {α Θ : Type} [Lean.Grind.CommRing α] (p : Obelisk.Pt α Θ) :
  Obelisk.radialArm p = Obelisk.departure p
-/
#guard_msgs in
#check Obelisk.radialArm_eq_departure

/--
info: 'Obelisk.verticalArm_eq_departure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.verticalArm_eq_departure

/--
info: Obelisk.verticalArm_eq_departure {α Θ : Type} [Lean.Grind.CommRing α] (p : Obelisk.Pt α Θ) :
  Obelisk.verticalArm p = Obelisk.departure p
-/
#guard_msgs in
#check Obelisk.verticalArm_eq_departure

/--
info: 'Obelisk.arms_equal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.arms_equal

/--
info: Obelisk.arms_equal {α Θ : Type} [Lean.Grind.CommRing α] (p : Obelisk.Pt α Θ) :
  Obelisk.radialArm p = Obelisk.verticalArm p
-/
#guard_msgs in
#check Obelisk.arms_equal

/--
info: 'Obelisk.departure_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.departure_eq_zero_iff

/--
info: Obelisk.departure_eq_zero_iff {α Θ : Type} [Lean.Grind.CommRing α] (p : Obelisk.Pt α Θ) :
  Obelisk.departure p = 0 ↔ p.r = 1 - p.h
-/
#guard_msgs in
#check Obelisk.departure_eq_zero_iff

/--
info: 'Obelisk.swap_involutive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.swap_involutive

/--
info: Obelisk.swap_involutive {α Θ : Type} [Lean.Grind.CommRing α] (p : Obelisk.Pt α Θ) : Obelisk.swap (Obelisk.swap p) = p
-/
#guard_msgs in
#check Obelisk.swap_involutive

/--
info: 'Obelisk.swap_departure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.swap_departure

/--
info: Obelisk.swap_departure {α Θ : Type} [Lean.Grind.CommRing α] (p : Obelisk.Pt α Θ) :
  Obelisk.departure (Obelisk.swap p) = -Obelisk.departure p
-/
#guard_msgs in
#check Obelisk.swap_departure

/--
info: 'Obelisk.meridian_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.meridian_square

/--
info: Obelisk.meridian_square {α Θ : Type} [Lean.Grind.CommRing α] (p : Obelisk.Pt α Θ) :
  Obelisk.radialSetpoint (Obelisk.swap p) = Obelisk.verticalSetpoint p ∧
    Obelisk.verticalSetpoint (Obelisk.swap p) = Obelisk.radialSetpoint p ∧
      (Obelisk.swap p).r = (Obelisk.radialSetpoint p).r ∧
        (Obelisk.swap p).h = (Obelisk.verticalSetpoint p).h ∧
          (Obelisk.radialSetpoint p).r - (Obelisk.swap p).r = 0 ∧
            (Obelisk.radialSetpoint p).h - (Obelisk.swap p).h = Obelisk.departure p ∧
              (Obelisk.verticalSetpoint p).r - (Obelisk.swap p).r = Obelisk.departure p ∧
                (Obelisk.verticalSetpoint p).h - (Obelisk.swap p).h = 0
-/
#guard_msgs in
#check Obelisk.meridian_square

/--
info: 'Obelisk.verticalSetpoint_valid_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.verticalSetpoint_valid_iff

/--
info: Obelisk.verticalSetpoint_valid_iff {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p : Obelisk.Pt α Θ) :
  Obelisk.InCone (Obelisk.verticalSetpoint p) ↔ 0 ≤ p.r ∧ p.r ≤ 1
-/
#guard_msgs in
#check Obelisk.verticalSetpoint_valid_iff

/--
info: 'Obelisk.isCell_iff_inCellDomain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.isCell_iff_inCellDomain

/--
info: Obelisk.isCell_iff_inCellDomain {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p : Obelisk.Pt α Θ) : Obelisk.IsCell p ↔ Obelisk.InCellDomain p
-/
#guard_msgs in
#check Obelisk.isCell_iff_inCellDomain

/--
info: 'Obelisk.departure_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.departure_bounds

/--
info: Obelisk.departure_bounds {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
  [Lean.Grind.OrderedRing α] (p : Obelisk.Pt α Θ) (hp : Obelisk.IsCell p) :
  0 ≤ Obelisk.departure p ∧ Obelisk.departure p ≤ p.h
-/
#guard_msgs in
#check Obelisk.departure_bounds

/--
info: 'Obelisk.inCellDomain_iff_split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.inCellDomain_iff_split

/--
info: Obelisk.inCellDomain_iff_split {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p : Obelisk.Pt α Θ) :
  Obelisk.InCellDomain p ↔ Obelisk.OnLateralInterface p ∨ Obelisk.InStrictExterior p
-/
#guard_msgs in
#check Obelisk.inCellDomain_iff_split

/--
info: 'Obelisk.swap_exchanges_strict_domains' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.swap_exchanges_strict_domains

/--
info: Obelisk.swap_exchanges_strict_domains {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p : Obelisk.Pt α Θ) :
  (Obelisk.OnLateralInterface p → Obelisk.swap p = p) ∧
    (Obelisk.InStrictExterior p ↔ Obelisk.InStrictInterior (Obelisk.swap p)) ∧
      (Obelisk.InStrictInterior p ↔ Obelisk.InStrictExterior (Obelisk.swap p))
-/
#guard_msgs in
#check Obelisk.swap_exchanges_strict_domains

/--
info: 'Obelisk.strict_exterior_order' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.strict_exterior_order

/--
info: Obelisk.strict_exterior_order {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p : Obelisk.Pt α Θ) (hp : Obelisk.InStrictExterior p) :
  0 < 1 - p.h ∧ 1 - p.h < p.r
-/
#guard_msgs in
#check Obelisk.strict_exterior_order

/--
info: 'Obelisk.strictExterior_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.strictExterior_nonempty

/--
info: Obelisk.strictExterior_nonempty : ∃ (p : Obelisk.Pt Rat Unit), Obelisk.InStrictExterior p
-/
#guard_msgs in
#check Obelisk.strictExterior_nonempty

/--
info: 'Obelisk.cell_off_axis' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.cell_off_axis

/--
info: Obelisk.cell_off_axis {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
  [Lean.Grind.OrderedRing α] (p : Obelisk.Pt α Θ) (hp : Obelisk.IsCell p) : 0 < 1 - p.h ∧ 1 - p.h ≤ p.r ∧ 0 < p.r
-/
#guard_msgs in
#check Obelisk.cell_off_axis

/--
info: 'Obelisk.apex_in_cone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.apex_in_cone

/--
info: Obelisk.apex_in_cone {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
  [Lean.Grind.OrderedRing α] (θ : Θ) : Obelisk.InCone (Obelisk.apex θ)
-/
#guard_msgs in
#check Obelisk.apex_in_cone

/--
info: 'Obelisk.interior_domain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.interior_domain

/--
info: Obelisk.interior_domain {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
  [Lean.Grind.OrderedRing α] (p : Obelisk.Pt α Θ) :
  (Obelisk.InStrictInterior p → Obelisk.InInterior p) ∧
    (Obelisk.InInterior p → Obelisk.InCone p) ∧ (Obelisk.InInterior p → ¬Obelisk.IsExteriorSite p)
-/
#guard_msgs in
#check Obelisk.interior_domain

/--
info: 'Obelisk.axis_in_interior' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.axis_in_interior

/--
info: Obelisk.axis_in_interior {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
  [Lean.Grind.OrderedRing α] (θ : Θ) (h : α) (h0 : 0 ≤ h) (h1 : h < 1) : Obelisk.InInterior { r := 0, θ := θ, h := h }
-/
#guard_msgs in
#check Obelisk.axis_in_interior

/--
info: 'Obelisk.apex_in_neither_domain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.apex_in_neither_domain

/--
info: Obelisk.apex_in_neither_domain {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (θ : Θ) :
  ¬Obelisk.InInterior (Obelisk.apex θ) ∧ ¬Obelisk.IsExteriorSite (Obelisk.apex θ)
-/
#guard_msgs in
#check Obelisk.apex_in_neither_domain

/--
info: 'Obelisk.departure_after_moves' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.departure_after_moves

/--
info: Obelisk.departure_after_moves {α Θ : Type} [Lean.Grind.CommRing α] (p : Obelisk.Pt α Θ) (a b : α) :
  Obelisk.departure { r := p.r - b, θ := p.θ, h := p.h - a } = Obelisk.departure p - (a + b)
-/
#guard_msgs in
#check Obelisk.departure_after_moves

/--
info: 'Obelisk.reaches_surface_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.reaches_surface_iff

/--
info: Obelisk.reaches_surface_iff {α Θ : Type} [Lean.Grind.CommRing α] (p : Obelisk.Pt α Θ) (a b : α) :
  Obelisk.departure { r := p.r - b, θ := p.θ, h := p.h - a } = 0 ↔ a + b = Obelisk.departure p
-/
#guard_msgs in
#check Obelisk.reaches_surface_iff

/-! ## The two fields and the boundary as three orders of two setpoints — `Obelisk/ThreeOrders.lean` -/

/--
info: def Obelisk.ThreeOrders.x : {α Θ : Type} → [Lean.Grind.CommRing α] → Obelisk.Pt α Θ → α :=
fun {α Θ : Type} [Lean.Grind.CommRing α] (p : Obelisk.Pt α Θ) => (Obelisk.radialSetpoint p).r
-/
#guard_msgs in
#print Obelisk.ThreeOrders.x

/--
info: def Obelisk.ThreeOrders.y : {α Θ : Type} → [Lean.Grind.CommRing α] → Obelisk.Pt α Θ → α :=
fun {α Θ : Type} [Lean.Grind.CommRing α] (p : Obelisk.Pt α Θ) => (Obelisk.verticalSetpoint p).r
-/
#guard_msgs in
#print Obelisk.ThreeOrders.y

/--
info: 'Obelisk.ThreeOrders.x_eq' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.ThreeOrders.x_eq

/--
info: Obelisk.ThreeOrders.x_eq {α Θ : Type} [Lean.Grind.CommRing α] (p : Obelisk.Pt α Θ) : Obelisk.ThreeOrders.x p = 1 - p.h
-/
#guard_msgs in
#check Obelisk.ThreeOrders.x_eq

/--
info: 'Obelisk.ThreeOrders.y_eq' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.ThreeOrders.y_eq

/--
info: Obelisk.ThreeOrders.y_eq {α Θ : Type} [Lean.Grind.CommRing α] (p : Obelisk.Pt α Θ) : Obelisk.ThreeOrders.y p = p.r
-/
#guard_msgs in
#check Obelisk.ThreeOrders.y_eq

/--
info: 'Obelisk.ThreeOrders.cell_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.ThreeOrders.cell_iff

/--
info: Obelisk.ThreeOrders.cell_iff {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p : Obelisk.Pt α Θ) :
  Obelisk.IsCell p ↔
    0 < Obelisk.ThreeOrders.x p ∧ Obelisk.ThreeOrders.x p ≤ Obelisk.ThreeOrders.y p ∧ Obelisk.ThreeOrders.y p ≤ 1
-/
#guard_msgs in
#check Obelisk.ThreeOrders.cell_iff

/--
info: 'Obelisk.ThreeOrders.interface_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.ThreeOrders.interface_iff

/--
info: Obelisk.ThreeOrders.interface_iff {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p : Obelisk.Pt α Θ) :
  Obelisk.OnLateralInterface p ↔
    0 < Obelisk.ThreeOrders.x p ∧ Obelisk.ThreeOrders.x p = Obelisk.ThreeOrders.y p ∧ Obelisk.ThreeOrders.x p ≤ 1
-/
#guard_msgs in
#check Obelisk.ThreeOrders.interface_iff

/--
info: 'Obelisk.ThreeOrders.interior_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.ThreeOrders.interior_iff

/--
info: Obelisk.ThreeOrders.interior_iff {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p : Obelisk.Pt α Θ) :
  Obelisk.InInterior p ↔
    0 ≤ Obelisk.ThreeOrders.y p ∧ Obelisk.ThreeOrders.y p < Obelisk.ThreeOrders.x p ∧ Obelisk.ThreeOrders.x p ≤ 1
-/
#guard_msgs in
#check Obelisk.ThreeOrders.interior_iff

/-! ## The implied boundary: the cylinder r = 1 — `Obelisk/ImpliedBoundary.lean` -/

/--
info: 'Obelisk.ImpliedBoundary.radialSetpoint_inCone_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.ImpliedBoundary.radialSetpoint_inCone_iff

/--
info: Obelisk.ImpliedBoundary.radialSetpoint_inCone_iff {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p : Obelisk.Pt α Θ) :
  Obelisk.InCone (Obelisk.radialSetpoint p) ↔ 0 ≤ p.h ∧ p.h ≤ 1
-/
#guard_msgs in
#check Obelisk.ImpliedBoundary.radialSetpoint_inCone_iff

/--
info: 'Obelisk.ImpliedBoundary.verticalSetpoint_inCone_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.ImpliedBoundary.verticalSetpoint_inCone_iff

/--
info: Obelisk.ImpliedBoundary.verticalSetpoint_inCone_iff {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p : Obelisk.Pt α Θ) :
  Obelisk.InCone (Obelisk.verticalSetpoint p) ↔ 0 ≤ p.r ∧ p.r ≤ 1
-/
#guard_msgs in
#check Obelisk.ImpliedBoundary.verticalSetpoint_inCone_iff

/--
info: 'Obelisk.ImpliedBoundary.cell_r_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.ImpliedBoundary.cell_r_le_one

/--
info: Obelisk.ImpliedBoundary.cell_r_le_one {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p : Obelisk.Pt α Θ) (hp : Obelisk.IsCell p) : p.r ≤ 1
-/
#guard_msgs in
#check Obelisk.ImpliedBoundary.cell_r_le_one

/--
info: 'Obelisk.ImpliedBoundary.no_cell_beyond' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.ImpliedBoundary.no_cell_beyond

/--
info: Obelisk.ImpliedBoundary.no_cell_beyond {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p : Obelisk.Pt α Θ) (hr : 1 < p.r) : ¬Obelisk.IsCell p
-/
#guard_msgs in
#check Obelisk.ImpliedBoundary.no_cell_beyond

/--
info: 'Obelisk.ImpliedBoundary.cylinder_is_cells' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.ImpliedBoundary.cylinder_is_cells

/--
info: Obelisk.ImpliedBoundary.cylinder_is_cells {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (θ : Θ) (h : α) :
  Obelisk.IsCell { r := 1, θ := θ, h := h } ↔ 0 ≤ h ∧ h < 1
-/
#guard_msgs in
#check Obelisk.ImpliedBoundary.cylinder_is_cells

/-! ## A is the one point of the cone in neither field — `Obelisk/Apex.lean` -/

/--
info: 'Obelisk.cone_outside_fields_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.cone_outside_fields_iff

/--
info: Obelisk.cone_outside_fields_iff {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p : Obelisk.Pt α Θ) :
  Obelisk.InCone p ∧ ¬Obelisk.InInterior p ∧ ¬Obelisk.IsExteriorSite p ↔ p.r = 0 ∧ p.h = 1
-/
#guard_msgs in
#check Obelisk.cone_outside_fields_iff

/--
info: 'Obelisk.cone_outside_fields_eq_apex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.cone_outside_fields_eq_apex

/--
info: Obelisk.cone_outside_fields_eq_apex {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p : Obelisk.Pt α Θ)
  (h : Obelisk.InCone p ∧ ¬Obelisk.InInterior p ∧ ¬Obelisk.IsExteriorSite p) : p = Obelisk.apex p.θ
-/
#guard_msgs in
#check Obelisk.cone_outside_fields_eq_apex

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

/-! ## The two domains and their boundary — `Obelisk/DomainBoundary.lean` -/

/--
info: def Obelisk.InGamma : {α Θ : Type} → [Lean.Grind.CommRing α] → [LE α] → Obelisk.Pt α Θ → Prop :=
fun {α Θ : Type} [Lean.Grind.CommRing α] [LE α] (p : Obelisk.Pt α Θ) => p.r = 1 - p.h ∧ 0 ≤ p.h ∧ p.h ≤ 1
-/
#guard_msgs in
#print Obelisk.InGamma

/--
info: 'Obelisk.inCone_iff_interior_or_gamma' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.inCone_iff_interior_or_gamma

/--
info: Obelisk.inCone_iff_interior_or_gamma {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p : Obelisk.Pt α Θ) :
  Obelisk.InCone p ↔ Obelisk.InInterior p ∨ Obelisk.InGamma p
-/
#guard_msgs in
#check Obelisk.inCone_iff_interior_or_gamma

/--
info: 'Obelisk.interior_gamma_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.interior_gamma_disjoint

/--
info: Obelisk.interior_gamma_disjoint {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p : Obelisk.Pt α Θ) : ¬(Obelisk.InInterior p ∧ Obelisk.InGamma p)
-/
#guard_msgs in
#check Obelisk.interior_gamma_disjoint

/--
info: 'Obelisk.interior_cellDomain_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.interior_cellDomain_disjoint

/--
info: Obelisk.interior_cellDomain_disjoint {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p : Obelisk.Pt α Θ) :
  ¬(Obelisk.InInterior p ∧ Obelisk.InCellDomain p)
-/
#guard_msgs in
#check Obelisk.interior_cellDomain_disjoint

/--
info: 'Obelisk.cellDomain_inter_cone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.cellDomain_inter_cone

/--
info: Obelisk.cellDomain_inter_cone {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p : Obelisk.Pt α Θ) :
  Obelisk.InCellDomain p ∧ Obelisk.InCone p ↔ Obelisk.OnLateralInterface p
-/
#guard_msgs in
#check Obelisk.cellDomain_inter_cone

/--
info: 'Obelisk.inGamma0_iff_cell_departure_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.inGamma0_iff_cell_departure_zero

/--
info: Obelisk.inGamma0_iff_cell_departure_zero {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p : Obelisk.Pt α Θ) :
  Obelisk.OnLateralInterface p ↔ Obelisk.InCellDomain p ∧ Obelisk.departure p = 0
-/
#guard_msgs in
#check Obelisk.inGamma0_iff_cell_departure_zero

/--
info: 'Obelisk.interior_points_near_gamma0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.interior_points_near_gamma0

/--
info: Obelisk.interior_points_near_gamma0 {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p : Obelisk.Pt α Θ) (hp : Obelisk.OnLateralInterface p) (ε : α)
  (h0 : 0 < ε) (h1 : ε ≤ p.r) : Obelisk.InInterior { r := p.r - ε, θ := p.θ, h := p.h }
-/
#guard_msgs in
#check Obelisk.interior_points_near_gamma0

/--
info: 'Obelisk.apex_on_gamma_in_neither_domain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.apex_on_gamma_in_neither_domain

/--
info: Obelisk.apex_on_gamma_in_neither_domain {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p : Obelisk.Pt α Θ) (hp : p.r = 0 ∧ p.h = 1) :
  Obelisk.InGamma p ∧ ¬Obelisk.InInterior p ∧ ¬Obelisk.InCellDomain p
-/
#guard_msgs in
#check Obelisk.apex_on_gamma_in_neither_domain

/--
info: 'Obelisk.interior_points_near_apex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.interior_points_near_apex

/--
info: Obelisk.interior_points_near_apex {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (θ : Θ) (ε : α) (h0 : 0 < ε) (h1 : ε ≤ 1) :
  Obelisk.InInterior { r := 0, θ := θ, h := 1 - ε }
-/
#guard_msgs in
#check Obelisk.interior_points_near_apex

/--
info: 'Obelisk.cells_near_apex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.cells_near_apex

/--
info: Obelisk.cells_near_apex {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
  [Lean.Grind.OrderedRing α] (θ : Θ) (ε : α) (h0 : 0 < ε) (h1 : ε ≤ 1) :
  Obelisk.InCellDomain { r := ε, θ := θ, h := 1 - ε }
-/
#guard_msgs in
#check Obelisk.cells_near_apex

/--
info: 'Obelisk.no_interior_point_near_cell_off_gamma' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.no_interior_point_near_cell_off_gamma

/--
info: Obelisk.no_interior_point_near_cell_off_gamma {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p q : Obelisk.Pt α Θ) (e₁ e₂ : α) (hr : p.r - e₁ < q.r)
  (hh : p.h - e₂ < q.h) (he : e₁ + e₂ ≤ Obelisk.departure p) : ¬Obelisk.InInterior q
-/
#guard_msgs in
#check Obelisk.no_interior_point_near_cell_off_gamma

/--
info: 'Obelisk.no_cell_near_interior_point' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.no_cell_near_interior_point

/--
info: Obelisk.no_cell_near_interior_point {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p q : Obelisk.Pt α Θ) (e₁ e₂ : α) (hr : q.r < p.r + e₁)
  (hh : q.h < p.h + e₂) (he : e₁ + e₂ ≤ 1 - p.h - p.r) : ¬Obelisk.InCellDomain q
-/
#guard_msgs in
#check Obelisk.no_cell_near_interior_point

/--
info: 'Obelisk.separation_margins_positive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.separation_margins_positive

/--
info: Obelisk.separation_margins_positive {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p : Obelisk.Pt α Θ) :
  (Obelisk.InCellDomain p ∧ ¬Obelisk.OnLateralInterface p → 0 < Obelisk.departure p) ∧
    (Obelisk.InInterior p → 0 < 1 - p.h - p.r)
-/
#guard_msgs in
#check Obelisk.separation_margins_positive

/--
info: 'Obelisk.swap_centerline_leaves_domains' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.swap_centerline_leaves_domains

/--
info: Obelisk.swap_centerline_leaves_domains {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p : Obelisk.Pt α Θ) (hr : p.r = 0) (h1 : p.h < 1) :
  0 < (Obelisk.swap p).r ∧
    (Obelisk.swap p).h = 1 ∧ ¬Obelisk.InCellDomain (Obelisk.swap p) ∧ ¬Obelisk.InInterior (Obelisk.swap p)
-/
#guard_msgs in
#check Obelisk.swap_centerline_leaves_domains

/--
info: 'Obelisk.centerline_in_no_domain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.centerline_in_no_domain

/--
info: Obelisk.centerline_in_no_domain {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p : Obelisk.Pt α Θ) (hr : p.r = 0) (h1 : p.h < 1) :
  ¬Obelisk.InStrictExterior p ∧ ¬Obelisk.InStrictInterior p ∧ ¬Obelisk.OnLateralInterface p
-/
#guard_msgs in
#check Obelisk.centerline_in_no_domain

/-! ## Contraction toward A — `Obelisk/Contraction.lean` -/

/--
info: def Obelisk.contract : {α Θ : Type} → [Lean.Grind.CommRing α] → α → Obelisk.Pt α Θ → Obelisk.Pt α Θ :=
fun {α Θ : Type} [Lean.Grind.CommRing α] (c : α) (p : Obelisk.Pt α Θ) =>
  { r := c * p.r, θ := p.θ, h := 1 - c * (1 - p.h) }
-/
#guard_msgs in
#print Obelisk.contract

/--
info: 'Obelisk.contract_keeps_θ' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.contract_keeps_θ

/--
info: Obelisk.contract_keeps_θ {α Θ : Type} [Lean.Grind.CommRing α] (c : α) (p : Obelisk.Pt α Θ) :
  (Obelisk.contract c p).θ = p.θ
-/
#guard_msgs in
#check Obelisk.contract_keeps_θ

/--
info: 'Obelisk.contract_apex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.contract_apex

/--
info: Obelisk.contract_apex {α Θ : Type} [Lean.Grind.CommRing α] (c : α) (θ : Θ) :
  Obelisk.contract c { r := 0, θ := θ, h := 1 } = { r := 0, θ := θ, h := 1 }
-/
#guard_msgs in
#check Obelisk.contract_apex

/--
info: 'Obelisk.contract_D' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.contract_D

/--
info: Obelisk.contract_D {α Θ : Type} [Lean.Grind.CommRing α] (c : α) (p : Obelisk.Pt α Θ) :
  1 - (Obelisk.contract c p).h = c * (1 - p.h)
-/
#guard_msgs in
#check Obelisk.contract_D

/--
info: 'Obelisk.contract_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.contract_comp

/--
info: Obelisk.contract_comp {α Θ : Type} [Lean.Grind.CommRing α] (c c' : α) (p : Obelisk.Pt α Θ) :
  Obelisk.contract c (Obelisk.contract c' p) = Obelisk.contract (c * c') p
-/
#guard_msgs in
#check Obelisk.contract_comp

/--
info: 'Obelisk.contract_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.contract_one

/--
info: Obelisk.contract_one {α Θ : Type} [Lean.Grind.CommRing α] (p : Obelisk.Pt α Θ) : Obelisk.contract 1 p = p
-/
#guard_msgs in
#check Obelisk.contract_one

/--
info: 'Obelisk.contract_departure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.contract_departure

/--
info: Obelisk.contract_departure {α Θ : Type} [Lean.Grind.CommRing α] (c : α) (p : Obelisk.Pt α Θ) :
  Obelisk.departure (Obelisk.contract c p) = c * Obelisk.departure p
-/
#guard_msgs in
#check Obelisk.contract_departure

/--
info: 'Obelisk.contract_inverse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.contract_inverse

/--
info: Obelisk.contract_inverse {α Θ : Type} [Lean.Grind.CommRing α] (c c' : α) (hc : c * c' = 1) (q : Obelisk.Pt α Θ) :
  Obelisk.contract c (Obelisk.contract c' q) = q
-/
#guard_msgs in
#check Obelisk.contract_inverse

/--
info: 'Obelisk.swap_contract' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.swap_contract

/--
info: Obelisk.swap_contract {α Θ : Type} [Lean.Grind.CommRing α] (c : α) (p : Obelisk.Pt α Θ) :
  Obelisk.swap (Obelisk.contract c p) = Obelisk.contract c (Obelisk.swap p)
-/
#guard_msgs in
#check Obelisk.swap_contract

/--
info: 'Obelisk.contract_depth_cross_product' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.contract_depth_cross_product

/--
info: Obelisk.contract_depth_cross_product {α Θ : Type} [Lean.Grind.CommRing α] (c : α) (p : Obelisk.Pt α Θ) :
  (1 - (Obelisk.contract c p).h) * p.r = (1 - p.h) * (Obelisk.contract c p).r
-/
#guard_msgs in
#check Obelisk.contract_depth_cross_product

/--
info: 'Obelisk.contract_depth_ratio' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.contract_depth_ratio

/--
info: Obelisk.contract_depth_ratio {Θ : Type} (c : Rat) (p : Obelisk.Pt Rat Θ) (hc : c ≠ 0) :
  (1 - (Obelisk.contract c p).h) / (Obelisk.contract c p).r = (1 - p.h) / p.r
-/
#guard_msgs in
#check Obelisk.contract_depth_ratio

/--
info: 'Obelisk.scale_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.scale_le

/--
info: Obelisk.scale_le {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
  [Lean.Grind.OrderedRing α] (c a b : α) (c0 : 0 ≤ c) (hab : a ≤ b) : c * a ≤ c * b
-/
#guard_msgs in
#check Obelisk.scale_le

/--
info: 'Obelisk.scale_lt' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.scale_lt

/--
info: Obelisk.scale_lt {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Lean.Grind.OrderedRing α]
  (c a b : α) (c0 : 0 < c) (hab : a < b) : c * a < c * b
-/
#guard_msgs in
#check Obelisk.scale_lt

/--
info: 'Obelisk.inverse_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.inverse_pos

/--
info: Obelisk.inverse_pos {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
  [Lean.Grind.OrderedRing α] (c c' : α) (c0 : 0 < c) (hc : c * c' = 1) : 0 < c'
-/
#guard_msgs in
#check Obelisk.inverse_pos

/--
info: 'Obelisk.contract_maps_cone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.contract_maps_cone

/--
info: Obelisk.contract_maps_cone {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (c : α) (c0 : 0 < c) (c1 : c ≤ 1) (p : Obelisk.Pt α Θ)
  (hp : Obelisk.InCone p) : Obelisk.InCone (Obelisk.contract c p) ∧ 1 - c ≤ (Obelisk.contract c p).h
-/
#guard_msgs in
#check Obelisk.contract_maps_cone

/--
info: 'Obelisk.contract_cone_onto' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.contract_cone_onto

/--
info: Obelisk.contract_cone_onto {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (c c' : α) (c0 : 0 < c) (hc : c * c' = 1) (q : Obelisk.Pt α Θ)
  (hq : Obelisk.InCone q) (hh : 1 - c ≤ q.h) :
  Obelisk.InCone (Obelisk.contract c' q) ∧ Obelisk.contract c (Obelisk.contract c' q) = q
-/
#guard_msgs in
#check Obelisk.contract_cone_onto

/--
info: 'Obelisk.contract_height_lt_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.contract_height_lt_one

/--
info: Obelisk.contract_height_lt_one {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (c : α) (c0 : 0 < c) (p : Obelisk.Pt α Θ) (hp : p.h < 1) :
  (Obelisk.contract c p).h < 1
-/
#guard_msgs in
#check Obelisk.contract_height_lt_one

/--
info: 'Obelisk.contract_maps_gamma' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.contract_maps_gamma

/--
info: Obelisk.contract_maps_gamma {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (c : α) (c0 : 0 < c) (c1 : c ≤ 1) (p : Obelisk.Pt α Θ)
  (hp : Obelisk.InGamma p) : Obelisk.InGamma (Obelisk.contract c p)
-/
#guard_msgs in
#check Obelisk.contract_maps_gamma

/--
info: 'Obelisk.contract_maps_interior' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.contract_maps_interior

/--
info: Obelisk.contract_maps_interior {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (c : α) (c0 : 0 < c) (c1 : c ≤ 1) (p : Obelisk.Pt α Θ)
  (hp : Obelisk.InInterior p) : Obelisk.InInterior (Obelisk.contract c p)
-/
#guard_msgs in
#check Obelisk.contract_maps_interior

/--
info: 'Obelisk.contract_maps_cells' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.contract_maps_cells

/--
info: Obelisk.contract_maps_cells {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (c : α) (c0 : 0 < c) (c1 : c ≤ 1) (p : Obelisk.Pt α Θ)
  (hp : Obelisk.InCellDomain p) :
  Obelisk.InCellDomain (Obelisk.contract c p) ∧ 1 - c ≤ (Obelisk.contract c p).h ∧ (Obelisk.contract c p).r ≤ c
-/
#guard_msgs in
#check Obelisk.contract_maps_cells

/--
info: 'Obelisk.contract_misses_cells_beyond_c' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.contract_misses_cells_beyond_c

/--
info: Obelisk.contract_misses_cells_beyond_c {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (c : α) (c0 : 0 < c) (p q : Obelisk.Pt α Θ)
  (hp : Obelisk.InCellDomain p) (hq : c < q.r) : Obelisk.contract c p ≠ q
-/
#guard_msgs in
#check Obelisk.contract_misses_cells_beyond_c

/--
info: 'Obelisk.contract_proper_subregion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.contract_proper_subregion

/--
info: Obelisk.contract_proper_subregion {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (c : α) (c0 : 0 < c) (c1 : c < 1) (θ : Θ) :
  Obelisk.InCellDomain { r := 1, θ := θ, h := 0 } ∧
    ∀ (p : Obelisk.Pt α Θ), Obelisk.InCellDomain p → Obelisk.contract c p ≠ { r := 1, θ := θ, h := 0 }
-/
#guard_msgs in
#check Obelisk.contract_proper_subregion

/--
info: 'Obelisk.contract_exteriorSite_cell_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.contract_exteriorSite_cell_iff

/--
info: Obelisk.contract_exteriorSite_cell_iff {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (c : α) (c0 : 0 < c) (c1 : c ≤ 1) (p : Obelisk.Pt α Θ)
  (hp : Obelisk.IsExteriorSite p) : Obelisk.InCellDomain (Obelisk.contract c p) ↔ c * p.r ≤ 1
-/
#guard_msgs in
#check Obelisk.contract_exteriorSite_cell_iff

/--
info: 'Obelisk.contract_noncell_to_cell' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.contract_noncell_to_cell

/--
info: Obelisk.contract_noncell_to_cell {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (c : α) (c0 : 0 < c) (c1 : c ≤ 1) (p : Obelisk.Pt α Θ)
  (hp : Obelisk.IsExteriorSite p) (hr : 1 < p.r) (hcr : c * p.r ≤ 1) :
  ¬Obelisk.IsCell p ∧ Obelisk.InCellDomain (Obelisk.contract c p)
-/
#guard_msgs in
#check Obelisk.contract_noncell_to_cell

/--
info: 'Obelisk.contract_maps_exteriorSites' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.contract_maps_exteriorSites

/--
info: Obelisk.contract_maps_exteriorSites {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (c : α) (c0 : 0 < c) (c1 : c ≤ 1) (p : Obelisk.Pt α Θ)
  (hp : Obelisk.IsExteriorSite p) : Obelisk.IsExteriorSite (Obelisk.contract c p)
-/
#guard_msgs in
#check Obelisk.contract_maps_exteriorSites

/--
info: 'Obelisk.contract_fixed_iff_apex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.contract_fixed_iff_apex

/--
info: Obelisk.contract_fixed_iff_apex {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (c : α) (hc : c < 1) (p : Obelisk.Pt α Θ) :
  Obelisk.contract c p = p ↔ p = Obelisk.apex p.θ
-/
#guard_msgs in
#check Obelisk.contract_fixed_iff_apex

/-! ## Two setpoints name one cell; endpoint totals lose the pairing — `Obelisk/Pairs.lean` -/

/--
info: def Obelisk.pairX : {α Θ : Type} → [Lean.Grind.CommRing α] → Obelisk.Pt α Θ → α :=
fun {α Θ : Type} [Lean.Grind.CommRing α] (p : Obelisk.Pt α Θ) => 1 - p.h
-/
#guard_msgs in
#print Obelisk.pairX

/--
info: def Obelisk.pairY : {α Θ : Type} → Obelisk.Pt α Θ → α :=
fun {α Θ : Type} (p : Obelisk.Pt α Θ) => p.r
-/
#guard_msgs in
#print Obelisk.pairY

/--
info: def Obelisk.ofPair : {α Θ : Type} → [Lean.Grind.CommRing α] → α → α → Θ → Obelisk.Pt α Θ :=
fun {α Θ : Type} [Lean.Grind.CommRing α] (x y : α) (θ : Θ) => { r := y, θ := θ, h := 1 - x }
-/
#guard_msgs in
#print Obelisk.ofPair

/--
info: 'Obelisk.ofPair_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.ofPair_pair

/--
info: Obelisk.ofPair_pair {α Θ : Type} [Lean.Grind.CommRing α] (p : Obelisk.Pt α Θ) :
  Obelisk.ofPair (Obelisk.pairX p) (Obelisk.pairY p) p.θ = p
-/
#guard_msgs in
#check Obelisk.ofPair_pair

/--
info: 'Obelisk.pair_ofPair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.pair_ofPair

/--
info: Obelisk.pair_ofPair {α Θ : Type} [Lean.Grind.CommRing α] (x y : α) (θ : Θ) :
  Obelisk.pairX (Obelisk.ofPair x y θ) = x ∧ Obelisk.pairY (Obelisk.ofPair x y θ) = y ∧ (Obelisk.ofPair x y θ).θ = θ
-/
#guard_msgs in
#check Obelisk.pair_ofPair

/--
info: 'Obelisk.pair_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.pair_injective

/--
info: Obelisk.pair_injective {α Θ : Type} [Lean.Grind.CommRing α] (p q : Obelisk.Pt α Θ)
  (hx : Obelisk.pairX p = Obelisk.pairX q) (hy : Obelisk.pairY p = Obelisk.pairY q) (hθ : p.θ = q.θ) : p = q
-/
#guard_msgs in
#check Obelisk.pair_injective

/--
info: 'Obelisk.setpoints_ofPair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.setpoints_ofPair

/--
info: Obelisk.setpoints_ofPair {α Θ : Type} [Lean.Grind.CommRing α] (x y : α) (θ : Θ) :
  Obelisk.radialSetpoint (Obelisk.ofPair x y θ) = Obelisk.ofPair x x θ ∧
    Obelisk.verticalSetpoint (Obelisk.ofPair x y θ) = Obelisk.ofPair y y θ
-/
#guard_msgs in
#check Obelisk.setpoints_ofPair

/--
info: 'Obelisk.setpoints_coincide_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.setpoints_coincide_iff

/--
info: Obelisk.setpoints_coincide_iff {α Θ : Type} [Lean.Grind.CommRing α] (p : Obelisk.Pt α Θ) :
  Obelisk.radialSetpoint p = Obelisk.verticalSetpoint p ↔ Obelisk.pairX p = Obelisk.pairY p
-/
#guard_msgs in
#check Obelisk.setpoints_coincide_iff

/--
info: 'Obelisk.departure_eq_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.departure_eq_pair

/--
info: Obelisk.departure_eq_pair {α Θ : Type} [Lean.Grind.CommRing α] (p : Obelisk.Pt α Θ) :
  Obelisk.departure p = Obelisk.pairY p - Obelisk.pairX p
-/
#guard_msgs in
#check Obelisk.departure_eq_pair

/--
info: 'Obelisk.isCell_ofPair_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.isCell_ofPair_iff

/--
info: Obelisk.isCell_ofPair_iff {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
  [Lean.Grind.OrderedRing α] (x y : α) (θ : Θ) : Obelisk.IsCell (Obelisk.ofPair x y θ) ↔ 0 < x ∧ x ≤ y ∧ y ≤ 1
-/
#guard_msgs in
#check Obelisk.isCell_ofPair_iff

/--
info: 'Obelisk.crossed_cells_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.crossed_cells_iff

/--
info: Obelisk.crossed_cells_iff {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
  [Lean.Grind.OrderedRing α] (x y u v : α) (θ : Θ) (hp : Obelisk.IsCell (Obelisk.ofPair x y θ))
  (hq : Obelisk.IsCell (Obelisk.ofPair u v θ)) :
  Obelisk.IsCell (Obelisk.ofPair x v θ) ∧ Obelisk.IsCell (Obelisk.ofPair u y θ) ↔ x ≤ v ∧ u ≤ y
-/
#guard_msgs in
#check Obelisk.crossed_cells_iff

/--
info: 'Obelisk.one_anchor_pairings_admissible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.one_anchor_pairings_admissible

/--
info: Obelisk.one_anchor_pairings_admissible {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (l a : α) (θ : Θ) (hl : 0 < l) (h9 : 9 * l ≤ 1) (h3a : 3 * l ≤ a)
  (ha : a ≤ 1) :
  (Obelisk.IsCell (Obelisk.ofPair l (9 * l) θ) ∧ Obelisk.IsCell (Obelisk.ofPair (3 * l) a θ)) ∧
    Obelisk.IsCell (Obelisk.ofPair l a θ) ∧ Obelisk.IsCell (Obelisk.ofPair (3 * l) (9 * l) θ)
-/
#guard_msgs in
#check Obelisk.one_anchor_pairings_admissible

/--
info: @[reducible] def Obelisk.Table : Type :=
List (Nat × Nat × Rat)
-/
#guard_msgs in
#print Obelisk.Table

/--
info: def Obelisk.radialTotal : Obelisk.Table → Nat → Rat :=
fun (s : Obelisk.Table) (k : Nat) =>
  List.foldr (fun (e : Nat × Nat × Rat) (acc : Rat) => (if e.fst = k then e.snd.snd else 0) + acc) 0 s
-/
#guard_msgs in
#print Obelisk.radialTotal

/--
info: def Obelisk.verticalTotal : Obelisk.Table → Nat → Rat :=
fun (s : Obelisk.Table) (k : Nat) =>
  List.foldr (fun (e : Nat × Nat × Rat) (acc : Rat) => (if e.snd.fst = k then e.snd.snd else 0) + acc) 0 s
-/
#guard_msgs in
#print Obelisk.verticalTotal

/--
info: def Obelisk.coincidentMass : Obelisk.Table → Rat :=
fun (s : Obelisk.Table) =>
  List.foldr (fun (e : Nat × Nat × Rat) (acc : Rat) => (if e.fst = e.snd.fst then e.snd.snd else 0) + acc) 0 s
-/
#guard_msgs in
#print Obelisk.coincidentMass

/--
info: 'Obelisk.swapped_pairs_same_totals' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.swapped_pairs_same_totals

/--
info: Obelisk.swapped_pairs_same_totals (i i' j j' k : Nat) (m : Rat) :
  Obelisk.radialTotal [(i, j, m), (i', j', m)] k = Obelisk.radialTotal [(i, j', m), (i', j, m)] k ∧
    Obelisk.verticalTotal [(i, j, m), (i', j', m)] k = Obelisk.verticalTotal [(i, j', m), (i', j, m)] k
-/
#guard_msgs in
#check Obelisk.swapped_pairs_same_totals

/--
info: def Obelisk.prepI : Obelisk.Table :=
[(1, 2, 1 / 2), (2, 3, 1 / 2)]
-/
#guard_msgs in
#print Obelisk.prepI

/--
info: def Obelisk.prepII : Obelisk.Table :=
[(1, 3, 1 / 2), (2, 2, 1 / 2)]
-/
#guard_msgs in
#print Obelisk.prepII

/--
info: 'Obelisk.table_same_totals' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.table_same_totals

/--
info: Obelisk.table_same_totals (k : Nat) :
  Obelisk.radialTotal Obelisk.prepI k = Obelisk.radialTotal Obelisk.prepII k ∧
    Obelisk.verticalTotal Obelisk.prepI k = Obelisk.verticalTotal Obelisk.prepII k
-/
#guard_msgs in
#check Obelisk.table_same_totals

/--
info: 'Obelisk.table_coincident_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.table_coincident_mass

/--
info: Obelisk.table_coincident_mass : Obelisk.coincidentMass Obelisk.prepI = 0 ∧ Obelisk.coincidentMass Obelisk.prepII = 1 / 2
-/
#guard_msgs in
#check Obelisk.table_coincident_mass

/--
info: equations:
@[backward_defeq] theorem Obelisk.sumTo.eq_1 : ∀ (f : Nat → Rat), Obelisk.sumTo 0 f = 0
@[backward_defeq] theorem Obelisk.sumTo.eq_2 : ∀ (f : Nat → Rat) (n_2 : Nat),
  Obelisk.sumTo n_2.succ f = Obelisk.sumTo n_2 f + f n_2
-/
#guard_msgs in
#print equations Obelisk.sumTo

/--
info: 'Obelisk.sumTo_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.sumTo_zero

/--
info: Obelisk.sumTo_zero (n : Nat) (f : Nat → Rat) (h : ∀ (i : Nat), i < n → f i = 0) : Obelisk.sumTo n f = 0
-/
#guard_msgs in
#check Obelisk.sumTo_zero

/--
info: 'Obelisk.sumTo_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.sumTo_sub

/--
info: Obelisk.sumTo_sub (n : Nat) (f g : Nat → Rat) :
  Obelisk.sumTo n f - Obelisk.sumTo n g = Obelisk.sumTo n fun (i : Nat) => f i - g i
-/
#guard_msgs in
#check Obelisk.sumTo_sub

/--
info: 'Obelisk.sumTo_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.sumTo_single

/--
info: Obelisk.sumTo_single (n j : Nat) (f : Nat → Rat) (hj : j < n) (h : ∀ (i : Nat), i < n → i ≠ j → f i = 0) :
  Obelisk.sumTo n f = f j
-/
#guard_msgs in
#check Obelisk.sumTo_single

/--
info: def Obelisk.ofTable : Obelisk.Table → Nat → Nat → Rat :=
fun (s : Obelisk.Table) (x y : Nat) =>
  List.foldr (fun (e : Nat × Nat × Rat) (acc : Rat) => (if e.fst = x ∧ e.snd.fst = y then e.snd.snd else 0) + acc) 0 s
-/
#guard_msgs in
#print Obelisk.ofTable

/-! ## What the endpoint totals cannot see — `Obelisk/EndpointKernel.lean` -/

/--
info: @[reducible] def Obelisk.EndpointKernel.Grid : Type :=
Nat → Nat → Rat
-/
#guard_msgs in
#print Obelisk.EndpointKernel.Grid

/--
info: def Obelisk.EndpointKernel.zeroMargins : Nat → Obelisk.EndpointKernel.Grid → Prop :=
fun (n : Nat) (v : Obelisk.EndpointKernel.Grid) =>
  (∀ (i : Nat), i < n → Obelisk.sumTo n (v i) = 0) ∧ ∀ (j : Nat), j < n → (Obelisk.sumTo n fun (i : Nat) => v i j) = 0
-/
#guard_msgs in
#print Obelisk.EndpointKernel.zeroMargins

/--
info: def Obelisk.EndpointKernel.prefixMass : Obelisk.EndpointKernel.Grid → Nat → Nat → Rat :=
fun (v : Obelisk.EndpointKernel.Grid) (a b : Nat) => Obelisk.sumTo a fun (i : Nat) => Obelisk.sumTo b (v i)
-/
#guard_msgs in
#print Obelisk.EndpointKernel.prefixMass

/--
info: 'Obelisk.EndpointKernel.sum_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EndpointKernel.sum_add

/--
info: Obelisk.EndpointKernel.sum_add (n : Nat) (f g : Nat → Rat) :
  (Obelisk.sumTo n fun (i : Nat) => f i + g i) = Obelisk.sumTo n f + Obelisk.sumTo n g
-/
#guard_msgs in
#check Obelisk.EndpointKernel.sum_add

/--
info: 'Obelisk.EndpointKernel.prefix_transpose' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EndpointKernel.prefix_transpose

/--
info: Obelisk.EndpointKernel.prefix_transpose (v : Obelisk.EndpointKernel.Grid) (a b : Nat) :
  Obelisk.EndpointKernel.prefixMass v a b = Obelisk.sumTo b fun (j : Nat) => Obelisk.sumTo a fun (i : Nat) => v i j
-/
#guard_msgs in
#check Obelisk.EndpointKernel.prefix_transpose

/--
info: 'Obelisk.EndpointKernel.truncate_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EndpointKernel.truncate_sum

/--
info: Obelisk.EndpointKernel.truncate_sum (f : Nat → Rat) (a n : Nat) (le : a ≤ n)
  (tail : ∀ (i : Nat), a ≤ i → i < n → f i = 0) : Obelisk.sumTo n f = Obelisk.sumTo a f
-/
#guard_msgs in
#check Obelisk.EndpointKernel.truncate_sum

/--
info: def Obelisk.EndpointKernel.squareSum : Obelisk.EndpointKernel.Grid → Nat → Nat → Rat :=
fun (c : Obelisk.EndpointKernel.Grid) (i j : Nat) => c (i + 1) (j + 1) - c i (j + 1) - c (i + 1) j + c i j
-/
#guard_msgs in
#print Obelisk.EndpointKernel.squareSum

/--
info: 'Obelisk.EndpointKernel.prefix_inversion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EndpointKernel.prefix_inversion

/--
info: Obelisk.EndpointKernel.prefix_inversion (v : Obelisk.EndpointKernel.Grid) (i j : Nat) :
  Obelisk.EndpointKernel.squareSum (Obelisk.EndpointKernel.prefixMass v) i j = v i j
-/
#guard_msgs in
#check Obelisk.EndpointKernel.prefix_inversion

/--
info: 'Obelisk.EndpointKernel.prefix_boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EndpointKernel.prefix_boundary

/--
info: Obelisk.EndpointKernel.prefix_boundary (v : Obelisk.EndpointKernel.Grid) (n a b : Nat) (ha : a ≤ n) (hb : b ≤ n)
  (tri : ∀ (i j : Nat), j < i → v i j = 0) (zero : Obelisk.EndpointKernel.zeroMargins n v)
  (edge : ¬(0 < a ∧ a < b ∧ b < n)) : Obelisk.EndpointKernel.prefixMass v a b = 0
-/
#guard_msgs in
#check Obelisk.EndpointKernel.prefix_boundary

/--
info: 'Obelisk.EndpointKernel.edge_telescope' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EndpointKernel.edge_telescope

/--
info: Obelisk.EndpointKernel.edge_telescope (f : Nat → Rat) (n : Nat) :
  (Obelisk.sumTo n fun (i : Nat) => f (i + 1) - f i) = f n - f 0
-/
#guard_msgs in
#check Obelisk.EndpointKernel.edge_telescope

/--
info: 'Obelisk.EndpointKernel.kernel_is_square_span' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EndpointKernel.kernel_is_square_span

/--
info: Obelisk.EndpointKernel.kernel_is_square_span (v : Obelisk.EndpointKernel.Grid) (n : Nat)
  (tri : ∀ (i j : Nat), j < i → v i j = 0) :
  Obelisk.EndpointKernel.zeroMargins n v ↔
    ∃ (c : Obelisk.EndpointKernel.Grid),
      (∀ (a b : Nat), ¬(0 < a ∧ a < b ∧ b < n) → c a b = 0) ∧
        ∀ (i j : Nat), i < n → j < n → v i j = Obelisk.EndpointKernel.squareSum c i j
-/
#guard_msgs in
#check Obelisk.EndpointKernel.kernel_is_square_span

/--
info: 'Obelisk.EndpointKernel.square_prefix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EndpointKernel.square_prefix

/--
info: Obelisk.EndpointKernel.square_prefix (c : Obelisk.EndpointKernel.Grid) (a b : Nat) :
  Obelisk.EndpointKernel.prefixMass (Obelisk.EndpointKernel.squareSum c) a b = c a b - c 0 b - c a 0 + c 0 0
-/
#guard_msgs in
#check Obelisk.EndpointKernel.square_prefix

/--
info: 'Obelisk.EndpointKernel.free_square_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EndpointKernel.free_square_coordinates

/--
info: Obelisk.EndpointKernel.free_square_coordinates (n : Nat) (c : Obelisk.EndpointKernel.Grid)
  (support : ∀ (a b : Nat), ¬(0 < a ∧ a < b ∧ b < n) → c a b = 0) :
  Obelisk.EndpointKernel.zeroMargins n (Obelisk.EndpointKernel.squareSum c) ∧
    (∀ (i j : Nat), j < i → Obelisk.EndpointKernel.squareSum c i j = 0) ∧
      ∀ (a b : Nat), Obelisk.EndpointKernel.prefixMass (Obelisk.EndpointKernel.squareSum c) a b = c a b
-/
#guard_msgs in
#check Obelisk.EndpointKernel.free_square_coordinates

/--
info: equations:
@[backward_defeq] theorem Obelisk.EndpointKernel.corners.eq_1 : Obelisk.EndpointKernel.corners 0 = []
@[backward_defeq] theorem Obelisk.EndpointKernel.corners.eq_2 : ∀ (n : Nat),
  Obelisk.EndpointKernel.corners n.succ =
    Obelisk.EndpointKernel.corners n ++ List.map (fun (i : Nat) => (i + 1, n)) (List.range (n - 1))
-/
#guard_msgs in
#print equations Obelisk.EndpointKernel.corners

/--
info: 'Obelisk.EndpointKernel.corner_membership' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EndpointKernel.corner_membership

/--
info: Obelisk.EndpointKernel.corner_membership (n a b : Nat) :
  (a, b) ∈ Obelisk.EndpointKernel.corners n ↔ 0 < a ∧ a < b ∧ b < n
-/
#guard_msgs in
#check Obelisk.EndpointKernel.corner_membership

/--
info: 'Obelisk.EndpointKernel.corners_nodup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EndpointKernel.corners_nodup

/--
info: Obelisk.EndpointKernel.corners_nodup (n : Nat) : (Obelisk.EndpointKernel.corners n).Nodup
-/
#guard_msgs in
#check Obelisk.EndpointKernel.corners_nodup

/--
info: 'Obelisk.EndpointKernel.twice_free_coordinate_count' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EndpointKernel.twice_free_coordinate_count

/--
info: Obelisk.EndpointKernel.twice_free_coordinate_count (n : Nat) :
  2 * (Obelisk.EndpointKernel.corners n).length = (n - 1) * (n - 2)
-/
#guard_msgs in
#check Obelisk.EndpointKernel.twice_free_coordinate_count

/--
info: def Obelisk.EndpointKernel.fits : Nat → Obelisk.Table → Prop :=
fun (n : Nat) (s : Obelisk.Table) => ∀ (e : Nat × Nat × Rat), e ∈ s → e.fst ≤ e.snd.fst ∧ e.snd.fst < n
-/
#guard_msgs in
#print Obelisk.EndpointKernel.fits

/--
info: def Obelisk.EndpointKernel.reading : Obelisk.EndpointKernel.Grid → Obelisk.Table → Rat :=
fun (f : Obelisk.EndpointKernel.Grid) (s : Obelisk.Table) =>
  List.foldr
    (fun (x : Nat × Nat × Rat) (z : Rat) =>
      match x with
      | (i, j, w) => w * f i j + z)
    0 s
-/
#guard_msgs in
#print Obelisk.EndpointKernel.reading

/--
info: 'Obelisk.EndpointKernel.separated_reading' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EndpointKernel.separated_reading

/--
info: Obelisk.EndpointKernel.separated_reading (n : Nat) (F G : Nat → Rat) (s : Obelisk.Table)
  (hs : Obelisk.EndpointKernel.fits n s) :
  Obelisk.EndpointKernel.reading (fun (i j : Nat) => F i + G j) s =
    Obelisk.sumTo n fun (i : Nat) => F i * Obelisk.radialTotal s i + G i * Obelisk.verticalTotal s i
-/
#guard_msgs in
#check Obelisk.EndpointKernel.separated_reading

/--
info: def Obelisk.EndpointKernel.determined : Nat → Obelisk.EndpointKernel.Grid → Prop :=
fun (n : Nat) (f : Obelisk.EndpointKernel.Grid) =>
  ∀ (s t : Obelisk.Table),
    Obelisk.EndpointKernel.fits n s →
      Obelisk.EndpointKernel.fits n t →
        (∀ (k : Nat),
            Obelisk.radialTotal s k = Obelisk.radialTotal t k ∧ Obelisk.verticalTotal s k = Obelisk.verticalTotal t k) →
          Obelisk.EndpointKernel.reading f s = Obelisk.EndpointKernel.reading f t
-/
#guard_msgs in
#print Obelisk.EndpointKernel.determined

/--
info: 'Obelisk.EndpointKernel.determined_iff_endpoint_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EndpointKernel.determined_iff_endpoint_sum

/--
info: Obelisk.EndpointKernel.determined_iff_endpoint_sum (n : Nat) (f : Obelisk.EndpointKernel.Grid) :
  Obelisk.EndpointKernel.determined n f ↔
    ∃ (F : Nat → Rat), ∃ (G : Nat → Rat), ∀ (i j : Nat), i ≤ j → j < n → f i j = F i + G j
-/
#guard_msgs in
#check Obelisk.EndpointKernel.determined_iff_endpoint_sum

/--
info: 'Obelisk.EndpointKernel.cut_determined' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EndpointKernel.cut_determined

/--
info: Obelisk.EndpointKernel.cut_determined (n k : Nat) :
  Obelisk.EndpointKernel.determined n fun (i j : Nat) => if i ≤ k ∧ k < j then 1 else 0
-/
#guard_msgs in
#check Obelisk.EndpointKernel.cut_determined

/--
info: 'Obelisk.EndpointKernel.departure_mean_determined' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EndpointKernel.departure_mean_determined

/--
info: Obelisk.EndpointKernel.departure_mean_determined (n : Nat) (depth : Nat → Rat) :
  Obelisk.EndpointKernel.determined n fun (i j : Nat) => depth j - depth i
-/
#guard_msgs in
#check Obelisk.EndpointKernel.departure_mean_determined

/--
info: 'Obelisk.EndpointKernel.departure_square_lost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EndpointKernel.departure_square_lost

/--
info: Obelisk.EndpointKernel.departure_square_lost :
  (∀ (k : Nat),
      Obelisk.radialTotal Obelisk.prepI k = Obelisk.radialTotal Obelisk.prepII k ∧
        Obelisk.verticalTotal Obelisk.prepI k = Obelisk.verticalTotal Obelisk.prepII k) ∧
    Obelisk.EndpointKernel.reading (fun (i j : Nat) => ((↑j : Rat) - (↑i : Rat)) ^ 2) Obelisk.prepI = 1 ∧
      Obelisk.EndpointKernel.reading (fun (i j : Nat) => ((↑j : Rat) - (↑i : Rat)) ^ 2) Obelisk.prepII = 2
-/
#guard_msgs in
#check Obelisk.EndpointKernel.departure_square_lost

/--
info: 'Obelisk.EndpointKernel.ofTable_margins' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EndpointKernel.ofTable_margins

/--
info: Obelisk.EndpointKernel.ofTable_margins (n : Nat) (s : Obelisk.Table) (hs : Obelisk.EndpointKernel.fits n s) (k : Nat) :
  Obelisk.sumTo n (Obelisk.ofTable s k) = Obelisk.radialTotal s k ∧
    (Obelisk.sumTo n fun (i : Nat) => Obelisk.ofTable s i k) = Obelisk.verticalTotal s k
-/
#guard_msgs in
#check Obelisk.EndpointKernel.ofTable_margins

/--
info: 'Obelisk.EndpointKernel.ofTable_triangular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EndpointKernel.ofTable_triangular

/--
info: Obelisk.EndpointKernel.ofTable_triangular (n : Nat) (s : Obelisk.Table) (hs : Obelisk.EndpointKernel.fits n s)
  (i j : Nat) (h : j < i) : Obelisk.ofTable s i j = 0
-/
#guard_msgs in
#check Obelisk.EndpointKernel.ofTable_triangular

/--
info: 'Obelisk.EndpointKernel.table_difference_iff_square_span' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EndpointKernel.table_difference_iff_square_span

/--
info: Obelisk.EndpointKernel.table_difference_iff_square_span (n : Nat) (s t : Obelisk.Table)
  (hs : Obelisk.EndpointKernel.fits n s) (ht : Obelisk.EndpointKernel.fits n t) :
  (∀ (k : Nat),
      k < n →
        Obelisk.radialTotal s k = Obelisk.radialTotal t k ∧ Obelisk.verticalTotal s k = Obelisk.verticalTotal t k) ↔
    ∃ (c : Obelisk.EndpointKernel.Grid),
      (∀ (a b : Nat), ¬(0 < a ∧ a < b ∧ b < n) → c a b = 0) ∧
        ∀ (i j : Nat),
          i < n → j < n → Obelisk.ofTable s i j - Obelisk.ofTable t i j = Obelisk.EndpointKernel.squareSum c i j
-/
#guard_msgs in
#check Obelisk.EndpointKernel.table_difference_iff_square_span

/--
info: 'Obelisk.EndpointKernel.cut_mass_eq_cumulative_totals' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EndpointKernel.cut_mass_eq_cumulative_totals

/--
info: Obelisk.EndpointKernel.cut_mass_eq_cumulative_totals (n : Nat) (s : Obelisk.Table)
  (hs : Obelisk.EndpointKernel.fits n s) (left : Nat → Prop) [DecidablePred left]
  (initial : ∀ (i j : Nat), i ≤ j → j < n → left j → left i) :
  Obelisk.EndpointKernel.reading (fun (i j : Nat) => if left i ∧ ¬left j then 1 else 0) s =
    Obelisk.sumTo n fun (i : Nat) => if left i then Obelisk.radialTotal s i - Obelisk.verticalTotal s i else 0
-/
#guard_msgs in
#check Obelisk.EndpointKernel.cut_mass_eq_cumulative_totals

/--
info: 'Obelisk.EndpointKernel.height_cut_mass_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EndpointKernel.height_cut_mass_eq

/--
info: Obelisk.EndpointKernel.height_cut_mass_eq (n : Nat) (s : Obelisk.Table) (hs : Obelisk.EndpointKernel.fits n s)
  (depth : Nat → Rat) (increasing : ∀ (i j : Nat), i ≤ j → j < n → depth i ≤ depth j) (t : Rat) :
  Obelisk.EndpointKernel.reading (fun (i j : Nat) => if depth i < t ∧ t ≤ depth j then 1 else 0) s =
    Obelisk.sumTo n fun (i : Nat) => if depth i < t then Obelisk.radialTotal s i - Obelisk.verticalTotal s i else 0
-/
#guard_msgs in
#check Obelisk.EndpointKernel.height_cut_mass_eq

/--
info: 'Obelisk.EndpointKernel.departure_moment_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EndpointKernel.departure_moment_eq

/--
info: Obelisk.EndpointKernel.departure_moment_eq (n : Nat) (s : Obelisk.Table) (hs : Obelisk.EndpointKernel.fits n s)
  (depth : Nat → Rat) :
  Obelisk.EndpointKernel.reading (fun (i j : Nat) => depth j - depth i) s =
    Obelisk.sumTo n fun (k : Nat) => depth k * (Obelisk.verticalTotal s k - Obelisk.radialTotal s k)
-/
#guard_msgs in
#check Obelisk.EndpointKernel.departure_moment_eq

/--
info: 'Obelisk.EndpointKernel.physical_departure_square_lost' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EndpointKernel.physical_departure_square_lost

/--
info: Obelisk.EndpointKernel.physical_departure_square_lost :
  have depth := fun (k : Nat) => ((↑k : Rat) + 1) / 4;
  have d := fun (i j : Nat) => depth j - depth i;
  (∀ (k : Nat),
      Obelisk.radialTotal Obelisk.prepI k = Obelisk.radialTotal Obelisk.prepII k ∧
        Obelisk.verticalTotal Obelisk.prepI k = Obelisk.verticalTotal Obelisk.prepII k) ∧
    Obelisk.EndpointKernel.reading d Obelisk.prepI = 1 / 4 ∧
      Obelisk.EndpointKernel.reading d Obelisk.prepII = 1 / 4 ∧
        Obelisk.EndpointKernel.reading (fun (i j : Nat) => d i j ^ 2) Obelisk.prepI = 1 / 16 ∧
          Obelisk.EndpointKernel.reading (fun (i j : Nat) => d i j ^ 2) Obelisk.prepII = 1 / 8
-/
#guard_msgs in
#check Obelisk.EndpointKernel.physical_departure_square_lost

/--
info: 'Obelisk.EndpointKernel.endpoint_margin_range' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EndpointKernel.endpoint_margin_range

/--
info: Obelisk.EndpointKernel.endpoint_margin_range (n : Nat) (hn : 0 < n) (r c : Nat → Rat) :
  (∃ (t : Obelisk.EndpointKernel.Grid),
      (∀ (i j : Nat), j < i → t i j = 0) ∧
        (∀ (i : Nat), i < n → Obelisk.sumTo n (t i) = r i) ∧
          ∀ (j : Nat), j < n → (Obelisk.sumTo n fun (i : Nat) => t i j) = c j) ↔
    Obelisk.sumTo n r = Obelisk.sumTo n c
-/
#guard_msgs in
#check Obelisk.EndpointKernel.endpoint_margin_range

/-! ## The weight on one pair from weights on bands — `Obelisk/BandInversion.lean` -/

/--
info: def Obelisk.containedMass : Obelisk.Table → Nat → Nat → Rat :=
fun (s : Obelisk.Table) (a b : Nat) =>
  List.foldr
    (fun (x : Nat × Nat × Rat) (z : Rat) =>
      match x with
      | (i, j, w) => (if a ≤ i ∧ i ≤ j ∧ j < b then w else 0) + z)
    0 s
-/
#guard_msgs in
#print Obelisk.containedMass

/--
info: def Obelisk.massAt : Obelisk.Table → Nat → Nat → Rat :=
fun (s : Obelisk.Table) (i j : Nat) =>
  List.foldr
    (fun (x : Nat × Nat × Rat) (z : Rat) =>
      match x with
      | (x, y, w) => (if x = i ∧ y = j then w else 0) + z)
    0 s
-/
#guard_msgs in
#print Obelisk.massAt

/--
info: 'Obelisk.all_bands_recover' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.all_bands_recover

/--
info: Obelisk.all_bands_recover (s : Obelisk.Table) (i j : Nat) (ordered : i ≤ j) :
  Obelisk.containedMass s i (j + 1) - Obelisk.containedMass s (i + 1) (j + 1) - Obelisk.containedMass s i j +
      Obelisk.containedMass s (i + 1) j =
    Obelisk.massAt s i j
-/
#guard_msgs in
#check Obelisk.all_bands_recover

/--
info: def Obelisk.intervalCell : (Nat → Nat → Rat) → Nat → Nat → Rat :=
fun (s : Nat → Nat → Rat) (i j : Nat) => s i j + s (i + 1) (j + 1) - s (i + 1) j - s i (j + 1)
-/
#guard_msgs in
#print Obelisk.intervalCell

/--
info: 'Obelisk.sum_forward_difference' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.sum_forward_difference

/--
info: Obelisk.sum_forward_difference (f : Nat → Rat) (L n : Nat) :
  (Obelisk.sumTo n fun (i : Nat) => f (L + i + 1) - f (L + i)) = f (L + n) - f L
-/
#guard_msgs in
#check Obelisk.sum_forward_difference

/--
info: 'Obelisk.interval_column' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.interval_column

/--
info: Obelisk.interval_column (s : Nat → Nat → Rat) (empty : ∀ (k : Nat), s k k = 0) (L n : Nat) :
  (Obelisk.sumTo n fun (i : Nat) => Obelisk.intervalCell s (L + i) (L + n)) =
    s L (L + n) + s (L + n) (L + n + 1) - s L (L + n + 1)
-/
#guard_msgs in
#check Obelisk.interval_column

/--
info: 'Obelisk.interval_window_telescopes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.interval_window_telescopes

/--
info: Obelisk.interval_window_telescopes (s : Nat → Nat → Rat) (empty : ∀ (k : Nat), s k k = 0) (L n : Nat) :
  (Obelisk.sumTo n fun (j : Nat) => Obelisk.sumTo j fun (i : Nat) => Obelisk.intervalCell s (L + i) (L + j)) =
    (Obelisk.sumTo n fun (j : Nat) => s (L + j) (L + j + 1)) - s L (L + n)
-/
#guard_msgs in
#check Obelisk.interval_window_telescopes

/--
info: def Obelisk.windowScore : (Nat → Nat → Rat) → Nat → Nat → Rat :=
fun (s : Nat → Nat → Rat) (L n : Nat) =>
  Obelisk.sumTo n fun (j : Nat) => Obelisk.sumTo j fun (i : Nat) => Obelisk.intervalCell s (L + i) (L + j)
-/
#guard_msgs in
#print Obelisk.windowScore

/--
info: 'Obelisk.window_diagonal_append' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.window_diagonal_append

/--
info: Obelisk.window_diagonal_append (f : Nat → Rat) (L a b : Nat) :
  (Obelisk.sumTo (a + b) fun (j : Nat) => f (L + j)) =
    (Obelisk.sumTo a fun (j : Nat) => f (L + j)) + Obelisk.sumTo b fun (j : Nat) => f (L + a + j)
-/
#guard_msgs in
#check Obelisk.window_diagonal_append

/--
info: 'Obelisk.four_window_blocks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.four_window_blocks

/--
info: Obelisk.four_window_blocks (s : Nat → Nat → Rat) (empty : ∀ (k : Nat), s k k = 0) (L a b c : Nat) :
  Obelisk.windowScore s L (a + b + c) - Obelisk.windowScore s L (a + b) - Obelisk.windowScore s (L + a) (b + c) +
      Obelisk.windowScore s (L + a) b =
    s L (L + a + b) + s (L + a) (L + a + b + c) - s (L + a) (L + a + b) - s L (L + a + b + c)
-/
#guard_msgs in
#check Obelisk.four_window_blocks

/--
info: 'Obelisk.mass_from_inner_bands' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.mass_from_inner_bands

/--
info: Obelisk.mass_from_inner_bands (n : Nat) (s t : Obelisk.Table) (hs : Obelisk.EndpointKernel.fits n s)
  (ht : Obelisk.EndpointKernel.fits n t)
  (profiles :
    ∀ (k : Nat),
      k < n → Obelisk.radialTotal s k = Obelisk.radialTotal t k ∧ Obelisk.verticalTotal s k = Obelisk.verticalTotal t k)
  (inner : ∀ (a b : Nat), 0 < a → a < b → b < n → Obelisk.containedMass s a b = Obelisk.containedMass t a b) (i j : Nat)
  (ij : i ≤ j) (jn : j < n) : Obelisk.massAt s i j = Obelisk.massAt t i j
-/
#guard_msgs in
#check Obelisk.mass_from_inner_bands

/--
info: 'Obelisk.omitted_band_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.omitted_band_swap

/--
info: Obelisk.omitted_band_swap (n a b : Nat) (ha : 0 < a) (hab : a < b) (hb : b < n) :
  have s := [(a - 1, b - 1, 1 / 2), (a, b, 1 / 2)];
  have t := [(a - 1, b, 1 / 2), (a, b - 1, 1 / 2)];
  Obelisk.EndpointKernel.fits n s ∧
    Obelisk.EndpointKernel.fits n t ∧
      (∀ (k : Nat),
          Obelisk.radialTotal s k = Obelisk.radialTotal t k ∧ Obelisk.verticalTotal s k = Obelisk.verticalTotal t k) ∧
        ∀ (l r : Nat), Obelisk.containedMass s l r - Obelisk.containedMass t l r = if l = a ∧ r = b then -(1 / 2) else 0
-/
#guard_msgs in
#check Obelisk.omitted_band_swap

/-! ## Fields under the swap of the two setpoints — `Obelisk/SwapFields.lean` -/

/--
info: @[reducible] def Obelisk.SwapFields.Field : Type → Type → Type → Type :=
fun (α Θ β : Type) => Obelisk.Pt α Θ → β
-/
#guard_msgs in
#print Obelisk.SwapFields.Field

/--
info: 'Obelisk.SwapFields.x_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SwapFields.x_swap

/--
info: Obelisk.SwapFields.x_swap {α Θ : Type} [Lean.Grind.CommRing α] (p : Obelisk.Pt α Θ) :
  Obelisk.ThreeOrders.x (Obelisk.swap p) = Obelisk.ThreeOrders.y p
-/
#guard_msgs in
#check Obelisk.SwapFields.x_swap

/--
info: 'Obelisk.SwapFields.y_swap' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Obelisk.SwapFields.y_swap

/--
info: Obelisk.SwapFields.y_swap {α Θ : Type} [Lean.Grind.CommRing α] (p : Obelisk.Pt α Θ) :
  Obelisk.ThreeOrders.y (Obelisk.swap p) = Obelisk.ThreeOrders.x p
-/
#guard_msgs in
#check Obelisk.SwapFields.y_swap

/--
info: 'Obelisk.SwapFields.swap_fixed_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SwapFields.swap_fixed_iff

/--
info: Obelisk.SwapFields.swap_fixed_iff {α Θ : Type} [Lean.Grind.CommRing α] (p : Obelisk.Pt α Θ) :
  Obelisk.swap p = p ↔ Obelisk.ThreeOrders.x p = Obelisk.ThreeOrders.y p
-/
#guard_msgs in
#check Obelisk.SwapFields.swap_fixed_iff

/--
info: def Obelisk.SwapFields.Even : {α Θ β : Type} → [Lean.Grind.CommRing α] → Obelisk.SwapFields.Field α Θ β → Prop :=
fun {α Θ β : Type} [Lean.Grind.CommRing α] (F : Obelisk.SwapFields.Field α Θ β) =>
  ∀ (p : Obelisk.Pt α Θ), F (Obelisk.swap p) = F p
-/
#guard_msgs in
#print Obelisk.SwapFields.Even

/--
info: def Obelisk.SwapFields.Odd : {α Θ β : Type} →
  [Lean.Grind.CommRing α] → [Lean.Grind.CommRing β] → Obelisk.SwapFields.Field α Θ β → Prop :=
fun {α Θ β : Type} [Lean.Grind.CommRing α] [Lean.Grind.CommRing β] (F : Obelisk.SwapFields.Field α Θ β) =>
  ∀ (p : Obelisk.Pt α Θ), F (Obelisk.swap p) = -F p
-/
#guard_msgs in
#print Obelisk.SwapFields.Odd

/--
info: def Obelisk.SwapFields.evenPart : {α Θ β : Type} →
  [Lean.Grind.CommRing α] → [Lean.Grind.CommRing β] → Obelisk.SwapFields.Field α Θ β → Obelisk.SwapFields.Field α Θ β :=
fun {α Θ β : Type} [Lean.Grind.CommRing α] [Lean.Grind.CommRing β] (F : Obelisk.SwapFields.Field α Θ β)
    (p : Obelisk.Pt α Θ) =>
  F p + F (Obelisk.swap p)
-/
#guard_msgs in
#print Obelisk.SwapFields.evenPart

/--
info: def Obelisk.SwapFields.oddPart : {α Θ β : Type} →
  [Lean.Grind.CommRing α] → [Lean.Grind.CommRing β] → Obelisk.SwapFields.Field α Θ β → Obelisk.SwapFields.Field α Θ β :=
fun {α Θ β : Type} [Lean.Grind.CommRing α] [Lean.Grind.CommRing β] (F : Obelisk.SwapFields.Field α Θ β)
    (p : Obelisk.Pt α Θ) =>
  F p - F (Obelisk.swap p)
-/
#guard_msgs in
#print Obelisk.SwapFields.oddPart

/--
info: 'Obelisk.SwapFields.evenPart_even' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SwapFields.evenPart_even

/--
info: Obelisk.SwapFields.evenPart_even {α Θ β : Type} [Lean.Grind.CommRing α] [Lean.Grind.CommRing β]
  (F : Obelisk.SwapFields.Field α Θ β) : Obelisk.SwapFields.Even (Obelisk.SwapFields.evenPart F)
-/
#guard_msgs in
#check Obelisk.SwapFields.evenPart_even

/--
info: 'Obelisk.SwapFields.oddPart_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SwapFields.oddPart_odd

/--
info: Obelisk.SwapFields.oddPart_odd {α Θ β : Type} [Lean.Grind.CommRing α] [Lean.Grind.CommRing β]
  (F : Obelisk.SwapFields.Field α Θ β) : Obelisk.SwapFields.Odd (Obelisk.SwapFields.oddPart F)
-/
#guard_msgs in
#check Obelisk.SwapFields.oddPart_odd

/--
info: 'Obelisk.SwapFields.split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SwapFields.split

/--
info: Obelisk.SwapFields.split {α Θ β : Type} [Lean.Grind.CommRing α] [Lean.Grind.CommRing β]
  (F : Obelisk.SwapFields.Field α Θ β) (p : Obelisk.Pt α Θ) :
  2 * F p = Obelisk.SwapFields.evenPart F p + Obelisk.SwapFields.oddPart F p
-/
#guard_msgs in
#check Obelisk.SwapFields.split

/--
info: 'Obelisk.SwapFields.odd_vanishes_on_boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SwapFields.odd_vanishes_on_boundary

/--
info: Obelisk.SwapFields.odd_vanishes_on_boundary {α Θ β : Type} [Lean.Grind.CommRing α] [Lean.Grind.CommRing β]
  [Lean.Grind.NoNatZeroDivisors β] (F : Obelisk.SwapFields.Field α Θ β) (ho : Obelisk.SwapFields.Odd F)
  (p : Obelisk.Pt α Θ) (hp : Obelisk.ThreeOrders.x p = Obelisk.ThreeOrders.y p) : F p = 0
-/
#guard_msgs in
#check Obelisk.SwapFields.odd_vanishes_on_boundary

/--
info: 'Obelisk.SwapFields.even_and_odd_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SwapFields.even_and_odd_zero

/--
info: Obelisk.SwapFields.even_and_odd_zero {α Θ β : Type} [Lean.Grind.CommRing α] [Lean.Grind.CommRing β]
  [Lean.Grind.NoNatZeroDivisors β] (F : Obelisk.SwapFields.Field α Θ β) (he : Obelisk.SwapFields.Even F)
  (ho : Obelisk.SwapFields.Odd F) (p : Obelisk.Pt α Θ) : F p = 0
-/
#guard_msgs in
#check Obelisk.SwapFields.even_and_odd_zero

/--
info: def Obelisk.SwapFields.join : {α Θ β : Type} →
  [Lean.Grind.CommRing α] →
    [LE α] → Obelisk.SwapFields.Field α Θ β → Obelisk.SwapFields.Field α Θ β → Obelisk.SwapFields.Field α Θ β :=
fun {α Θ β : Type} [Lean.Grind.CommRing α] [LE α] (g k : Obelisk.SwapFields.Field α Θ β) (p : Obelisk.Pt α Θ) =>
  if Obelisk.ThreeOrders.x p ≤ Obelisk.ThreeOrders.y p then g p else k p
-/
#guard_msgs in
#print Obelisk.SwapFields.join

/--
info: 'Obelisk.SwapFields.two_fields_free' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SwapFields.two_fields_free

/--
info: Obelisk.SwapFields.two_fields_free {α Θ β : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (g k : Obelisk.SwapFields.Field α Θ β) :
  (∀ (p : Obelisk.Pt α Θ), Obelisk.ThreeOrders.x p ≤ Obelisk.ThreeOrders.y p → Obelisk.SwapFields.join g k p = g p) ∧
    ∀ (p : Obelisk.Pt α Θ), Obelisk.ThreeOrders.y p < Obelisk.ThreeOrders.x p → Obelisk.SwapFields.join g k p = k p
-/
#guard_msgs in
#check Obelisk.SwapFields.two_fields_free

/--
info: def Obelisk.SwapFields.foldExt : {α Θ β : Type} →
  [Lean.Grind.CommRing α] → [LE α] → Obelisk.SwapFields.Field α Θ β → Obelisk.SwapFields.Field α Θ β :=
fun {α Θ β : Type} [Lean.Grind.CommRing α] [LE α] (g : Obelisk.SwapFields.Field α Θ β) (p : Obelisk.Pt α Θ) =>
  if Obelisk.ThreeOrders.x p ≤ Obelisk.ThreeOrders.y p then g p else g (Obelisk.swap p)
-/
#guard_msgs in
#print Obelisk.SwapFields.foldExt

/--
info: 'Obelisk.SwapFields.foldExt_agrees' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SwapFields.foldExt_agrees

/--
info: Obelisk.SwapFields.foldExt_agrees {α Θ β : Type} [Lean.Grind.CommRing α] [LE α] (g : Obelisk.SwapFields.Field α Θ β)
  (p : Obelisk.Pt α Θ) (hp : Obelisk.ThreeOrders.x p ≤ Obelisk.ThreeOrders.y p) : Obelisk.SwapFields.foldExt g p = g p
-/
#guard_msgs in
#check Obelisk.SwapFields.foldExt_agrees

/--
info: 'Obelisk.SwapFields.foldExt_even' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SwapFields.foldExt_even

/--
info: Obelisk.SwapFields.foldExt_even {α Θ β : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (g : Obelisk.SwapFields.Field α Θ β) :
  Obelisk.SwapFields.Even (Obelisk.SwapFields.foldExt g)
-/
#guard_msgs in
#check Obelisk.SwapFields.foldExt_even

/--
info: 'Obelisk.SwapFields.even_determined' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SwapFields.even_determined

/--
info: Obelisk.SwapFields.even_determined {α Θ β : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (F G : Obelisk.SwapFields.Field α Θ β)
  (hF : Obelisk.SwapFields.Even F) (hG : Obelisk.SwapFields.Even G)
  (h : ∀ (p : Obelisk.Pt α Θ), Obelisk.ThreeOrders.x p ≤ Obelisk.ThreeOrders.y p → F p = G p) (p : Obelisk.Pt α Θ) :
  F p = G p
-/
#guard_msgs in
#check Obelisk.SwapFields.even_determined

/--
info: def Obelisk.SwapFields.oddExt : {α Θ β : Type} →
  [Lean.Grind.CommRing α] →
    [Lean.Grind.CommRing β] → [LE α] → Obelisk.SwapFields.Field α Θ β → Obelisk.SwapFields.Field α Θ β :=
fun {α Θ β : Type} [Lean.Grind.CommRing α] [Lean.Grind.CommRing β] [LE α] (g : Obelisk.SwapFields.Field α Θ β)
    (p : Obelisk.Pt α Θ) =>
  if Obelisk.ThreeOrders.x p ≤ Obelisk.ThreeOrders.y p then g p else -g (Obelisk.swap p)
-/
#guard_msgs in
#print Obelisk.SwapFields.oddExt

/--
info: 'Obelisk.SwapFields.oddExt_agrees' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SwapFields.oddExt_agrees

/--
info: Obelisk.SwapFields.oddExt_agrees {α Θ β : Type} [Lean.Grind.CommRing α] [Lean.Grind.CommRing β] [LE α]
  (g : Obelisk.SwapFields.Field α Θ β) (p : Obelisk.Pt α Θ) (hp : Obelisk.ThreeOrders.x p ≤ Obelisk.ThreeOrders.y p) :
  Obelisk.SwapFields.oddExt g p = g p
-/
#guard_msgs in
#check Obelisk.SwapFields.oddExt_agrees

/--
info: 'Obelisk.SwapFields.oddExt_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SwapFields.oddExt_odd

/--
info: Obelisk.SwapFields.oddExt_odd {α Θ β : Type} [Lean.Grind.CommRing α] [Lean.Grind.CommRing β] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (g : Obelisk.SwapFields.Field α Θ β)
  (hg : ∀ (p : Obelisk.Pt α Θ), Obelisk.ThreeOrders.x p = Obelisk.ThreeOrders.y p → g p = 0) :
  Obelisk.SwapFields.Odd (Obelisk.SwapFields.oddExt g)
-/
#guard_msgs in
#check Obelisk.SwapFields.oddExt_odd

/--
info: 'Obelisk.SwapFields.odd_determined' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SwapFields.odd_determined

/--
info: Obelisk.SwapFields.odd_determined {α Θ β : Type} [Lean.Grind.CommRing α] [Lean.Grind.CommRing β] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (F G : Obelisk.SwapFields.Field α Θ β)
  (hF : Obelisk.SwapFields.Odd F) (hG : Obelisk.SwapFields.Odd G)
  (h : ∀ (p : Obelisk.Pt α Θ), Obelisk.ThreeOrders.x p ≤ Obelisk.ThreeOrders.y p → F p = G p) (p : Obelisk.Pt α Θ) :
  F p = G p
-/
#guard_msgs in
#check Obelisk.SwapFields.odd_determined

/--
info: 'Obelisk.SwapFields.odd_needs_zero_on_boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SwapFields.odd_needs_zero_on_boundary

/--
info: Obelisk.SwapFields.odd_needs_zero_on_boundary {α Θ β : Type} [Lean.Grind.CommRing α] [Lean.Grind.CommRing β] [LE α]
  [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] [Lean.Grind.NoNatZeroDivisors β]
  (g : Obelisk.SwapFields.Field α Θ β) (p : Obelisk.Pt α Θ) (hp : Obelisk.ThreeOrders.x p = Obelisk.ThreeOrders.y p)
  (hg : g p ≠ 0) :
  ¬∃ (F : Obelisk.SwapFields.Field α Θ β),
      Obelisk.SwapFields.Odd F ∧ ∀ (q : Obelisk.Pt α Θ), Obelisk.ThreeOrders.x q ≤ Obelisk.ThreeOrders.y q → F q = g q
-/
#guard_msgs in
#check Obelisk.SwapFields.odd_needs_zero_on_boundary

/-! ## The cone at every slope — `Obelisk/SlopeFamily.lean` -/

/--
info: def Obelisk.Slope.radial : {α Θ : Type} → [Lean.Grind.CommRing α] → α → Obelisk.Pt α Θ → Obelisk.Pt α Θ :=
fun {α Θ : Type} [Lean.Grind.CommRing α] (m : α) (p : Obelisk.Pt α Θ) => { r := m * (1 - p.h), θ := p.θ, h := p.h }
-/
#guard_msgs in
#print Obelisk.Slope.radial

/--
info: def Obelisk.Slope.vertical : {α Θ : Type} → [Lean.Grind.CommRing α] → α → Obelisk.Pt α Θ → Obelisk.Pt α Θ :=
fun {α Θ : Type} [Lean.Grind.CommRing α] (k : α) (p : Obelisk.Pt α Θ) => { r := p.r, θ := p.θ, h := 1 - k * p.r }
-/
#guard_msgs in
#print Obelisk.Slope.vertical

/--
info: def Obelisk.Slope.cone : {α Θ : Type} → [Lean.Grind.CommRing α] → [LE α] → α → Obelisk.Pt α Θ → Prop :=
fun {α Θ : Type} [Lean.Grind.CommRing α] [LE α] (m : α) (p : Obelisk.Pt α Θ) =>
  0 ≤ p.h ∧ p.h ≤ 1 ∧ 0 ≤ p.r ∧ p.r ≤ m * (1 - p.h)
-/
#guard_msgs in
#print Obelisk.Slope.cone

/--
info: def Obelisk.Slope.cell : {α Θ : Type} → [Lean.Grind.CommRing α] → [LE α] → [LT α] → α → α → Obelisk.Pt α Θ → Prop :=
fun {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] (m k : α) (p : Obelisk.Pt α Θ) =>
  0 ≤ p.h ∧
    p.h < 1 ∧
      m * (1 - p.h) ≤ p.r ∧
        Obelisk.Slope.cone m (Obelisk.Slope.radial m p) ∧ Obelisk.Slope.cone m (Obelisk.Slope.vertical k p)
-/
#guard_msgs in
#print Obelisk.Slope.cell

/--
info: def Obelisk.Slope.slopeSwap : {α Θ : Type} → [Lean.Grind.CommRing α] → α → α → Obelisk.Pt α Θ → Obelisk.Pt α Θ :=
fun {α Θ : Type} [Lean.Grind.CommRing α] (m k : α) (p : Obelisk.Pt α Θ) =>
  { r := m * (1 - p.h), θ := p.θ, h := 1 - k * p.r }
-/
#guard_msgs in
#print Obelisk.Slope.slopeSwap

/--
info: def Obelisk.Slope.fromDepths : {α Θ : Type} → [Lean.Grind.CommRing α] → α → α → α → Θ → Obelisk.Pt α Θ :=
fun {α Θ : Type} [Lean.Grind.CommRing α] (m x y : α) (θ : Θ) => { r := m * y, θ := θ, h := 1 - x }
-/
#guard_msgs in
#print Obelisk.Slope.fromDepths

/--
info: 'Obelisk.Slope.cell_depths' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Slope.cell_depths

/--
info: Obelisk.Slope.cell_depths {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
  [Lean.Grind.OrderedRing α] (m k : α) (hm : 0 < m) (hk : 0 < k) (inv : m * k = 1) (p : Obelisk.Pt α Θ) :
  Obelisk.Slope.cell m k p ↔ 0 < 1 - p.h ∧ 1 - p.h ≤ k * p.r ∧ k * p.r ≤ 1
-/
#guard_msgs in
#check Obelisk.Slope.cell_depths

/--
info: 'Obelisk.Slope.pair_bijection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Slope.pair_bijection

/--
info: Obelisk.Slope.pair_bijection {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (m k : α) (inv : m * k = 1) (p : Obelisk.Pt α Θ) (x y : α) (θ : Θ) :
  Obelisk.Slope.fromDepths m (1 - p.h) (k * p.r) p.θ = p ∧
    (1 - (Obelisk.Slope.fromDepths m x y θ).h, k * (Obelisk.Slope.fromDepths m x y θ).r,
        (Obelisk.Slope.fromDepths m x y θ).θ) =
      (x, y, θ)
-/
#guard_msgs in
#check Obelisk.Slope.pair_bijection

/--
info: 'Obelisk.Slope.slopeSwap_involution' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Slope.slopeSwap_involution

/--
info: Obelisk.Slope.slopeSwap_involution {α Θ : Type} [Lean.Grind.CommRing α] (m k : α) (inv : m * k = 1)
  (p : Obelisk.Pt α Θ) : Obelisk.Slope.slopeSwap m k (Obelisk.Slope.slopeSwap m k p) = p
-/
#guard_msgs in
#check Obelisk.Slope.slopeSwap_involution

/--
info: 'Obelisk.Slope.arm_ratio' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Slope.arm_ratio

/--
info: Obelisk.Slope.arm_ratio {α Θ : Type} [Lean.Grind.CommRing α] (m k : α) (inv : m * k = 1) (p : Obelisk.Pt α Θ) :
  p.r - (Obelisk.Slope.radial m p).r = m * (p.h - (Obelisk.Slope.vertical k p).h)
-/
#guard_msgs in
#check Obelisk.Slope.arm_ratio

/--
info: 'Obelisk.Slope.cancel_positive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Slope.cancel_positive

/--
info: Obelisk.Slope.cancel_positive {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (a b : α) (hb : 0 < b) (zero : a * b = 0) : a = 0
-/
#guard_msgs in
#check Obelisk.Slope.cancel_positive

/--
info: 'Obelisk.Slope.equal_arms_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Slope.equal_arms_iff

/--
info: Obelisk.Slope.equal_arms_iff {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (m k : α) (hm : 0 < m) (hk : 0 < k) (inv : m * k = 1) (θ : Θ) :
  (∀ (p : Obelisk.Pt α Θ),
      Obelisk.Slope.cell m k p → p.r - (Obelisk.Slope.radial m p).r = p.h - (Obelisk.Slope.vertical k p).h) ↔
    m = 1
-/
#guard_msgs in
#check Obelisk.Slope.equal_arms_iff

/--
info: 'Obelisk.Slope.canonical_cells_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Slope.canonical_cells_iff

/--
info: Obelisk.Slope.canonical_cells_iff {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (m k : α) (hm : 0 < m) (hk : 0 < k) (inv : m * k = 1) (θ : Θ) :
  (∀ (p : Obelisk.Pt α Θ), Obelisk.Slope.cell m k p ↔ Obelisk.IsCell p) ↔ m = 1
-/
#guard_msgs in
#check Obelisk.Slope.canonical_cells_iff

/--
info: 'Obelisk.Slope.slopeSwap_depths' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Slope.slopeSwap_depths

/--
info: Obelisk.Slope.slopeSwap_depths {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (m k : α) (inv : m * k = 1) (p : Obelisk.Pt α Θ) :
  1 - (Obelisk.Slope.slopeSwap m k p).h = k * p.r ∧ k * (Obelisk.Slope.slopeSwap m k p).r = 1 - p.h
-/
#guard_msgs in
#check Obelisk.Slope.slopeSwap_depths

/--
info: 'Obelisk.Slope.equal_arms_rational' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Slope.equal_arms_rational

/--
info: Obelisk.Slope.equal_arms_rational {Θ : Type} (m : Rat) (hm : 0 < m) (θ : Θ) :
  (∀ (p : Obelisk.Pt Rat Θ),
      Obelisk.Slope.cell m m⁻¹ p → p.r - (Obelisk.Slope.radial m p).r = p.h - (Obelisk.Slope.vertical m⁻¹ p).h) ↔
    m = 1
-/
#guard_msgs in
#check Obelisk.Slope.equal_arms_rational

/--
info: def Obelisk.Slope.strictOuter : {α Θ : Type} →
  [Lean.Grind.CommRing α] → [LE α] → [LT α] → α → α → Obelisk.Pt α Θ → Prop :=
fun {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] (m k : α) (p : Obelisk.Pt α Θ) =>
  Obelisk.Slope.cell m k p ∧ m * (1 - p.h) < p.r
-/
#guard_msgs in
#print Obelisk.Slope.strictOuter

/--
info: def Obelisk.Slope.strictInner : {α Θ : Type} → [Lean.Grind.CommRing α] → [LE α] → [LT α] → α → Obelisk.Pt α Θ → Prop :=
fun {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] (m : α) (p : Obelisk.Pt α Θ) =>
  0 ≤ p.h ∧ p.h < 1 ∧ 0 < p.r ∧ p.r < m * (1 - p.h)
-/
#guard_msgs in
#print Obelisk.Slope.strictInner

/--
info: 'Obelisk.Slope.slopeSwap_exchanges' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Slope.slopeSwap_exchanges

/--
info: Obelisk.Slope.slopeSwap_exchanges {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (m k : α) (hm : 0 < m) (hk : 0 < k) (inv : m * k = 1)
  (p : Obelisk.Pt α Θ) :
  (Obelisk.Slope.strictOuter m k p ↔ Obelisk.Slope.strictInner m (Obelisk.Slope.slopeSwap m k p)) ∧
    (Obelisk.Slope.strictInner m p ↔ Obelisk.Slope.strictOuter m k (Obelisk.Slope.slopeSwap m k p))
-/
#guard_msgs in
#check Obelisk.Slope.slopeSwap_exchanges

/-! ## What singles out slope 1, and what does not — `Obelisk/SlopeOne.lean` -/

/--
info: def Obelisk.Slope.surface : {α Θ : Type} → [Lean.Grind.CommRing α] → [LE α] → [LT α] → α → Obelisk.Pt α Θ → Prop :=
fun {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] (m : α) (p : Obelisk.Pt α Θ) =>
  0 ≤ p.h ∧ p.h < 1 ∧ p.r = m * (1 - p.h)
-/
#guard_msgs in
#print Obelisk.Slope.surface

/--
info: 'Obelisk.Slope.swap_exchanges_setpoints_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Slope.swap_exchanges_setpoints_iff

/--
info: Obelisk.Slope.swap_exchanges_setpoints_iff {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (m k : α) (inv : m * k = 1) (θ : Θ) :
  (∀ (p : Obelisk.Pt α Θ),
      Obelisk.Slope.radial m (Obelisk.swap p) = Obelisk.Slope.vertical k p ∧
        Obelisk.Slope.vertical k (Obelisk.swap p) = Obelisk.Slope.radial m p) ↔
    m = 1
-/
#guard_msgs in
#check Obelisk.Slope.swap_exchanges_setpoints_iff

/--
info: 'Obelisk.Slope.swap_fixes_surface_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Slope.swap_fixes_surface_iff

/--
info: Obelisk.Slope.swap_fixes_surface_iff {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (m : α) (θ : Θ) :
  (∀ (p : Obelisk.Pt α Θ), Obelisk.Slope.surface m p → Obelisk.swap p = p) ↔ m = 1
-/
#guard_msgs in
#check Obelisk.Slope.swap_fixes_surface_iff

/--
info: 'Obelisk.Slope.swap_exchanges_domains_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Slope.swap_exchanges_domains_iff

/--
info: Obelisk.Slope.swap_exchanges_domains_iff {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (m k : α) (hm : 0 < m) (hk : 0 < k) (inv : m * k = 1) (θ : Θ) :
  (∀ (p : Obelisk.Pt α Θ), Obelisk.Slope.strictOuter m k p ↔ Obelisk.Slope.strictInner m (Obelisk.swap p)) ↔ m = 1
-/
#guard_msgs in
#check Obelisk.Slope.swap_exchanges_domains_iff

/--
info: 'Obelisk.Slope.slope_one_cells' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Slope.slope_one_cells

/--
info: Obelisk.Slope.slope_one_cells {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (θ : Θ) (p : Obelisk.Pt α Θ) :
  Obelisk.Slope.cell 1 1 p ↔ Obelisk.IsCell p
-/
#guard_msgs in
#check Obelisk.Slope.slope_one_cells

/-! ## The cone's own norm — `Obelisk/BaseNorm.lean` -/

/--
info: def Obelisk.BaseNorm.absA : {α : Type} → [Lean.Grind.CommRing α] → [LE α] → α → α :=
fun {α : Type} [Lean.Grind.CommRing α] [LE α] (x : α) => if 0 ≤ x then x else -x
-/
#guard_msgs in
#print Obelisk.BaseNorm.absA

/--
info: def Obelisk.BaseNorm.maxA : {α : Type} → [LE α] → α → α → α :=
fun {α : Type} [LE α] (x y : α) => if x ≤ y then y else x
-/
#guard_msgs in
#print Obelisk.BaseNorm.maxA

/--
info: def Obelisk.BaseNorm.InK : {α : Type} → [Lean.Grind.CommRing α] → [LE α] → α → α → α → Prop :=
fun {α : Type} [Lean.Grind.CommRing α] [LE α] (m D v : α) => -(m * D) ≤ v ∧ v ≤ m * D
-/
#guard_msgs in
#print Obelisk.BaseNorm.InK

/--
info: def Obelisk.BaseNorm.baseNorm : {α : Type} → [Lean.Grind.CommRing α] → [LE α] → α → α → α → α :=
fun {α : Type} [Lean.Grind.CommRing α] [LE α] (k D v : α) =>
  Obelisk.BaseNorm.maxA (Obelisk.BaseNorm.absA D) (k * Obelisk.BaseNorm.absA v)
-/
#guard_msgs in
#print Obelisk.BaseNorm.baseNorm

/--
info: 'Obelisk.BaseNorm.absA_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.BaseNorm.absA_nonneg

/--
info: Obelisk.BaseNorm.absA_nonneg {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (x : α) : 0 ≤ Obelisk.BaseNorm.absA x
-/
#guard_msgs in
#check Obelisk.BaseNorm.absA_nonneg

/--
info: 'Obelisk.BaseNorm.le_absA' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.BaseNorm.le_absA

/--
info: Obelisk.BaseNorm.le_absA {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
  [Lean.Grind.OrderedRing α] (x : α) : x ≤ Obelisk.BaseNorm.absA x ∧ -x ≤ Obelisk.BaseNorm.absA x
-/
#guard_msgs in
#check Obelisk.BaseNorm.le_absA

/--
info: 'Obelisk.BaseNorm.absA_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.BaseNorm.absA_le_iff

/--
info: Obelisk.BaseNorm.absA_le_iff {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (x c : α) : Obelisk.BaseNorm.absA x ≤ c ↔ x ≤ c ∧ -x ≤ c
-/
#guard_msgs in
#check Obelisk.BaseNorm.absA_le_iff

/--
info: 'Obelisk.BaseNorm.maxA_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.BaseNorm.maxA_le_iff

/--
info: Obelisk.BaseNorm.maxA_le_iff {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (x y c : α) : Obelisk.BaseNorm.maxA x y ≤ c ↔ x ≤ c ∧ y ≤ c
-/
#guard_msgs in
#check Obelisk.BaseNorm.maxA_le_iff

/--
info: 'Obelisk.BaseNorm.maxA_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.BaseNorm.maxA_comm

/--
info: Obelisk.BaseNorm.maxA_comm {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
  [Lean.Grind.OrderedRing α] (x y : α) : Obelisk.BaseNorm.maxA x y = Obelisk.BaseNorm.maxA y x
-/
#guard_msgs in
#check Obelisk.BaseNorm.maxA_comm

/--
info: 'Obelisk.BaseNorm.mul_absA' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.BaseNorm.mul_absA

/--
info: Obelisk.BaseNorm.mul_absA {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
  [Lean.Grind.OrderedRing α] (k x : α) (hk : 0 ≤ k) : k * Obelisk.BaseNorm.absA x = Obelisk.BaseNorm.absA (k * x)
-/
#guard_msgs in
#check Obelisk.BaseNorm.mul_absA

/--
info: 'Obelisk.BaseNorm.baseNorm_le_split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.BaseNorm.baseNorm_le_split

/--
info: Obelisk.BaseNorm.baseNorm_le_split {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (m k : α) (hm : 0 < m) (hk : 0 < k) (inv : m * k = 1)
  (Da va Db vb : α) (ha : Obelisk.BaseNorm.InK m Da va) (hb : Obelisk.BaseNorm.InK m Db vb) :
  Obelisk.BaseNorm.baseNorm k (Da - Db) (va - vb) ≤ Da + Db
-/
#guard_msgs in
#check Obelisk.BaseNorm.baseNorm_le_split

/--
info: 'Obelisk.BaseNorm.edge_inK' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.BaseNorm.edge_inK

/--
info: Obelisk.BaseNorm.edge_inK (m a : Rat) (hm : 0 < m) (ha : 0 ≤ a) :
  Obelisk.BaseNorm.InK m a (m * a) ∧ Obelisk.BaseNorm.InK m a (-(m * a))
-/
#guard_msgs in
#check Obelisk.BaseNorm.edge_inK

/--
info: 'Obelisk.BaseNorm.baseNorm_attained' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.BaseNorm.baseNorm_attained

/--
info: Obelisk.BaseNorm.baseNorm_attained (m k : Rat) (hm : 0 < m) (inv : m * k = 1) (D v : Rat) :
  ∃ (Da : Rat),
    ∃ (va : Rat),
      ∃ (Db : Rat),
        ∃ (vb : Rat),
          Obelisk.BaseNorm.InK m Da va ∧
            Obelisk.BaseNorm.InK m Db vb ∧ Da - Db = D ∧ va - vb = v ∧ Da + Db = Obelisk.BaseNorm.baseNorm k D v
-/
#guard_msgs in
#check Obelisk.BaseNorm.baseNorm_attained

/--
info: 'Obelisk.BaseNorm.setpoints_land_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.BaseNorm.setpoints_land_iff

/--
info: Obelisk.BaseNorm.setpoints_land_iff {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (m k : α) (hm : 0 < m) (hk : 0 < k) (inv : m * k = 1)
  (p : Obelisk.Pt α Θ) :
  Obelisk.Slope.cone m (Obelisk.Slope.radial m p) ∧ Obelisk.Slope.cone m (Obelisk.Slope.vertical k p) ↔
    0 ≤ 1 - p.h ∧ 0 ≤ p.r ∧ Obelisk.BaseNorm.baseNorm k (1 - p.h) p.r ≤ 1
-/
#guard_msgs in
#check Obelisk.BaseNorm.setpoints_land_iff

/--
info: 'Obelisk.BaseNorm.arms_equal_baseNorm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.BaseNorm.arms_equal_baseNorm

/--
info: Obelisk.BaseNorm.arms_equal_baseNorm {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (m k : α) (hk : 0 < k) (inv : m * k = 1) (p : Obelisk.Pt α Θ) :
  Obelisk.BaseNorm.baseNorm k 0 (p.r - (Obelisk.Slope.radial m p).r) =
    Obelisk.BaseNorm.baseNorm k (1 - p.h - (1 - (Obelisk.Slope.vertical k p).h)) 0
-/
#guard_msgs in
#check Obelisk.BaseNorm.arms_equal_baseNorm

/--
info: 'Obelisk.BaseNorm.slopeSwap_isometry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.BaseNorm.slopeSwap_isometry

/--
info: Obelisk.BaseNorm.slopeSwap_isometry {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (m k : α) (hk : 0 < k) (inv : m * k = 1) (p q : Obelisk.Pt α Θ) :
  Obelisk.BaseNorm.baseNorm k (1 - (Obelisk.Slope.slopeSwap m k p).h - (1 - (Obelisk.Slope.slopeSwap m k q).h))
      ((Obelisk.Slope.slopeSwap m k p).r - (Obelisk.Slope.slopeSwap m k q).r) =
    Obelisk.BaseNorm.baseNorm k (1 - p.h - (1 - q.h)) (p.r - q.r)
-/
#guard_msgs in
#check Obelisk.BaseNorm.slopeSwap_isometry

/-! ## A as the centre of a scale gauge: the cone, its slope and the cylinder — `Obelisk/ScaleGauge.lean` -/

/--
info: def Obelisk.ScaleGauge.bdryPt : {α Θ : Type} → [Lean.Grind.CommRing α] → (α → α) → Θ → α → Obelisk.Pt α Θ :=
fun {α Θ : Type} [Lean.Grind.CommRing α] (φ : α → α) (θ : Θ) (d : α) => { r := φ d, θ := θ, h := 1 - d }
-/
#guard_msgs in
#print Obelisk.ScaleGauge.bdryPt

/--
info: def Obelisk.ScaleGauge.ContractionInvariant : {α : Type} → [Lean.Grind.CommRing α] → [LE α] → [LT α] → (α → α) → Prop :=
fun {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] (φ : α → α) =>
  ∀ (c d : α), 0 < c → c ≤ 1 → 0 ≤ d → d ≤ 1 → φ (c * d) = c * φ d
-/
#guard_msgs in
#print Obelisk.ScaleGauge.ContractionInvariant

/--
info: 'Obelisk.ScaleGauge.contractionInvariant_iff_points' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.ScaleGauge.contractionInvariant_iff_points

/--
info: Obelisk.ScaleGauge.contractionInvariant_iff_points {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] (φ : α → α)
  (θ : Θ) :
  Obelisk.ScaleGauge.ContractionInvariant φ ↔
    ∀ (c d : α),
      0 < c →
        c ≤ 1 →
          0 ≤ d → d ≤ 1 → Obelisk.contract c (Obelisk.ScaleGauge.bdryPt φ θ d) = Obelisk.ScaleGauge.bdryPt φ θ (c * d)
-/
#guard_msgs in
#check Obelisk.ScaleGauge.contractionInvariant_iff_points

/--
info: 'Obelisk.ScaleGauge.contraction_invariant_is_cone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.ScaleGauge.contraction_invariant_is_cone

/--
info: Obelisk.ScaleGauge.contraction_invariant_is_cone {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (φ : α → α) (h : Obelisk.ScaleGauge.ContractionInvariant φ) (d : α) :
  0 < d → d ≤ 1 → φ d = φ 1 * d
-/
#guard_msgs in
#check Obelisk.ScaleGauge.contraction_invariant_is_cone

/--
info: 'Obelisk.ScaleGauge.contraction_invariant_at_A' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.ScaleGauge.contraction_invariant_at_A

/--
info: Obelisk.ScaleGauge.contraction_invariant_at_A {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (φ : α → α) (h : Obelisk.ScaleGauge.ContractionInvariant φ) (c : α)
  (c0 : 0 < c) (c1 : c < 1) : φ 0 = 0
-/
#guard_msgs in
#check Obelisk.ScaleGauge.contraction_invariant_at_A

/--
info: 'Obelisk.ScaleGauge.cone_is_contraction_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.ScaleGauge.cone_is_contraction_invariant

/--
info: Obelisk.ScaleGauge.cone_is_contraction_invariant {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] (m : α) :
  Obelisk.ScaleGauge.ContractionInvariant fun (d : α) => m * d
-/
#guard_msgs in
#check Obelisk.ScaleGauge.cone_is_contraction_invariant

/--
info: def Obelisk.ScaleGauge.unitChange : {α Θ : Type} → [Lean.Grind.CommRing α] → α → Obelisk.Pt α Θ → Obelisk.Pt α Θ :=
fun {α Θ : Type} [Lean.Grind.CommRing α] (k : α) (p : Obelisk.Pt α Θ) => { r := k * p.r, θ := p.θ, h := p.h }
-/
#guard_msgs in
#print Obelisk.ScaleGauge.unitChange

/--
info: 'Obelisk.ScaleGauge.unitChange_cell' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.ScaleGauge.unitChange_cell

/--
info: Obelisk.ScaleGauge.unitChange_cell {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (m k : α) (hm : 0 < m) (hk : 0 < k) (inv : m * k = 1)
  (p : Obelisk.Pt α Θ) : Obelisk.Slope.cell m k p ↔ Obelisk.IsCell (Obelisk.ScaleGauge.unitChange k p)
-/
#guard_msgs in
#check Obelisk.ScaleGauge.unitChange_cell

/--
info: 'Obelisk.ScaleGauge.unitChange_slopeSwap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.ScaleGauge.unitChange_slopeSwap

/--
info: Obelisk.ScaleGauge.unitChange_slopeSwap {α Θ : Type} [Lean.Grind.CommRing α] (m k : α) (inv : m * k = 1)
  (p : Obelisk.Pt α Θ) :
  Obelisk.ScaleGauge.unitChange k (Obelisk.Slope.slopeSwap m k p) = Obelisk.swap (Obelisk.ScaleGauge.unitChange k p)
-/
#guard_msgs in
#check Obelisk.ScaleGauge.unitChange_slopeSwap

/--
info: 'Obelisk.ScaleGauge.contract_cell_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.ScaleGauge.contract_cell_iff

/--
info: Obelisk.ScaleGauge.contract_cell_iff {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (c c' : α) (c0 : 0 < c) (c1 : c ≤ 1) (hc : c * c' = 1)
  (q : Obelisk.Pt α Θ) :
  (∃ (p : Obelisk.Pt α Θ), Obelisk.IsCell p ∧ Obelisk.contract c p = q) ↔ Obelisk.IsCell q ∧ Obelisk.ThreeOrders.y q ≤ c
-/
#guard_msgs in
#check Obelisk.ScaleGauge.contract_cell_iff

/-! ## Pure gauge iff zero around every plaquette of cells — `Obelisk/Plaquette.lean` -/

/--
info: def Obelisk.Plaquette.Flat : Nat → Obelisk.EndpointKernel.Grid → Prop :=
fun (n : Nat) (f : Obelisk.EndpointKernel.Grid) =>
  ∀ (a b : Nat), a + 1 ≤ b → b + 1 < n → Obelisk.EndpointKernel.squareSum f a b = 0
-/
#guard_msgs in
#print Obelisk.Plaquette.Flat

/--
info: 'Obelisk.Plaquette.flat_iff_endpoint_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Plaquette.flat_iff_endpoint_sum

/--
info: Obelisk.Plaquette.flat_iff_endpoint_sum (n : Nat) (f : Obelisk.EndpointKernel.Grid) :
  Obelisk.Plaquette.Flat n f ↔ ∃ (F : Nat → Rat), ∃ (G : Nat → Rat), ∀ (a b : Nat), a ≤ b → b < n → f a b = F a + G b
-/
#guard_msgs in
#check Obelisk.Plaquette.flat_iff_endpoint_sum

/--
info: 'Obelisk.Plaquette.flat_iff_determined' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Plaquette.flat_iff_determined

/--
info: Obelisk.Plaquette.flat_iff_determined (n : Nat) (f : Obelisk.EndpointKernel.Grid) :
  Obelisk.Plaquette.Flat n f ↔ Obelisk.EndpointKernel.determined n f
-/
#guard_msgs in
#check Obelisk.Plaquette.flat_iff_determined

/--
info: 'Obelisk.Plaquette.flat_count' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Plaquette.flat_count

/--
info: Obelisk.Plaquette.flat_count (n : Nat) :
  (∀ (a b : Nat), (a, b) ∈ Obelisk.EndpointKernel.corners n ↔ 0 < a ∧ a < b ∧ b < n) ∧
    2 * (Obelisk.EndpointKernel.corners n).length = (n - 1) * (n - 2)
-/
#guard_msgs in
#check Obelisk.Plaquette.flat_count

/-! ## Reading: Euclidean distance in a meridian (adds a squared distance) — `Obelisk/Readings/Distance.lean` -/

/--
info: def Obelisk.sqDistApex : {α Θ : Type} → [Lean.Grind.CommRing α] → Obelisk.Pt α Θ → α :=
fun {α Θ : Type} [Lean.Grind.CommRing α] (p : Obelisk.Pt α Θ) => p.r ^ 2 + (1 - p.h) ^ 2
-/
#guard_msgs in
#print Obelisk.sqDistApex

/--
info: 'Obelisk.arms_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.arms_orthogonal

/--
info: Obelisk.arms_orthogonal {α Θ : Type} [Lean.Grind.CommRing α] (p : Obelisk.Pt α Θ) :
  (p.r - (Obelisk.radialSetpoint p).r) * (p.r - (Obelisk.verticalSetpoint p).r) +
      (p.h - (Obelisk.radialSetpoint p).h) * (p.h - (Obelisk.verticalSetpoint p).h) =
    0
-/
#guard_msgs in
#check Obelisk.arms_orthogonal

/--
info: 'Obelisk.swap_meridional_isometry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.swap_meridional_isometry

/--
info: Obelisk.swap_meridional_isometry {α Θ : Type} [Lean.Grind.CommRing α] (p q : Obelisk.Pt α Θ) :
  ((Obelisk.swap p).r - (Obelisk.swap q).r) ^ 2 + ((Obelisk.swap p).h - (Obelisk.swap q).h) ^ 2 =
    (p.r - q.r) ^ 2 + (p.h - q.h) ^ 2
-/
#guard_msgs in
#check Obelisk.swap_meridional_isometry

/--
info: 'Obelisk.axle_perp_interface' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.axle_perp_interface

/--
info: Obelisk.axle_perp_interface {α Θ : Type} [Lean.Grind.CommRing α] (p : Obelisk.Pt α Θ) :
  (p.r - (Obelisk.swap p).r) * ((Obelisk.verticalSetpoint p).r - (Obelisk.radialSetpoint p).r) +
      (p.h - (Obelisk.swap p).h) * ((Obelisk.verticalSetpoint p).h - (Obelisk.radialSetpoint p).h) =
    0
-/
#guard_msgs in
#check Obelisk.axle_perp_interface

/--
info: 'Obelisk.sqDistApex_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.sqDistApex_swap

/--
info: Obelisk.sqDistApex_swap {α Θ : Type} [Lean.Grind.CommRing α] (p : Obelisk.Pt α Θ) :
  Obelisk.sqDistApex (Obelisk.swap p) = Obelisk.sqDistApex p
-/
#guard_msgs in
#check Obelisk.sqDistApex_swap

/--
info: 'Obelisk.sqDistApex_setpoints' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.sqDistApex_setpoints

/--
info: Obelisk.sqDistApex_setpoints {α Θ : Type} [Lean.Grind.CommRing α] (p : Obelisk.Pt α Θ) :
  Obelisk.sqDistApex (Obelisk.radialSetpoint p) = 2 * (1 - p.h) ^ 2 ∧
    Obelisk.sqDistApex (Obelisk.verticalSetpoint p) = 2 * p.r ^ 2
-/
#guard_msgs in
#check Obelisk.sqDistApex_setpoints

/--
info: 'Obelisk.sqDistApex_setpoint_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.sqDistApex_setpoint_diff

/--
info: Obelisk.sqDistApex_setpoint_diff {α Θ : Type} [Lean.Grind.CommRing α] (p : Obelisk.Pt α Θ) :
  Obelisk.sqDistApex (Obelisk.verticalSetpoint p) - Obelisk.sqDistApex (Obelisk.radialSetpoint p) =
    2 * Obelisk.departure p * (p.r + 1 - p.h)
-/
#guard_msgs in
#check Obelisk.sqDistApex_setpoint_diff

/--
info: 'Obelisk.sqDistApex_eq_dist_to_apex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.sqDistApex_eq_dist_to_apex

/--
info: Obelisk.sqDistApex_eq_dist_to_apex {α Θ : Type} [Lean.Grind.CommRing α] (p : Obelisk.Pt α Θ) :
  Obelisk.sqDistApex p = (p.r - (Obelisk.apex p.θ).r) ^ 2 + ((Obelisk.apex p.θ).h - p.h) ^ 2
-/
#guard_msgs in
#check Obelisk.sqDistApex_eq_dist_to_apex

/--
info: 'Obelisk.apex_sqDist_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.apex_sqDist_zero

/--
info: Obelisk.apex_sqDist_zero {α Θ : Type} [Lean.Grind.CommRing α] (θ : Θ) : Obelisk.sqDistApex (Obelisk.apex θ) = 0
-/
#guard_msgs in
#check Obelisk.apex_sqDist_zero

/--
info: 'Obelisk.contract_scales_sq_dist' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.contract_scales_sq_dist

/--
info: Obelisk.contract_scales_sq_dist {α Θ : Type} [Lean.Grind.CommRing α] (c : α) (p q : Obelisk.Pt α Θ) :
  ((Obelisk.contract c p).r - (Obelisk.contract c q).r) ^ 2 +
      ((Obelisk.contract c p).h - (Obelisk.contract c q).h) ^ 2 =
    c ^ 2 * ((p.r - q.r) ^ 2 + (p.h - q.h) ^ 2)
-/
#guard_msgs in
#check Obelisk.contract_scales_sq_dist

/--
info: 'Obelisk.contract_scales_sq_dist_to_apex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.contract_scales_sq_dist_to_apex

/--
info: Obelisk.contract_scales_sq_dist_to_apex {α Θ : Type} [Lean.Grind.CommRing α] (c : α) (p : Obelisk.Pt α Θ) :
  (Obelisk.contract c p).r ^ 2 + (1 - (Obelisk.contract c p).h) ^ 2 = c ^ 2 * (p.r ^ 2 + (1 - p.h) ^ 2)
-/
#guard_msgs in
#check Obelisk.contract_scales_sq_dist_to_apex

/--
info: 'Obelisk.strict_exterior_apex_order' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.strict_exterior_apex_order

/--
info: Obelisk.strict_exterior_apex_order {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p : Obelisk.Pt α Θ) (hp : Obelisk.InStrictExterior p) :
  0 < 1 - p.h ∧
    1 - p.h < p.r ∧ Obelisk.sqDistApex (Obelisk.radialSetpoint p) < Obelisk.sqDistApex (Obelisk.verticalSetpoint p)
-/
#guard_msgs in
#check Obelisk.strict_exterior_apex_order

/--
info: 'Obelisk.apex_limit_of_both_domains' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.apex_limit_of_both_domains

/--
info: Obelisk.apex_limit_of_both_domains {Θ : Type} (θ : Θ) (ε : Rat) (pos : 0 < ε) :
  ∃ (p : Obelisk.Pt Rat Θ),
    ∃ (q : Obelisk.Pt Rat Θ),
      p.θ = θ ∧
        q.θ = θ ∧
          Obelisk.InInterior p ∧
            Obelisk.IsCell q ∧
              Obelisk.InStrictExterior q ∧
                0 < Obelisk.sqDistApex p ∧
                  Obelisk.sqDistApex p < ε ^ 2 ∧ 0 < Obelisk.sqDistApex q ∧ Obelisk.sqDistApex q < ε ^ 2
-/
#guard_msgs in
#check Obelisk.apex_limit_of_both_domains

/--
info: 'Obelisk.Slope.setpoint_ratio' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Slope.setpoint_ratio

/--
info: Obelisk.Slope.setpoint_ratio {α Θ : Type} [Lean.Grind.CommRing α] (m k : α) (inv : m * k = 1) (p : Obelisk.Pt α Θ) :
  Obelisk.sqDistApex (Obelisk.Slope.radial m p) = (1 + m ^ 2) * (1 - p.h) ^ 2 ∧
    Obelisk.sqDistApex (Obelisk.Slope.vertical k p) = (1 + m ^ 2) * (k * p.r) ^ 2
-/
#guard_msgs in
#check Obelisk.Slope.setpoint_ratio

/-! ## Reading: a local Hamiltonian (adds a Hamiltonian and a touching relation) — `Obelisk/Readings/Locality.lean` -/

/--
info: structure Obelisk.Readings.Locality.LocalAlgebra (S Op : Type) : Type
number of parameters: 2
fields:
  Obelisk.Readings.Locality.LocalAlgebra.zero : Op
  Obelisk.Readings.Locality.LocalAlgebra.add : Op → Op → Op
  Obelisk.Readings.Locality.LocalAlgebra.br : Op → Op → Op
  Obelisk.Readings.Locality.LocalAlgebra.SuppIn : Op → (S → Prop) → Prop
  Obelisk.Readings.Locality.LocalAlgebra.mono : ∀ {a : Op} {X Y : S → Prop},
      self.SuppIn a X → (∀ (s : S), X s → Y s) → self.SuppIn a Y
  Obelisk.Readings.Locality.LocalAlgebra.zero_supp : ∀ (X : S → Prop), self.SuppIn self.zero X
  Obelisk.Readings.Locality.LocalAlgebra.add_supp : ∀ {a b : Op} {X : S → Prop},
      self.SuppIn a X → self.SuppIn b X → self.SuppIn (self.add a b) X
  Obelisk.Readings.Locality.LocalAlgebra.br_supp : ∀ {a b : Op} {X Y : S → Prop},
      self.SuppIn a X → self.SuppIn b Y → self.SuppIn (self.br a b) fun (s : S) => X s ∨ Y s
  Obelisk.Readings.Locality.LocalAlgebra.br_disjoint : ∀ {a b : Op} {X Y : S → Prop},
      self.SuppIn a X → self.SuppIn b Y → (∀ (s : S), ¬(X s ∧ Y s)) → self.br a b = self.zero
constructor:
  Obelisk.Readings.Locality.LocalAlgebra.mk {S Op : Type} (zero : Op) (add br : Op → Op → Op)
    (SuppIn : Op → (S → Prop) → Prop)
    (mono : ∀ {a : Op} {X Y : S → Prop}, SuppIn a X → (∀ (s : S), X s → Y s) → SuppIn a Y)
    (zero_supp : ∀ (X : S → Prop), SuppIn zero X)
    (add_supp : ∀ {a b : Op} {X : S → Prop}, SuppIn a X → SuppIn b X → SuppIn (add a b) X)
    (br_supp : ∀ {a b : Op} {X Y : S → Prop}, SuppIn a X → SuppIn b Y → SuppIn (br a b) fun (s : S) => X s ∨ Y s)
    (br_disjoint : ∀ {a b : Op} {X Y : S → Prop}, SuppIn a X → SuppIn b Y → (∀ (s : S), ¬(X s ∧ Y s)) → br a b = zero) :
    Obelisk.Readings.Locality.LocalAlgebra S Op
-/
#guard_msgs in
#print Obelisk.Readings.Locality.LocalAlgebra

/--
info: def Obelisk.Readings.Locality.nbhd : {S : Type} → (S → S → Prop) → (S → Prop) → S → Prop :=
fun {S : Type} (adj : S → S → Prop) (X : S → Prop) (s : S) => X s ∨ ∃ (t : S), X t ∧ adj t s
-/
#guard_msgs in
#print Obelisk.Readings.Locality.nbhd

/--
info: equations:
@[backward_defeq] theorem Obelisk.Readings.Locality.ball.eq_1 : ∀ {S : Type} (adj : S → S → Prop) (x : S → Prop),
  Obelisk.Readings.Locality.ball adj 0 x = x
@[backward_defeq] theorem Obelisk.Readings.Locality.ball.eq_2 : ∀ {S : Type} (adj : S → S → Prop) (x : S → Prop)
  (k : Nat),
  Obelisk.Readings.Locality.ball adj k.succ x =
    Obelisk.Readings.Locality.nbhd adj (Obelisk.Readings.Locality.ball adj k x)
-/
#guard_msgs in
#print equations Obelisk.Readings.Locality.ball

/--
info: def Obelisk.Readings.Locality.IsLocal : {S : Type} → (S → S → Prop) → (S → Prop) → Prop :=
fun {S : Type} (adj : S → S → Prop) (T : S → Prop) => ∀ (s t : S), T s → T t → s = t ∨ adj s t
-/
#guard_msgs in
#print Obelisk.Readings.Locality.IsLocal

/--
info: def Obelisk.Readings.Locality.ad : {S Op : Type} →
  Obelisk.Readings.Locality.LocalAlgebra S Op → List (Op × (S → Prop)) → Op → Op :=
fun {S Op : Type} (A : Obelisk.Readings.Locality.LocalAlgebra S Op) (H : List (Op × (S → Prop))) (a : Op) =>
  List.foldr (fun (t : Op × (S → Prop)) (acc : Op) => A.add (A.br t.fst a) acc) A.zero H
-/
#guard_msgs in
#print Obelisk.Readings.Locality.ad

/--
info: equations:
@[backward_defeq] theorem Obelisk.Readings.Locality.adPow.eq_1 : ∀ {S Op : Type}
  (A : Obelisk.Readings.Locality.LocalAlgebra S Op) (H : List (Op × (S → Prop))) (x : Op),
  Obelisk.Readings.Locality.adPow A H 0 x = x
@[backward_defeq] theorem Obelisk.Readings.Locality.adPow.eq_2 : ∀ {S Op : Type}
  (A : Obelisk.Readings.Locality.LocalAlgebra S Op) (H : List (Op × (S → Prop))) (x : Op) (k : Nat),
  Obelisk.Readings.Locality.adPow A H k.succ x =
    Obelisk.Readings.Locality.ad A H (Obelisk.Readings.Locality.adPow A H k x)
-/
#guard_msgs in
#print equations Obelisk.Readings.Locality.adPow

/--
info: 'Obelisk.Readings.Locality.ad_supp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Locality.ad_supp

/--
info: Obelisk.Readings.Locality.ad_supp {S Op : Type} (A : Obelisk.Readings.Locality.LocalAlgebra S Op) (adj : S → S → Prop)
  (H : List (Op × (S → Prop)))
  (hH : ∀ (t : Op × (S → Prop)), t ∈ H → A.SuppIn t.fst t.snd ∧ Obelisk.Readings.Locality.IsLocal adj t.snd) (a : Op)
  (X : S → Prop) (ha : A.SuppIn a X) :
  A.SuppIn (Obelisk.Readings.Locality.ad A H a) (Obelisk.Readings.Locality.nbhd adj X)
-/
#guard_msgs in
#check Obelisk.Readings.Locality.ad_supp

/--
info: 'Obelisk.Readings.Locality.adPow_supp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Locality.adPow_supp

/--
info: Obelisk.Readings.Locality.adPow_supp {S Op : Type} (A : Obelisk.Readings.Locality.LocalAlgebra S Op)
  (adj : S → S → Prop) (H : List (Op × (S → Prop)))
  (hH : ∀ (t : Op × (S → Prop)), t ∈ H → A.SuppIn t.fst t.snd ∧ Obelisk.Readings.Locality.IsLocal adj t.snd) (a : Op)
  (X : S → Prop) (ha : A.SuppIn a X) (k : Nat) :
  A.SuppIn (Obelisk.Readings.Locality.adPow A H k a) (Obelisk.Readings.Locality.ball adj k X)
-/
#guard_msgs in
#check Obelisk.Readings.Locality.adPow_supp

/--
info: 'Obelisk.Readings.Locality.outside_cone_commutes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Locality.outside_cone_commutes

/--
info: Obelisk.Readings.Locality.outside_cone_commutes {S Op : Type} (A : Obelisk.Readings.Locality.LocalAlgebra S Op)
  (adj : S → S → Prop) (H : List (Op × (S → Prop)))
  (hH : ∀ (t : Op × (S → Prop)), t ∈ H → A.SuppIn t.fst t.snd ∧ Obelisk.Readings.Locality.IsLocal adj t.snd) (a b : Op)
  (X Y : S → Prop) (ha : A.SuppIn a X) (hb : A.SuppIn b Y) (k : Nat)
  (hfar : ∀ (s : S), ¬(Obelisk.Readings.Locality.ball adj k X s ∧ Y s)) :
  A.br (Obelisk.Readings.Locality.adPow A H k a) b = A.zero
-/
#guard_msgs in
#check Obelisk.Readings.Locality.outside_cone_commutes

/--
info: 'Obelisk.Readings.Locality.ball_mono' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.Readings.Locality.ball_mono

/--
info: Obelisk.Readings.Locality.ball_mono {S : Type} (adj : S → S → Prop) (X : S → Prop) {k K : Nat} :
  k ≤ K → ∀ (s : S), Obelisk.Readings.Locality.ball adj k X s → Obelisk.Readings.Locality.ball adj K X s
-/
#guard_msgs in
#check Obelisk.Readings.Locality.ball_mono

/--
info: 'Obelisk.Readings.Locality.cone_spectator' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Locality.cone_spectator

/--
info: Obelisk.Readings.Locality.cone_spectator {S Op St : Type} (A : Obelisk.Readings.Locality.LocalAlgebra S Op)
  (adj : S → S → Prop) (H : List (Op × (S → Prop)))
  (hH : ∀ (t : Op × (S → Prop)), t ∈ H → A.SuppIn t.fst t.snd ∧ Obelisk.Readings.Locality.IsLocal adj t.snd)
  (read : St → Op → Int) (ψ φ : St) (a : Op) (X : S → Prop) (ha : A.SuppIn a X) (K : Nat)
  (hagree : ∀ (b : Op), A.SuppIn b (Obelisk.Readings.Locality.ball adj K X) → read ψ b = read φ b) (k : Nat) :
  k ≤ K → read ψ (Obelisk.Readings.Locality.adPow A H k a) = read φ (Obelisk.Readings.Locality.adPow A H k a)
-/
#guard_msgs in
#check Obelisk.Readings.Locality.cone_spectator

/--
info: equations:
@[backward_defeq] theorem Obelisk.Readings.Locality.transcript.eq_1 : ∀ {S Op St : Type}
  (A : Obelisk.Readings.Locality.LocalAlgebra S Op) (H : List (Op × (S → Prop))) (read : St → Op → Int) (ψ : St)
  (a : Op), Obelisk.Readings.Locality.transcript A H read ψ a 0 = [read ψ a]
@[backward_defeq] theorem Obelisk.Readings.Locality.transcript.eq_2 : ∀ {S Op St : Type}
  (A : Obelisk.Readings.Locality.LocalAlgebra S Op) (H : List (Op × (S → Prop))) (read : St → Op → Int) (ψ : St)
  (a : Op) (k : Nat),
  Obelisk.Readings.Locality.transcript A H read ψ a k.succ =
    Obelisk.Readings.Locality.transcript A H read ψ a k ++ [read ψ (Obelisk.Readings.Locality.adPow A H (k + 1) a)]
-/
#guard_msgs in
#print equations Obelisk.Readings.Locality.transcript

/--
info: 'Obelisk.Readings.Locality.transcript_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Locality.transcript_eq

/--
info: Obelisk.Readings.Locality.transcript_eq {S Op St : Type} (A : Obelisk.Readings.Locality.LocalAlgebra S Op)
  (adj : S → S → Prop) (H : List (Op × (S → Prop)))
  (hH : ∀ (t : Op × (S → Prop)), t ∈ H → A.SuppIn t.fst t.snd ∧ Obelisk.Readings.Locality.IsLocal adj t.snd)
  (read : St → Op → Int) (ψ φ : St) (a : Op) (X : S → Prop) (ha : A.SuppIn a X) (K : Nat)
  (hagree : ∀ (b : Op), A.SuppIn b (Obelisk.Readings.Locality.ball adj K X) → read ψ b = read φ b) (k : Nat) :
  k ≤ K → Obelisk.Readings.Locality.transcript A H read ψ a k = Obelisk.Readings.Locality.transcript A H read φ a k
-/
#guard_msgs in
#check Obelisk.Readings.Locality.transcript_eq

/-! ## Reading: which cells touch, and what the commutator cone then says — `Obelisk/Readings/CellTouching.lean` -/

/--
info: def Obelisk.Readings.CellTouching.withDepths : {α Θ : Type} → [Lean.Grind.CommRing α] → α → α → Θ → Obelisk.Pt α Θ :=
fun {α Θ : Type} [Lean.Grind.CommRing α] (u v : α) (θ : Θ) => { r := v, θ := θ, h := 1 - u }
-/
#guard_msgs in
#print Obelisk.Readings.CellTouching.withDepths

/--
info: 'Obelisk.Readings.CellTouching.x_withDepths' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellTouching.x_withDepths

/--
info: Obelisk.Readings.CellTouching.x_withDepths {α Θ : Type} [Lean.Grind.CommRing α] (u v : α) (θ : Θ) :
  Obelisk.ThreeOrders.x (Obelisk.Readings.CellTouching.withDepths u v θ) = u
-/
#guard_msgs in
#check Obelisk.Readings.CellTouching.x_withDepths

/--
info: 'Obelisk.Readings.CellTouching.y_withDepths' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellTouching.y_withDepths

/--
info: Obelisk.Readings.CellTouching.y_withDepths {α Θ : Type} [Lean.Grind.CommRing α] (u v : α) (θ : Θ) :
  Obelisk.ThreeOrders.y (Obelisk.Readings.CellTouching.withDepths u v θ) = v
-/
#guard_msgs in
#check Obelisk.Readings.CellTouching.y_withDepths

/--
info: def Obelisk.Readings.CellTouching.Overlap : {α Θ : Type} →
  [Lean.Grind.CommRing α] → [LE α] → [LT α] → Obelisk.Pt α Θ → Obelisk.Pt α Θ → Prop :=
fun {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] (p q : Obelisk.Pt α Θ) =>
  Obelisk.IsCell p ∧
    Obelisk.IsCell q ∧
      Obelisk.ThreeOrders.x p ≤ Obelisk.ThreeOrders.y q ∧ Obelisk.ThreeOrders.x q ≤ Obelisk.ThreeOrders.y p
-/
#guard_msgs in
#print Obelisk.Readings.CellTouching.Overlap

/--
info: def Obelisk.Readings.CellTouching.ShareLevel : {α Θ : Type} →
  [Lean.Grind.CommRing α] → [LE α] → [LT α] → Obelisk.Pt α Θ → Obelisk.Pt α Θ → Prop :=
fun {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] (p q : Obelisk.Pt α Θ) =>
  Obelisk.IsCell p ∧
    Obelisk.IsCell q ∧
      (Obelisk.ThreeOrders.x p = Obelisk.ThreeOrders.x q ∨ Obelisk.ThreeOrders.y p = Obelisk.ThreeOrders.y q)
-/
#guard_msgs in
#print Obelisk.Readings.CellTouching.ShareLevel

/--
info: 'Obelisk.Readings.CellTouching.withDepths_isCell' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellTouching.withDepths_isCell

/--
info: Obelisk.Readings.CellTouching.withDepths_isCell {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (u v : α) (θ : Θ) :
  Obelisk.IsCell (Obelisk.Readings.CellTouching.withDepths u v θ) ↔ 0 < u ∧ u ≤ v ∧ v ≤ 1
-/
#guard_msgs in
#check Obelisk.Readings.CellTouching.withDepths_isCell

/--
info: 'Obelisk.Readings.CellTouching.overlap_two_steps' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellTouching.overlap_two_steps

/--
info: Obelisk.Readings.CellTouching.overlap_two_steps {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p q : Obelisk.Pt α Θ) (hp : Obelisk.IsCell p)
  (hq : Obelisk.IsCell q) :
  ∃ (r : Obelisk.Pt α Θ), Obelisk.Readings.CellTouching.Overlap p r ∧ Obelisk.Readings.CellTouching.Overlap r q
-/
#guard_msgs in
#check Obelisk.Readings.CellTouching.overlap_two_steps

/--
info: 'Obelisk.Readings.CellTouching.shareLevel_two_steps' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellTouching.shareLevel_two_steps

/--
info: Obelisk.Readings.CellTouching.shareLevel_two_steps {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p q : Obelisk.Pt α Θ) (hp : Obelisk.IsCell p)
  (hq : Obelisk.IsCell q) :
  ∃ (r : Obelisk.Pt α Θ), Obelisk.Readings.CellTouching.ShareLevel p r ∧ Obelisk.Readings.CellTouching.ShareLevel r q
-/
#guard_msgs in
#check Obelisk.Readings.CellTouching.shareLevel_two_steps

/--
info: 'Obelisk.Readings.CellTouching.ball_two_of_two_steps' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellTouching.ball_two_of_two_steps

/--
info: Obelisk.Readings.CellTouching.ball_two_of_two_steps {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α]
  (adj : Obelisk.Pt α Θ → Obelisk.Pt α Θ → Prop)
  (two : ∀ (p q : Obelisk.Pt α Θ), Obelisk.IsCell p → Obelisk.IsCell q → ∃ (r : Obelisk.Pt α Θ), adj p r ∧ adj r q)
  (X : Obelisk.Pt α Θ → Prop) (p : Obelisk.Pt α Θ) (hX : X p) (hp : Obelisk.IsCell p) (q : Obelisk.Pt α Θ)
  (hq : Obelisk.IsCell q) : Obelisk.Readings.Locality.ball adj 2 X q
-/
#guard_msgs in
#check Obelisk.Readings.CellTouching.ball_two_of_two_steps

/--
info: 'Obelisk.Readings.CellTouching.overlap_ball_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellTouching.overlap_ball_two

/--
info: Obelisk.Readings.CellTouching.overlap_ball_two {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (X : Obelisk.Pt α Θ → Prop) (p : Obelisk.Pt α Θ) (hX : X p)
  (hp : Obelisk.IsCell p) (q : Obelisk.Pt α Θ) (hq : Obelisk.IsCell q) :
  Obelisk.Readings.Locality.ball Obelisk.Readings.CellTouching.Overlap 2 X q
-/
#guard_msgs in
#check Obelisk.Readings.CellTouching.overlap_ball_two

/--
info: 'Obelisk.Readings.CellTouching.shareLevel_ball_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellTouching.shareLevel_ball_two

/--
info: Obelisk.Readings.CellTouching.shareLevel_ball_two {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (X : Obelisk.Pt α Θ → Prop)
  (p : Obelisk.Pt α Θ) (hX : X p) (hp : Obelisk.IsCell p) (q : Obelisk.Pt α Θ) (hq : Obelisk.IsCell q) :
  Obelisk.Readings.Locality.ball Obelisk.Readings.CellTouching.ShareLevel 2 X q
-/
#guard_msgs in
#check Obelisk.Readings.CellTouching.shareLevel_ball_two

/--
info: 'Obelisk.Readings.CellTouching.no_cone_of_two_steps' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellTouching.no_cone_of_two_steps

/--
info: Obelisk.Readings.CellTouching.no_cone_of_two_steps {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α]
  (adj : Obelisk.Pt α Θ → Obelisk.Pt α Θ → Prop)
  (two : ∀ (p q : Obelisk.Pt α Θ), Obelisk.IsCell p → Obelisk.IsCell q → ∃ (r : Obelisk.Pt α Θ), adj p r ∧ adj r q)
  (X Y : Obelisk.Pt α Θ → Prop) (p : Obelisk.Pt α Θ) (hX : X p) (hp : Obelisk.IsCell p) (k : Nat) (hk : 2 ≤ k)
  (hfar : ∀ (s : Obelisk.Pt α Θ), ¬(Obelisk.Readings.Locality.ball adj k X s ∧ Y s)) (q : Obelisk.Pt α Θ) :
  Y q → ¬Obelisk.IsCell q
-/
#guard_msgs in
#check Obelisk.Readings.CellTouching.no_cone_of_two_steps

/--
info: 'Obelisk.Readings.CellTouching.overlap_no_cone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellTouching.overlap_no_cone

/--
info: Obelisk.Readings.CellTouching.overlap_no_cone {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (X Y : Obelisk.Pt α Θ → Prop) (p : Obelisk.Pt α Θ) (hX : X p)
  (hp : Obelisk.IsCell p) (k : Nat) (hk : 2 ≤ k)
  (hfar : ∀ (s : Obelisk.Pt α Θ), ¬(Obelisk.Readings.Locality.ball Obelisk.Readings.CellTouching.Overlap k X s ∧ Y s))
  (q : Obelisk.Pt α Θ) : Y q → ¬Obelisk.IsCell q
-/
#guard_msgs in
#check Obelisk.Readings.CellTouching.overlap_no_cone

/--
info: 'Obelisk.Readings.CellTouching.shareLevel_no_cone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellTouching.shareLevel_no_cone

/--
info: Obelisk.Readings.CellTouching.shareLevel_no_cone {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (X Y : Obelisk.Pt α Θ → Prop)
  (p : Obelisk.Pt α Θ) (hX : X p) (hp : Obelisk.IsCell p) (k : Nat) (hk : 2 ≤ k)
  (hfar :
    ∀ (s : Obelisk.Pt α Θ), ¬(Obelisk.Readings.Locality.ball Obelisk.Readings.CellTouching.ShareLevel k X s ∧ Y s))
  (q : Obelisk.Pt α Θ) : Y q → ¬Obelisk.IsCell q
-/
#guard_msgs in
#check Obelisk.Readings.CellTouching.shareLevel_no_cone

/--
info: 'Obelisk.Readings.CellTouching.overlap_not_one_step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellTouching.overlap_not_one_step

/--
info: Obelisk.Readings.CellTouching.overlap_not_one_step :
  Obelisk.IsCell (Obelisk.Readings.CellTouching.withDepths (1 / 4) (1 / 2) ()) ∧
    Obelisk.IsCell (Obelisk.Readings.CellTouching.withDepths (3 / 4) 1 ()) ∧
      ¬Obelisk.Readings.CellTouching.Overlap (Obelisk.Readings.CellTouching.withDepths (1 / 4) (1 / 2) ())
          (Obelisk.Readings.CellTouching.withDepths (3 / 4) 1 ())
-/
#guard_msgs in
#check Obelisk.Readings.CellTouching.overlap_not_one_step

/--
info: 'Obelisk.Readings.CellTouching.shareLevel_not_one_step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellTouching.shareLevel_not_one_step

/--
info: Obelisk.Readings.CellTouching.shareLevel_not_one_step :
  ¬Obelisk.Readings.CellTouching.ShareLevel (Obelisk.Readings.CellTouching.withDepths (1 / 4) (1 / 2) ())
      (Obelisk.Readings.CellTouching.withDepths (3 / 4) 1 ())
-/
#guard_msgs in
#check Obelisk.Readings.CellTouching.shareLevel_not_one_step

/--
info: def Obelisk.Readings.CellTouching.GridNear : Nat × Nat → Nat × Nat → Prop :=
fun (u v : Nat × Nat) => u.fst ≤ v.fst + 1 ∧ v.fst ≤ u.fst + 1 ∧ u.snd ≤ v.snd + 1 ∧ v.snd ≤ u.snd + 1
-/
#guard_msgs in
#print Obelisk.Readings.CellTouching.GridNear

/--
info: 'Obelisk.Readings.CellTouching.grid_ball' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellTouching.grid_ball

/--
info: Obelisk.Readings.CellTouching.grid_ball (u : Nat × Nat) (k : Nat) (v : Nat × Nat)
  (h : Obelisk.Readings.Locality.ball Obelisk.Readings.CellTouching.GridNear k (fun (x : Nat × Nat) => x = u) v) :
  v.fst ≤ u.fst + k ∧ u.fst ≤ v.fst + k ∧ v.snd ≤ u.snd + k ∧ u.snd ≤ v.snd + k
-/
#guard_msgs in
#check Obelisk.Readings.CellTouching.grid_ball

/--
info: 'Obelisk.Readings.CellTouching.grid_cone_commutes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellTouching.grid_cone_commutes

/--
info: Obelisk.Readings.CellTouching.grid_cone_commutes {Op : Type} (A : Obelisk.Readings.Locality.LocalAlgebra (Nat × Nat) Op)
  (H : List (Op × (Nat × Nat → Prop)))
  (hH :
    ∀ (t : Op × (Nat × Nat → Prop)),
      t ∈ H → A.SuppIn t.fst t.snd ∧ Obelisk.Readings.Locality.IsLocal Obelisk.Readings.CellTouching.GridNear t.snd)
  (a b : Op) (u : Nat × Nat) (Y : Nat × Nat → Prop) (ha : A.SuppIn a fun (x : Nat × Nat) => x = u) (hb : A.SuppIn b Y)
  (k : Nat)
  (hfar : ∀ (v : Nat × Nat), Y v → u.fst + k < v.fst ∨ v.fst + k < u.fst ∨ u.snd + k < v.snd ∨ v.snd + k < u.snd) :
  A.br (Obelisk.Readings.Locality.adPow A H k a) b = A.zero
-/
#guard_msgs in
#check Obelisk.Readings.CellTouching.grid_cone_commutes

/-! ## Reading: a cone in scale, from a touching ratio — `Obelisk/Readings/ScaleCone.lean` -/

/--
info: def Obelisk.Readings.ScaleCone.RatioNear : {α Θ : Type} →
  [Lean.Grind.CommRing α] → [LE α] → [LT α] → α → Obelisk.Pt α Θ → Obelisk.Pt α Θ → Prop :=
fun {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] (ρ : α) (p q : Obelisk.Pt α Θ) =>
  Obelisk.IsCell p ∧
    Obelisk.IsCell q ∧
      Obelisk.ThreeOrders.x p ≤ ρ * Obelisk.ThreeOrders.x q ∧
        Obelisk.ThreeOrders.x q ≤ ρ * Obelisk.ThreeOrders.x p ∧
          Obelisk.ThreeOrders.y p ≤ ρ * Obelisk.ThreeOrders.y q ∧ Obelisk.ThreeOrders.y q ≤ ρ * Obelisk.ThreeOrders.y p
-/
#guard_msgs in
#print Obelisk.Readings.ScaleCone.RatioNear

/--
info: 'Obelisk.Readings.ScaleCone.x_contract' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ScaleCone.x_contract

/--
info: Obelisk.Readings.ScaleCone.x_contract {α Θ : Type} [Lean.Grind.CommRing α] (c : α) (p : Obelisk.Pt α Θ) :
  Obelisk.ThreeOrders.x (Obelisk.contract c p) = c * Obelisk.ThreeOrders.x p
-/
#guard_msgs in
#check Obelisk.Readings.ScaleCone.x_contract

/--
info: 'Obelisk.Readings.ScaleCone.y_contract' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ScaleCone.y_contract

/--
info: Obelisk.Readings.ScaleCone.y_contract {α Θ : Type} [Lean.Grind.CommRing α] (c : α) (p : Obelisk.Pt α Θ) :
  Obelisk.ThreeOrders.y (Obelisk.contract c p) = c * Obelisk.ThreeOrders.y p
-/
#guard_msgs in
#check Obelisk.Readings.ScaleCone.y_contract

/--
info: 'Obelisk.Readings.ScaleCone.ratioNear_contract' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ScaleCone.ratioNear_contract

/--
info: Obelisk.Readings.ScaleCone.ratioNear_contract {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (ρ c : α) (c0 : 0 < c) (p q : Obelisk.Pt α Θ)
  (hp : Obelisk.IsCell (Obelisk.contract c p)) (hq : Obelisk.IsCell (Obelisk.contract c q))
  (h : Obelisk.Readings.ScaleCone.RatioNear ρ p q) :
  Obelisk.Readings.ScaleCone.RatioNear ρ (Obelisk.contract c p) (Obelisk.contract c q)
-/
#guard_msgs in
#check Obelisk.Readings.ScaleCone.ratioNear_contract

/--
info: def Obelisk.Readings.ScaleCone.Within : {α Θ : Type} →
  [Lean.Grind.CommRing α] → [LE α] → α → Obelisk.Pt α Θ → Obelisk.Pt α Θ → Prop :=
fun {α Θ : Type} [Lean.Grind.CommRing α] [LE α] (f : α) (p q : Obelisk.Pt α Θ) =>
  Obelisk.ThreeOrders.x q ≤ f * Obelisk.ThreeOrders.x p ∧
    Obelisk.ThreeOrders.x p ≤ f * Obelisk.ThreeOrders.x q ∧
      Obelisk.ThreeOrders.y q ≤ f * Obelisk.ThreeOrders.y p ∧ Obelisk.ThreeOrders.y p ≤ f * Obelisk.ThreeOrders.y q
-/
#guard_msgs in
#print Obelisk.Readings.ScaleCone.Within

/--
info: 'Obelisk.Readings.ScaleCone.ball_cells' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.Readings.ScaleCone.ball_cells

/--
info: Obelisk.Readings.ScaleCone.ball_cells {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] (ρ : α) (p : Obelisk.Pt α Θ)
  (hp : Obelisk.IsCell p) (k : Nat) (q : Obelisk.Pt α Θ)
  (h :
    Obelisk.Readings.Locality.ball (Obelisk.Readings.ScaleCone.RatioNear ρ) k (fun (x : Obelisk.Pt α Θ) => x = p) q) :
  Obelisk.IsCell q
-/
#guard_msgs in
#check Obelisk.Readings.ScaleCone.ball_cells

/--
info: 'Obelisk.Readings.ScaleCone.ratio_ball' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ScaleCone.ratio_ball

/--
info: Obelisk.Readings.ScaleCone.ratio_ball {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (ρ : α) (hρ : 1 ≤ ρ) (p : Obelisk.Pt α Θ) (hp : Obelisk.IsCell p)
  (k : Nat) (q : Obelisk.Pt α Θ)
  (h :
    Obelisk.Readings.Locality.ball (Obelisk.Readings.ScaleCone.RatioNear ρ) k (fun (x : Obelisk.Pt α Θ) => x = p) q) :
  Obelisk.Readings.ScaleCone.Within (ρ ^ k) p q
-/
#guard_msgs in
#check Obelisk.Readings.ScaleCone.ratio_ball

/--
info: 'Obelisk.Readings.ScaleCone.ratio_cone_commutes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ScaleCone.ratio_cone_commutes

/--
info: Obelisk.Readings.ScaleCone.ratio_cone_commutes {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] {Op : Type} (ρ : α) (hρ : 1 ≤ ρ)
  (A : Obelisk.Readings.Locality.LocalAlgebra (Obelisk.Pt α Θ) Op) (H : List (Op × (Obelisk.Pt α Θ → Prop)))
  (hH :
    ∀ (t : Op × (Obelisk.Pt α Θ → Prop)),
      t ∈ H → A.SuppIn t.fst t.snd ∧ Obelisk.Readings.Locality.IsLocal (Obelisk.Readings.ScaleCone.RatioNear ρ) t.snd)
  (a b : Op) (p : Obelisk.Pt α Θ) (hp : Obelisk.IsCell p) (Y : Obelisk.Pt α Θ → Prop)
  (ha : A.SuppIn a fun (x : Obelisk.Pt α Θ) => x = p) (hb : A.SuppIn b Y) (k : Nat)
  (hfar : ∀ (q : Obelisk.Pt α Θ), Y q → ¬Obelisk.Readings.ScaleCone.Within (ρ ^ k) p q) :
  A.br (Obelisk.Readings.Locality.adPow A H k a) b = A.zero
-/
#guard_msgs in
#check Obelisk.Readings.ScaleCone.ratio_cone_commutes

/--
info: 'Obelisk.Readings.ScaleCone.ratio_apex_unreachable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ScaleCone.ratio_apex_unreachable

/--
info: Obelisk.Readings.ScaleCone.ratio_apex_unreachable {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (ρ : α) (hρ : 1 ≤ ρ) (p : Obelisk.Pt α Θ)
  (hp : Obelisk.IsCell p) (k : Nat) (q : Obelisk.Pt α Θ)
  (hq : ρ ^ k * Obelisk.ThreeOrders.x q < Obelisk.ThreeOrders.x p) :
  ¬Obelisk.Readings.Locality.ball (Obelisk.Readings.ScaleCone.RatioNear ρ) k (fun (x : Obelisk.Pt α Θ) => x = p) q
-/
#guard_msgs in
#check Obelisk.Readings.ScaleCone.ratio_apex_unreachable

/--
info: 'Obelisk.Readings.ScaleCone.ratio_two_far' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.ScaleCone.ratio_two_far

/--
info: Obelisk.Readings.ScaleCone.ratio_two_far :
  ¬Obelisk.Readings.Locality.ball (Obelisk.Readings.ScaleCone.RatioNear 2) 2
      (fun (x : Obelisk.Pt Rat Unit) => x = Obelisk.Readings.CellTouching.withDepths (1 / 2) 1 ())
      (Obelisk.Readings.CellTouching.withDepths (1 / 16) 1 ())
-/
#guard_msgs in
#check Obelisk.Readings.ScaleCone.ratio_two_far

/-! ## Reading: the second-order term of the permanent, on the cells — `Obelisk/Readings/CellPermanent.lean` -/

/--
info: 'Obelisk.Readings.CellPermanent.sumTo_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellPermanent.sumTo_shift

/--
info: Obelisk.Readings.CellPermanent.sumTo_shift (m : Nat) (f : Nat → Rat) :
  Obelisk.sumTo (m + 1) f = f 0 + Obelisk.sumTo m fun (j : Nat) => f (j + 1)
-/
#guard_msgs in
#check Obelisk.Readings.CellPermanent.sumTo_shift

/--
info: 'Obelisk.Readings.CellPermanent.sumTo_const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellPermanent.sumTo_const

/--
info: Obelisk.Readings.CellPermanent.sumTo_const (m : Nat) (f : Nat → Rat) (b : Rat) (h : ∀ (j : Nat), j < m → f j = b) :
  Obelisk.sumTo m f = (↑m : Rat) * b
-/
#guard_msgs in
#check Obelisk.Readings.CellPermanent.sumTo_const

/--
info: 'Obelisk.Readings.CellPermanent.three_part' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellPermanent.three_part

/--
info: Obelisk.Readings.CellPermanent.three_part (k : Nat) (f : Nat → Rat) (b : Rat)
  (hmid : ∀ (j : Nat), 1 ≤ j → j ≤ k → f j = b) : Obelisk.sumTo (k + 2) f = f 0 + (↑k : Rat) * b + f (k + 1)
-/
#guard_msgs in
#check Obelisk.Readings.CellPermanent.three_part

/--
info: 'Obelisk.Readings.CellPermanent.sumTo_ite_const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellPermanent.sumTo_ite_const

/--
info: Obelisk.Readings.CellPermanent.sumTo_ite_const (n : Nat) (P : Prop) [Decidable P] (h : Nat → Rat) :
  (Obelisk.sumTo n fun (j : Nat) => if P then h j else 0) = if P then Obelisk.sumTo n h else 0
-/
#guard_msgs in
#check Obelisk.Readings.CellPermanent.sumTo_ite_const

/--
info: 'Obelisk.Readings.CellPermanent.sum4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellPermanent.sum4

/--
info: Obelisk.Readings.CellPermanent.sum4 (n : Nat) (f g h e : Nat → Rat) :
  (Obelisk.sumTo n fun (i : Nat) => f i - g i - h i + e i) =
    Obelisk.sumTo n f - Obelisk.sumTo n g - Obelisk.sumTo n h + Obelisk.sumTo n e
-/
#guard_msgs in
#check Obelisk.Readings.CellPermanent.sum4

/--
info: 'Obelisk.Readings.CellPermanent.sumTo_eq_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellPermanent.sumTo_eq_single

/--
info: Obelisk.Readings.CellPermanent.sumTo_eq_single (n i' : Nat) (hi : i' < n) (h : Nat → Rat) :
  (Obelisk.sumTo n fun (i : Nat) => if i = i' then h i else 0) = h i'
-/
#guard_msgs in
#check Obelisk.Readings.CellPermanent.sumTo_eq_single

/--
info: def Obelisk.Readings.CellPermanent.onCells : Obelisk.EndpointKernel.Grid → Obelisk.EndpointKernel.Grid :=
fun (v : Obelisk.EndpointKernel.Grid) (a b : Nat) => if a ≤ b then v a b else 0
-/
#guard_msgs in
#print Obelisk.Readings.CellPermanent.onCells

/--
info: def Obelisk.Readings.CellPermanent.G : Nat → Obelisk.EndpointKernel.Grid → Nat → Nat → Rat :=
fun (n : Nat) (v : Obelisk.EndpointKernel.Grid) (a' b' : Nat) =>
  Obelisk.sumTo n fun (a : Nat) => Obelisk.sumTo n fun (b : Nat) => if a ≤ b ∧ a ≠ a' ∧ b ≠ b' then v a b else 0
-/
#guard_msgs in
#print Obelisk.Readings.CellPermanent.G

/--
info: def Obelisk.Readings.CellPermanent.pair : Nat → Obelisk.EndpointKernel.Grid → Obelisk.EndpointKernel.Grid → Rat :=
fun (n : Nat) (v w : Obelisk.EndpointKernel.Grid) =>
  Obelisk.sumTo n fun (a' : Nat) =>
    Obelisk.sumTo n fun (b' : Nat) =>
      Obelisk.Readings.CellPermanent.onCells w a' b' * Obelisk.Readings.CellPermanent.G n v a' b'
-/
#guard_msgs in
#print Obelisk.Readings.CellPermanent.pair

/--
info: def Obelisk.Readings.CellPermanent.total : Nat → Obelisk.EndpointKernel.Grid → Rat :=
fun (n : Nat) (v : Obelisk.EndpointKernel.Grid) =>
  Obelisk.sumTo n fun (a : Nat) => Obelisk.sumTo n fun (b : Nat) => Obelisk.Readings.CellPermanent.onCells v a b
-/
#guard_msgs in
#print Obelisk.Readings.CellPermanent.total

/--
info: def Obelisk.Readings.CellPermanent.rowOf : Nat → Obelisk.EndpointKernel.Grid → Nat → Rat :=
fun (n : Nat) (v : Obelisk.EndpointKernel.Grid) (a' : Nat) =>
  Obelisk.sumTo n fun (b : Nat) => Obelisk.Readings.CellPermanent.onCells v a' b
-/
#guard_msgs in
#print Obelisk.Readings.CellPermanent.rowOf

/--
info: def Obelisk.Readings.CellPermanent.colOf : Nat → Obelisk.EndpointKernel.Grid → Nat → Rat :=
fun (n : Nat) (v : Obelisk.EndpointKernel.Grid) (b' : Nat) =>
  Obelisk.sumTo n fun (a : Nat) => Obelisk.Readings.CellPermanent.onCells v a b'
-/
#guard_msgs in
#print Obelisk.Readings.CellPermanent.colOf

/--
info: 'Obelisk.Readings.CellPermanent.G_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellPermanent.G_eq

/--
info: Obelisk.Readings.CellPermanent.G_eq (n : Nat) (v : Obelisk.EndpointKernel.Grid) (a' b' : Nat) (ha : a' < n)
  (hb : b' < n) :
  Obelisk.Readings.CellPermanent.G n v a' b' =
    Obelisk.Readings.CellPermanent.total n v - Obelisk.Readings.CellPermanent.rowOf n v a' -
        Obelisk.Readings.CellPermanent.colOf n v b' +
      Obelisk.Readings.CellPermanent.onCells v a' b'
-/
#guard_msgs in
#check Obelisk.Readings.CellPermanent.G_eq

/--
info: def Obelisk.Readings.CellPermanent.hook : Nat → Obelisk.EndpointKernel.Grid :=
fun (k a b : Nat) =>
  if a = 0 ∧ b = 0 then 1
  else
    if a = 0 ∧ b ≤ k then -(↑k : Rat)⁻¹
    else if b = k + 1 ∧ 1 ≤ a ∧ a ≤ k then (↑k : Rat)⁻¹ else if a = k + 1 ∧ b = k + 1 then -1 else 0
-/
#guard_msgs in
#print Obelisk.Readings.CellPermanent.hook

/--
info: 'Obelisk.Readings.CellPermanent.k_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellPermanent.k_inv

/--
info: Obelisk.Readings.CellPermanent.k_inv (k : Nat) (hk : 1 ≤ k) : (↑k : Rat) * (↑k : Rat)⁻¹ = 1
-/
#guard_msgs in
#check Obelisk.Readings.CellPermanent.k_inv

/--
info: def Obelisk.Readings.CellPermanent.rowVal : Nat → Nat → Rat :=
fun (k a : Nat) => if a = 0 then 0 else if a ≤ k then (↑k : Rat)⁻¹ else if a = k + 1 then -1 else 0
-/
#guard_msgs in
#print Obelisk.Readings.CellPermanent.rowVal

/--
info: def Obelisk.Readings.CellPermanent.colVal : Nat → Nat → Rat :=
fun (k b : Nat) => if b = 0 then 1 else if b ≤ k then -(↑k : Rat)⁻¹ else 0
-/
#guard_msgs in
#print Obelisk.Readings.CellPermanent.colVal

/--
info: 'Obelisk.Readings.CellPermanent.hook_row' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellPermanent.hook_row

/--
info: Obelisk.Readings.CellPermanent.hook_row (k : Nat) (hk : 1 ≤ k) (a : Nat) (ha : a < k + 2) :
  Obelisk.Readings.CellPermanent.rowOf (k + 2) (Obelisk.Readings.CellPermanent.hook k) a =
    Obelisk.Readings.CellPermanent.rowVal k a
-/
#guard_msgs in
#check Obelisk.Readings.CellPermanent.hook_row

/--
info: 'Obelisk.Readings.CellPermanent.hook_col' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellPermanent.hook_col

/--
info: Obelisk.Readings.CellPermanent.hook_col (k : Nat) (hk : 1 ≤ k) (b : Nat) (hb : b < k + 2) :
  Obelisk.Readings.CellPermanent.colOf (k + 2) (Obelisk.Readings.CellPermanent.hook k) b =
    Obelisk.Readings.CellPermanent.colVal k b
-/
#guard_msgs in
#check Obelisk.Readings.CellPermanent.hook_col

/--
info: 'Obelisk.Readings.CellPermanent.hook_total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellPermanent.hook_total

/--
info: Obelisk.Readings.CellPermanent.hook_total (k : Nat) (hk : 1 ≤ k) :
  Obelisk.Readings.CellPermanent.total (k + 2) (Obelisk.Readings.CellPermanent.hook k) = 0
-/
#guard_msgs in
#check Obelisk.Readings.CellPermanent.hook_total

/--
info: 'Obelisk.Readings.CellPermanent.hook_G_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellPermanent.hook_G_zero

/--
info: Obelisk.Readings.CellPermanent.hook_G_zero (k : Nat) (hk : 1 ≤ k) (a' b' : Nat) (hab : a' ≤ b') (hb : b' < k + 2) :
  Obelisk.Readings.CellPermanent.G (k + 2) (Obelisk.Readings.CellPermanent.hook k) a' b' = 0
-/
#guard_msgs in
#check Obelisk.Readings.CellPermanent.hook_G_zero

/--
info: 'Obelisk.Readings.CellPermanent.hook_null' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellPermanent.hook_null

/--
info: Obelisk.Readings.CellPermanent.hook_null (k : Nat) (hk : 1 ≤ k) (w : Obelisk.EndpointKernel.Grid) :
  Obelisk.Readings.CellPermanent.pair (k + 2) (Obelisk.Readings.CellPermanent.hook k) w = 0
-/
#guard_msgs in
#check Obelisk.Readings.CellPermanent.hook_null

/--
info: 'Obelisk.Readings.CellPermanent.hook_ne_zero' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellPermanent.hook_ne_zero

/--
info: Obelisk.Readings.CellPermanent.hook_ne_zero (k : Nat) : Obelisk.Readings.CellPermanent.hook k 0 0 = 1
-/
#guard_msgs in
#check Obelisk.Readings.CellPermanent.hook_ne_zero

/-! ## Reading: the hook is the only null direction of σ₂ on the cells — `Obelisk/Readings/CellRadical.lean` -/

/--
info: 'Obelisk.Readings.CellPermanent.sumTo_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellPermanent.sumTo_congr

/--
info: Obelisk.Readings.CellPermanent.sumTo_congr (m : Nat) (f g : Nat → Rat) (h : ∀ (i : Nat), i < m → f i = g i) :
  Obelisk.sumTo m f = Obelisk.sumTo m g
-/
#guard_msgs in
#check Obelisk.Readings.CellPermanent.sumTo_congr

/--
info: 'Obelisk.Readings.CellPermanent.sumTo_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellPermanent.sumTo_mul

/--
info: Obelisk.Readings.CellPermanent.sumTo_mul (m : Nat) (s : Rat) (f : Nat → Rat) :
  (Obelisk.sumTo m fun (i : Nat) => s * f i) = s * Obelisk.sumTo m f
-/
#guard_msgs in
#check Obelisk.Readings.CellPermanent.sumTo_mul

/--
info: 'Obelisk.Readings.CellPermanent.sum_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellPermanent.sum_le

/--
info: Obelisk.Readings.CellPermanent.sum_le (n b : Nat) (hb : b < n) (f : Nat → Rat) :
  (Obelisk.sumTo n fun (a : Nat) => if a ≤ b then f a else 0) = Obelisk.sumTo (b + 1) f
-/
#guard_msgs in
#check Obelisk.Readings.CellPermanent.sum_le

/--
info: 'Obelisk.Readings.CellPermanent.sum_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellPermanent.sum_ge

/--
info: Obelisk.Readings.CellPermanent.sum_ge (n a : Nat) (ha : a ≤ n) (f : Nat → Rat) :
  (Obelisk.sumTo n fun (b : Nat) => if a ≤ b then f b else 0) = Obelisk.sumTo n f - Obelisk.sumTo a f
-/
#guard_msgs in
#check Obelisk.Readings.CellPermanent.sum_ge

/--
info: def Obelisk.Readings.CellPermanent.unit : Nat → Nat → Obelisk.EndpointKernel.Grid :=
fun (a b x y : Nat) => if x = a ∧ y = b then 1 else 0
-/
#guard_msgs in
#print Obelisk.Readings.CellPermanent.unit

/--
info: 'Obelisk.Readings.CellPermanent.pair_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellPermanent.pair_sub

/--
info: Obelisk.Readings.CellPermanent.pair_sub (n : Nat) (v w₁ w₂ : Obelisk.EndpointKernel.Grid) :
  (Obelisk.Readings.CellPermanent.pair n v fun (x y : Nat) => w₁ x y - w₂ x y) =
    Obelisk.Readings.CellPermanent.pair n v w₁ - Obelisk.Readings.CellPermanent.pair n v w₂
-/
#guard_msgs in
#check Obelisk.Readings.CellPermanent.pair_sub

/--
info: 'Obelisk.Readings.CellPermanent.total_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellPermanent.total_sub

/--
info: Obelisk.Readings.CellPermanent.total_sub (n : Nat) (w₁ w₂ : Obelisk.EndpointKernel.Grid) :
  (Obelisk.Readings.CellPermanent.total n fun (x y : Nat) => w₁ x y - w₂ x y) =
    Obelisk.Readings.CellPermanent.total n w₁ - Obelisk.Readings.CellPermanent.total n w₂
-/
#guard_msgs in
#check Obelisk.Readings.CellPermanent.total_sub

/--
info: 'Obelisk.Readings.CellPermanent.pair_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellPermanent.pair_unit

/--
info: Obelisk.Readings.CellPermanent.pair_unit (n : Nat) (v : Obelisk.EndpointKernel.Grid) (a b : Nat) (hab : a ≤ b)
  (hb : b < n) :
  Obelisk.Readings.CellPermanent.pair n v (Obelisk.Readings.CellPermanent.unit a b) =
    Obelisk.Readings.CellPermanent.G n v a b
-/
#guard_msgs in
#check Obelisk.Readings.CellPermanent.pair_unit

/--
info: 'Obelisk.Readings.CellPermanent.total_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellPermanent.total_unit

/--
info: Obelisk.Readings.CellPermanent.total_unit (n a b : Nat) (hab : a ≤ b) (hb : b < n) :
  Obelisk.Readings.CellPermanent.total n (Obelisk.Readings.CellPermanent.unit a b) = 1
-/
#guard_msgs in
#check Obelisk.Readings.CellPermanent.total_unit

/--
info: def Obelisk.Readings.CellPermanent.Null : Nat → Obelisk.EndpointKernel.Grid → Prop :=
fun (n : Nat) (v : Obelisk.EndpointKernel.Grid) =>
  ∀ (w : Obelisk.EndpointKernel.Grid),
    Obelisk.Readings.CellPermanent.total n w = 0 → Obelisk.Readings.CellPermanent.pair n v w = 0
-/
#guard_msgs in
#print Obelisk.Readings.CellPermanent.Null

/--
info: 'Obelisk.Readings.CellPermanent.G_const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellPermanent.G_const

/--
info: Obelisk.Readings.CellPermanent.G_const (n : Nat) (v : Obelisk.EndpointKernel.Grid)
  (hv : Obelisk.Readings.CellPermanent.Null n v) (a b : Nat) (hab : a ≤ b) (hb : b < n) :
  Obelisk.Readings.CellPermanent.G n v a b = Obelisk.Readings.CellPermanent.G n v 0 0
-/
#guard_msgs in
#check Obelisk.Readings.CellPermanent.G_const

/--
info: 'Obelisk.Readings.CellPermanent.colOf_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellPermanent.colOf_eq

/--
info: Obelisk.Readings.CellPermanent.colOf_eq (n : Nat) (v : Obelisk.EndpointKernel.Grid) (b : Nat) (hb : b < n) :
  Obelisk.Readings.CellPermanent.colOf n v b = Obelisk.sumTo (b + 1) fun (a : Nat) => v a b
-/
#guard_msgs in
#check Obelisk.Readings.CellPermanent.colOf_eq

/--
info: 'Obelisk.Readings.CellPermanent.rowOf_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellPermanent.rowOf_eq

/--
info: Obelisk.Readings.CellPermanent.rowOf_eq (n : Nat) (v : Obelisk.EndpointKernel.Grid) (a : Nat) (ha : a ≤ n) :
  Obelisk.Readings.CellPermanent.rowOf n v a = Obelisk.sumTo n (v a) - Obelisk.sumTo a (v a)
-/
#guard_msgs in
#check Obelisk.Readings.CellPermanent.rowOf_eq

/--
info: 'Obelisk.Readings.CellPermanent.total_eq_cols' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellPermanent.total_eq_cols

/--
info: Obelisk.Readings.CellPermanent.total_eq_cols (n : Nat) (v : Obelisk.EndpointKernel.Grid) :
  Obelisk.Readings.CellPermanent.total n v = Obelisk.sumTo n fun (b : Nat) => Obelisk.Readings.CellPermanent.colOf n v b
-/
#guard_msgs in
#check Obelisk.Readings.CellPermanent.total_eq_cols

/--
info: 'Obelisk.Readings.CellPermanent.seq_solve' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellPermanent.seq_solve

/--
info: Obelisk.Readings.CellPermanent.seq_solve (k : Nat) (hk : 1 ≤ k) (F Gs : Nat → Rat) (κ : Rat)
  (E1 : ∀ (b : Nat), b < k + 2 → (↑b : Rat) * Gs b + Obelisk.sumTo (b + 1) F = 0)
  (E2 :
    ∀ (a : Nat),
      a < k + 2 → ((↑k : Rat) + 1 - (↑a : Rat)) * F a + Obelisk.sumTo (k + 2) Gs - Obelisk.sumTo a Gs + κ = 0)
  (E3 : Obelisk.sumTo (k + 2) Gs = 0) :
  F 0 = 0 ∧
    Gs 0 = -(↑k : Rat) * Gs 1 ∧
      (∀ (j : Nat), 1 ≤ j → j ≤ k → Gs j = Gs 1 ∧ F j = -Gs 1) ∧ Gs (k + 1) = 0 ∧ F (k + 1) = (↑k : Rat) * Gs 1
-/
#guard_msgs in
#check Obelisk.Readings.CellPermanent.seq_solve

/--
info: 'Obelisk.Readings.CellPermanent.radical_eq_hook' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellPermanent.radical_eq_hook

/--
info: Obelisk.Readings.CellPermanent.radical_eq_hook (k : Nat) (hk : 1 ≤ k) (v : Obelisk.EndpointKernel.Grid)
  (hv : Obelisk.Readings.CellPermanent.Null (k + 2) v) (ht : Obelisk.Readings.CellPermanent.total (k + 2) v = 0) :
  ∃ (s : Rat), ∀ (a b : Nat), a ≤ b → b < k + 2 → v a b = s * Obelisk.Readings.CellPermanent.hook k a b
-/
#guard_msgs in
#check Obelisk.Readings.CellPermanent.radical_eq_hook

/--
info: 'Obelisk.Readings.CellPermanent.hook_radical' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellPermanent.hook_radical

/--
info: Obelisk.Readings.CellPermanent.hook_radical (k : Nat) (hk : 1 ≤ k) (s : Rat) (w : Obelisk.EndpointKernel.Grid) :
  Obelisk.Readings.CellPermanent.pair (k + 2) (fun (a b : Nat) => s * Obelisk.Readings.CellPermanent.hook k a b) w = 0
-/
#guard_msgs in
#check Obelisk.Readings.CellPermanent.hook_radical

/--
info: def Obelisk.Readings.CellPermanent.topRow : Nat → Obelisk.EndpointKernel.Grid :=
fun (k a b : Nat) => if a = 0 then if b = 0 then -(↑k : Rat) else 1 else 0
-/
#guard_msgs in
#print Obelisk.Readings.CellPermanent.topRow

/--
info: 'Obelisk.Readings.CellPermanent.topRow_row' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellPermanent.topRow_row

/--
info: Obelisk.Readings.CellPermanent.topRow_row (k a : Nat) :
  Obelisk.Readings.CellPermanent.rowOf (k + 2) (Obelisk.Readings.CellPermanent.topRow k) a = if a = 0 then 1 else 0
-/
#guard_msgs in
#check Obelisk.Readings.CellPermanent.topRow_row

/--
info: 'Obelisk.Readings.CellPermanent.topRow_col' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellPermanent.topRow_col

/--
info: Obelisk.Readings.CellPermanent.topRow_col (k b : Nat) :
  Obelisk.Readings.CellPermanent.colOf (k + 2) (Obelisk.Readings.CellPermanent.topRow k) b =
    if b = 0 then -(↑k : Rat) else 1
-/
#guard_msgs in
#check Obelisk.Readings.CellPermanent.topRow_col

/--
info: 'Obelisk.Readings.CellPermanent.topRow_total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellPermanent.topRow_total

/--
info: Obelisk.Readings.CellPermanent.topRow_total (k : Nat) :
  Obelisk.Readings.CellPermanent.total (k + 2) (Obelisk.Readings.CellPermanent.topRow k) = 1
-/
#guard_msgs in
#check Obelisk.Readings.CellPermanent.topRow_total

/--
info: 'Obelisk.Readings.CellPermanent.topRow_G_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellPermanent.topRow_G_zero

/--
info: Obelisk.Readings.CellPermanent.topRow_G_zero (k a' b' : Nat) (hab : a' ≤ b') (hb : b' < k + 2) :
  Obelisk.Readings.CellPermanent.G (k + 2) (Obelisk.Readings.CellPermanent.topRow k) a' b' = 0
-/
#guard_msgs in
#check Obelisk.Readings.CellPermanent.topRow_G_zero

/--
info: 'Obelisk.Readings.CellPermanent.topRow_null' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellPermanent.topRow_null

/--
info: Obelisk.Readings.CellPermanent.topRow_null (k : Nat) (w : Obelisk.EndpointKernel.Grid) :
  Obelisk.Readings.CellPermanent.pair (k + 2) (Obelisk.Readings.CellPermanent.topRow k) w = 0
-/
#guard_msgs in
#check Obelisk.Readings.CellPermanent.topRow_null

/--
info: 'Obelisk.Readings.CellPermanent.G_sub_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellPermanent.G_sub_smul

/--
info: Obelisk.Readings.CellPermanent.G_sub_smul (n : Nat) (v u : Obelisk.EndpointKernel.Grid) (c : Rat) (a' b' : Nat) :
  Obelisk.Readings.CellPermanent.G n (fun (a b : Nat) => v a b - c * u a b) a' b' =
    Obelisk.Readings.CellPermanent.G n v a' b' - c * Obelisk.Readings.CellPermanent.G n u a' b'
-/
#guard_msgs in
#check Obelisk.Readings.CellPermanent.G_sub_smul

/--
info: 'Obelisk.Readings.CellPermanent.total_sub_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellPermanent.total_sub_smul

/--
info: Obelisk.Readings.CellPermanent.total_sub_smul (n : Nat) (v u : Obelisk.EndpointKernel.Grid) (c : Rat) :
  (Obelisk.Readings.CellPermanent.total n fun (a b : Nat) => v a b - c * u a b) =
    Obelisk.Readings.CellPermanent.total n v - c * Obelisk.Readings.CellPermanent.total n u
-/
#guard_msgs in
#check Obelisk.Readings.CellPermanent.total_sub_smul

/--
info: 'Obelisk.Readings.CellPermanent.null_eq_topRow_hook' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellPermanent.null_eq_topRow_hook

/--
info: Obelisk.Readings.CellPermanent.null_eq_topRow_hook (k : Nat) (hk : 1 ≤ k) (v : Obelisk.EndpointKernel.Grid)
  (hv : ∀ (w : Obelisk.EndpointKernel.Grid), Obelisk.Readings.CellPermanent.pair (k + 2) v w = 0) :
  ∃ (s : Rat),
    ∀ (a b : Nat),
      a ≤ b →
        b < k + 2 →
          v a b =
            Obelisk.Readings.CellPermanent.total (k + 2) v * Obelisk.Readings.CellPermanent.topRow k a b +
              s * Obelisk.Readings.CellPermanent.hook k a b
-/
#guard_msgs in
#check Obelisk.Readings.CellPermanent.null_eq_topRow_hook

/--
info: 'Obelisk.Readings.CellPermanent.topRow_hook_independent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.CellPermanent.topRow_hook_independent

/--
info: Obelisk.Readings.CellPermanent.topRow_hook_independent (k : Nat) (hk : 1 ≤ k) :
  Obelisk.Readings.CellPermanent.total (k + 2) (Obelisk.Readings.CellPermanent.topRow k) = 1 ∧
    Obelisk.Readings.CellPermanent.total (k + 2) (Obelisk.Readings.CellPermanent.hook k) = 0
-/
#guard_msgs in
#check Obelisk.Readings.CellPermanent.topRow_hook_independent

/-! ## Reading: the 2 × 2 permanent puts the two fields on either side of the cone — `Obelisk/Readings/PermanentCone.lean` -/

/--
info: def Obelisk.Readings.PermanentCone.perm2 : {α : Type} → [Lean.Grind.CommRing α] → α → α → α → α → α :=
fun {α : Type} [Lean.Grind.CommRing α] (a b c d : α) => a * d + b * c
-/
#guard_msgs in
#print Obelisk.Readings.PermanentCone.perm2

/--
info: def Obelisk.Readings.PermanentCone.table2 : {α : Type} → [Lean.Grind.CommRing α] → α → α → α → α × α × α × α :=
fun {α : Type} [Lean.Grind.CommRing α] (s p q : α) => (s + p + q, -s + p - q, -s - p + q, s - p - q)
-/
#guard_msgs in
#print Obelisk.Readings.PermanentCone.table2

/--
info: 'Obelisk.Readings.PermanentCone.perm_table2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.PermanentCone.perm_table2

/--
info: Obelisk.Readings.PermanentCone.perm_table2 {α : Type} [Lean.Grind.CommRing α] (s p q : α) :
  Obelisk.Readings.PermanentCone.perm2 (1 + (Obelisk.Readings.PermanentCone.table2 s p q).fst)
      (1 + (Obelisk.Readings.PermanentCone.table2 s p q).snd.fst)
      (1 + (Obelisk.Readings.PermanentCone.table2 s p q).snd.snd.fst)
      (1 + (Obelisk.Readings.PermanentCone.table2 s p q).snd.snd.snd) =
    2 + 2 * (s ^ 2 - p ^ 2 - q ^ 2)
-/
#guard_msgs in
#check Obelisk.Readings.PermanentCone.perm_table2

/--
info: 'Obelisk.Readings.PermanentCone.perm_axis' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.PermanentCone.perm_axis

/--
info: Obelisk.Readings.PermanentCone.perm_axis {α : Type} [Lean.Grind.CommRing α] (s : α) :
  Obelisk.Readings.PermanentCone.perm2 (1 + (Obelisk.Readings.PermanentCone.table2 s 0 0).fst)
      (1 + (Obelisk.Readings.PermanentCone.table2 s 0 0).snd.fst)
      (1 + (Obelisk.Readings.PermanentCone.table2 s 0 0).snd.snd.fst)
      (1 + (Obelisk.Readings.PermanentCone.table2 s 0 0).snd.snd.snd) =
    2 + 2 * s ^ 2
-/
#guard_msgs in
#check Obelisk.Readings.PermanentCone.perm_axis

/--
info: def Obelisk.Readings.PermanentCone.permAt : {α Θ : Type} → [Lean.Grind.CommRing α] → Obelisk.Pt α Θ → α :=
fun {α Θ : Type} [Lean.Grind.CommRing α] (pt : Obelisk.Pt α Θ) => 2 + 2 * ((1 - pt.h) ^ 2 - pt.r ^ 2)
-/
#guard_msgs in
#print Obelisk.Readings.PermanentCone.permAt

/--
info: 'Obelisk.Readings.PermanentCone.perm_eq_permAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.PermanentCone.perm_eq_permAt

/--
info: Obelisk.Readings.PermanentCone.perm_eq_permAt {α Θ : Type} [Lean.Grind.CommRing α] (pt : Obelisk.Pt α Θ) (p q : α)
  (hr : p ^ 2 + q ^ 2 = pt.r ^ 2) :
  Obelisk.Readings.PermanentCone.perm2 (1 + (Obelisk.Readings.PermanentCone.table2 (1 - pt.h) p q).fst)
      (1 + (Obelisk.Readings.PermanentCone.table2 (1 - pt.h) p q).snd.fst)
      (1 + (Obelisk.Readings.PermanentCone.table2 (1 - pt.h) p q).snd.snd.fst)
      (1 + (Obelisk.Readings.PermanentCone.table2 (1 - pt.h) p q).snd.snd.snd) =
    Obelisk.Readings.PermanentCone.permAt pt
-/
#guard_msgs in
#check Obelisk.Readings.PermanentCone.perm_eq_permAt

/--
info: 'Obelisk.Readings.PermanentCone.permAt_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.PermanentCone.permAt_swap

/--
info: Obelisk.Readings.PermanentCone.permAt_swap {α Θ : Type} [Lean.Grind.CommRing α] (pt : Obelisk.Pt α Θ) :
  Obelisk.Readings.PermanentCone.permAt (Obelisk.swap pt) - 2 = -(Obelisk.Readings.PermanentCone.permAt pt - 2)
-/
#guard_msgs in
#check Obelisk.Readings.PermanentCone.permAt_swap

/--
info: 'Obelisk.Readings.PermanentCone.permAt_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.PermanentCone.permAt_odd

/--
info: Obelisk.Readings.PermanentCone.permAt_odd {α Θ : Type} [Lean.Grind.CommRing α] :
  Obelisk.SwapFields.Odd fun (pt : Obelisk.Pt α Θ) => Obelisk.Readings.PermanentCone.permAt pt - 2
-/
#guard_msgs in
#check Obelisk.Readings.PermanentCone.permAt_odd

/--
info: 'Obelisk.Readings.PermanentCone.perm_interior' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.PermanentCone.perm_interior

/--
info: Obelisk.Readings.PermanentCone.perm_interior {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (pt : Obelisk.Pt α Θ) (hr : 0 ≤ pt.r) (hh : pt.h ≤ 1) :
  2 < Obelisk.Readings.PermanentCone.permAt pt ↔ pt.r < 1 - pt.h
-/
#guard_msgs in
#check Obelisk.Readings.PermanentCone.perm_interior

/--
info: 'Obelisk.Readings.PermanentCone.perm_exterior' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.PermanentCone.perm_exterior

/--
info: Obelisk.Readings.PermanentCone.perm_exterior {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (pt : Obelisk.Pt α Θ) (hr : 0 ≤ pt.r) (hh : pt.h ≤ 1) :
  Obelisk.Readings.PermanentCone.permAt pt < 2 ↔ 1 - pt.h < pt.r
-/
#guard_msgs in
#check Obelisk.Readings.PermanentCone.perm_exterior

/--
info: 'Obelisk.Readings.PermanentCone.perm_boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.PermanentCone.perm_boundary

/--
info: Obelisk.Readings.PermanentCone.perm_boundary {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (pt : Obelisk.Pt α Θ) (hr : 0 ≤ pt.r) (hh : pt.h ≤ 1) :
  Obelisk.Readings.PermanentCone.permAt pt = 2 ↔ pt.r = 1 - pt.h
-/
#guard_msgs in
#check Obelisk.Readings.PermanentCone.perm_boundary

/-! ## Reading: the matrix chart, where the cone is `det M ≥ 0` and the swap negates `det M` — `Obelisk/Readings/MatrixChart.lean` -/

/--
info: def Obelisk.Readings.MatrixChart.det2 : {α : Type} → [Lean.Grind.CommRing α] → α → α → α → α → α :=
fun {α : Type} [Lean.Grind.CommRing α] (a b c d : α) => a * d - b * c
-/
#guard_msgs in
#print Obelisk.Readings.MatrixChart.det2

/--
info: def Obelisk.Readings.MatrixChart.chart : {α : Type} → [Lean.Grind.CommRing α] → α → α → α → α × α × α × α :=
fun {α : Type} [Lean.Grind.CommRing α] (t x y : α) => (t + x, y, y, t - x)
-/
#guard_msgs in
#print Obelisk.Readings.MatrixChart.chart

/--
info: 'Obelisk.Readings.MatrixChart.det_chart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.MatrixChart.det_chart

/--
info: Obelisk.Readings.MatrixChart.det_chart {α : Type} [Lean.Grind.CommRing α] (t x y : α) :
  Obelisk.Readings.MatrixChart.det2 (Obelisk.Readings.MatrixChart.chart t x y).fst
      (Obelisk.Readings.MatrixChart.chart t x y).snd.fst (Obelisk.Readings.MatrixChart.chart t x y).snd.snd.fst
      (Obelisk.Readings.MatrixChart.chart t x y).snd.snd.snd =
    t ^ 2 - x ^ 2 - y ^ 2
-/
#guard_msgs in
#check Obelisk.Readings.MatrixChart.det_chart

/--
info: 'Obelisk.Readings.MatrixChart.perm_chart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.MatrixChart.perm_chart

/--
info: Obelisk.Readings.MatrixChart.perm_chart {α : Type} [Lean.Grind.CommRing α] (t x y : α) :
  Obelisk.Readings.PermanentCone.perm2 (Obelisk.Readings.MatrixChart.chart t x y).fst
      (Obelisk.Readings.MatrixChart.chart t x y).snd.fst (Obelisk.Readings.MatrixChart.chart t x y).snd.snd.fst
      (Obelisk.Readings.MatrixChart.chart t x y).snd.snd.snd =
    t ^ 2 - x ^ 2 + y ^ 2
-/
#guard_msgs in
#check Obelisk.Readings.MatrixChart.perm_chart

/--
info: 'Obelisk.Readings.MatrixChart.trace_chart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.MatrixChart.trace_chart

/--
info: Obelisk.Readings.MatrixChart.trace_chart {α : Type} [Lean.Grind.CommRing α] (t x y : α) :
  (Obelisk.Readings.MatrixChart.chart t x y).fst + (Obelisk.Readings.MatrixChart.chart t x y).snd.snd.snd = 2 * t
-/
#guard_msgs in
#check Obelisk.Readings.MatrixChart.trace_chart

/--
info: def Obelisk.Readings.MatrixChart.detAt : {α Θ : Type} → [Lean.Grind.CommRing α] → Obelisk.Pt α Θ → α :=
fun {α Θ : Type} [Lean.Grind.CommRing α] (pt : Obelisk.Pt α Θ) => (1 - pt.h) ^ 2 - pt.r ^ 2
-/
#guard_msgs in
#print Obelisk.Readings.MatrixChart.detAt

/--
info: 'Obelisk.Readings.MatrixChart.det_eq_detAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.MatrixChart.det_eq_detAt

/--
info: Obelisk.Readings.MatrixChart.det_eq_detAt {α Θ : Type} [Lean.Grind.CommRing α] (pt : Obelisk.Pt α Θ) (x y : α)
  (hr : x ^ 2 + y ^ 2 = pt.r ^ 2) :
  Obelisk.Readings.MatrixChart.det2 (Obelisk.Readings.MatrixChart.chart (1 - pt.h) x y).fst
      (Obelisk.Readings.MatrixChart.chart (1 - pt.h) x y).snd.fst
      (Obelisk.Readings.MatrixChart.chart (1 - pt.h) x y).snd.snd.fst
      (Obelisk.Readings.MatrixChart.chart (1 - pt.h) x y).snd.snd.snd =
    Obelisk.Readings.MatrixChart.detAt pt
-/
#guard_msgs in
#check Obelisk.Readings.MatrixChart.det_eq_detAt

/--
info: 'Obelisk.Readings.MatrixChart.permAt_eq_detAt' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Obelisk.Readings.MatrixChart.permAt_eq_detAt

/--
info: Obelisk.Readings.MatrixChart.permAt_eq_detAt {α Θ : Type} [Lean.Grind.CommRing α] (pt : Obelisk.Pt α Θ) :
  Obelisk.Readings.PermanentCone.permAt pt = 2 + 2 * Obelisk.Readings.MatrixChart.detAt pt
-/
#guard_msgs in
#check Obelisk.Readings.MatrixChart.permAt_eq_detAt

/--
info: 'Obelisk.Readings.MatrixChart.detAt_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.MatrixChart.detAt_swap

/--
info: Obelisk.Readings.MatrixChart.detAt_swap {α Θ : Type} [Lean.Grind.CommRing α] (pt : Obelisk.Pt α Θ) :
  Obelisk.Readings.MatrixChart.detAt (Obelisk.swap pt) = -Obelisk.Readings.MatrixChart.detAt pt
-/
#guard_msgs in
#check Obelisk.Readings.MatrixChart.detAt_swap

/--
info: 'Obelisk.Readings.MatrixChart.detAt_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.MatrixChart.detAt_odd

/--
info: Obelisk.Readings.MatrixChart.detAt_odd {α Θ : Type} [Lean.Grind.CommRing α] :
  Obelisk.SwapFields.Odd fun (pt : Obelisk.Pt α Θ) => Obelisk.Readings.MatrixChart.detAt pt
-/
#guard_msgs in
#check Obelisk.Readings.MatrixChart.detAt_odd

/--
info: 'Obelisk.Readings.MatrixChart.det_interior' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.MatrixChart.det_interior

/--
info: Obelisk.Readings.MatrixChart.det_interior {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (pt : Obelisk.Pt α Θ) (hr : 0 ≤ pt.r) (hh : pt.h ≤ 1) :
  0 < Obelisk.Readings.MatrixChart.detAt pt ↔ pt.r < 1 - pt.h
-/
#guard_msgs in
#check Obelisk.Readings.MatrixChart.det_interior

/--
info: 'Obelisk.Readings.MatrixChart.det_exterior' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.MatrixChart.det_exterior

/--
info: Obelisk.Readings.MatrixChart.det_exterior {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (pt : Obelisk.Pt α Θ) (hr : 0 ≤ pt.r) (hh : pt.h ≤ 1) :
  Obelisk.Readings.MatrixChart.detAt pt < 0 ↔ 1 - pt.h < pt.r
-/
#guard_msgs in
#check Obelisk.Readings.MatrixChart.det_exterior

/--
info: 'Obelisk.Readings.MatrixChart.det_boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.MatrixChart.det_boundary

/--
info: Obelisk.Readings.MatrixChart.det_boundary {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (pt : Obelisk.Pt α Θ) (hr : 0 ≤ pt.r) (hh : pt.h ≤ 1) :
  Obelisk.Readings.MatrixChart.detAt pt = 0 ↔ pt.r = 1 - pt.h
-/
#guard_msgs in
#check Obelisk.Readings.MatrixChart.det_boundary

/--
info: 'Obelisk.Readings.MatrixChart.chart_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.MatrixChart.chart_zero_iff

/--
info: Obelisk.Readings.MatrixChart.chart_zero_iff {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (t x y : α) :
  Obelisk.Readings.MatrixChart.chart t x y = (0, 0, 0, 0) ↔ t = 0 ∧ x = 0 ∧ y = 0
-/
#guard_msgs in
#check Obelisk.Readings.MatrixChart.chart_zero_iff
/-! ## Reading: the block [[1 − h, r], [r, 1 − h]] of a point, its permanent and Bethe value — `Obelisk/Readings/Block.lean` -/

/--
info: def Obelisk.Readings.Block.det2 : {α : Type} → [Lean.Grind.CommRing α] → α → α → α → α → α :=
fun {α : Type} [Lean.Grind.CommRing α] (a b c d : α) => a * d - b * c
-/
#guard_msgs in
#print Obelisk.Readings.Block.det2

/--
info: def Obelisk.Readings.Block.block : {α Θ : Type} → [Lean.Grind.CommRing α] → Obelisk.Pt α Θ → α × α × α × α :=
fun {α Θ : Type} [Lean.Grind.CommRing α] (pt : Obelisk.Pt α Θ) => (1 - pt.h, pt.r, pt.r, 1 - pt.h)
-/
#guard_msgs in
#print Obelisk.Readings.Block.block

/--
info: def Obelisk.Readings.Block.colSwap : {α : Type} → α × α × α × α → α × α × α × α :=
fun {α : Type} (m : α × α × α × α) => (m.snd.fst, m.fst, m.snd.snd.snd, m.snd.snd.fst)
-/
#guard_msgs in
#print Obelisk.Readings.Block.colSwap

/--
info: def Obelisk.Readings.Block.perm : {α Θ : Type} → [Lean.Grind.CommRing α] → Obelisk.Pt α Θ → α :=
fun {α Θ : Type} [Lean.Grind.CommRing α] (pt : Obelisk.Pt α Θ) =>
  Obelisk.Readings.PermanentCone.perm2 (Obelisk.Readings.Block.block pt).fst (Obelisk.Readings.Block.block pt).snd.fst
    (Obelisk.Readings.Block.block pt).snd.snd.fst (Obelisk.Readings.Block.block pt).snd.snd.snd
-/
#guard_msgs in
#print Obelisk.Readings.Block.perm

/--
info: def Obelisk.Readings.Block.det : {α Θ : Type} → [Lean.Grind.CommRing α] → Obelisk.Pt α Θ → α :=
fun {α Θ : Type} [Lean.Grind.CommRing α] (pt : Obelisk.Pt α Θ) =>
  Obelisk.Readings.Block.det2 (Obelisk.Readings.Block.block pt).fst (Obelisk.Readings.Block.block pt).snd.fst
    (Obelisk.Readings.Block.block pt).snd.snd.fst (Obelisk.Readings.Block.block pt).snd.snd.snd
-/
#guard_msgs in
#print Obelisk.Readings.Block.det

/--
info: 'Obelisk.Readings.Block.perm_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Block.perm_eq

/--
info: Obelisk.Readings.Block.perm_eq {α Θ : Type} [Lean.Grind.CommRing α] (pt : Obelisk.Pt α Θ) :
  Obelisk.Readings.Block.perm pt = (1 - pt.h) ^ 2 + pt.r ^ 2
-/
#guard_msgs in
#check Obelisk.Readings.Block.perm_eq

/--
info: 'Obelisk.Readings.Block.det_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Block.det_eq

/--
info: Obelisk.Readings.Block.det_eq {α Θ : Type} [Lean.Grind.CommRing α] (pt : Obelisk.Pt α Θ) :
  Obelisk.Readings.Block.det pt = (1 - pt.h) ^ 2 - pt.r ^ 2
-/
#guard_msgs in
#check Obelisk.Readings.Block.det_eq

/--
info: 'Obelisk.Readings.Block.two_det_eq_permAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Block.two_det_eq_permAt

/--
info: Obelisk.Readings.Block.two_det_eq_permAt {α Θ : Type} [Lean.Grind.CommRing α] (pt : Obelisk.Pt α Θ) :
  2 * Obelisk.Readings.Block.det pt = Obelisk.Readings.PermanentCone.permAt pt - 2
-/
#guard_msgs in
#check Obelisk.Readings.Block.two_det_eq_permAt

/--
info: 'Obelisk.Readings.Block.block_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Block.block_swap

/--
info: Obelisk.Readings.Block.block_swap {α Θ : Type} [Lean.Grind.CommRing α] (pt : Obelisk.Pt α Θ) :
  Obelisk.Readings.Block.block (Obelisk.swap pt) = Obelisk.Readings.Block.colSwap (Obelisk.Readings.Block.block pt)
-/
#guard_msgs in
#check Obelisk.Readings.Block.block_swap

/--
info: 'Obelisk.Readings.Block.perm2_colSwap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Block.perm2_colSwap

/--
info: Obelisk.Readings.Block.perm2_colSwap {α : Type} [Lean.Grind.CommRing α] (a b c d : α) :
  Obelisk.Readings.PermanentCone.perm2 b a d c = Obelisk.Readings.PermanentCone.perm2 a b c d
-/
#guard_msgs in
#check Obelisk.Readings.Block.perm2_colSwap

/--
info: 'Obelisk.Readings.Block.det2_colSwap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Block.det2_colSwap

/--
info: Obelisk.Readings.Block.det2_colSwap {α : Type} [Lean.Grind.CommRing α] (a b c d : α) :
  Obelisk.Readings.Block.det2 b a d c = -Obelisk.Readings.Block.det2 a b c d
-/
#guard_msgs in
#check Obelisk.Readings.Block.det2_colSwap

/--
info: 'Obelisk.Readings.Block.perm_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Block.perm_swap

/--
info: Obelisk.Readings.Block.perm_swap {α Θ : Type} [Lean.Grind.CommRing α] (pt : Obelisk.Pt α Θ) :
  Obelisk.Readings.Block.perm (Obelisk.swap pt) = Obelisk.Readings.Block.perm pt
-/
#guard_msgs in
#check Obelisk.Readings.Block.perm_swap

/--
info: 'Obelisk.Readings.Block.det_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Block.det_swap

/--
info: Obelisk.Readings.Block.det_swap {α Θ : Type} [Lean.Grind.CommRing α] (pt : Obelisk.Pt α Θ) :
  Obelisk.Readings.Block.det (Obelisk.swap pt) = -Obelisk.Readings.Block.det pt
-/
#guard_msgs in
#check Obelisk.Readings.Block.det_swap

/--
info: 'Obelisk.Readings.Block.perm_contract' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Block.perm_contract

/--
info: Obelisk.Readings.Block.perm_contract {α Θ : Type} [Lean.Grind.CommRing α] (c : α) (pt : Obelisk.Pt α Θ) :
  Obelisk.Readings.Block.perm (Obelisk.contract c pt) = c ^ 2 * Obelisk.Readings.Block.perm pt
-/
#guard_msgs in
#check Obelisk.Readings.Block.perm_contract

/--
info: 'Obelisk.Readings.Block.det_contract' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Block.det_contract

/--
info: Obelisk.Readings.Block.det_contract {α Θ : Type} [Lean.Grind.CommRing α] (c : α) (pt : Obelisk.Pt α Θ) :
  Obelisk.Readings.Block.det (Obelisk.contract c pt) = c ^ 2 * Obelisk.Readings.Block.det pt
-/
#guard_msgs in
#check Obelisk.Readings.Block.det_contract

/--
info: def Obelisk.Readings.Block.bethe2 : {α : Type} → [Lean.Grind.CommRing α] → [LE α] → α → α → α → α → α :=
fun {α : Type} [Lean.Grind.CommRing α] [LE α] (a b c d : α) => if a * d ≤ b * c then b * c else a * d
-/
#guard_msgs in
#print Obelisk.Readings.Block.bethe2

/--
info: def Obelisk.Readings.Block.bethe : {α Θ : Type} → [Lean.Grind.CommRing α] → [LE α] → Obelisk.Pt α Θ → α :=
fun {α Θ : Type} [Lean.Grind.CommRing α] [LE α] (pt : Obelisk.Pt α Θ) =>
  Obelisk.Readings.Block.bethe2 (Obelisk.Readings.Block.block pt).fst (Obelisk.Readings.Block.block pt).snd.fst
    (Obelisk.Readings.Block.block pt).snd.snd.fst (Obelisk.Readings.Block.block pt).snd.snd.snd
-/
#guard_msgs in
#print Obelisk.Readings.Block.bethe

/--
info: 'Obelisk.Readings.Block.bethe2_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Block.bethe2_comm

/--
info: Obelisk.Readings.Block.bethe2_comm {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (a b c d : α) :
  Obelisk.Readings.Block.bethe2 b a d c = Obelisk.Readings.Block.bethe2 a b c d
-/
#guard_msgs in
#check Obelisk.Readings.Block.bethe2_comm

/--
info: 'Obelisk.Readings.Block.bethe_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Block.bethe_swap

/--
info: Obelisk.Readings.Block.bethe_swap {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (pt : Obelisk.Pt α Θ) :
  Obelisk.Readings.Block.bethe (Obelisk.swap pt) = Obelisk.Readings.Block.bethe pt
-/
#guard_msgs in
#check Obelisk.Readings.Block.bethe_swap

/--
info: 'Obelisk.Readings.Block.bethe_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Block.bethe_eq

/--
info: Obelisk.Readings.Block.bethe_eq {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (pt : Obelisk.Pt α Θ) :
  Obelisk.Readings.Block.bethe pt = if (1 - pt.h) ^ 2 ≤ pt.r ^ 2 then pt.r ^ 2 else (1 - pt.h) ^ 2
-/
#guard_msgs in
#check Obelisk.Readings.Block.bethe_eq

/--
info: 'Obelisk.Readings.Block.sq_lt_sq_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Block.sq_lt_sq_iff

/--
info: Obelisk.Readings.Block.sq_lt_sq_iff {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (u v : α) (hu : 0 ≤ u) (hv : 0 ≤ v) : v ^ 2 < u ^ 2 ↔ v < u
-/
#guard_msgs in
#check Obelisk.Readings.Block.sq_lt_sq_iff

/--
info: 'Obelisk.Readings.Block.sq_eq_sq_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Block.sq_eq_sq_iff

/--
info: Obelisk.Readings.Block.sq_eq_sq_iff {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (u v : α) (hu : 0 ≤ u) (hv : 0 ≤ v) : v ^ 2 = u ^ 2 ↔ v = u
-/
#guard_msgs in
#check Obelisk.Readings.Block.sq_eq_sq_iff

/--
info: 'Obelisk.Readings.Block.bethe_interior' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Block.bethe_interior

/--
info: Obelisk.Readings.Block.bethe_interior {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (pt : Obelisk.Pt α Θ) (hr : 0 ≤ pt.r) (hi : pt.r < 1 - pt.h) :
  Obelisk.Readings.Block.bethe pt = (1 - pt.h) ^ 2
-/
#guard_msgs in
#check Obelisk.Readings.Block.bethe_interior

/--
info: 'Obelisk.Readings.Block.sq_le_sq_cell' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Block.sq_le_sq_cell

/--
info: Obelisk.Readings.Block.sq_le_sq_cell {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (pt : Obelisk.Pt α Θ) (hc : Obelisk.IsCell pt) :
  (1 - pt.h) ^ 2 ≤ pt.r ^ 2
-/
#guard_msgs in
#check Obelisk.Readings.Block.sq_le_sq_cell

/--
info: 'Obelisk.Readings.Block.bethe_cell' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Block.bethe_cell

/--
info: Obelisk.Readings.Block.bethe_cell {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (pt : Obelisk.Pt α Θ) (hc : Obelisk.IsCell pt) :
  Obelisk.Readings.Block.bethe pt = pt.r ^ 2
-/
#guard_msgs in
#check Obelisk.Readings.Block.bethe_cell

/--
info: 'Obelisk.Readings.Block.tie_iff_boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Block.tie_iff_boundary

/--
info: Obelisk.Readings.Block.tie_iff_boundary {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (pt : Obelisk.Pt α Θ) (hr : 0 ≤ pt.r) (hh : pt.h ≤ 1) :
  Obelisk.Readings.Block.perm pt = 2 * Obelisk.Readings.Block.bethe pt ↔ pt.r = 1 - pt.h
-/
#guard_msgs in
#check Obelisk.Readings.Block.tie_iff_boundary

/--
info: 'Obelisk.Readings.Block.perm_cell' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Block.perm_cell

/--
info: Obelisk.Readings.Block.perm_cell {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (pt : Obelisk.Pt α Θ) (hc : Obelisk.IsCell pt) :
  Obelisk.Readings.Block.perm pt = Obelisk.Readings.Block.bethe pt + (1 - pt.h) ^ 2
-/
#guard_msgs in
#check Obelisk.Readings.Block.perm_cell

/--
info: 'Obelisk.Readings.Block.sq_mul_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Block.sq_mul_le_iff

/--
info: Obelisk.Readings.Block.sq_mul_le_iff {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (c u v : α) (hc : c ≠ 0) : c ^ 2 * u ≤ c ^ 2 * v ↔ u ≤ v
-/
#guard_msgs in
#check Obelisk.Readings.Block.sq_mul_le_iff

/--
info: 'Obelisk.Readings.Block.bethe_contract' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Block.bethe_contract

/--
info: Obelisk.Readings.Block.bethe_contract {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (c : α) (pt : Obelisk.Pt α Θ) :
  Obelisk.Readings.Block.bethe (Obelisk.contract c pt) = c ^ 2 * Obelisk.Readings.Block.bethe pt
-/
#guard_msgs in
#check Obelisk.Readings.Block.bethe_contract

/--
info: 'Obelisk.Readings.Block.pair_contract' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Block.pair_contract

/--
info: Obelisk.Readings.Block.pair_contract {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (c : α) (pt : Obelisk.Pt α Θ) :
  Obelisk.Readings.Block.perm (Obelisk.contract c pt) * Obelisk.Readings.Block.bethe pt =
    Obelisk.Readings.Block.perm pt * Obelisk.Readings.Block.bethe (Obelisk.contract c pt)
-/
#guard_msgs in
#check Obelisk.Readings.Block.pair_contract

/--
info: 'Obelisk.Readings.Block.bethe2_le_perm2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Block.bethe2_le_perm2

/--
info: Obelisk.Readings.Block.bethe2_le_perm2 {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (a b c d : α) (h1 : 0 ≤ a * d) (h2 : 0 ≤ b * c) :
  Obelisk.Readings.Block.bethe2 a b c d ≤ Obelisk.Readings.PermanentCone.perm2 a b c d
-/
#guard_msgs in
#check Obelisk.Readings.Block.bethe2_le_perm2

/--
info: 'Obelisk.Readings.Block.perm2_le_two_bethe2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Block.perm2_le_two_bethe2

/--
info: Obelisk.Readings.Block.perm2_le_two_bethe2 {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (a b c d : α) :
  Obelisk.Readings.PermanentCone.perm2 a b c d ≤ 2 * Obelisk.Readings.Block.bethe2 a b c d
-/
#guard_msgs in
#check Obelisk.Readings.Block.perm2_le_two_bethe2

/--
info: 'Obelisk.Readings.Block.tie_iff_det_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Block.tie_iff_det_zero

/--
info: Obelisk.Readings.Block.tie_iff_det_zero {α : Type} [Lean.Grind.CommRing α] [LE α] (a b c d : α) :
  Obelisk.Readings.PermanentCone.perm2 a b c d = 2 * Obelisk.Readings.Block.bethe2 a b c d ↔
    Obelisk.Readings.Block.det2 a b c d = 0
-/
#guard_msgs in
#check Obelisk.Readings.Block.tie_iff_det_zero

/--
info: 'Obelisk.Readings.Block.sq_le_sq_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Block.sq_le_sq_of_le

/--
info: Obelisk.Readings.Block.sq_le_sq_of_le {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (x y : α) (hx : 0 ≤ x) (h : x ≤ y) : x ^ 2 ≤ y ^ 2
-/
#guard_msgs in
#check Obelisk.Readings.Block.sq_le_sq_of_le

/--
info: 'Obelisk.Readings.Block.bethe_interior_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Block.bethe_interior_le

/--
info: Obelisk.Readings.Block.bethe_interior_le {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (pt : Obelisk.Pt α Θ) (hr : 0 ≤ pt.r) (hi : pt.r ≤ 1 - pt.h) :
  Obelisk.Readings.Block.bethe pt = (1 - pt.h) ^ 2
-/
#guard_msgs in
#check Obelisk.Readings.Block.bethe_interior_le

/--
info: 'Obelisk.Readings.Block.bethe_swapSide' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Block.bethe_swapSide

/--
info: Obelisk.Readings.Block.bethe_swapSide {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (pt : Obelisk.Pt α Θ) (hD : 0 ≤ 1 - pt.h) (h : 1 - pt.h ≤ pt.r) :
  Obelisk.Readings.Block.bethe pt = pt.r ^ 2
-/
#guard_msgs in
#check Obelisk.Readings.Block.bethe_swapSide

/--
info: 'Obelisk.Readings.Block.perm_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Block.perm_gap

/--
info: Obelisk.Readings.Block.perm_gap {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (pt : Obelisk.Pt α Θ) (hD : 0 ≤ 1 - pt.h) (h : 1 - pt.h ≤ pt.r) :
  Obelisk.Readings.Block.perm pt = Obelisk.Readings.Block.bethe pt + (1 - pt.h) ^ 2
-/
#guard_msgs in
#check Obelisk.Readings.Block.perm_gap

/--
info: 'Obelisk.Readings.Block.perm_form' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Block.perm_form

/--
info: Obelisk.Readings.Block.perm_form {α : Type} [Lean.Grind.CommRing α] (al be ga de : α) :
  Obelisk.Readings.PermanentCone.perm2 (al + ga) (be - de) (be + de) (al - ga) = al * al + be * be - ga * ga - de * de
-/
#guard_msgs in
#check Obelisk.Readings.Block.perm_form

/--
info: 'Obelisk.Readings.Block.det_form' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Block.det_form

/--
info: Obelisk.Readings.Block.det_form {α : Type} [Lean.Grind.CommRing α] (al be ga de : α) :
  Obelisk.Readings.Block.det2 (al + ga) (be - de) (be + de) (al - ga) = al * al - be * be - ga * ga + de * de
-/
#guard_msgs in
#check Obelisk.Readings.Block.det_form

/--
info: 'Obelisk.Readings.Block.det_is_perm_flipped' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Block.det_is_perm_flipped

/--
info: Obelisk.Readings.Block.det_is_perm_flipped {α : Type} [Lean.Grind.CommRing α] (a b c d : α) :
  Obelisk.Readings.Block.det2 a b c d = Obelisk.Readings.PermanentCone.perm2 a (-b) c d
-/
#guard_msgs in
#check Obelisk.Readings.Block.det_is_perm_flipped

/--
info: 'Obelisk.Readings.Block.block_form' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Block.block_form

/--
info: Obelisk.Readings.Block.block_form {α Θ : Type} [Lean.Grind.CommRing α] (pt : Obelisk.Pt α Θ) :
  Obelisk.Readings.Block.block pt = (1 - pt.h + 0, pt.r - 0, pt.r + 0, 1 - pt.h - 0)
-/
#guard_msgs in
#check Obelisk.Readings.Block.block_form

/--
info: 'Obelisk.Readings.Block.unit_square_perm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Block.unit_square_perm

/--
info: Obelisk.Readings.Block.unit_square_perm {α : Type} [Lean.Grind.CommRing α] (m s p q : α) :
  Obelisk.Readings.PermanentCone.perm2 (m + s + p + q) (m - s + p - q) (m - s - p + q) (m + s - p - q) =
    2 * (m * m + s * s - p * p - q * q)
-/
#guard_msgs in
#check Obelisk.Readings.Block.unit_square_perm

/--
info: 'Obelisk.Readings.Block.unit_square_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Block.unit_square_det

/--
info: Obelisk.Readings.Block.unit_square_det {α : Type} [Lean.Grind.CommRing α] (m s p q : α) :
  Obelisk.Readings.Block.det2 (m + s + p + q) (m - s + p - q) (m - s - p + q) (m + s - p - q) = 4 * m * s - 4 * p * q
-/
#guard_msgs in
#check Obelisk.Readings.Block.unit_square_det

/--
info: 'Obelisk.Readings.Block.det_table2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Block.det_table2

/--
info: Obelisk.Readings.Block.det_table2 {α : Type} [Lean.Grind.CommRing α] (s p q : α) :
  Obelisk.Readings.Block.det2 (1 + (Obelisk.Readings.PermanentCone.table2 s p q).fst)
      (1 + (Obelisk.Readings.PermanentCone.table2 s p q).snd.fst)
      (1 + (Obelisk.Readings.PermanentCone.table2 s p q).snd.snd.fst)
      (1 + (Obelisk.Readings.PermanentCone.table2 s p q).snd.snd.snd) =
    4 * (s - p * q)
-/
#guard_msgs in
#check Obelisk.Readings.Block.det_table2

/--
info: def Obelisk.Readings.Block.om : {α : Type} → [Lean.Grind.CommRing α] → α → α → α → α → α :=
fun {α : Type} [Lean.Grind.CommRing α] (a al b be : α) => a * be - al * b
-/
#guard_msgs in
#print Obelisk.Readings.Block.om

/--
info: 'Obelisk.Readings.Block.signed_swap_keeps' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Block.signed_swap_keeps

/--
info: Obelisk.Readings.Block.signed_swap_keeps {α : Type} [Lean.Grind.CommRing α] (a al b be : α) :
  Obelisk.Readings.Block.om al (-a) be (-b) = Obelisk.Readings.Block.om a al b be
-/
#guard_msgs in
#check Obelisk.Readings.Block.signed_swap_keeps

/--
info: 'Obelisk.Readings.Block.plain_swap_negates' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Block.plain_swap_negates

/--
info: Obelisk.Readings.Block.plain_swap_negates {α : Type} [Lean.Grind.CommRing α] (a al b be : α) :
  Obelisk.Readings.Block.om al a be b = -Obelisk.Readings.Block.om a al b be
-/
#guard_msgs in
#check Obelisk.Readings.Block.plain_swap_negates

/--
info: def Obelisk.Readings.Block.mul2 : {α : Type} →
  [Lean.Grind.CommRing α] → α × α × α × α → α × α × α × α → α × α × α × α :=
fun {α : Type} [Lean.Grind.CommRing α] (m n : α × α × α × α) =>
  (m.fst * n.fst + m.snd.fst * n.snd.snd.fst, m.fst * n.snd.fst + m.snd.fst * n.snd.snd.snd,
    m.snd.snd.fst * n.fst + m.snd.snd.snd * n.snd.snd.fst, m.snd.snd.fst * n.snd.fst + m.snd.snd.snd * n.snd.snd.snd)
-/
#guard_msgs in
#print Obelisk.Readings.Block.mul2

/--
info: 'Obelisk.Readings.Block.clifford_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Block.clifford_square

/--
info: Obelisk.Readings.Block.clifford_square {α : Type} [Lean.Grind.CommRing α] (a b : α) :
  Obelisk.Readings.Block.mul2 (a, b, b, -a) (a, b, b, -a) = (a * a + b * b, 0, 0, a * a + b * b)
-/
#guard_msgs in
#check Obelisk.Readings.Block.clifford_square

/--
info: 'Obelisk.Readings.Block.block_clifford' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Block.block_clifford

/--
info: Obelisk.Readings.Block.block_clifford {α Θ : Type} [Lean.Grind.CommRing α] (pt : Obelisk.Pt α Θ) :
  Obelisk.Readings.Block.block pt = (1 - pt.h + 0, pt.r, pt.r, 1 - pt.h - 0)
-/
#guard_msgs in
#check Obelisk.Readings.Block.block_clifford

/--
info: 'Obelisk.Readings.Block.plain_swap_keeps_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Block.plain_swap_keeps_iff

/--
info: Obelisk.Readings.Block.plain_swap_keeps_iff (n : Int) :
  (∀ (a al b be : Int), n ∣ Obelisk.Readings.Block.om al a be b - Obelisk.Readings.Block.om a al b be) ↔ n ∣ 2
-/
#guard_msgs in
#check Obelisk.Readings.Block.plain_swap_keeps_iff

/--
info: def Obelisk.Readings.Block.Psd2 : {α : Type} → [Lean.Grind.CommRing α] → [LE α] → α → α → α → Prop :=
fun {α : Type} [Lean.Grind.CommRing α] [LE α] (p q s : α) => 0 ≤ p ∧ 0 ≤ s ∧ 0 ≤ p * s - q * q
-/
#guard_msgs in
#print Obelisk.Readings.Block.Psd2

/--
info: 'Obelisk.Readings.Block.clifford_cone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Block.clifford_cone

/--
info: Obelisk.Readings.Block.clifford_cone {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (t a b : α) :
  Obelisk.Readings.Block.Psd2 (t + a) b (t - a) ↔ 0 ≤ t ∧ a * a + b * b ≤ t * t
-/
#guard_msgs in
#check Obelisk.Readings.Block.clifford_cone

/--
info: 'Obelisk.Readings.Block.block_psd_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Block.block_psd_iff

/--
info: Obelisk.Readings.Block.block_psd_iff {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (pt : Obelisk.Pt α Θ) (hr : 0 ≤ pt.r) :
  Obelisk.Readings.Block.Psd2 (Obelisk.Readings.Block.block pt).fst (Obelisk.Readings.Block.block pt).snd.fst
      (Obelisk.Readings.Block.block pt).snd.snd.snd ↔
    pt.r ≤ 1 - pt.h
-/
#guard_msgs in
#check Obelisk.Readings.Block.block_psd_iff
