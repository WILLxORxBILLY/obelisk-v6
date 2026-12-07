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
import Obelisk.Recovery
import Obelisk.EndpointGains
import Obelisk.DualNorms
import Obelisk.Readings.Hierarchy
import Obelisk.Readings.Obstructions
import Obelisk.Readings.BlindEvolution
import Obelisk.Readings.MeridianSymmetry
import Obelisk.Readings.MirrorQuotient
import Obelisk.Readings.FiniteTransport
import Obelisk.Readings.Counterexamples
import Obelisk.Readings.SurfaceReading
import Obelisk.Readings.VolumeLaws
import Obelisk.Readings.InteriorGradients
import Obelisk.Readings.ArchimedesChart
import Obelisk.Readings.BandIdentity
import Obelisk.Readings.BlochHalfBall
import Obelisk.Readings.Ceiling
import Obelisk.Readings.FoldKernel
import Obelisk.Readings.EqualHalfGrid
import Obelisk.Readings.FortyFive
import Obelisk.Readings.MirrorCoupling
import Obelisk.Readings.PairFold
import Obelisk.Readings.SealedApex
import Obelisk.Readings.SetpointSignal
import Obelisk.Readings.SmoothFold
import Obelisk.Readings.NonInvertibility
import Obelisk.Readings.Spectator
import Obelisk.Readings.SealedJordan
import Obelisk.Readings.PermanentLevel
import Obelisk.Readings.Walk
import Obelisk.Readings.SlopeMetric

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

/-! ## `Obelisk/Recovery.lean` -/

/--
info: 'Obelisk.recovery_iff_constant_on_fibres' depends on axioms: [Classical.choice]
-/
#guard_msgs in
#print axioms Obelisk.recovery_iff_constant_on_fibres

/--
info: Obelisk.recovery_iff_constant_on_fibres {X Y Z : Type} (read : X → Y) (target : X → Z) :
  (∃ (decode : { y : Y // ∃ (x : X), read x = y } → Z), ∀ (x : X), decode ⟨read x, ⋯⟩ = target x) ↔
    ∀ (x x' : X), read x = read x' → target x = target x'
-/
#guard_msgs in
#check Obelisk.recovery_iff_constant_on_fibres

/-! ## `Obelisk/EndpointGains.lean` -/

/--
info: def Obelisk.endpointRatio : Rat → Rat → Rat → Rat → Rat :=
fun (a b c d : Rat) => a * d / (b * c)
-/
#guard_msgs in
#print Obelisk.endpointRatio

/--
info: 'Obelisk.product_weight_cancels' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.product_weight_cancels

/--
info: Obelisk.product_weight_cancels (u v x y a b c d : Rat) (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) :
  Obelisk.endpointRatio (u * a * x) (u * b * y) (v * c * x) (v * d * y) = Obelisk.endpointRatio a b c d
-/
#guard_msgs in
#check Obelisk.product_weight_cancels

/--
info: 'Obelisk.endpoint_unknown_gains' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.endpoint_unknown_gains

/--
info: Obelisk.endpoint_unknown_gains (l u v x y a b c d : Rat) (hl : l ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) (hx : x ≠ 0)
  (hy : y ≠ 0) :
  Obelisk.endpointRatio (l * u * a * x) (l * u * b * y) (l * v * c * x) (l * v * d * y) = Obelisk.endpointRatio a b c d
-/
#guard_msgs in
#check Obelisk.endpoint_unknown_gains

/--
info: 'Obelisk.pooling_changes_cross_ratio' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.pooling_changes_cross_ratio

/--
info: Obelisk.pooling_changes_cross_ratio :
  have j := 1 / 4;
  have a := j / 2;
  have b := j;
  have c := j / 4;
  have d := j / 2;
  Obelisk.endpointRatio a b c d = 1 ∧ Obelisk.endpointRatio a ((b + c) / 2) ((b + c) / 2) d = 16 / 25
-/
#guard_msgs in
#check Obelisk.pooling_changes_cross_ratio

/-! ## `Obelisk/DualNorms.lean` -/

/--
info: def Obelisk.InClosedCylinder : {Θ : Type} → Obelisk.Pt Rat Θ → Prop :=
fun {Θ : Type} (p : Obelisk.Pt Rat Θ) => 0 ≤ p.h ∧ p.h ≤ 1 ∧ 0 ≤ p.r ∧ p.r ≤ 1
-/
#guard_msgs in
#print Obelisk.InClosedCylinder

/--
info: 'Obelisk.cone_unit_ball' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.cone_unit_ball

/--
info: Obelisk.cone_unit_ball {Θ : Type} (p : Obelisk.Pt Rat Θ) : Obelisk.InCone p ↔ 0 ≤ p.r ∧ 0 ≤ p.h ∧ p.r + p.h ≤ 1
-/
#guard_msgs in
#check Obelisk.cone_unit_ball

/--
info: 'Obelisk.cylinder_unit_ball' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.cylinder_unit_ball

/--
info: Obelisk.cylinder_unit_ball {Θ : Type} (p : Obelisk.Pt Rat Θ) :
  Obelisk.InClosedCylinder p ↔ 0 ≤ p.r ∧ 0 ≤ p.h ∧ max p.r p.h ≤ 1
-/
#guard_msgs in
#check Obelisk.cylinder_unit_ball

/--
info: 'Obelisk.sum_ball_support' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.sum_ball_support

/--
info: Obelisk.sum_ball_support {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
  [Lean.Grind.OrderedRing α] [Max α] [Std.LawfulOrderMax α] (a b : α) (ha : 0 ≤ a) (_hb : 0 ≤ b) (k : α) :
  (∀ (r h : α), 0 ≤ r → 0 ≤ h → r + h ≤ 1 → a * r + b * h ≤ k) ↔ max a b ≤ k
-/
#guard_msgs in
#check Obelisk.sum_ball_support

/--
info: 'Obelisk.max_ball_support' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.max_ball_support

/--
info: Obelisk.max_ball_support {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
  [Lean.Grind.OrderedRing α] [Max α] [Std.LawfulOrderMax α] (a b : α) (ha : 0 ≤ a) (hb : 0 ≤ b) (k : α) :
  (∀ (r h : α), 0 ≤ r → 0 ≤ h → max r h ≤ 1 → a * r + b * h ≤ k) ↔ a + b ≤ k
-/
#guard_msgs in
#check Obelisk.max_ball_support

/--
info: def Obelisk.spatialPair : {α : Type} → [Lean.Grind.CommRing α] → α → α → α → α → α → α → α → α → α → α → α :=
fun {α : Type} [Lean.Grind.CommRing α] (a b u v e r h x y s : α) => a * r * (u * x + v * y) + b * h * (e * s)
-/
#guard_msgs in
#print Obelisk.spatialPair

/--
info: 'Obelisk.spatial_pair_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.spatial_pair_bound

/--
info: Obelisk.spatial_pair_bound {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
  [Lean.Grind.OrderedRing α] (a b u v e r h x y s : α) (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r) (hh : 0 ≤ h)
  (cov : u ^ 2 + v ^ 2 = 1) (point : x ^ 2 + y ^ 2 = 1) (es : e ^ 2 = 1) (ss : s ^ 2 = 1) :
  Obelisk.spatialPair a b u v e r h x y s ≤ a * r + b * h
-/
#guard_msgs in
#check Obelisk.spatial_pair_bound

/--
info: 'Obelisk.spatial_support_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.spatial_support_iff

/--
info: Obelisk.spatial_support_iff {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
  [Lean.Grind.OrderedRing α] (a b u v e k : α) (body : α → α → Prop) (ha : 0 ≤ a) (hb : 0 ≤ b) (cov : u ^ 2 + v ^ 2 = 1)
  (es : e ^ 2 = 1) :
  (∀ (r h x y s : α),
      0 ≤ r → 0 ≤ h → body r h → x ^ 2 + y ^ 2 = 1 → s ^ 2 = 1 → Obelisk.spatialPair a b u v e r h x y s ≤ k) ↔
    ∀ (r h : α), 0 ≤ r → 0 ≤ h → body r h → a * r + b * h ≤ k
-/
#guard_msgs in
#check Obelisk.spatial_support_iff

/--
info: 'Obelisk.spatial_dual_norms' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.spatial_dual_norms

/--
info: Obelisk.spatial_dual_norms {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
  [Lean.Grind.OrderedRing α] [Max α] [Std.LawfulOrderMax α] (a b u v e k : α) (ha : 0 ≤ a) (hb : 0 ≤ b)
  (cov : u ^ 2 + v ^ 2 = 1) (es : e ^ 2 = 1) :
  ((∀ (r h x y s : α),
        0 ≤ r → 0 ≤ h → r + h ≤ 1 → x ^ 2 + y ^ 2 = 1 → s ^ 2 = 1 → Obelisk.spatialPair a b u v e r h x y s ≤ k) ↔
      max a b ≤ k) ∧
    ((∀ (r h x y s : α),
        0 ≤ r → 0 ≤ h → max r h ≤ 1 → x ^ 2 + y ^ 2 = 1 → s ^ 2 = 1 → Obelisk.spatialPair a b u v e r h x y s ≤ k) ↔
      a + b ≤ k)
-/
#guard_msgs in
#check Obelisk.spatial_dual_norms

/--
info: 'Obelisk.cylinder_below_top' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.cylinder_below_top

/--
info: Obelisk.cylinder_below_top {Θ : Type} (p : Obelisk.Pt Rat Θ) (below : p.h < 1) :
  Obelisk.InClosedCylinder p ↔ Obelisk.InCone p ∨ Obelisk.IsCell p
-/
#guard_msgs in
#check Obelisk.cylinder_below_top

/--
info: 'Obelisk.cylinder_from_cells' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.cylinder_from_cells

/--
info: Obelisk.cylinder_from_cells {Θ : Type} (p : Obelisk.Pt Rat Θ) :
  Obelisk.InClosedCylinder p ↔ Obelisk.InCone p ∨ Obelisk.IsCell p ∨ p.h = 1 ∧ 0 ≤ p.r ∧ p.r ≤ 1
-/
#guard_msgs in
#check Obelisk.cylinder_from_cells

/--
info: 'Obelisk.top_disk_approached' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.top_disk_approached

/--
info: Obelisk.top_disk_approached {Θ : Type} (r : Rat) (θ : Θ) (hr : 0 ≤ r) (hr1 : r ≤ 1) (ε : Rat) (hε : 0 < ε) :
  ∃ (q : Obelisk.Pt Rat Θ), q.r = r ∧ q.θ = θ ∧ (Obelisk.InCone q ∨ Obelisk.IsCell q) ∧ 0 < 1 - q.h ∧ 1 - q.h < ε
-/
#guard_msgs in
#check Obelisk.top_disk_approached

/-! ## `Obelisk/Readings/Hierarchy.lean` -/

/--
info: def Obelisk.RingWeighted : (H : Type) →
  {α : Type} → [inst : Lean.Grind.CommRing α] → [inst_1 : LE α] → [Obelisk.WeightedHost H α] → Prop :=
fun (H : Type) {α : Type} [Lean.Grind.CommRing α] [LE α] [Obelisk.WeightedHost H α] =>
  ∀ (p : H), Obelisk.WeightedHost.weight p = Obelisk.PairSpace.depthY p
-/
#guard_msgs in
#print Obelisk.RingWeighted

/--
info: def Obelisk.UniformWeighted : (H : Type) →
  {α : Type} → [inst : Lean.Grind.CommRing α] → [inst_1 : LE α] → [Obelisk.WeightedHost H α] → Prop :=
fun (H : Type) {α : Type} [Lean.Grind.CommRing α] [LE α] [Obelisk.WeightedHost H α] =>
  ∀ (p q : H), Obelisk.WeightedHost.weight p = Obelisk.WeightedHost.weight q
-/
#guard_msgs in
#print Obelisk.UniformWeighted

/--
info: def Obelisk.pairDeparture : {H α : Type} →
  [inst : Lean.Grind.CommRing α] → [inst_1 : LE α] → [Obelisk.PairSpace H α] → H → α :=
fun {H α : Type} [Lean.Grind.CommRing α] [LE α] [Obelisk.PairSpace H α] (p : H) =>
  Obelisk.PairSpace.depthY p - Obelisk.PairSpace.depthX p
-/
#guard_msgs in
#print Obelisk.pairDeparture

/--
info: 'Obelisk.meridional_partner_departure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.meridional_partner_departure

/--
info: Obelisk.meridional_partner_departure {H α : Type} [Lean.Grind.CommRing α] [LE α] [Obelisk.Meridional2D H α] (p : H) :
  Obelisk.pairDeparture (Obelisk.Meridional2D.partner p) = -Obelisk.pairDeparture p
-/
#guard_msgs in
#check Obelisk.meridional_partner_departure

/--
info: 'Obelisk.pairDeparture_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.pairDeparture_nonneg

/--
info: Obelisk.pairDeparture_nonneg {H α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] [Obelisk.PairSpace H α] (p : H)
  (hp : Obelisk.PairSpace.Admissible p) : 0 ≤ Obelisk.pairDeparture p
-/
#guard_msgs in
#check Obelisk.pairDeparture_nonneg

/--
info: 'Obelisk.pt_ringWeighted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.pt_ringWeighted

/--
info: Obelisk.pt_ringWeighted {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
  [Lean.Grind.OrderedRing α] : Obelisk.RingWeighted (Obelisk.Pt α Θ)
-/
#guard_msgs in
#check Obelisk.pt_ringWeighted

/--
info: 'Obelisk.flat_uniformWeighted' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.flat_uniformWeighted

/--
info: Obelisk.flat_uniformWeighted {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] :
  Obelisk.UniformWeighted (Obelisk.FlatMeridianPt α)
-/
#guard_msgs in
#check Obelisk.flat_uniformWeighted

/--
info: 'Obelisk.flat_not_ringWeighted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.flat_not_ringWeighted

/--
info: Obelisk.flat_not_ringWeighted : ¬Obelisk.RingWeighted (Obelisk.FlatMeridianPt Rat)
-/
#guard_msgs in
#check Obelisk.flat_not_ringWeighted

/-! ## `Obelisk/Readings/Obstructions.lean` -/

/--
info: @[reducible] def Obelisk.State : Type → Type → Type :=
fun (H α : Type) => List (H × α)
-/
#guard_msgs in
#print Obelisk.State

/--
info: def Obelisk.pooled : {H α : Type} →
  [inst : Lean.Grind.CommRing α] → [inst_1 : LE α] → [Obelisk.Meridional2D H α] → (α → α) → Obelisk.State H α → α :=
fun {H α : Type} [Lean.Grind.CommRing α] [LE α] [Obelisk.Meridional2D H α] (w : α → α) (s : Obelisk.State H α) =>
  List.foldr
    (fun (e : H × α) (acc : α) =>
      e.snd * (w (Obelisk.PairSpace.depthX e.fst) + w (Obelisk.PairSpace.depthY e.fst)) + acc)
    0 s
-/
#guard_msgs in
#print Obelisk.pooled

/--
info: def Obelisk.toPartners : {H α : Type} →
  [inst : Lean.Grind.CommRing α] →
    [inst_1 : LE α] → [Obelisk.Meridional2D H α] → Obelisk.State H α → Obelisk.State H α :=
fun {H α : Type} [Lean.Grind.CommRing α] [LE α] [Obelisk.Meridional2D H α] (s : Obelisk.State H α) =>
  List.map (fun (e : H × α) => (Obelisk.Meridional2D.partner e.fst, e.snd)) s
-/
#guard_msgs in
#print Obelisk.toPartners

/--
info: 'Obelisk.pooled_blind_to_partner_relabel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.pooled_blind_to_partner_relabel

/--
info: Obelisk.pooled_blind_to_partner_relabel {H α : Type} [Lean.Grind.CommRing α] [LE α] [Obelisk.Meridional2D H α]
  (w : α → α) (s : Obelisk.State H α) : Obelisk.pooled w (Obelisk.toPartners s) = Obelisk.pooled w s
-/
#guard_msgs in
#check Obelisk.pooled_blind_to_partner_relabel

/--
info: 'Obelisk.toPartners_toPartners' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.toPartners_toPartners

/--
info: Obelisk.toPartners_toPartners {H α : Type} [Lean.Grind.CommRing α] [LE α] [Obelisk.Meridional2D H α]
  (s : Obelisk.State H α) : Obelisk.toPartners (Obelisk.toPartners s) = s
-/
#guard_msgs in
#check Obelisk.toPartners_toPartners

/--
info: 'Obelisk.pooled_blind_to_partner_transfer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.pooled_blind_to_partner_transfer

/--
info: Obelisk.pooled_blind_to_partner_transfer {H α : Type} [Lean.Grind.CommRing α] [LE α] [Obelisk.Meridional2D H α]
  (w : α → α) (s : Obelisk.State H α) (p : H) (a : α) :
  Obelisk.pooled w ((p, -a) :: (Obelisk.Meridional2D.partner p, a) :: s) = Obelisk.pooled w s
-/
#guard_msgs in
#check Obelisk.pooled_blind_to_partner_transfer

/--
info: 'Obelisk.ring_partner_weight' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.ring_partner_weight

/--
info: Obelisk.ring_partner_weight {H α : Type} [Lean.Grind.CommRing α] [LE α] [Obelisk.WeightedHost H α]
  (hr : Obelisk.RingWeighted H) (p : H) :
  Obelisk.WeightedHost.weight (Obelisk.Meridional2D.partner p) = Obelisk.PairSpace.depthX p
-/
#guard_msgs in
#check Obelisk.ring_partner_weight

/--
info: 'Obelisk.ring_pair_weight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.ring_pair_weight

/--
info: Obelisk.ring_pair_weight {H α : Type} [Lean.Grind.CommRing α] [LE α] [Obelisk.WeightedHost H α]
  (hr : Obelisk.RingWeighted H) (p : H) :
  Obelisk.WeightedHost.weight p + Obelisk.WeightedHost.weight (Obelisk.Meridional2D.partner p) =
    Obelisk.PairSpace.depthX p + Obelisk.PairSpace.depthY p
-/
#guard_msgs in
#check Obelisk.ring_pair_weight

/--
info: 'Obelisk.uniform_partner_weights_equal' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.uniform_partner_weights_equal

/--
info: Obelisk.uniform_partner_weights_equal {H α : Type} [Lean.Grind.CommRing α] [LE α] [Obelisk.WeightedHost H α]
  (hu : Obelisk.UniformWeighted H) (p : H) :
  Obelisk.WeightedHost.weight (Obelisk.Meridional2D.partner p) = Obelisk.WeightedHost.weight p
-/
#guard_msgs in
#check Obelisk.uniform_partner_weights_equal

/--
info: 'Obelisk.ring_partner_weights_differ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.ring_partner_weights_differ

/--
info: Obelisk.ring_partner_weights_differ {H α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Obelisk.WeightedHost H α] (hr : Obelisk.RingWeighted H) (p : H)
  (h : Obelisk.PairSpace.depthX p < Obelisk.PairSpace.depthY p) :
  Obelisk.WeightedHost.weight (Obelisk.Meridional2D.partner p) ≠ Obelisk.WeightedHost.weight p
-/
#guard_msgs in
#check Obelisk.ring_partner_weights_differ

/--
info: 'Obelisk.ring_weight_needed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.ring_weight_needed

/--
info: Obelisk.ring_weight_needed :
  ∃ (p : Obelisk.FlatMeridianPt Rat),
    Obelisk.PairSpace.Admissible p ∧
      Obelisk.PairSpace.depthX p < Obelisk.PairSpace.depthY p ∧
        Obelisk.WeightedHost.weight (Obelisk.Meridional2D.partner p) = Obelisk.WeightedHost.weight p
-/
#guard_msgs in
#check Obelisk.ring_weight_needed

/--
info: def Obelisk.sqRadius : {α : Type} → [Lean.Grind.CommRing α] → Obelisk.Cart α → α :=
fun {α : Type} [Lean.Grind.CommRing α] (c : Obelisk.Cart α) => c.u ^ 2 + c.v ^ 2
-/
#guard_msgs in
#print Obelisk.sqRadius

/--
info: def Obelisk.sqDistApexCart : {α : Type} → [Lean.Grind.CommRing α] → Obelisk.Cart α → α :=
fun {α : Type} [Lean.Grind.CommRing α] (c : Obelisk.Cart α) => Obelisk.sqRadius c + (1 - c.h) ^ 2
-/
#guard_msgs in
#print Obelisk.sqDistApexCart

/--
info: def Obelisk.halfTurn : {α : Type} → [Lean.Grind.CommRing α] → Obelisk.Cart α → Obelisk.Cart α :=
fun {α : Type} [Lean.Grind.CommRing α] (c : Obelisk.Cart α) => { u := -c.u, v := -c.v, h := c.h }
-/
#guard_msgs in
#print Obelisk.halfTurn

/--
info: def Obelisk.reading : {α : Type} → [Lean.Grind.CommRing α] → α → α → Obelisk.Cart α → α :=
fun {α : Type} [Lean.Grind.CommRing α] (a b : α) (c : Obelisk.Cart α) => a * c.u + b * c.v
-/
#guard_msgs in
#print Obelisk.reading

/--
info: 'Obelisk.reading_halfTurn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.reading_halfTurn

/--
info: Obelisk.reading_halfTurn {α : Type} [Lean.Grind.CommRing α] (a b : α) (c : Obelisk.Cart α) :
  Obelisk.reading a b (Obelisk.halfTurn c) = -Obelisk.reading a b c
-/
#guard_msgs in
#check Obelisk.reading_halfTurn

/--
info: def Obelisk.InConeCart : {α : Type} → [Lean.Grind.CommRing α] → [LE α] → Obelisk.Cart α → Prop :=
fun {α : Type} [Lean.Grind.CommRing α] [LE α] (c : Obelisk.Cart α) =>
  0 ≤ c.h ∧ c.h ≤ 1 ∧ Obelisk.sqRadius c ≤ (1 - c.h) ^ 2
-/
#guard_msgs in
#print Obelisk.InConeCart

/--
info: 'Obelisk.halfTurn_preserves' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.halfTurn_preserves

/--
info: Obelisk.halfTurn_preserves {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
  [Lean.Grind.OrderedRing α] (c : Obelisk.Cart α) :
  (Obelisk.InConeCart (Obelisk.halfTurn c) ↔ Obelisk.InConeCart c) ∧
    (Obelisk.halfTurn c).h = c.h ∧
      Obelisk.sqRadius (Obelisk.halfTurn c) = Obelisk.sqRadius c ∧
        Obelisk.sqDistApexCart (Obelisk.halfTurn c) = Obelisk.sqDistApexCart c
-/
#guard_msgs in
#check Obelisk.halfTurn_preserves

/--
info: 'Obelisk.halfTurn_fixes_only_axis' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.halfTurn_fixes_only_axis

/--
info: Obelisk.halfTurn_fixes_only_axis {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (c : Obelisk.Cart α) : Obelisk.halfTurn c = c ↔ c.u = 0 ∧ c.v = 0
-/
#guard_msgs in
#check Obelisk.halfTurn_fixes_only_axis

/--
info: 'Obelisk.no_marker_survives' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.no_marker_survives

/--
info: Obelisk.no_marker_survives {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
  [Lean.Grind.OrderedRing α] (a b : α) (c : Obelisk.Cart α)
  (h : Obelisk.reading a b (Obelisk.halfTurn c) = Obelisk.reading a b c) : Obelisk.reading a b c = 0
-/
#guard_msgs in
#check Obelisk.no_marker_survives

/--
info: 'Obelisk.angle_is_inert' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.angle_is_inert

/--
info: Obelisk.angle_is_inert {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] (τ : Θ → Θ) (p : Obelisk.Pt α Θ) :
  (Obelisk.IsCell (Obelisk.relabel τ p) ↔ Obelisk.IsCell p) ∧
    Obelisk.radialSetpoint (Obelisk.relabel τ p) = Obelisk.relabel τ (Obelisk.radialSetpoint p) ∧
      Obelisk.verticalSetpoint (Obelisk.relabel τ p) = Obelisk.relabel τ (Obelisk.verticalSetpoint p) ∧
        Obelisk.swap (Obelisk.relabel τ p) = Obelisk.relabel τ (Obelisk.swap p) ∧
          Obelisk.departure (Obelisk.relabel τ p) = Obelisk.departure p ∧
            Obelisk.sqDistApex (Obelisk.relabel τ p) = Obelisk.sqDistApex p
-/
#guard_msgs in
#check Obelisk.angle_is_inert

/--
info: 'Obelisk.inside_stays_inside' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.inside_stays_inside

/--
info: Obelisk.inside_stays_inside {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α]
  [Lean.Grind.OrderedRing α] (r t r' t' : α) (hin : r < t) (hspeed : r' ≤ r + (t' - t)) : r' < t'
-/
#guard_msgs in
#check Obelisk.inside_stays_inside

/--
info: 'Obelisk.swap_breaks_time_order' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.swap_breaks_time_order

/--
info: Obelisk.swap_breaks_time_order :
  ∃ (p : Obelisk.Pt Rat Unit),
    ∃ (q : Obelisk.Pt Rat Unit),
      p.r = q.r ∧ Obelisk.pairX p < Obelisk.pairX q ∧ Obelisk.pairX (Obelisk.swap p) = Obelisk.pairX (Obelisk.swap q)
-/
#guard_msgs in
#check Obelisk.swap_breaks_time_order

/--
info: 'Obelisk.snapshot_cannot_predict' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.snapshot_cannot_predict

/--
info: Obelisk.snapshot_cannot_predict {S A B : Type} (snap : S → A) (later : S → B) (u v : S) (hsame : snap u = snap v)
  (hdiff : later u ≠ later v) : ¬∃ (f : A → B), ∀ (s : S), f (snap s) = later s
-/
#guard_msgs in
#check Obelisk.snapshot_cannot_predict

/--
info: 'Obelisk.table_totals_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.table_totals_eq

/--
info: Obelisk.table_totals_eq :
  (Obelisk.radialTotal Obelisk.prepI, Obelisk.verticalTotal Obelisk.prepI) =
    (Obelisk.radialTotal Obelisk.prepII, Obelisk.verticalTotal Obelisk.prepII)
-/
#guard_msgs in
#check Obelisk.table_totals_eq

/--
info: 'Obelisk.endpoint_totals_cannot_predict' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.endpoint_totals_cannot_predict

/--
info: Obelisk.endpoint_totals_cannot_predict :
  ¬∃ (f : (Nat → Rat) × (Nat → Rat) → Rat),
      ∀ (s : Obelisk.Table), f (Obelisk.radialTotal s, Obelisk.verticalTotal s) = Obelisk.coincidentMass s
-/
#guard_msgs in
#check Obelisk.endpoint_totals_cannot_predict

/--
info: 'Obelisk.endpoint_totals_cannot_predict_arrivals' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.endpoint_totals_cannot_predict_arrivals

/--
info: Obelisk.endpoint_totals_cannot_predict_arrivals (a pD pX : Rat) (hp : pD + pX ≠ 0) :
  ¬∃ (f : (Nat → Rat) × (Nat → Rat) → Rat),
      ∀ (s : Obelisk.Table),
        f (Obelisk.radialTotal s, Obelisk.verticalTotal s) =
          Obelisk.arrivalBy (Obelisk.kappa a pD pX) (Obelisk.ofTable s) 2 0
-/
#guard_msgs in
#check Obelisk.endpoint_totals_cannot_predict_arrivals

/--
info: 'Obelisk.sqDistApex_contract' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.sqDistApex_contract

/--
info: Obelisk.sqDistApex_contract {α Θ : Type} [Lean.Grind.CommRing α] (c : α) (p : Obelisk.Pt α Θ) :
  Obelisk.sqDistApex (Obelisk.contract c p) = c ^ 2 * Obelisk.sqDistApex p
-/
#guard_msgs in
#check Obelisk.sqDistApex_contract

/--
info: def Obelisk.secondMoment : {Θ : Type} → List (Rat × Obelisk.Pt Rat Θ) → Rat :=
fun {Θ : Type} (s : List (Rat × Obelisk.Pt Rat Θ)) =>
  List.foldr (fun (e : Rat × Obelisk.Pt Rat Θ) (acc : Rat) => e.fst * Obelisk.sqDistApex e.snd + acc) 0 s
-/
#guard_msgs in
#print Obelisk.secondMoment

/--
info: def Obelisk.contractSample : {Θ : Type} → Rat → List (Rat × Obelisk.Pt Rat Θ) → List (Rat × Obelisk.Pt Rat Θ) :=
fun {Θ : Type} (c : Rat) (s : List (Rat × Obelisk.Pt Rat Θ)) =>
  List.map (fun (e : Rat × Obelisk.Pt Rat Θ) => (e.fst, Obelisk.contract c e.snd)) s
-/
#guard_msgs in
#print Obelisk.contractSample

/--
info: 'Obelisk.secondMoment_contract' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.secondMoment_contract

/--
info: Obelisk.secondMoment_contract {Θ : Type} (c : Rat) (s : List (Rat × Obelisk.Pt Rat Θ)) :
  Obelisk.secondMoment (Obelisk.contractSample c s) = c ^ 2 * Obelisk.secondMoment s
-/
#guard_msgs in
#check Obelisk.secondMoment_contract

/--
info: 'Obelisk.contraction_fixes_only_apex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.contraction_fixes_only_apex

/--
info: Obelisk.contraction_fixes_only_apex {Θ : Type} (c : Rat) (h0 : 0 ≤ c) (h1 : c < 1) (s : List (Rat × Obelisk.Pt Rat Θ))
  (h : Obelisk.secondMoment (Obelisk.contractSample c s) = Obelisk.secondMoment s) : Obelisk.secondMoment s = 0
-/
#guard_msgs in
#check Obelisk.contraction_fixes_only_apex

/--
info: 'Obelisk.sqDistApex_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.sqDistApex_nonneg

/--
info: Obelisk.sqDistApex_nonneg {Θ : Type} (p : Obelisk.Pt Rat Θ) : 0 ≤ Obelisk.sqDistApex p
-/
#guard_msgs in
#check Obelisk.sqDistApex_nonneg

/--
info: 'Obelisk.secondMoment_zero_at_apex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.secondMoment_zero_at_apex

/--
info: Obelisk.secondMoment_zero_at_apex {Θ : Type} (s : List (Rat × Obelisk.Pt Rat Θ))
  (hpos : ∀ (e : Rat × Obelisk.Pt Rat Θ), e ∈ s → 0 ≤ e.fst) (h : Obelisk.secondMoment s = 0)
  (e : Rat × Obelisk.Pt Rat Θ) : e ∈ s → e.fst * Obelisk.sqDistApex e.snd = 0
-/
#guard_msgs in
#check Obelisk.secondMoment_zero_at_apex

/-! ## `Obelisk/Readings/BlindEvolution.lean` -/

/--
info: def Obelisk.evolve : {X : Type} → (X → X) → Nat → X → X :=
fun {X : Type} (step : X → X) (x : Nat) (x_1 : X) =>
  Nat.brecOn (motive := fun (x : Nat) => X → X) x (Obelisk.evolve._f step) x_1
-/
#guard_msgs in
#print Obelisk.evolve

/--
info: 'Obelisk.evolve_commutes' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Obelisk.evolve_commutes

/--
info: Obelisk.evolve_commutes {X : Type} (s step : X → X) (comm : ∀ (x : X), step (s x) = s (step x)) (n : Nat) (x : X) :
  Obelisk.evolve step n (s x) = s (Obelisk.evolve step n x)
-/
#guard_msgs in
#check Obelisk.evolve_commutes

/--
info: 'Obelisk.future_reading_blind' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Obelisk.future_reading_blind

/--
info: Obelisk.future_reading_blind {X Y : Type} (s step : X → X) (read : X → Y) (comm : ∀ (x : X), step (s x) = s (step x))
  (blind : ∀ (x : X), read (s x) = read x) (n : Nat) (x : X) :
  read (Obelisk.evolve step n (s x)) = read (Obelisk.evolve step n x)
-/
#guard_msgs in
#check Obelisk.future_reading_blind

/--
info: def Obelisk.transcript : {X A Y : Type} → (A → X → X) → (X → Y) → (List Y → A) → Nat → X → List Y → List Y :=
fun {X A Y : Type} (step : A → X → X) (read : X → Y) (policy : List Y → A) (x : Nat) (x_1 : X) (x_2 : List Y) =>
  Nat.brecOn (motive := fun (x : Nat) => X → List Y → List Y) x (Obelisk.transcript._f step read policy) x_1 x_2
-/
#guard_msgs in
#print Obelisk.transcript

/--
info: 'Obelisk.adaptive_transcript_blind' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Obelisk.adaptive_transcript_blind

/--
info: Obelisk.adaptive_transcript_blind {X A Y : Type} (s : X → X) (step : A → X → X) (read : X → Y) (policy : List Y → A)
  (comm : ∀ (a : A) (x : X), step a (s x) = s (step a x)) (blind : ∀ (x : X), read (s x) = read x) (n : Nat) (x : X)
  (history : List Y) :
  Obelisk.transcript step read policy n (s x) history = Obelisk.transcript step read policy n x history
-/
#guard_msgs in
#check Obelisk.adaptive_transcript_blind

/--
info: 'Obelisk.evolve_additive' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Obelisk.evolve_additive

/--
info: Obelisk.evolve_additive {X : Type} [Add X] (step : X → X) (addStep : ∀ (u v : X), step (u + v) = step u + step v)
  (n : Nat) (x δ : X) : Obelisk.evolve step n (x + δ) = Obelisk.evolve step n x + Obelisk.evolve step n δ
-/
#guard_msgs in
#check Obelisk.evolve_additive

/--
info: 'Obelisk.later_transfer_visible_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.later_transfer_visible_iff

/--
info: Obelisk.later_transfer_visible_iff {X : Type} [Add X] (step : X → X) (read : X → Rat)
  (addStep : ∀ (u v : X), step (u + v) = step u + step v) (addRead : ∀ (u v : X), read (u + v) = read u + read v)
  (x δ : X) :
  (∃ (n : Nat), 0 < n ∧ read (Obelisk.evolve step n (x + δ)) ≠ read (Obelisk.evolve step n x)) ↔
    ∃ (n : Nat), 0 < n ∧ read (Obelisk.evolve step n δ) ≠ 0
-/
#guard_msgs in
#check Obelisk.later_transfer_visible_iff

/--
info: 'Obelisk.adaptive_odd_transfer_blind' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.adaptive_odd_transfer_blind

/--
info: Obelisk.adaptive_odd_transfer_blind {X A : Type} [Add X] [Neg X] (s : X → X) (step : A → X → X) (read : X → Rat)
  (policy : List Rat → A) (comm : ∀ (a : A) (v : X), step a (s v) = s (step a v))
  (sumStep : ∀ (a : A) (u v : X), step a (u + v) = step a u + step a v)
  (negStep : ∀ (a : A) (v : X), step a (-v) = -step a v) (blind : ∀ (v : X), read (s v) = read v)
  (sumRead : ∀ (u v : X), read (u + v) = read u + read v) (negRead : ∀ (v : X), read (-v) = -read v) (n : Nat) (x δ : X)
  (odd : s δ = -δ) (history : List Rat) :
  Obelisk.transcript step read policy n (x + δ) history = Obelisk.transcript step read policy n x history
-/
#guard_msgs in
#check Obelisk.adaptive_odd_transfer_blind

/--
info: 'Obelisk.evolved_odd_transfer_blind' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.evolved_odd_transfer_blind

/--
info: Obelisk.evolved_odd_transfer_blind {X : Type} [Add X] [Neg X] (s step : X → X) (read : X → Rat)
  (comm : ∀ (v : X), step (s v) = s (step v)) (sumStep : ∀ (u v : X), step (u + v) = step u + step v)
  (negStep : ∀ (v : X), step (-v) = -step v) (blind : ∀ (v : X), read (s v) = read v)
  (sumRead : ∀ (u v : X), read (u + v) = read u + read v) (negRead : ∀ (v : X), read (-v) = -read v) (n : Nat) (x δ : X)
  (odd : s δ = -δ) : read (Obelisk.evolve step n (x + δ)) = read (Obelisk.evolve step n x)
-/
#guard_msgs in
#check Obelisk.evolved_odd_transfer_blind

/-! ## `Obelisk/Readings/MeridianSymmetry.lean` -/

/--
info: def Obelisk.MeridianSymmetry.Sign.mul : Obelisk.MeridianSymmetry.Sign →
  Obelisk.MeridianSymmetry.Sign → Obelisk.MeridianSymmetry.Sign :=
fun (x x_1 : Obelisk.MeridianSymmetry.Sign) =>
  match x, x_1 with
  | Obelisk.MeridianSymmetry.Sign.pos, s => s
  | Obelisk.MeridianSymmetry.Sign.neg, Obelisk.MeridianSymmetry.Sign.pos => Obelisk.MeridianSymmetry.Sign.neg
  | Obelisk.MeridianSymmetry.Sign.neg, Obelisk.MeridianSymmetry.Sign.neg => Obelisk.MeridianSymmetry.Sign.pos
-/
#guard_msgs in
#print Obelisk.MeridianSymmetry.Sign.mul

/--
info: 'Obelisk.MeridianSymmetry.Sign.mul_assoc' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.MeridianSymmetry.Sign.mul_assoc

/--
info: Obelisk.MeridianSymmetry.Sign.mul_assoc (a b c : Obelisk.MeridianSymmetry.Sign) : (a.mul b).mul c = a.mul (b.mul c)
-/
#guard_msgs in
#check Obelisk.MeridianSymmetry.Sign.mul_assoc

/--
info: 'Obelisk.MeridianSymmetry.Sign.mul_comm' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.MeridianSymmetry.Sign.mul_comm

/--
info: Obelisk.MeridianSymmetry.Sign.mul_comm (a b : Obelisk.MeridianSymmetry.Sign) : a.mul b = b.mul a
-/
#guard_msgs in
#check Obelisk.MeridianSymmetry.Sign.mul_comm

/--
info: 'Obelisk.MeridianSymmetry.Sign.mul_self' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.MeridianSymmetry.Sign.mul_self

/--
info: Obelisk.MeridianSymmetry.Sign.mul_self (a : Obelisk.MeridianSymmetry.Sign) : a.mul a = Obelisk.MeridianSymmetry.Sign.pos
-/
#guard_msgs in
#check Obelisk.MeridianSymmetry.Sign.mul_self

/--
info: 'Obelisk.MeridianSymmetry.Sign.mul_pos' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.MeridianSymmetry.Sign.mul_pos

/--
info: Obelisk.MeridianSymmetry.Sign.mul_pos (a : Obelisk.MeridianSymmetry.Sign) : a.mul Obelisk.MeridianSymmetry.Sign.pos = a
-/
#guard_msgs in
#check Obelisk.MeridianSymmetry.Sign.mul_pos

/--
info: 'Obelisk.MeridianSymmetry.Sign.pos_mul' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.MeridianSymmetry.Sign.pos_mul

/--
info: Obelisk.MeridianSymmetry.Sign.pos_mul (a : Obelisk.MeridianSymmetry.Sign) : Obelisk.MeridianSymmetry.Sign.pos.mul a = a
-/
#guard_msgs in
#check Obelisk.MeridianSymmetry.Sign.pos_mul

/--
info: def Obelisk.MeridianSymmetry.smul : Obelisk.MeridianSymmetry.Sign → Int → Int :=
fun (x : Obelisk.MeridianSymmetry.Sign) (x_1 : Int) =>
  match x, x_1 with
  | Obelisk.MeridianSymmetry.Sign.pos, n => n
  | Obelisk.MeridianSymmetry.Sign.neg, n => -n
-/
#guard_msgs in
#print Obelisk.MeridianSymmetry.smul

/--
info: def Obelisk.MeridianSymmetry.e : Obelisk.MeridianSymmetry.Sym :=
{ swap := false, ex := Obelisk.MeridianSymmetry.Sign.pos, ey := Obelisk.MeridianSymmetry.Sign.pos }
-/
#guard_msgs in
#print Obelisk.MeridianSymmetry.e

/--
info: def Obelisk.MeridianSymmetry.sy : Obelisk.MeridianSymmetry.Sym :=
{ swap := false, ex := Obelisk.MeridianSymmetry.Sign.pos, ey := Obelisk.MeridianSymmetry.Sign.neg }
-/
#guard_msgs in
#print Obelisk.MeridianSymmetry.sy

/--
info: def Obelisk.MeridianSymmetry.sx : Obelisk.MeridianSymmetry.Sym :=
{ swap := false, ex := Obelisk.MeridianSymmetry.Sign.neg, ey := Obelisk.MeridianSymmetry.Sign.pos }
-/
#guard_msgs in
#print Obelisk.MeridianSymmetry.sx

/--
info: def Obelisk.MeridianSymmetry.c : Obelisk.MeridianSymmetry.Sym :=
{ swap := false, ex := Obelisk.MeridianSymmetry.Sign.neg, ey := Obelisk.MeridianSymmetry.Sign.neg }
-/
#guard_msgs in
#print Obelisk.MeridianSymmetry.c

/--
info: def Obelisk.MeridianSymmetry.s1 : Obelisk.MeridianSymmetry.Sym :=
{ swap := true, ex := Obelisk.MeridianSymmetry.Sign.pos, ey := Obelisk.MeridianSymmetry.Sign.pos }
-/
#guard_msgs in
#print Obelisk.MeridianSymmetry.s1

/--
info: def Obelisk.MeridianSymmetry.r : Obelisk.MeridianSymmetry.Sym :=
{ swap := true, ex := Obelisk.MeridianSymmetry.Sign.neg, ey := Obelisk.MeridianSymmetry.Sign.pos }
-/
#guard_msgs in
#print Obelisk.MeridianSymmetry.r

/--
info: def Obelisk.MeridianSymmetry.r3 : Obelisk.MeridianSymmetry.Sym :=
{ swap := true, ex := Obelisk.MeridianSymmetry.Sign.pos, ey := Obelisk.MeridianSymmetry.Sign.neg }
-/
#guard_msgs in
#print Obelisk.MeridianSymmetry.r3

/--
info: def Obelisk.MeridianSymmetry.s2 : Obelisk.MeridianSymmetry.Sym :=
{ swap := true, ex := Obelisk.MeridianSymmetry.Sign.neg, ey := Obelisk.MeridianSymmetry.Sign.neg }
-/
#guard_msgs in
#print Obelisk.MeridianSymmetry.s2

/--
info: def Obelisk.MeridianSymmetry.elts : List Obelisk.MeridianSymmetry.Sym :=
[Obelisk.MeridianSymmetry.e, Obelisk.MeridianSymmetry.sy, Obelisk.MeridianSymmetry.sx, Obelisk.MeridianSymmetry.c,
  Obelisk.MeridianSymmetry.s1, Obelisk.MeridianSymmetry.r, Obelisk.MeridianSymmetry.r3, Obelisk.MeridianSymmetry.s2]
-/
#guard_msgs in
#print Obelisk.MeridianSymmetry.elts

/--
info: def Obelisk.MeridianSymmetry.Sym.mul : Obelisk.MeridianSymmetry.Sym →
  Obelisk.MeridianSymmetry.Sym → Obelisk.MeridianSymmetry.Sym :=
fun (g h : Obelisk.MeridianSymmetry.Sym) =>
  { swap := g.swap != h.swap, ex := g.ex.mul (if g.swap = true then h.ey else h.ex),
    ey := g.ey.mul (if g.swap = true then h.ex else h.ey) }
-/
#guard_msgs in
#print Obelisk.MeridianSymmetry.Sym.mul

/--
info: def Obelisk.MeridianSymmetry.Sym.inv : Obelisk.MeridianSymmetry.Sym → Obelisk.MeridianSymmetry.Sym :=
fun (g : Obelisk.MeridianSymmetry.Sym) =>
  { swap := g.swap, ex := if g.swap = true then g.ey else g.ex, ey := if g.swap = true then g.ex else g.ey }
-/
#guard_msgs in
#print Obelisk.MeridianSymmetry.Sym.inv

/--
info: def Obelisk.MeridianSymmetry.act : Obelisk.MeridianSymmetry.Sym →
  Obelisk.MeridianSymmetry.Plane → Obelisk.MeridianSymmetry.Plane :=
fun (g : Obelisk.MeridianSymmetry.Sym) (p : Obelisk.MeridianSymmetry.Plane) =>
  have a := if g.swap = true then p.y else p.x;
  have b := if g.swap = true then p.x else p.y;
  { x := Obelisk.MeridianSymmetry.smul g.ex a, y := Obelisk.MeridianSymmetry.smul g.ey b }
-/
#guard_msgs in
#print Obelisk.MeridianSymmetry.act

/--
info: 'Obelisk.MeridianSymmetry.act_e' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.MeridianSymmetry.act_e

/--
info: Obelisk.MeridianSymmetry.act_e (x y : Int) :
  Obelisk.MeridianSymmetry.act Obelisk.MeridianSymmetry.e { x := x, y := y } = { x := x, y := y }
-/
#guard_msgs in
#check Obelisk.MeridianSymmetry.act_e

/--
info: 'Obelisk.MeridianSymmetry.act_sy' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.MeridianSymmetry.act_sy

/--
info: Obelisk.MeridianSymmetry.act_sy (x y : Int) :
  Obelisk.MeridianSymmetry.act Obelisk.MeridianSymmetry.sy { x := x, y := y } = { x := x, y := -y }
-/
#guard_msgs in
#check Obelisk.MeridianSymmetry.act_sy

/--
info: 'Obelisk.MeridianSymmetry.act_sx' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.MeridianSymmetry.act_sx

/--
info: Obelisk.MeridianSymmetry.act_sx (x y : Int) :
  Obelisk.MeridianSymmetry.act Obelisk.MeridianSymmetry.sx { x := x, y := y } = { x := -x, y := y }
-/
#guard_msgs in
#check Obelisk.MeridianSymmetry.act_sx

/--
info: 'Obelisk.MeridianSymmetry.act_c' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.MeridianSymmetry.act_c

/--
info: Obelisk.MeridianSymmetry.act_c (x y : Int) :
  Obelisk.MeridianSymmetry.act Obelisk.MeridianSymmetry.c { x := x, y := y } = { x := -x, y := -y }
-/
#guard_msgs in
#check Obelisk.MeridianSymmetry.act_c

/--
info: 'Obelisk.MeridianSymmetry.act_s1' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.MeridianSymmetry.act_s1

/--
info: Obelisk.MeridianSymmetry.act_s1 (x y : Int) :
  Obelisk.MeridianSymmetry.act Obelisk.MeridianSymmetry.s1 { x := x, y := y } = { x := y, y := x }
-/
#guard_msgs in
#check Obelisk.MeridianSymmetry.act_s1

/--
info: 'Obelisk.MeridianSymmetry.act_r' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.MeridianSymmetry.act_r

/--
info: Obelisk.MeridianSymmetry.act_r (x y : Int) :
  Obelisk.MeridianSymmetry.act Obelisk.MeridianSymmetry.r { x := x, y := y } = { x := -y, y := x }
-/
#guard_msgs in
#check Obelisk.MeridianSymmetry.act_r

/--
info: 'Obelisk.MeridianSymmetry.act_r3' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.MeridianSymmetry.act_r3

/--
info: Obelisk.MeridianSymmetry.act_r3 (x y : Int) :
  Obelisk.MeridianSymmetry.act Obelisk.MeridianSymmetry.r3 { x := x, y := y } = { x := y, y := -x }
-/
#guard_msgs in
#check Obelisk.MeridianSymmetry.act_r3

/--
info: 'Obelisk.MeridianSymmetry.act_s2' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.MeridianSymmetry.act_s2

/--
info: Obelisk.MeridianSymmetry.act_s2 (x y : Int) :
  Obelisk.MeridianSymmetry.act Obelisk.MeridianSymmetry.s2 { x := x, y := y } = { x := -y, y := -x }
-/
#guard_msgs in
#check Obelisk.MeridianSymmetry.act_s2

/--
info: 'Obelisk.MeridianSymmetry.smul_mul' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Obelisk.MeridianSymmetry.smul_mul

/--
info: Obelisk.MeridianSymmetry.smul_mul (a b : Obelisk.MeridianSymmetry.Sign) (n : Int) :
  Obelisk.MeridianSymmetry.smul (a.mul b) n = Obelisk.MeridianSymmetry.smul a (Obelisk.MeridianSymmetry.smul b n)
-/
#guard_msgs in
#check Obelisk.MeridianSymmetry.smul_mul

/--
info: 'Obelisk.MeridianSymmetry.act_mul' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Obelisk.MeridianSymmetry.act_mul

/--
info: Obelisk.MeridianSymmetry.act_mul (g h : Obelisk.MeridianSymmetry.Sym) (p : Obelisk.MeridianSymmetry.Plane) :
  Obelisk.MeridianSymmetry.act (g.mul h) p = Obelisk.MeridianSymmetry.act g (Obelisk.MeridianSymmetry.act h p)
-/
#guard_msgs in
#check Obelisk.MeridianSymmetry.act_mul

/--
info: 'Obelisk.MeridianSymmetry.mul_assoc' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.MeridianSymmetry.mul_assoc

/--
info: Obelisk.MeridianSymmetry.mul_assoc (a b c : Obelisk.MeridianSymmetry.Sym) : (a.mul b).mul c = a.mul (b.mul c)
-/
#guard_msgs in
#check Obelisk.MeridianSymmetry.mul_assoc

/--
info: 'Obelisk.MeridianSymmetry.mul_one' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.MeridianSymmetry.mul_one

/--
info: Obelisk.MeridianSymmetry.mul_one (g : Obelisk.MeridianSymmetry.Sym) : g.mul Obelisk.MeridianSymmetry.e = g
-/
#guard_msgs in
#check Obelisk.MeridianSymmetry.mul_one

/--
info: 'Obelisk.MeridianSymmetry.one_mul' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.MeridianSymmetry.one_mul

/--
info: Obelisk.MeridianSymmetry.one_mul (g : Obelisk.MeridianSymmetry.Sym) : Obelisk.MeridianSymmetry.e.mul g = g
-/
#guard_msgs in
#check Obelisk.MeridianSymmetry.one_mul

/--
info: 'Obelisk.MeridianSymmetry.mul_inv' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.MeridianSymmetry.mul_inv

/--
info: Obelisk.MeridianSymmetry.mul_inv (g : Obelisk.MeridianSymmetry.Sym) : g.mul g.inv = Obelisk.MeridianSymmetry.e
-/
#guard_msgs in
#check Obelisk.MeridianSymmetry.mul_inv

/--
info: 'Obelisk.MeridianSymmetry.inv_mul' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.MeridianSymmetry.inv_mul

/--
info: Obelisk.MeridianSymmetry.inv_mul (g : Obelisk.MeridianSymmetry.Sym) : g.inv.mul g = Obelisk.MeridianSymmetry.e
-/
#guard_msgs in
#check Obelisk.MeridianSymmetry.inv_mul

/--
info: def Obelisk.MeridianSymmetry.probe : Obelisk.MeridianSymmetry.Plane :=
{ x := 1, y := 2 }
-/
#guard_msgs in
#print Obelisk.MeridianSymmetry.probe

/--
info: def Obelisk.MeridianSymmetry.decode : Obelisk.MeridianSymmetry.Plane → Obelisk.MeridianSymmetry.Sym :=
fun (p : Obelisk.MeridianSymmetry.Plane) =>
  { swap := p.x.natAbs == 2,
    ex := if p.x < 0 then Obelisk.MeridianSymmetry.Sign.neg else Obelisk.MeridianSymmetry.Sign.pos,
    ey := if p.y < 0 then Obelisk.MeridianSymmetry.Sign.neg else Obelisk.MeridianSymmetry.Sign.pos }
-/
#guard_msgs in
#print Obelisk.MeridianSymmetry.decode

/--
info: 'Obelisk.MeridianSymmetry.decode_probe' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.MeridianSymmetry.decode_probe

/--
info: Obelisk.MeridianSymmetry.decode_probe (g : Obelisk.MeridianSymmetry.Sym) :
  Obelisk.MeridianSymmetry.decode (Obelisk.MeridianSymmetry.act g Obelisk.MeridianSymmetry.probe) = g
-/
#guard_msgs in
#check Obelisk.MeridianSymmetry.decode_probe

/--
info: 'Obelisk.MeridianSymmetry.faithful' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.MeridianSymmetry.faithful

/--
info: Obelisk.MeridianSymmetry.faithful (g h : Obelisk.MeridianSymmetry.Sym)
  (hact :
    Obelisk.MeridianSymmetry.act g Obelisk.MeridianSymmetry.probe =
      Obelisk.MeridianSymmetry.act h Obelisk.MeridianSymmetry.probe) :
  g = h
-/
#guard_msgs in
#check Obelisk.MeridianSymmetry.faithful

/--
info: 'Obelisk.MeridianSymmetry.elts_complete' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Obelisk.MeridianSymmetry.elts_complete

/--
info: Obelisk.MeridianSymmetry.elts_complete (g : Obelisk.MeridianSymmetry.Sym) : g ∈ Obelisk.MeridianSymmetry.elts
-/
#guard_msgs in
#check Obelisk.MeridianSymmetry.elts_complete

/--
info: 'Obelisk.MeridianSymmetry.elts_unique' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.MeridianSymmetry.elts_unique

/--
info: Obelisk.MeridianSymmetry.elts_unique (g : Obelisk.MeridianSymmetry.Sym) :
  (List.filter (fun (x : Obelisk.MeridianSymmetry.Sym) => x == g) Obelisk.MeridianSymmetry.elts).length = 1
-/
#guard_msgs in
#check Obelisk.MeridianSymmetry.elts_unique

/--
info: def Obelisk.MeridianSymmetry.inH : Obelisk.MeridianSymmetry.Sym → Bool :=
fun (g : Obelisk.MeridianSymmetry.Sym) => !g.swap && g.ex == Obelisk.MeridianSymmetry.Sign.pos
-/
#guard_msgs in
#print Obelisk.MeridianSymmetry.inH

/--
info: 'Obelisk.MeridianSymmetry.inH_iff' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.MeridianSymmetry.inH_iff

/--
info: Obelisk.MeridianSymmetry.inH_iff (g : Obelisk.MeridianSymmetry.Sym) :
  Obelisk.MeridianSymmetry.inH g = true ↔ g = Obelisk.MeridianSymmetry.e ∨ g = Obelisk.MeridianSymmetry.sy
-/
#guard_msgs in
#check Obelisk.MeridianSymmetry.inH_iff

/--
info: 'Obelisk.MeridianSymmetry.h_closed' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Obelisk.MeridianSymmetry.h_closed

/--
info: Obelisk.MeridianSymmetry.h_closed (g h : Obelisk.MeridianSymmetry.Sym) (hg : Obelisk.MeridianSymmetry.inH g = true)
  (hh : Obelisk.MeridianSymmetry.inH h = true) : Obelisk.MeridianSymmetry.inH (g.mul h) = true
-/
#guard_msgs in
#check Obelisk.MeridianSymmetry.h_closed

/--
info: 'Obelisk.MeridianSymmetry.h_square' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Obelisk.MeridianSymmetry.h_square

/--
info: Obelisk.MeridianSymmetry.h_square (g : Obelisk.MeridianSymmetry.Sym) (hg : Obelisk.MeridianSymmetry.inH g = true) :
  g.mul g = Obelisk.MeridianSymmetry.e
-/
#guard_msgs in
#check Obelisk.MeridianSymmetry.h_square

/--
info: 'Obelisk.MeridianSymmetry.axial_subgroup_not_normal' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.MeridianSymmetry.axial_subgroup_not_normal

/--
info: Obelisk.MeridianSymmetry.axial_subgroup_not_normal :
  Obelisk.MeridianSymmetry.inH Obelisk.MeridianSymmetry.sy = true ∧
    Obelisk.MeridianSymmetry.sy.mul Obelisk.MeridianSymmetry.sy = Obelisk.MeridianSymmetry.e ∧
      Obelisk.MeridianSymmetry.s1.mul Obelisk.MeridianSymmetry.s1 = Obelisk.MeridianSymmetry.e ∧
        (Obelisk.MeridianSymmetry.s1.mul Obelisk.MeridianSymmetry.sy).mul Obelisk.MeridianSymmetry.s1 =
            Obelisk.MeridianSymmetry.sx ∧
          Obelisk.MeridianSymmetry.inH Obelisk.MeridianSymmetry.sx = false
-/
#guard_msgs in
#check Obelisk.MeridianSymmetry.axial_subgroup_not_normal

/--
info: 'Obelisk.MeridianSymmetry.sy_s1_fail_to_commute' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.MeridianSymmetry.sy_s1_fail_to_commute

/--
info: Obelisk.MeridianSymmetry.sy_s1_fail_to_commute :
  Obelisk.MeridianSymmetry.sy.mul Obelisk.MeridianSymmetry.s1 ≠
    Obelisk.MeridianSymmetry.s1.mul Obelisk.MeridianSymmetry.sy
-/
#guard_msgs in
#check Obelisk.MeridianSymmetry.sy_s1_fail_to_commute

/--
info: 'Obelisk.MeridianSymmetry.center_iff' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Obelisk.MeridianSymmetry.center_iff

/--
info: Obelisk.MeridianSymmetry.center_iff (g : Obelisk.MeridianSymmetry.Sym) :
  (∀ (h : Obelisk.MeridianSymmetry.Sym), g.mul h = h.mul g) ↔
    g = Obelisk.MeridianSymmetry.e ∨ g = Obelisk.MeridianSymmetry.c
-/
#guard_msgs in
#check Obelisk.MeridianSymmetry.center_iff

/--
info: def Obelisk.MeridianSymmetry.inKlein : Obelisk.MeridianSymmetry.Sym → Bool :=
fun (g : Obelisk.MeridianSymmetry.Sym) => !g.swap
-/
#guard_msgs in
#print Obelisk.MeridianSymmetry.inKlein

/--
info: 'Obelisk.MeridianSymmetry.klein_iff' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.MeridianSymmetry.klein_iff

/--
info: Obelisk.MeridianSymmetry.klein_iff (g : Obelisk.MeridianSymmetry.Sym) :
  Obelisk.MeridianSymmetry.inKlein g = true ↔
    g = Obelisk.MeridianSymmetry.e ∨
      g = Obelisk.MeridianSymmetry.sx ∨ g = Obelisk.MeridianSymmetry.sy ∨ g = Obelisk.MeridianSymmetry.c
-/
#guard_msgs in
#check Obelisk.MeridianSymmetry.klein_iff

/--
info: 'Obelisk.MeridianSymmetry.normalizer_iff' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.MeridianSymmetry.normalizer_iff

/--
info: Obelisk.MeridianSymmetry.normalizer_iff (g : Obelisk.MeridianSymmetry.Sym) :
  Obelisk.MeridianSymmetry.inH ((g.mul Obelisk.MeridianSymmetry.sy).mul g.inv) = true ↔
    Obelisk.MeridianSymmetry.inKlein g = true
-/
#guard_msgs in
#check Obelisk.MeridianSymmetry.normalizer_iff

/--
info: def Obelisk.MeridianSymmetry.coset : Obelisk.MeridianSymmetry.Sym → Obelisk.MeridianSymmetry.Coset :=
fun (g : Obelisk.MeridianSymmetry.Sym) =>
  if g.swap = true then Obelisk.MeridianSymmetry.Coset.wall
  else
    if (g.ex == Obelisk.MeridianSymmetry.Sign.pos) = true then Obelisk.MeridianSymmetry.Coset.axial
    else Obelisk.MeridianSymmetry.Coset.apex
-/
#guard_msgs in
#print Obelisk.MeridianSymmetry.coset

/--
info: 'Obelisk.MeridianSymmetry.coset_axial_iff' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.MeridianSymmetry.coset_axial_iff

/--
info: Obelisk.MeridianSymmetry.coset_axial_iff (g : Obelisk.MeridianSymmetry.Sym) :
  Obelisk.MeridianSymmetry.coset g = Obelisk.MeridianSymmetry.Coset.axial ↔
    g = Obelisk.MeridianSymmetry.e ∨ g = Obelisk.MeridianSymmetry.sy
-/
#guard_msgs in
#check Obelisk.MeridianSymmetry.coset_axial_iff

/--
info: 'Obelisk.MeridianSymmetry.coset_apex_iff' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.MeridianSymmetry.coset_apex_iff

/--
info: Obelisk.MeridianSymmetry.coset_apex_iff (g : Obelisk.MeridianSymmetry.Sym) :
  Obelisk.MeridianSymmetry.coset g = Obelisk.MeridianSymmetry.Coset.apex ↔
    g = Obelisk.MeridianSymmetry.sx ∨ g = Obelisk.MeridianSymmetry.c
-/
#guard_msgs in
#check Obelisk.MeridianSymmetry.coset_apex_iff

/--
info: 'Obelisk.MeridianSymmetry.coset_wall_iff' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.MeridianSymmetry.coset_wall_iff

/--
info: Obelisk.MeridianSymmetry.coset_wall_iff (g : Obelisk.MeridianSymmetry.Sym) :
  Obelisk.MeridianSymmetry.coset g = Obelisk.MeridianSymmetry.Coset.wall ↔
    g = Obelisk.MeridianSymmetry.s1 ∨
      g = Obelisk.MeridianSymmetry.r ∨ g = Obelisk.MeridianSymmetry.r3 ∨ g = Obelisk.MeridianSymmetry.s2
-/
#guard_msgs in
#check Obelisk.MeridianSymmetry.coset_wall_iff

/--
info: 'Obelisk.MeridianSymmetry.axial_products' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.MeridianSymmetry.axial_products

/--
info: Obelisk.MeridianSymmetry.axial_products :
  Obelisk.MeridianSymmetry.e.mul (Obelisk.MeridianSymmetry.e.mul Obelisk.MeridianSymmetry.e) =
      Obelisk.MeridianSymmetry.e ∧
    Obelisk.MeridianSymmetry.e.mul (Obelisk.MeridianSymmetry.e.mul Obelisk.MeridianSymmetry.sy) =
        Obelisk.MeridianSymmetry.sy ∧
      Obelisk.MeridianSymmetry.sy.mul (Obelisk.MeridianSymmetry.e.mul Obelisk.MeridianSymmetry.e) =
          Obelisk.MeridianSymmetry.sy ∧
        Obelisk.MeridianSymmetry.sy.mul (Obelisk.MeridianSymmetry.e.mul Obelisk.MeridianSymmetry.sy) =
          Obelisk.MeridianSymmetry.e
-/
#guard_msgs in
#check Obelisk.MeridianSymmetry.axial_products

/--
info: 'Obelisk.MeridianSymmetry.apex_products' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.MeridianSymmetry.apex_products

/--
info: Obelisk.MeridianSymmetry.apex_products :
  Obelisk.MeridianSymmetry.e.mul (Obelisk.MeridianSymmetry.sx.mul Obelisk.MeridianSymmetry.e) =
      Obelisk.MeridianSymmetry.sx ∧
    Obelisk.MeridianSymmetry.e.mul (Obelisk.MeridianSymmetry.sx.mul Obelisk.MeridianSymmetry.sy) =
        Obelisk.MeridianSymmetry.c ∧
      Obelisk.MeridianSymmetry.sy.mul (Obelisk.MeridianSymmetry.sx.mul Obelisk.MeridianSymmetry.e) =
          Obelisk.MeridianSymmetry.c ∧
        Obelisk.MeridianSymmetry.sy.mul (Obelisk.MeridianSymmetry.sx.mul Obelisk.MeridianSymmetry.sy) =
          Obelisk.MeridianSymmetry.sx
-/
#guard_msgs in
#check Obelisk.MeridianSymmetry.apex_products

/--
info: 'Obelisk.MeridianSymmetry.wall_products' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.MeridianSymmetry.wall_products

/--
info: Obelisk.MeridianSymmetry.wall_products :
  Obelisk.MeridianSymmetry.e.mul (Obelisk.MeridianSymmetry.s1.mul Obelisk.MeridianSymmetry.e) =
      Obelisk.MeridianSymmetry.s1 ∧
    Obelisk.MeridianSymmetry.e.mul (Obelisk.MeridianSymmetry.s1.mul Obelisk.MeridianSymmetry.sy) =
        Obelisk.MeridianSymmetry.r ∧
      Obelisk.MeridianSymmetry.sy.mul (Obelisk.MeridianSymmetry.s1.mul Obelisk.MeridianSymmetry.e) =
          Obelisk.MeridianSymmetry.r3 ∧
        Obelisk.MeridianSymmetry.sy.mul (Obelisk.MeridianSymmetry.s1.mul Obelisk.MeridianSymmetry.sy) =
          Obelisk.MeridianSymmetry.s2
-/
#guard_msgs in
#check Obelisk.MeridianSymmetry.wall_products

/--
info: 'Obelisk.MeridianSymmetry.axial_double_coset' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.MeridianSymmetry.axial_double_coset

/--
info: Obelisk.MeridianSymmetry.axial_double_coset (g : Obelisk.MeridianSymmetry.Sym) :
  (∃ (h1 : Obelisk.MeridianSymmetry.Sym),
      ∃ (h2 : Obelisk.MeridianSymmetry.Sym),
        Obelisk.MeridianSymmetry.inH h1 = true ∧
          Obelisk.MeridianSymmetry.inH h2 = true ∧ h1.mul (Obelisk.MeridianSymmetry.e.mul h2) = g) ↔
    Obelisk.MeridianSymmetry.coset g = Obelisk.MeridianSymmetry.Coset.axial
-/
#guard_msgs in
#check Obelisk.MeridianSymmetry.axial_double_coset

/--
info: 'Obelisk.MeridianSymmetry.apex_double_coset' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.MeridianSymmetry.apex_double_coset

/--
info: Obelisk.MeridianSymmetry.apex_double_coset (g : Obelisk.MeridianSymmetry.Sym) :
  (∃ (h1 : Obelisk.MeridianSymmetry.Sym),
      ∃ (h2 : Obelisk.MeridianSymmetry.Sym),
        Obelisk.MeridianSymmetry.inH h1 = true ∧
          Obelisk.MeridianSymmetry.inH h2 = true ∧ h1.mul (Obelisk.MeridianSymmetry.sx.mul h2) = g) ↔
    Obelisk.MeridianSymmetry.coset g = Obelisk.MeridianSymmetry.Coset.apex
-/
#guard_msgs in
#check Obelisk.MeridianSymmetry.apex_double_coset

/--
info: 'Obelisk.MeridianSymmetry.wall_double_coset' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.MeridianSymmetry.wall_double_coset

/--
info: Obelisk.MeridianSymmetry.wall_double_coset (g : Obelisk.MeridianSymmetry.Sym) :
  (∃ (h1 : Obelisk.MeridianSymmetry.Sym),
      ∃ (h2 : Obelisk.MeridianSymmetry.Sym),
        Obelisk.MeridianSymmetry.inH h1 = true ∧
          Obelisk.MeridianSymmetry.inH h2 = true ∧ h1.mul (Obelisk.MeridianSymmetry.s1.mul h2) = g) ↔
    Obelisk.MeridianSymmetry.coset g = Obelisk.MeridianSymmetry.Coset.wall
-/
#guard_msgs in
#check Obelisk.MeridianSymmetry.wall_double_coset

/--
info: def Obelisk.MeridianSymmetry.card : (Obelisk.MeridianSymmetry.Sym → Bool) → Nat :=
fun (p : Obelisk.MeridianSymmetry.Sym → Bool) => (List.filter p Obelisk.MeridianSymmetry.elts).length
-/
#guard_msgs in
#print Obelisk.MeridianSymmetry.card

/--
info: 'Obelisk.MeridianSymmetry.card_axial' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.MeridianSymmetry.card_axial

/--
info: Obelisk.MeridianSymmetry.card_axial :
  (Obelisk.MeridianSymmetry.card fun (g : Obelisk.MeridianSymmetry.Sym) =>
      Obelisk.MeridianSymmetry.coset g == Obelisk.MeridianSymmetry.Coset.axial) =
    2
-/
#guard_msgs in
#check Obelisk.MeridianSymmetry.card_axial

/--
info: 'Obelisk.MeridianSymmetry.card_apex' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.MeridianSymmetry.card_apex

/--
info: Obelisk.MeridianSymmetry.card_apex :
  (Obelisk.MeridianSymmetry.card fun (g : Obelisk.MeridianSymmetry.Sym) =>
      Obelisk.MeridianSymmetry.coset g == Obelisk.MeridianSymmetry.Coset.apex) =
    2
-/
#guard_msgs in
#check Obelisk.MeridianSymmetry.card_apex

/--
info: 'Obelisk.MeridianSymmetry.card_wall' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.MeridianSymmetry.card_wall

/--
info: Obelisk.MeridianSymmetry.card_wall :
  (Obelisk.MeridianSymmetry.card fun (g : Obelisk.MeridianSymmetry.Sym) =>
      Obelisk.MeridianSymmetry.coset g == Obelisk.MeridianSymmetry.Coset.wall) =
    4
-/
#guard_msgs in
#check Obelisk.MeridianSymmetry.card_wall

/--
info: 'Obelisk.MeridianSymmetry.card_H' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.MeridianSymmetry.card_H

/--
info: Obelisk.MeridianSymmetry.card_H : Obelisk.MeridianSymmetry.card Obelisk.MeridianSymmetry.inH = 2
-/
#guard_msgs in
#check Obelisk.MeridianSymmetry.card_H

/--
info: def Obelisk.MeridianSymmetry.inConjugate : Obelisk.MeridianSymmetry.Sym → Bool :=
fun (g : Obelisk.MeridianSymmetry.Sym) => g == Obelisk.MeridianSymmetry.e || g == Obelisk.MeridianSymmetry.sx
-/
#guard_msgs in
#print Obelisk.MeridianSymmetry.inConjugate

/--
info: 'Obelisk.MeridianSymmetry.conjugate_iff' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.MeridianSymmetry.conjugate_iff

/--
info: Obelisk.MeridianSymmetry.conjugate_iff (g : Obelisk.MeridianSymmetry.Sym) :
  g = (Obelisk.MeridianSymmetry.s1.mul Obelisk.MeridianSymmetry.e).mul Obelisk.MeridianSymmetry.s1 ∨
      g = (Obelisk.MeridianSymmetry.s1.mul Obelisk.MeridianSymmetry.sy).mul Obelisk.MeridianSymmetry.s1 ↔
    g = Obelisk.MeridianSymmetry.e ∨ g = Obelisk.MeridianSymmetry.sx
-/
#guard_msgs in
#check Obelisk.MeridianSymmetry.conjugate_iff

/--
info: 'Obelisk.MeridianSymmetry.card_intersection' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.MeridianSymmetry.card_intersection

/--
info: Obelisk.MeridianSymmetry.card_intersection :
  (Obelisk.MeridianSymmetry.card fun (g : Obelisk.MeridianSymmetry.Sym) =>
      Obelisk.MeridianSymmetry.inH g && Obelisk.MeridianSymmetry.inConjugate g) =
    1
-/
#guard_msgs in
#check Obelisk.MeridianSymmetry.card_intersection

/--
info: 'Obelisk.MeridianSymmetry.mirror_line_index' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.MeridianSymmetry.mirror_line_index

/--
info: Obelisk.MeridianSymmetry.mirror_line_index :
  (Obelisk.MeridianSymmetry.card fun (g : Obelisk.MeridianSymmetry.Sym) =>
          Obelisk.MeridianSymmetry.coset g == Obelisk.MeridianSymmetry.Coset.wall) /
        Obelisk.MeridianSymmetry.card Obelisk.MeridianSymmetry.inH =
      2 ∧
    (Obelisk.MeridianSymmetry.card Obelisk.MeridianSymmetry.inH /
        Obelisk.MeridianSymmetry.card fun (g : Obelisk.MeridianSymmetry.Sym) =>
          Obelisk.MeridianSymmetry.inH g && Obelisk.MeridianSymmetry.inConjugate g) =
      2
-/
#guard_msgs in
#check Obelisk.MeridianSymmetry.mirror_line_index

/--
info: def Obelisk.MeridianSymmetry.depthBelowA : {α : Type} → [Lean.Grind.CommRing α] → Obelisk.Cart α → α :=
fun {α : Type} [Lean.Grind.CommRing α] (p : Obelisk.Cart α) => 1 - p.h
-/
#guard_msgs in
#print Obelisk.MeridianSymmetry.depthBelowA

/--
info: def Obelisk.MeridianSymmetry.throughA : {α : Type} → [Lean.Grind.CommRing α] → Obelisk.Cart α → Obelisk.Cart α :=
fun {α : Type} [Lean.Grind.CommRing α] (p : Obelisk.Cart α) => { u := p.u, v := p.v, h := 2 - p.h }
-/
#guard_msgs in
#print Obelisk.MeridianSymmetry.throughA

/--
info: 'Obelisk.MeridianSymmetry.meridian_halfTurns' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.MeridianSymmetry.meridian_halfTurns

/--
info: Obelisk.MeridianSymmetry.meridian_halfTurns {α : Type} [Lean.Grind.CommRing α] (y h : α) :
  have p := { u := y, v := 0, h := h };
  Obelisk.MeridianSymmetry.depthBelowA (Obelisk.halfTurn p) = Obelisk.MeridianSymmetry.depthBelowA p ∧
    (Obelisk.halfTurn p).u = -y ∧
      (Obelisk.halfTurn p).v = 0 ∧
        Obelisk.MeridianSymmetry.depthBelowA (Obelisk.MeridianSymmetry.throughA p) =
            -Obelisk.MeridianSymmetry.depthBelowA p ∧
          (Obelisk.MeridianSymmetry.throughA p).u = y ∧
            (Obelisk.MeridianSymmetry.throughA p).v = 0 ∧
              Obelisk.MeridianSymmetry.depthBelowA (Obelisk.halfTurn (Obelisk.MeridianSymmetry.throughA p)) =
                  -Obelisk.MeridianSymmetry.depthBelowA p ∧
                (Obelisk.halfTurn (Obelisk.MeridianSymmetry.throughA p)).u = -y ∧
                  (Obelisk.halfTurn (Obelisk.MeridianSymmetry.throughA p)).v = 0
-/
#guard_msgs in
#check Obelisk.MeridianSymmetry.meridian_halfTurns

/-! ## `Obelisk/Readings/MirrorQuotient.lean` -/

/--
info: def Obelisk.siteReading : {H α : Type} → [Lean.Grind.CommRing α] → (H → α) → Obelisk.State H α → α :=
fun {H α : Type} [Lean.Grind.CommRing α] (test : H → α) (s : Obelisk.State H α) =>
  List.foldr (fun (e : H × α) (acc : α) => e.snd * test e.fst + acc) 0 s
-/
#guard_msgs in
#print Obelisk.siteReading

/--
info: def Obelisk.transfer : {H α : Type} → [Lean.Grind.CommRing α] → H → H → α → Obelisk.State H α → Obelisk.State H α :=
fun {H α : Type} [Lean.Grind.CommRing α] (p q : H) (a : α) (s : Obelisk.State H α) => (p, -a) :: (q, a) :: s
-/
#guard_msgs in
#print Obelisk.transfer

/--
info: 'Obelisk.siteReading_transfer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.siteReading_transfer

/--
info: Obelisk.siteReading_transfer {H α : Type} [Lean.Grind.CommRing α] (test : H → α) (p q : H) (a : α)
  (s : Obelisk.State H α) :
  Obelisk.siteReading test (Obelisk.transfer p q a s) = a * (test q - test p) + Obelisk.siteReading test s
-/
#guard_msgs in
#check Obelisk.siteReading_transfer

/--
info: def Obelisk.MirrorOrbit : (H : Type) →
  {α : Type} → [inst : Lean.Grind.CommRing α] → [inst_1 : LE α] → [Obelisk.Meridional2D H α] → Type :=
fun (H : Type) {α : Type} [Lean.Grind.CommRing α] [LE α] [Obelisk.Meridional2D H α] =>
  Quot fun (p q : H) => q = Obelisk.Meridional2D.partner p
-/
#guard_msgs in
#print Obelisk.MirrorOrbit

/--
info: def Obelisk.mirrorOrbit : {H α : Type} →
  [inst : Lean.Grind.CommRing α] → [inst_1 : LE α] → [inst_2 : Obelisk.Meridional2D H α] → H → Obelisk.MirrorOrbit H :=
fun {H α : Type} [Lean.Grind.CommRing α] [LE α] [Obelisk.Meridional2D H α] (p : H) =>
  Quot.mk (fun (p q : H) => q = Obelisk.Meridional2D.partner p) p
-/
#guard_msgs in
#print Obelisk.mirrorOrbit

/--
info: 'Obelisk.mirror_transfer_iff_factors' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.mirror_transfer_iff_factors

/--
info: Obelisk.mirror_transfer_iff_factors {H α : Type} [Lean.Grind.CommRing α] [LE α] [Obelisk.Meridional2D H α]
  (test : H → α) :
  (∀ (p : H) (a : α) (s : Obelisk.State H α),
      Obelisk.siteReading test (Obelisk.transfer p (Obelisk.Meridional2D.partner p) a s) = Obelisk.siteReading test s) ↔
    ∃ (f : Obelisk.MirrorOrbit H → α), ∀ (p : H), test p = f (Obelisk.mirrorOrbit p)
-/
#guard_msgs in
#check Obelisk.mirror_transfer_iff_factors

/--
info: def Obelisk.orbitPairTest : {H α : Type} →
  [inst : Lean.Grind.CommRing α] →
    [inst_1 : LE α] →
      [inst_2 : Obelisk.Meridional2D H α] →
        (test : α → α → α) → (∀ (x y : α), test x y = test y x) → Obelisk.MirrorOrbit H → α :=
fun {H α : Type} [Lean.Grind.CommRing α] [LE α] [Obelisk.Meridional2D H α] (test : α → α → α)
    (hs : ∀ (x y : α), test x y = test y x) =>
  Quot.lift (fun (p : H) => test (Obelisk.PairSpace.depthX p) (Obelisk.PairSpace.depthY p)) ⋯
-/
#guard_msgs in
#print Obelisk.orbitPairTest

/-! ## `Obelisk/Readings/FiniteTransport.lean` -/

/--
info: def Obelisk.TransportEdge.flux : {H : Type} → Obelisk.TransportEdge H → (H → { v : Rat // 0 < v }) → (H → Rat) → Rat :=
fun {H : Type} (e : Obelisk.TransportEdge H) (vol : H → { v : Rat // 0 < v }) (amount : H → Rat) =>
  e.conductance * (amount e.source / (vol e.source).val - amount e.target / (vol e.target).val)
-/
#guard_msgs in
#print Obelisk.TransportEdge.flux

/--
info: def Obelisk.transportRate : {H : Type} →
  List (Obelisk.TransportEdge H) → (H → { v : Rat // 0 < v }) → (H → Rat) → Obelisk.State H Rat :=
fun {H : Type} (edges : List (Obelisk.TransportEdge H)) (vol : H → { v : Rat // 0 < v }) (amount : H → Rat) =>
  List.foldr
    (fun (e : Obelisk.TransportEdge H) (acc : Obelisk.State H Rat) =>
      Obelisk.transfer e.source e.target (e.flux vol amount) acc)
    [] edges
-/
#guard_msgs in
#print Obelisk.transportRate

/--
info: 'Obelisk.reading_transportRate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.reading_transportRate

/--
info: Obelisk.reading_transportRate {H : Type} (test : H → Rat) (edges : List (Obelisk.TransportEdge H))
  (vol : H → { v : Rat // 0 < v }) (amount : H → Rat) :
  Obelisk.siteReading test (Obelisk.transportRate edges vol amount) =
    (List.map (fun (e : Obelisk.TransportEdge H) => e.flux vol amount * (test e.target - test e.source)) edges).sum
-/
#guard_msgs in
#check Obelisk.reading_transportRate

/--
info: def Obelisk.pairedReading : {H : Type} → [Obelisk.PairSpace H Rat] → (Rat → Rat → Rat) → Obelisk.State H Rat → Rat :=
fun {H : Type} [Obelisk.PairSpace H Rat] (test : Rat → Rat → Rat) (s : Obelisk.State H Rat) =>
  Obelisk.siteReading (fun (p : H) => test (Obelisk.PairSpace.depthX p) (Obelisk.PairSpace.depthY p)) s
-/
#guard_msgs in
#print Obelisk.pairedReading

/--
info: def Obelisk.pooledMean : {H : Type} → [Obelisk.PairSpace H Rat] → (Rat → Rat) → Obelisk.State H Rat → Rat :=
fun {H : Type} [Obelisk.PairSpace H Rat] (w : Rat → Rat) (s : Obelisk.State H Rat) =>
  Obelisk.pairedReading (fun (x y : Rat) => (w x + w y) / 2) s
-/
#guard_msgs in
#print Obelisk.pooledMean

/--
info: 'Obelisk.twice_pooledMean' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.twice_pooledMean

/--
info: Obelisk.twice_pooledMean {H : Type} [Obelisk.Meridional2D H Rat] (w : Rat → Rat) (s : Obelisk.State H Rat) :
  2 * Obelisk.pooledMean w s = Obelisk.pooled w s
-/
#guard_msgs in
#check Obelisk.twice_pooledMean

/--
info: def Obelisk.mirrorEdge : {H : Type} →
  [Obelisk.Meridional2D H Rat] → (H → { v : Rat // 0 < v }) → { r : Rat // 0 ≤ r } → H → Obelisk.TransportEdge H :=
fun {H : Type} [Obelisk.Meridional2D H Rat] (vol : H → { v : Rat // 0 < v }) (g : { r : Rat // 0 ≤ r }) (p : H) =>
  { source := p, target := Obelisk.Meridional2D.partner p,
    conductance := g.val * ((vol p).val + (vol (Obelisk.Meridional2D.partner p)).val) / 2, nonneg := ⋯ }
-/
#guard_msgs in
#print Obelisk.mirrorEdge

/--
info: 'Obelisk.symmetric_reading_mirror_exchange' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.symmetric_reading_mirror_exchange

/--
info: Obelisk.symmetric_reading_mirror_exchange {H : Type} [Obelisk.Meridional2D H Rat] (test : Rat → Rat → Rat)
  (hs : ∀ (x y : Rat), test x y = test y x) (reps : List H) (edges : List (Obelisk.TransportEdge H))
  (vol : H → { v : Rat // 0 < v }) (g : { r : Rat // 0 ≤ r }) (amount : H → Rat) :
  Obelisk.pairedReading test (Obelisk.transportRate (List.map (Obelisk.mirrorEdge vol g) reps ++ edges) vol amount) =
    Obelisk.pairedReading test (Obelisk.transportRate edges vol amount)
-/
#guard_msgs in
#check Obelisk.symmetric_reading_mirror_exchange

/--
info: 'Obelisk.pooledMean_mirror_exchange' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.pooledMean_mirror_exchange

/--
info: Obelisk.pooledMean_mirror_exchange {H : Type} [Obelisk.Meridional2D H Rat] (w : Rat → Rat) (reps : List H)
  (edges : List (Obelisk.TransportEdge H)) (vol : H → { v : Rat // 0 < v }) (g : { r : Rat // 0 ≤ r })
  (amount : H → Rat) :
  Obelisk.pooledMean w (Obelisk.transportRate (List.map (Obelisk.mirrorEdge vol g) reps ++ edges) vol amount) =
    Obelisk.pooledMean w (Obelisk.transportRate edges vol amount)
-/
#guard_msgs in
#check Obelisk.pooledMean_mirror_exchange

/-! ## `Obelisk/Readings/Counterexamples.lean` -/

/--
info: 'Obelisk.asymmetric_reading_detects_mirror_exchange' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.asymmetric_reading_detects_mirror_exchange

/--
info: Obelisk.asymmetric_reading_detects_mirror_exchange :
  have p := { x := 1 / 8, y := 5 / 8 };
  have vol := fun (x : Obelisk.FlatMeridianPt Rat) => ⟨1, ⋯⟩;
  have g := ⟨1, ⋯⟩;
  have amount := fun (q : Obelisk.FlatMeridianPt Rat) => if q = p then 1 else 0;
  have rate := Obelisk.transportRate [Obelisk.mirrorEdge vol g p] vol amount;
  (∀ (w : Rat → Rat), Obelisk.pooledMean w rate = 0) ∧ Obelisk.pairedReading (fun (x x_1 : Rat) => x) rate = 1 / 2
-/
#guard_msgs in
#check Obelisk.asymmetric_reading_detects_mirror_exchange

/--
info: def Obelisk.fourBinPreparation : Bool → Obelisk.State (Obelisk.FlatMeridianPt Rat) Rat :=
fun (switched : Bool) =>
  if switched = true then [({ x := 1 / 8, y := 7 / 8 }, 1 / 2), ({ x := 3 / 8, y := 5 / 8 }, 1 / 2)]
  else [({ x := 1 / 8, y := 5 / 8 }, 1 / 2), ({ x := 3 / 8, y := 7 / 8 }, 1 / 2)]
-/
#guard_msgs in
#print Obelisk.fourBinPreparation

/--
info: 'Obelisk.fourBin_paired_pooled_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.fourBin_paired_pooled_witness

/--
info: Obelisk.fourBin_paired_pooled_witness :
  (∀ (w : Rat → Rat),
      Obelisk.pooledMean w (Obelisk.fourBinPreparation false) =
        Obelisk.pooledMean w (Obelisk.fourBinPreparation true)) ∧
    Obelisk.pairedReading (fun (x1 x2 : Rat) => x1 * x2) (Obelisk.fourBinPreparation false) = 13 / 64 ∧
      Obelisk.pairedReading (fun (x1 x2 : Rat) => x1 * x2) (Obelisk.fourBinPreparation true) = 11 / 64
-/
#guard_msgs in
#check Obelisk.fourBin_paired_pooled_witness

/--
info: 'Obelisk.pooledMean_cannot_predict_depth_product' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.pooledMean_cannot_predict_depth_product

/--
info: Obelisk.pooledMean_cannot_predict_depth_product :
  ¬∃ (f : ((Rat → Rat) → Rat) → Rat),
      ∀ (s : Obelisk.State (Obelisk.FlatMeridianPt Rat) Rat),
        (f fun (w : Rat → Rat) => Obelisk.pooledMean w s) = Obelisk.pairedReading (fun (x1 x2 : Rat) => x1 * x2) s
-/
#guard_msgs in
#check Obelisk.pooledMean_cannot_predict_depth_product

/-! ## `Obelisk/Readings/SurfaceReading.lean` -/

/--
info: def Obelisk.mirrorStretch : {Θ : Type} → Obelisk.Pt Rat Θ → Rat :=
fun {Θ : Type} (p : Obelisk.Pt Rat Θ) => (1 - p.h) / p.r
-/
#guard_msgs in
#print Obelisk.mirrorStretch

/--
info: 'Obelisk.mirror_stretch_reciprocal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.mirror_stretch_reciprocal

/--
info: Obelisk.mirror_stretch_reciprocal {Θ : Type} (p : Obelisk.Pt Rat Θ) (hr : 0 < p.r) (hh : p.h < 1) :
  Obelisk.mirrorStretch p * Obelisk.mirrorStretch (Obelisk.swap p) = 1
-/
#guard_msgs in
#check Obelisk.mirror_stretch_reciprocal

/--
info: 'Obelisk.mirror_stretch_one_on_surface' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.mirror_stretch_one_on_surface

/--
info: Obelisk.mirror_stretch_one_on_surface {Θ : Type} (p : Obelisk.Pt Rat Θ) (hp : Obelisk.OnLateralInterface p) :
  Obelisk.mirrorStretch p = 1
-/
#guard_msgs in
#check Obelisk.mirror_stretch_one_on_surface

/--
info: 'Obelisk.odd_surface_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.odd_surface_zero

/--
info: Obelisk.odd_surface_zero {Θ : Type} (f w : Obelisk.Pt Rat Θ → Rat)
  (unitWeight : ∀ (p : Obelisk.Pt Rat Θ), Obelisk.OnLateralInterface p → w p = 1)
  (odd : ∀ (p : Obelisk.Pt Rat Θ), Obelisk.OnLateralInterface p → w p * f (Obelisk.swap p) = -f p)
  (p : Obelisk.Pt Rat Θ) (hp : Obelisk.OnLateralInterface p) : f p = 0
-/
#guard_msgs in
#check Obelisk.odd_surface_zero

/--
info: 'Obelisk.surface_trace_blind_of_unit_weight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.surface_trace_blind_of_unit_weight

/--
info: Obelisk.surface_trace_blind_of_unit_weight {Θ Y : Type}
  (read : ({ p : Obelisk.Pt Rat Θ // Obelisk.OnLateralInterface p } → Rat) → Y) (base f w : Obelisk.Pt Rat Θ → Rat)
  (unitWeight : ∀ (p : Obelisk.Pt Rat Θ), Obelisk.OnLateralInterface p → w p = 1)
  (odd : ∀ (p : Obelisk.Pt Rat Θ), Obelisk.OnLateralInterface p → w p * f (Obelisk.swap p) = -f p) :
  (read fun (p : { p : Obelisk.Pt Rat Θ // Obelisk.OnLateralInterface p }) => base p.val + f p.val) =
    read fun (p : { p : Obelisk.Pt Rat Θ // Obelisk.OnLateralInterface p }) => base p.val
-/
#guard_msgs in
#check Obelisk.surface_trace_blind_of_unit_weight

/--
info: 'Obelisk.surface_reading_blind' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.surface_reading_blind

/--
info: Obelisk.surface_reading_blind {Θ Y : Type} (read : ({ p : Obelisk.Pt Rat Θ // Obelisk.OnLateralInterface p } → Rat) → Y)
  (base f : Obelisk.Pt Rat Θ → Rat) (odd : ∀ (p : Obelisk.Pt Rat Θ), f (Obelisk.swap p) = -f p) :
  (read fun (p : { p : Obelisk.Pt Rat Θ // Obelisk.OnLateralInterface p }) => base p.val + f p.val) =
    read fun (p : { p : Obelisk.Pt Rat Θ // Obelisk.OnLateralInterface p }) => base p.val
-/
#guard_msgs in
#check Obelisk.surface_reading_blind

/--
info: 'Obelisk.weighted_surface_reading_blind' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.weighted_surface_reading_blind

/--
info: Obelisk.weighted_surface_reading_blind {Θ Y : Type}
  (read : ({ p : Obelisk.Pt Rat Θ // Obelisk.OnLateralInterface p } → Rat) → Y) (base f : Obelisk.Pt Rat Θ → Rat)
  (odd : ∀ (p : Obelisk.Pt Rat Θ), Obelisk.mirrorStretch p * f (Obelisk.swap p) = -f p) :
  (read fun (p : { p : Obelisk.Pt Rat Θ // Obelisk.OnLateralInterface p }) => base p.val + f p.val) =
    read fun (p : { p : Obelisk.Pt Rat Θ // Obelisk.OnLateralInterface p }) => base p.val
-/
#guard_msgs in
#check Obelisk.weighted_surface_reading_blind

/-! ## `Obelisk/Readings/VolumeLaws.lean` -/

/--
info: def Obelisk.Volume.annulus : Rat → Rat → Rat :=
fun (a b : Rat) => b ^ 2 - a ^ 2
-/
#guard_msgs in
#print Obelisk.Volume.annulus

/--
info: def Obelisk.Volume.affineIntegral : Rat → Rat → Rat → Rat → Rat :=
fun (a b c m : Rat) => (b - a) * (2 * c + m * (a + b)) / 2
-/
#guard_msgs in
#print Obelisk.Volume.affineIntegral

/--
info: 'Obelisk.Volume.cylindrical_ratio_slices' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Volume.cylindrical_ratio_slices

/--
info: Obelisk.Volume.cylindrical_ratio_slices (y t : Rat) :
  Obelisk.Volume.affineIntegral 0 (t * y) y 0 = t * y ^ 2 ∧
    Obelisk.Volume.affineIntegral 0 (t * y) 0 1 = t ^ 2 * y ^ 2 / 2
-/
#guard_msgs in
#check Obelisk.Volume.cylindrical_ratio_slices

/--
info: def Obelisk.Volume.exteriorMass : Rat → Rat → Rat :=
fun (t y : Rat) => t * y ^ 3 / 3
-/
#guard_msgs in
#print Obelisk.Volume.exteriorMass

/--
info: def Obelisk.Volume.interiorMass : Rat → Rat → Rat :=
fun (t y : Rat) => t ^ 2 * y ^ 3 / 6
-/
#guard_msgs in
#print Obelisk.Volume.interiorMass

/--
info: 'Obelisk.Volume.radial_primitives' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Volume.radial_primitives

/--
info: Obelisk.Volume.radial_primitives (t y s : Rat) :
  Obelisk.Volume.exteriorMass t (y + s) - Obelisk.Volume.exteriorMass t y = s * t * (y ^ 2 + y * s + s ^ 2 / 3) ∧
    Obelisk.Volume.interiorMass t (y + s) - Obelisk.Volume.interiorMass t y =
      s * t ^ 2 * (y ^ 2 + y * s + s ^ 2 / 3) / 2
-/
#guard_msgs in
#check Obelisk.Volume.radial_primitives

/--
info: 'Obelisk.Volume.ratio_cdfs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Volume.ratio_cdfs

/--
info: Obelisk.Volume.ratio_cdfs (t : Rat) :
  Obelisk.Volume.exteriorMass t 1 / Obelisk.Volume.exteriorMass 1 1 = t ∧
    Obelisk.Volume.interiorMass t 1 / Obelisk.Volume.interiorMass 1 1 = t ^ 2
-/
#guard_msgs in
#check Obelisk.Volume.ratio_cdfs

/--
info: 'Obelisk.Volume.ratio_mass_increment' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Volume.ratio_mass_increment

/--
info: Obelisk.Volume.ratio_mass_increment (u s : Rat) :
  Obelisk.Volume.exteriorMass (u + s) 1 / Obelisk.Volume.exteriorMass 1 1 -
        Obelisk.Volume.exteriorMass u 1 / Obelisk.Volume.exteriorMass 1 1 =
      s ∧
    Obelisk.Volume.interiorMass (u + s) 1 / Obelisk.Volume.interiorMass 1 1 -
        Obelisk.Volume.interiorMass u 1 / Obelisk.Volume.interiorMass 1 1 =
      s * (2 * u + s)
-/
#guard_msgs in
#check Obelisk.Volume.ratio_mass_increment

/--
info: 'Obelisk.Volume.folded_odds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Volume.folded_odds

/--
info: Obelisk.Volume.folded_odds {Θ : Type} (p : Obelisk.Pt Rat Θ) (hp : Obelisk.InStrictExterior p) :
  have prob := p.r / (p.r + (Obelisk.swap p).r);
  prob / (1 - prob) = p.r / (1 - p.h)
-/
#guard_msgs in
#check Obelisk.Volume.folded_odds

/--
info: 'Obelisk.Volume.hemisphere_slice' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Volume.hemisphere_slice

/--
info: Obelisk.Volume.hemisphere_slice (h s : Rat) (sphere : s ^ 2 + (1 - h) ^ 2 = 1) :
  Obelisk.Volume.annulus (1 - h) 1 = Obelisk.Volume.annulus 0 s
-/
#guard_msgs in
#check Obelisk.Volume.hemisphere_slice

/--
info: 'Obelisk.Volume.departure_density' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Volume.departure_density

/--
info: Obelisk.Volume.departure_density (d : Rat) : Obelisk.Volume.annulus d 1 = 1 - d ^ 2
-/
#guard_msgs in
#check Obelisk.Volume.departure_density

/--
info: 'Obelisk.Volume.departure_slice_integral' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Volume.departure_slice_integral

/--
info: Obelisk.Volume.departure_slice_integral (d : Rat) :
  2 * Obelisk.Volume.affineIntegral d 1 0 1 = Obelisk.Volume.annulus d 1
-/
#guard_msgs in
#check Obelisk.Volume.departure_slice_integral

/--
info: 'Obelisk.Volume.ratio_cut_domains' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Volume.ratio_cut_domains

/--
info: Obelisk.Volume.ratio_cut_domains {Θ : Type} (θ : Θ) (y x t : Rat) (hy : 0 < y) (hy1 : y ≤ 1) (ht : t ≤ 1) :
  (Obelisk.IsCell { r := y, θ := θ, h := 1 - x } ∧ x / y ≤ t ↔ 0 < x ∧ x ≤ t * y) ∧
    (Obelisk.InCone { r := x, θ := θ, h := 1 - y } ∧ x / y ≤ t ↔ 0 ≤ x ∧ x ≤ t * y)
-/
#guard_msgs in
#check Obelisk.Volume.ratio_cut_domains

/--
info: 'Obelisk.Volume.hemisphere_squared_slice' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Volume.hemisphere_squared_slice

/--
info: Obelisk.Volume.hemisphere_squared_slice (D q : Rat) (h0 : 0 ≤ D) (h1 : D ≤ 1) :
  0 ≤ Obelisk.Volume.annulus D 1 ∧ (0 ≤ q ∧ q + D ^ 2 ≤ 1 ↔ 0 ≤ q ∧ q ≤ Obelisk.Volume.annulus D 1)
-/
#guard_msgs in
#check Obelisk.Volume.hemisphere_squared_slice

/--
info: 'Obelisk.Volume.departure_fibre' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Volume.departure_fibre

/--
info: Obelisk.Volume.departure_fibre {Θ : Type} (p : Obelisk.Pt Rat Θ) (d : Rat) :
  Obelisk.IsCell p ∧ Obelisk.departure p = d ↔ 0 ≤ d ∧ d < p.r ∧ p.r ≤ 1 ∧ p.h = 1 + d - p.r
-/
#guard_msgs in
#check Obelisk.Volume.departure_fibre

/--
info: def Obelisk.Volume.archimedesRadiusSq : Rat → Rat → Rat :=
fun (D q : Rat) => q - D ^ 2
-/
#guard_msgs in
#print Obelisk.Volume.archimedesRadiusSq

/--
info: def Obelisk.Volume.archimedesInverseSq : Rat → Rat → Rat :=
fun (D w : Rat) => w + D ^ 2
-/
#guard_msgs in
#print Obelisk.Volume.archimedesInverseSq

/--
info: 'Obelisk.Volume.archimedes_slice_equivalence' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Volume.archimedes_slice_equivalence

/--
info: Obelisk.Volume.archimedes_slice_equivalence (D q w : Rat) :
  (D ^ 2 ≤ q ∧ q ≤ 1 ↔ 0 ≤ Obelisk.Volume.archimedesRadiusSq D q ∧ Obelisk.Volume.archimedesRadiusSq D q + D ^ 2 ≤ 1) ∧
    Obelisk.Volume.archimedesInverseSq D (Obelisk.Volume.archimedesRadiusSq D q) = q ∧
      Obelisk.Volume.archimedesRadiusSq D (Obelisk.Volume.archimedesInverseSq D w) = w
-/
#guard_msgs in
#check Obelisk.Volume.archimedes_slice_equivalence

/--
info: 'Obelisk.Volume.cell_iff_archimedes_disk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Volume.cell_iff_archimedes_disk

/--
info: Obelisk.Volume.cell_iff_archimedes_disk {Θ : Type} (θ : Θ) (D r : Rat) (hr : 0 ≤ r) :
  Obelisk.IsCell { r := r, θ := θ, h := 1 - D } ↔
    0 < D ∧
      D ≤ 1 ∧ 0 ≤ Obelisk.Volume.archimedesRadiusSq D (r ^ 2) ∧ Obelisk.Volume.archimedesRadiusSq D (r ^ 2) + D ^ 2 ≤ 1
-/
#guard_msgs in
#check Obelisk.Volume.cell_iff_archimedes_disk

/--
info: 'Obelisk.Volume.archimedes_area_increment' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Volume.archimedes_area_increment

/--
info: Obelisk.Volume.archimedes_area_increment (D a b : Rat) :
  Obelisk.Volume.archimedesRadiusSq D (b ^ 2) - Obelisk.Volume.archimedesRadiusSq D (a ^ 2) = Obelisk.Volume.annulus a b
-/
#guard_msgs in
#check Obelisk.Volume.archimedes_area_increment

/--
info: def Obelisk.Volume.exteriorHeightMass : Rat → Rat :=
fun (h : Rat) => h ^ 2 - h ^ 3 / 3
-/
#guard_msgs in
#print Obelisk.Volume.exteriorHeightMass

/--
info: def Obelisk.Volume.exteriorHeightMoment : Rat → Rat :=
fun (h : Rat) => 2 * h ^ 3 / 3 - h ^ 4 / 4
-/
#guard_msgs in
#print Obelisk.Volume.exteriorHeightMoment

/--
info: 'Obelisk.Volume.exterior_height_primitives' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Volume.exterior_height_primitives

/--
info: Obelisk.Volume.exterior_height_primitives (h s : Rat) :
  Obelisk.Volume.exteriorHeightMass (h + s) - Obelisk.Volume.exteriorHeightMass h =
      s * (Obelisk.Volume.annulus (1 - h) 1 + s * (1 - h) - s ^ 2 / 3) ∧
    Obelisk.Volume.exteriorHeightMoment (h + s) - Obelisk.Volume.exteriorHeightMoment h =
      s * (h * Obelisk.Volume.annulus (1 - h) 1 + s * (2 * h - 3 * h ^ 2 / 2) + s ^ 2 * (2 / 3 - h) - s ^ 3 / 4)
-/
#guard_msgs in
#check Obelisk.Volume.exterior_height_primitives

/--
info: 'Obelisk.Volume.exterior_height_centroid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Volume.exterior_height_centroid

/--
info: Obelisk.Volume.exterior_height_centroid :
  Obelisk.Volume.exteriorHeightMass 1 - Obelisk.Volume.exteriorHeightMass 0 = 2 / 3 ∧
    Obelisk.Volume.exteriorHeightMoment 1 - Obelisk.Volume.exteriorHeightMoment 0 = 5 / 12 ∧
      (Obelisk.Volume.exteriorHeightMoment 1 - Obelisk.Volume.exteriorHeightMoment 0) /
          (Obelisk.Volume.exteriorHeightMass 1 - Obelisk.Volume.exteriorHeightMass 0) =
        5 / 8
-/
#guard_msgs in
#check Obelisk.Volume.exterior_height_centroid

/--
info: 'Obelisk.Volume.cone_exterior_cylinder_volumes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Volume.cone_exterior_cylinder_volumes

/--
info: Obelisk.Volume.cone_exterior_cylinder_volumes :
  Obelisk.Volume.interiorMass 1 1 = 1 / 6 ∧
    Obelisk.Volume.exteriorMass 1 1 = 2 * Obelisk.Volume.interiorMass 1 1 ∧
      Obelisk.Volume.affineIntegral 0 1 0 1 = 3 * Obelisk.Volume.interiorMass 1 1 ∧
        Obelisk.Volume.interiorMass 1 1 + Obelisk.Volume.exteriorMass 1 1 = Obelisk.Volume.affineIntegral 0 1 0 1
-/
#guard_msgs in
#check Obelisk.Volume.cone_exterior_cylinder_volumes

/-! ## `Obelisk/Readings/InteriorGradients.lean` -/

/--
info: def Obelisk.InteriorGradient.jet : Rat → List Rat → Rat × Rat :=
fun (r : Rat) (x : List Rat) => List.brecOn x (Obelisk.InteriorGradient.jet._f r)
-/
#guard_msgs in
#print Obelisk.InteriorGradient.jet

/--
info: def Obelisk.InteriorGradient.perturbation : Rat → List Rat :=
fun (h : Rat) =>
  have D := 1 - h;
  [-h * D ^ 6 / 4, 0, 3 * h * D ^ 4 / 2, 0, -9 * h * D ^ 2 / 4, 0, h]
-/
#guard_msgs in
#print Obelisk.InteriorGradient.perturbation

/--
info: def Obelisk.InteriorGradient.density : Rat → Rat → Rat → Rat :=
fun (e r h : Rat) =>
  if r < 1 - h then 1 + e * (Obelisk.InteriorGradient.jet r (Obelisk.InteriorGradient.perturbation h)).fst else 1
-/
#guard_msgs in
#print Obelisk.InteriorGradient.density

/--
info: 'Obelisk.InteriorGradient.interior_jet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.InteriorGradient.interior_jet

/--
info: Obelisk.InteriorGradient.interior_jet (r h : Rat) :
  have D := 1 - h;
  Obelisk.InteriorGradient.jet r (Obelisk.InteriorGradient.perturbation h) =
    (h * (D ^ 2 - r ^ 2) ^ 2 * (r ^ 2 - D ^ 2 / 4), 3 * h * r * (D ^ 2 - r ^ 2) * (D ^ 2 - 2 * r ^ 2))
-/
#guard_msgs in
#check Obelisk.InteriorGradient.interior_jet

/--
info: def Obelisk.InteriorGradient.slicePrimitive : Rat → List Rat :=
fun (h : Rat) =>
  have D := 1 - h;
  [0, 0, -h * D ^ 6 / 8, 0, 3 * h * D ^ 4 / 8, 0, -3 * h * D ^ 2 / 8, 0, h / 8]
-/
#guard_msgs in
#print Obelisk.InteriorGradient.slicePrimitive

/--
info: 'Obelisk.InteriorGradient.zero_slice_change' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.InteriorGradient.zero_slice_change

/--
info: Obelisk.InteriorGradient.zero_slice_change (h r : Rat) :
  (Obelisk.InteriorGradient.jet r (Obelisk.InteriorGradient.slicePrimitive h)).snd =
      r * (Obelisk.InteriorGradient.jet r (Obelisk.InteriorGradient.perturbation h)).fst ∧
    (Obelisk.InteriorGradient.jet (1 - h) (Obelisk.InteriorGradient.slicePrimitive h)).fst -
        (Obelisk.InteriorGradient.jet 0 (Obelisk.InteriorGradient.slicePrimitive h)).fst =
      0
-/
#guard_msgs in
#check Obelisk.InteriorGradient.zero_slice_change

/--
info: 'Obelisk.InteriorGradient.exterior_and_base_agree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.InteriorGradient.exterior_and_base_agree

/--
info: Obelisk.InteriorGradient.exterior_and_base_agree (e r h : Rat) :
  (1 - h ≤ r → Obelisk.InteriorGradient.density e r h = 1) ∧ Obelisk.InteriorGradient.density e r 0 = 1
-/
#guard_msgs in
#check Obelisk.InteriorGradient.exterior_and_base_agree

/--
info: 'Obelisk.InteriorGradient.interface_jet_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.InteriorGradient.interface_jet_zero

/--
info: Obelisk.InteriorGradient.interface_jet_zero (h : Rat) :
  Obelisk.InteriorGradient.jet (1 - h) (Obelisk.InteriorGradient.perturbation h) = (0, 0)
-/
#guard_msgs in
#check Obelisk.InteriorGradient.interface_jet_zero

/--
info: 'Obelisk.InteriorGradient.interface_directional_contact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.InteriorGradient.interface_directional_contact

/--
info: Obelisk.InteriorGradient.interface_directional_contact (h dr dh t : Rat) :
  (Obelisk.InteriorGradient.jet (1 - h + t * dr) (Obelisk.InteriorGradient.perturbation (h + t * dh))).fst =
    t ^ 2 *
      ((h + t * dh) * (dr + dh) ^ 2 * (2 * (1 - h) + t * (dr - dh)) ^ 2 *
        ((1 - h + t * dr) ^ 2 - (1 - h - t * dh) ^ 2 / 4))
-/
#guard_msgs in
#check Obelisk.InteriorGradient.interface_directional_contact

/--
info: 'Obelisk.InteriorGradient.density_positive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.InteriorGradient.density_positive

/--
info: Obelisk.InteriorGradient.density_positive (e r h : Rat) (hr : 0 ≤ r) (hh : 0 ≤ h) (hh1 : h ≤ 1) (lo : -1 < e)
  (hi : e < 1) : 0 < Obelisk.InteriorGradient.density e r h
-/
#guard_msgs in
#check Obelisk.InteriorGradient.density_positive

/--
info: 'Obelisk.InteriorGradient.opposite_gradients' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.InteriorGradient.opposite_gradients

/--
info: Obelisk.InteriorGradient.opposite_gradients :
  have r := 1 / 5;
  have h := 2 / 5;
  r < 1 - h ∧
    1 / 2 * (Obelisk.InteriorGradient.jet r (Obelisk.InteriorGradient.perturbation h)).snd = 168 / 15625 ∧
      -1 / 2 * (Obelisk.InteriorGradient.jet r (Obelisk.InteriorGradient.perturbation h)).snd = -168 / 15625
-/
#guard_msgs in
#check Obelisk.InteriorGradient.opposite_gradients

/--
info: 'Obelisk.InteriorGradient.exterior_cannot_determine_gradient_sign' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.InteriorGradient.exterior_cannot_determine_gradient_sign

/--
info: Obelisk.InteriorGradient.exterior_cannot_determine_gradient_sign :
  ¬∃ (decode : ({ p : Obelisk.Pt Rat Unit // Obelisk.IsCell p } → Rat) → Bool),
      ∀ (e : Rat),
        -1 < e →
          e < 1 →
            ((decode fun (p : { p : Obelisk.Pt Rat Unit // Obelisk.IsCell p }) =>
                  Obelisk.InteriorGradient.density e p.val.r p.val.h) =
                true ↔
              0 < e * (Obelisk.InteriorGradient.jet (1 / 5) (Obelisk.InteriorGradient.perturbation (2 / 5))).snd)
-/
#guard_msgs in
#check Obelisk.InteriorGradient.exterior_cannot_determine_gradient_sign

/-! ## `Obelisk/Readings/ArchimedesChart.lean` -/

/--
info: def Obelisk.ArchimedesChart.chartSq : Rat → Rat → Rat :=
fun (x y : Rat) => y ^ 2 - x ^ 2
-/
#guard_msgs in
#print Obelisk.ArchimedesChart.chartSq

/--
info: 'Obelisk.ArchimedesChart.chart_distance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.ArchimedesChart.chart_distance

/--
info: Obelisk.ArchimedesChart.chart_distance (x y : Rat) : Obelisk.ArchimedesChart.chartSq x y + x ^ 2 = y ^ 2
-/
#guard_msgs in
#check Obelisk.ArchimedesChart.chart_distance

/--
info: 'Obelisk.ArchimedesChart.chart_setpoints' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.ArchimedesChart.chart_setpoints

/--
info: Obelisk.ArchimedesChart.chart_setpoints (x y : Rat) :
  Obelisk.ArchimedesChart.chartSq x x = 0 ∧ Obelisk.ArchimedesChart.chartSq y y = 0
-/
#guard_msgs in
#check Obelisk.ArchimedesChart.chart_setpoints

/--
info: 'Obelisk.ArchimedesChart.chart_in_half_ball' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.ArchimedesChart.chart_in_half_ball

/--
info: Obelisk.ArchimedesChart.chart_in_half_ball (x y : Rat) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
  0 ≤ Obelisk.ArchimedesChart.chartSq x y ∧ Obelisk.ArchimedesChart.chartSq x y + x ^ 2 ≤ 1
-/
#guard_msgs in
#check Obelisk.ArchimedesChart.chart_in_half_ball

/--
info: 'Obelisk.ArchimedesChart.shell_slice_hatbox' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.ArchimedesChart.shell_slice_hatbox

/--
info: Obelisk.ArchimedesChart.shell_slice_hatbox (z y₁ y₂ : Rat) :
  Obelisk.ArchimedesChart.chartSq z y₂ - Obelisk.ArchimedesChart.chartSq z y₁ = y₂ ^ 2 - y₁ ^ 2
-/
#guard_msgs in
#check Obelisk.ArchimedesChart.shell_slice_hatbox

/--
info: 'Obelisk.ArchimedesChart.slice_ball_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.ArchimedesChart.slice_ball_unique

/--
info: Obelisk.ArchimedesChart.slice_ball_unique (c R2 : Rat) :
  (∀ (x : Rat), 0 < x → x ≤ 1 → R2 - (x - c) ^ 2 = 1 - x ^ 2) ↔ c = 0 ∧ R2 = 1
-/
#guard_msgs in
#check Obelisk.ArchimedesChart.slice_ball_unique

/--
info: 'Obelisk.ArchimedesChart.slope_slices_round' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.ArchimedesChart.slope_slices_round

/--
info: Obelisk.ArchimedesChart.slope_slices_round (m c R2 : Rat) :
  (∀ (x : Rat), 0 < x → x ≤ 1 → m ^ 2 * (1 - x ^ 2) = R2 - c * x ^ 2) ↔ R2 = m ^ 2 ∧ c = m ^ 2
-/
#guard_msgs in
#check Obelisk.ArchimedesChart.slope_slices_round

/--
info: 'Obelisk.ArchimedesChart.euclidean_round_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.ArchimedesChart.euclidean_round_iff

/--
info: Obelisk.ArchimedesChart.euclidean_round_iff (m : Rat) (hm : 0 < m) :
  (∀ (x : Rat), 0 < x → x ≤ 1 → m ^ 2 * (1 - x ^ 2) = m ^ 2 - x ^ 2) ↔ m = 1
-/
#guard_msgs in
#check Obelisk.ArchimedesChart.euclidean_round_iff

/--
info: 'Obelisk.ArchimedesChart.metric_equal_arms_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.ArchimedesChart.metric_equal_arms_iff

/--
info: Obelisk.ArchimedesChart.metric_equal_arms_iff (m c d : Rat) (hd : d ≠ 0) : (m * d) ^ 2 = c * d ^ 2 ↔ m ^ 2 = c
-/
#guard_msgs in
#check Obelisk.ArchimedesChart.metric_equal_arms_iff

/--
info: def Obelisk.ArchimedesChart.blockDet : Rat → Rat → Rat → Rat :=
fun (t a b : Rat) => (t + a) / 2 * ((t - a) / 2) - (b / 2) ^ 2
-/
#guard_msgs in
#print Obelisk.ArchimedesChart.blockDet

/--
info: 'Obelisk.ArchimedesChart.block_det_mirror_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.ArchimedesChart.block_det_mirror_odd

/--
info: Obelisk.ArchimedesChart.block_det_mirror_odd (x y co si : Rat) (unit : co ^ 2 + si ^ 2 = 1) :
  Obelisk.ArchimedesChart.blockDet x (y * co) (y * si) = (x ^ 2 - y ^ 2) / 4 ∧
    Obelisk.ArchimedesChart.blockDet y (x * co) (x * si) = (y ^ 2 - x ^ 2) / 4 ∧
      Obelisk.ArchimedesChart.blockDet y (x * co) (x * si) = -Obelisk.ArchimedesChart.blockDet x (y * co) (y * si)
-/
#guard_msgs in
#check Obelisk.ArchimedesChart.block_det_mirror_odd

/--
info: 'Obelisk.ArchimedesChart.coherence_eq_partner_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.ArchimedesChart.coherence_eq_partner_det

/--
info: Obelisk.ArchimedesChart.coherence_eq_partner_det (x y u w co si : Rat) (unit : co ^ 2 + si ^ 2 = 1)
  (chart : u ^ 2 + w ^ 2 + x ^ 2 = y ^ 2) : (u ^ 2 + w ^ 2) / 4 = Obelisk.ArchimedesChart.blockDet y (x * co) (x * si)
-/
#guard_msgs in
#check Obelisk.ArchimedesChart.coherence_eq_partner_det

/--
info: 'Obelisk.ArchimedesChart.offdiag_eq_gap_product' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.ArchimedesChart.offdiag_eq_gap_product

/--
info: Obelisk.ArchimedesChart.offdiag_eq_gap_product (μ ν b₁ b₂ l₁ l₂ : Rat) (sum : l₁ + l₂ = μ + ν)
  (prod : l₁ * l₂ = μ * ν - (b₁ ^ 2 + b₂ ^ 2)) : b₁ ^ 2 + b₂ ^ 2 = (l₁ - μ) * (μ - l₂)
-/
#guard_msgs in
#check Obelisk.ArchimedesChart.offdiag_eq_gap_product

/--
info: 'Obelisk.ArchimedesChart.partner_eigenvalues_are_gaps' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.ArchimedesChart.partner_eigenvalues_are_gaps

/--
info: Obelisk.ArchimedesChart.partner_eigenvalues_are_gaps (x y co si : Rat) (unit : co ^ 2 + si ^ 2 = 1) :
  have l₁ := (1 + y) / 2;
  have l₂ := (1 - y) / 2;
  have μ := (1 + x) / 2;
  have charPoly := fun (e : Rat) => ((y + x * co) / 2 - e) * ((y - x * co) / 2 - e) - (x * si / 2) ^ 2;
  charPoly (l₁ - μ) = 0 ∧ charPoly (μ - l₂) = 0
-/
#guard_msgs in
#check Obelisk.ArchimedesChart.partner_eigenvalues_are_gaps

/--
info: 'Obelisk.ArchimedesChart.cell_iff_upper_gt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.ArchimedesChart.cell_iff_upper_gt

/--
info: Obelisk.ArchimedesChart.cell_iff_upper_gt (x y : Rat) :
  0 < x ∧ x ≤ y ∧ y ≤ 1 ↔ ((1 + y) / 2 + (1 - y) / 2) / 2 < (1 + x) / 2 ∧ (1 + x) / 2 ≤ (1 + y) / 2 ∧ 0 ≤ (1 - y) / 2
-/
#guard_msgs in
#check Obelisk.ArchimedesChart.cell_iff_upper_gt

/--
info: def Obelisk.ArchimedesChart.cellBox : Rat → Rat → Rat → Rat → Rat :=
fun (x₁ x₂ y₁ y₂ : Rat) => (x₂ - x₁) * (y₂ ^ 2 - y₁ ^ 2) / 2
-/
#guard_msgs in
#print Obelisk.ArchimedesChart.cellBox

/--
info: 'Obelisk.ArchimedesChart.cellBox_additive_in_m' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.ArchimedesChart.cellBox_additive_in_m

/--
info: Obelisk.ArchimedesChart.cellBox_additive_in_m (x₁ x₂ x₃ y₁ y₂ : Rat) :
  Obelisk.ArchimedesChart.cellBox x₁ x₃ y₁ y₂ =
    Obelisk.ArchimedesChart.cellBox x₁ x₂ y₁ y₂ + Obelisk.ArchimedesChart.cellBox x₂ x₃ y₁ y₂
-/
#guard_msgs in
#check Obelisk.ArchimedesChart.cellBox_additive_in_m

/--
info: 'Obelisk.ArchimedesChart.cellBox_translation_invariant_in_m' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.ArchimedesChart.cellBox_translation_invariant_in_m

/--
info: Obelisk.ArchimedesChart.cellBox_translation_invariant_in_m (x₁ x₂ y₁ y₂ t : Rat) :
  Obelisk.ArchimedesChart.cellBox (x₁ + t) (x₂ + t) y₁ y₂ = Obelisk.ArchimedesChart.cellBox x₁ x₂ y₁ y₂
-/
#guard_msgs in
#check Obelisk.ArchimedesChart.cellBox_translation_invariant_in_m

/--
info: 'Obelisk.ArchimedesChart.flat_is_quadrant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.ArchimedesChart.flat_is_quadrant

/--
info: Obelisk.ArchimedesChart.flat_is_quadrant (j m : Rat) : 0 < m ∧ m ≤ j ↔ 0 ≤ j - m ∧ j - m < j + m
-/
#guard_msgs in
#check Obelisk.ArchimedesChart.flat_is_quadrant

/--
info: 'Obelisk.ArchimedesChart.interval_isometry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.ArchimedesChart.interval_isometry

/--
info: Obelisk.ArchimedesChart.interval_isometry (g : Rat → Rat) (a b : Rat) (hab : a < b)
  (iso : ∀ (p q : Rat), a ≤ p → p ≤ b → a ≤ q → q ≤ b → (g p - g q) ^ 2 = (p - q) ^ 2) :
  (∀ (q : Rat), a ≤ q → q ≤ b → g q = g a + (q - a)) ∨ ∀ (q : Rat), a ≤ q → q ≤ b → g q = g a - (q - a)
-/
#guard_msgs in
#check Obelisk.ArchimedesChart.interval_isometry

/-! ## `Obelisk/Readings/BandIdentity.lean` -/

/--
info: 'Obelisk.coherent_strip_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.coherent_strip_swap

/--
info: Obelisk.coherent_strip_swap {K : Type} [Lean.Grind.CommRing K] (l m r : K) : l + m + (m + r) = l + m + r + m
-/
#guard_msgs in
#check Obelisk.coherent_strip_swap

/--
info: 'Obelisk.strip_power_switch' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.strip_power_switch

/--
info: Obelisk.strip_power_switch {K : Type} [Lean.Grind.CommRing K] (l m r : K) :
  (l + m) ^ 2 + (m + r) ^ 2 - (l + m + r) ^ 2 - m ^ 2 = -2 * l * r
-/
#guard_msgs in
#check Obelisk.strip_power_switch

/--
info: 'Obelisk.switch_middle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.switch_middle

/--
info: Obelisk.switch_middle (q0 qL qM qR qLM qLR qMR qLMR : Rat) :
  qLM + qMR - qLMR - qM - (qL + qR - qLR - q0) = -(qLMR - qLM - qLR - qMR + qL + qM + qR - q0)
-/
#guard_msgs in
#check Obelisk.switch_middle

/--
info: 'Obelisk.remixed_bracket' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.remixed_bracket

/--
info: Obelisk.remixed_bracket {K : Type} [Lean.Grind.CommRing K] (x y u v a b c d g h : K) :
  g * (x * a + y * c) * (h * (u * b + v * d)) - g * (x * b + y * d) * (h * (u * a + v * c)) =
    g * h * (a * d - b * c) * (x * v - y * u)
-/
#guard_msgs in
#check Obelisk.remixed_bracket

/-! ## `Obelisk/Readings/BlochHalfBall.lean` -/

/--
info: def Obelisk.BlochHalfBall.BlochFor : {α Θ : Type} → [Lean.Grind.CommRing α] → Obelisk.Pt α Θ → α → α → α → Prop :=
fun {α Θ : Type} [Lean.Grind.CommRing α] (p : Obelisk.Pt α Θ) (nx ny nz : α) =>
  (nz = 1 - p.h ∨ nz = -(1 - p.h)) ∧ nx ^ 2 + ny ^ 2 + nz ^ 2 = p.r ^ 2
-/
#guard_msgs in
#print Obelisk.BlochHalfBall.BlochFor

/--
info: 'Obelisk.BlochHalfBall.transverseSq_eq_departure_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.BlochHalfBall.transverseSq_eq_departure_mul

/--
info: Obelisk.BlochHalfBall.transverseSq_eq_departure_mul {α Θ : Type} [Lean.Grind.CommRing α] (p : Obelisk.Pt α Θ)
  (nx ny nz : α) (hb : Obelisk.BlochHalfBall.BlochFor p nx ny nz) :
  nx ^ 2 + ny ^ 2 = Obelisk.departure p * (p.r + (1 - p.h))
-/
#guard_msgs in
#check Obelisk.BlochHalfBall.transverseSq_eq_departure_mul

/--
info: 'Obelisk.BlochHalfBall.setpoints_carry_diagonal_states' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.BlochHalfBall.setpoints_carry_diagonal_states

/--
info: Obelisk.BlochHalfBall.setpoints_carry_diagonal_states {α Θ : Type} [Lean.Grind.CommRing α] (p : Obelisk.Pt α Θ)
  (nx ny nz : α) (hb : Obelisk.BlochHalfBall.BlochFor p nx ny nz) :
  Obelisk.BlochHalfBall.BlochFor (Obelisk.radialSetpoint p) 0 0 nz ∧
    Obelisk.BlochHalfBall.BlochFor (Obelisk.verticalSetpoint p) 0 0 p.r
-/
#guard_msgs in
#check Obelisk.BlochHalfBall.setpoints_carry_diagonal_states

/--
info: 'Obelisk.BlochHalfBall.contract_scales_bloch' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.BlochHalfBall.contract_scales_bloch

/--
info: Obelisk.BlochHalfBall.contract_scales_bloch {α Θ : Type} [Lean.Grind.CommRing α] (c : α) (p : Obelisk.Pt α Θ)
  (nx ny nz : α) (hb : Obelisk.BlochHalfBall.BlochFor p nx ny nz) :
  Obelisk.BlochHalfBall.BlochFor (Obelisk.contract c p) (c * nx) (c * ny) (c * nz)
-/
#guard_msgs in
#check Obelisk.BlochHalfBall.contract_scales_bloch

/--
info: 'Obelisk.BlochHalfBall.coherence_zero_iff_interface' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.BlochHalfBall.coherence_zero_iff_interface

/--
info: Obelisk.BlochHalfBall.coherence_zero_iff_interface {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p : Obelisk.Pt α Θ) (hp : Obelisk.IsCell p)
  (nx ny nz : α) (hb : Obelisk.BlochHalfBall.BlochFor p nx ny nz) : nx ^ 2 + ny ^ 2 = 0 ↔ Obelisk.OnLateralInterface p
-/
#guard_msgs in
#check Obelisk.BlochHalfBall.coherence_zero_iff_interface

/--
info: 'Obelisk.BlochHalfBall.cell_iff_in_ball_off_equator' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.BlochHalfBall.cell_iff_in_ball_off_equator

/--
info: Obelisk.BlochHalfBall.cell_iff_in_ball_off_equator {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (p : Obelisk.Pt α Θ) (hr : 0 ≤ p.r)
  (hh : p.h ≤ 1) (nx ny nz : α) (hb : Obelisk.BlochHalfBall.BlochFor p nx ny nz) :
  Obelisk.IsCell p ↔ nz ≠ 0 ∧ nx ^ 2 + ny ^ 2 + nz ^ 2 ≤ 1
-/
#guard_msgs in
#check Obelisk.BlochHalfBall.cell_iff_in_ball_off_equator

/--
info: 'Obelisk.BlochHalfBall.blochFor_sampleCell' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.BlochHalfBall.blochFor_sampleCell

/--
info: Obelisk.BlochHalfBall.blochFor_sampleCell :
  Obelisk.BlochHalfBall.BlochFor Obelisk.sampleCell (1 / 2) (1 / 4) (1 / 2) ∧ Obelisk.IsCell Obelisk.sampleCell
-/
#guard_msgs in
#check Obelisk.BlochHalfBall.blochFor_sampleCell

/-! ## `Obelisk/Readings/Ceiling.lean` -/

/--
info: def Obelisk.Ceiling.Sys.run : {S U O : Type} → Obelisk.Ceiling.Sys S U O → S → List U → S :=
fun {S U O : Type} (σ : Obelisk.Ceiling.Sys S U O) (x : S) (x_1 : List U) =>
  List.brecOn (motive := fun (x : List U) => S → S) x_1 (Obelisk.Ceiling.Sys.run._f σ) x
-/
#guard_msgs in
#print Obelisk.Ceiling.Sys.run

/--
info: 'Obelisk.Ceiling.intertwined_readings' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Obelisk.Ceiling.intertwined_readings

/--
info: Obelisk.Ceiling.intertwined_readings {S S' U O : Type} (σ : Obelisk.Ceiling.Sys S U O) (τ : Obelisk.Ceiling.Sys S' U O)
  (T : S → S') (hstep : ∀ (x : S), T (σ.step x) = τ.step (T x)) (hinj : ∀ (u : U), T (σ.inj u) = τ.inj u)
  (hadd : ∀ (x y : S), T (σ.add x y) = τ.add (T x) (T y)) (hread : ∀ (x : S), τ.read (T x) = σ.read x) (us : List U)
  (x : S) : τ.read (τ.run (T x) us) = σ.read (σ.run x us)
-/
#guard_msgs in
#check Obelisk.Ceiling.intertwined_readings

/--
info: 'Obelisk.Ceiling.intertwined_transcripts' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Obelisk.Ceiling.intertwined_transcripts

/--
info: Obelisk.Ceiling.intertwined_transcripts {S S' U O : Type} (σ : Obelisk.Ceiling.Sys S U O)
  (τ : Obelisk.Ceiling.Sys S' U O) (T : S → S') (hstep : ∀ (x : S), T (σ.step x) = τ.step (T x))
  (hinj : ∀ (u : U), T (σ.inj u) = τ.inj u) (hadd : ∀ (x y : S), T (σ.add x y) = τ.add (T x) (T y))
  (hread : ∀ (x : S), τ.read (T x) = σ.read x) (x : S) (us : List U) (k : Nat) :
  τ.read (τ.run (T x) (List.take k us)) = σ.read (σ.run x (List.take k us))
-/
#guard_msgs in
#check Obelisk.Ceiling.intertwined_transcripts

/--
info: 'Obelisk.Ceiling.two_node_chain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Ceiling.two_node_chain

/--
info: Obelisk.Ceiling.two_node_chain (a0 a1 lam s : Rat) :
  have D := a0 + a1;
  have M0 := a0 * D;
  have M1 := a1 * D;
  have C := lam * a0 * a1;
  have kappa := a0 * D * D;
  have det := (s * M0 + C) * (s * M1 + C) - C * C;
  (s * M1 + C) * (s * (s + lam)) * kappa = (a0 * (s + lam) + a1 * s) * det
-/
#guard_msgs in
#check Obelisk.Ceiling.two_node_chain

/--
info: 'Obelisk.Ceiling.two_node_chain_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Ceiling.two_node_chain_pos

/--
info: Obelisk.Ceiling.two_node_chain_pos (a0 a1 lam : Rat) (h0 : 0 < a0) (h1 : 0 < a1) (hl : 0 < lam) :
  0 < a0 * (a0 + a1) ∧ 0 < a1 * (a0 + a1) ∧ 0 < lam * a0 * a1
-/
#guard_msgs in
#check Obelisk.Ceiling.two_node_chain_pos

/-! ## `Obelisk/Readings/FoldKernel.lean` -/

/--
info: def Obelisk.foldNext : {n : Nat} → Fin (n + 1) → Fin (n + 1) :=
fun {n : Nat} (i : Fin (n + 1)) => ⟨min ((↑i : Nat) + 1) n, ⋯⟩
-/
#guard_msgs in
#print Obelisk.foldNext

/--
info: def Obelisk.foldPrev : {n : Nat} → Fin (n + 1) → Fin (n + 1) :=
fun {n : Nat} (i : Fin (n + 1)) => ⟨(↑i : Nat) - 1, ⋯⟩
-/
#guard_msgs in
#print Obelisk.foldPrev

/--
info: def Obelisk.foldQ : {n : Nat} → Fin (n + 1) → Rat :=
fun {n : Nat} (i : Fin (n + 1)) => 1 / (2 * (↑(↑i : Nat) : Rat) + 1)
-/
#guard_msgs in
#print Obelisk.foldQ

/--
info: @[reducible] def Obelisk.FoldPattern : Nat → Type :=
fun (n : Nat) => Fin (n + 1) → Fin (n + 1) → Rat
-/
#guard_msgs in
#print Obelisk.FoldPattern

/--
info: def Obelisk.foldHeatRows : {n : Nat} → Obelisk.FoldPattern n → Fin (n + 1) → Fin (n + 1) → Rat × Rat :=
fun {n : Nat} (f : Obelisk.FoldPattern n) (i j : Fin (n + 1)) =>
  have a := f i j;
  have u := f (Obelisk.foldNext i) j - a;
  have d := f (Obelisk.foldPrev i) j - a;
  have v := f i (Obelisk.foldNext j) - a;
  have w := f i (Obelisk.foldPrev j) - a;
  if i = j then (2 * ((1 + Obelisk.foldQ i) * u + w), 2 * (u + (1 - Obelisk.foldQ j) * w))
  else
    ((1 + Obelisk.foldQ i) * u + (1 - Obelisk.foldQ i) * d + v + w,
      u + d + (1 + Obelisk.foldQ j) * v + (1 - Obelisk.foldQ j) * w)
-/
#guard_msgs in
#print Obelisk.foldHeatRows

/--
info: 'Obelisk.fold_hidden_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.fold_hidden_zero_iff

/--
info: Obelisk.fold_hidden_zero_iff (u v w : Rat) : u - (w * u + (1 - w) * v) = 0 ∧ v - (w * u + (1 - w) * v) = 0 ↔ u = v
-/
#guard_msgs in
#check Obelisk.fold_hidden_zero_iff

/--
info: def Obelisk.foldRowAction : {n : Nat} → Obelisk.FoldPattern n → Fin (n + 1) → Fin (n + 1) → Rat :=
fun {n : Nat} (f : Obelisk.FoldPattern n) (i j : Fin (n + 1)) =>
  Obelisk.foldQ i * (f (Obelisk.foldNext i) j - f (Obelisk.foldPrev i) j)
-/
#guard_msgs in
#print Obelisk.foldRowAction

/--
info: 'Obelisk.fold_kernel_reduction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.fold_kernel_reduction

/--
info: Obelisk.fold_kernel_reduction {n : Nat} (f : Obelisk.FoldPattern n) (symm : ∀ (i j : Fin (n + 1)), f i j = f j i) :
  (∀ (i j : Fin (n + 1)), j ≤ i → (Obelisk.foldHeatRows f i j).fst = (Obelisk.foldHeatRows f i j).snd) ↔
    (∀ (i j : Fin (n + 1)), Obelisk.foldRowAction f i j = Obelisk.foldRowAction f j i) ∧
      ∀ (i : Fin (n + 1)), f (Obelisk.foldNext i) i + f i (Obelisk.foldPrev i) = 2 * f i i
-/
#guard_msgs in
#check Obelisk.fold_kernel_reduction

/--
info: def Obelisk.foldBesselRow : {n : Nat} → (Fin (n + 1) → Rat) → Nat → Fin (n + 1) → Rat :=
fun {n : Nat} (g : Fin (n + 1) → Rat) (x : Nat) =>
  Nat.brecOn (motive := fun (x : Nat) => Fin (n + 1) → Rat) x (Obelisk.foldBesselRow._f g)
-/
#guard_msgs in
#print Obelisk.foldBesselRow

/--
info: 'Obelisk.fold_safe_bessel_rows' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.fold_safe_bessel_rows

/--
info: Obelisk.fold_safe_bessel_rows {n : Nat} (f : Obelisk.FoldPattern n) (symm : ∀ (i j : Fin (n + 1)), f i j = f j i)
  (safe : ∀ (i j : Fin (n + 1)), j ≤ i → (Obelisk.foldHeatRows f i j).fst = (Obelisk.foldHeatRows f i j).snd)
  (k : Nat) : k ≤ n + 1 → ∀ (j : Fin (n + 1)), Obelisk.foldBesselRow (f 0) k j = f ⟨min k n, ⋯⟩ j
-/
#guard_msgs in
#check Obelisk.fold_safe_bessel_rows

/--
info: def Obelisk.equalHalfFoldKernelConjecture : Prop :=
∀ (n : Nat),
  1 ≤ n →
    ∀ (f : Obelisk.FoldPattern n),
      (∀ (i j : Fin (n + 1)), f i j = f j i) →
        (∀ (i j : Fin (n + 1)), j ≤ i → (Obelisk.foldHeatRows f i j).fst = (Obelisk.foldHeatRows f i j).snd) →
          ∃ (c : Rat), ∀ (i j : Fin (n + 1)), f i j = c
-/
#guard_msgs in
#print Obelisk.equalHalfFoldKernelConjecture

/--
info: 'Obelisk.fold_conjecture_iff_first_row' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.fold_conjecture_iff_first_row

/--
info: Obelisk.fold_conjecture_iff_first_row :
  Obelisk.equalHalfFoldKernelConjecture ↔
    ∀ (n : Nat),
      1 ≤ n →
        ∀ (f : Obelisk.FoldPattern n),
          (∀ (i j : Fin (n + 1)), f i j = f j i) →
            (∀ (i j : Fin (n + 1)), Obelisk.foldRowAction f i j = Obelisk.foldRowAction f j i) →
              (∀ (i : Fin (n + 1)), f (Obelisk.foldNext i) i + f i (Obelisk.foldPrev i) = 2 * f i i) →
                ∃ (c : Rat), ∀ (j : Fin (n + 1)), f 0 j = c
-/
#guard_msgs in
#check Obelisk.fold_conjecture_iff_first_row

/-! ## `Obelisk/Readings/EqualHalfGrid.lean` -/

/--
info: def Obelisk.EqualHalfGrid.q : Nat → Rat :=
fun (i : Nat) => 1 / (2 * (↑i : Rat) + 1)
-/
#guard_msgs in
#print Obelisk.EqualHalfGrid.q

/--
info: 'Obelisk.EqualHalfGrid.q_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EqualHalfGrid.q_diff

/--
info: Obelisk.EqualHalfGrid.q_diff (i : Nat) :
  (Obelisk.EqualHalfGrid.q (i + 1) - Obelisk.EqualHalfGrid.q i) * ((2 * (↑i : Rat) + 1) * (2 * (↑i : Rat) + 3)) = -2
-/
#guard_msgs in
#check Obelisk.EqualHalfGrid.q_diff

/--
info: 'Obelisk.EqualHalfGrid.strict_slope' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EqualHalfGrid.strict_slope

/--
info: Obelisk.EqualHalfGrid.strict_slope {i j : Nat} (h : i < j) :
  Obelisk.EqualHalfGrid.q (i + 1) - Obelisk.EqualHalfGrid.q i <
    Obelisk.EqualHalfGrid.q (j + 1) - Obelisk.EqualHalfGrid.q j
-/
#guard_msgs in
#check Obelisk.EqualHalfGrid.strict_slope

/--
info: def Obelisk.EqualHalfGrid.atGrid : (n : Nat) → Nat → Fin (n + 1) :=
fun (n k : Nat) => ⟨min (k - 1) n, ⋯⟩
-/
#guard_msgs in
#print Obelisk.EqualHalfGrid.atGrid

/--
info: def Obelisk.EqualHalfGrid.g : {n : Nat} → Obelisk.FoldPattern n → Nat → Nat → Rat :=
fun {n : Nat} (f : Obelisk.FoldPattern n) (i j : Nat) =>
  f (Obelisk.EqualHalfGrid.atGrid n i) (Obelisk.EqualHalfGrid.atGrid n j)
-/
#guard_msgs in
#print Obelisk.EqualHalfGrid.g

/--
info: def Obelisk.EqualHalfGrid.w : Nat → Rat :=
fun (i : Nat) => Obelisk.EqualHalfGrid.q (i - 1)
-/
#guard_msgs in
#print Obelisk.EqualHalfGrid.w

/--
info: def Obelisk.EqualHalfGrid.t : Nat → Rat :=
fun (i : Nat) => Obelisk.EqualHalfGrid.w (i + 1) - Obelisk.EqualHalfGrid.w i
-/
#guard_msgs in
#print Obelisk.EqualHalfGrid.t

/--
info: def Obelisk.EqualHalfGrid.x : {n : Nat} → Obelisk.FoldPattern n → Nat → Nat → Rat :=
fun {n : Nat} (f : Obelisk.FoldPattern n) (i j : Nat) =>
  Obelisk.EqualHalfGrid.g f (i + 1) (j + 1) - Obelisk.EqualHalfGrid.g f i (j + 1) -
      Obelisk.EqualHalfGrid.g f (i + 1) j +
    Obelisk.EqualHalfGrid.g f i j
-/
#guard_msgs in
#print Obelisk.EqualHalfGrid.x

/--
info: def Obelisk.EqualHalfGrid.d : {n : Nat} → Obelisk.FoldPattern n → Nat → Rat :=
fun {n : Nat} (f : Obelisk.FoldPattern n) (i : Nat) =>
  Obelisk.EqualHalfGrid.g f i (i + 1) - Obelisk.EqualHalfGrid.g f i i
-/
#guard_msgs in
#print Obelisk.EqualHalfGrid.d

/--
info: 'Obelisk.EqualHalfGrid.atNext' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EqualHalfGrid.atNext

/--
info: Obelisk.EqualHalfGrid.atNext {n i : Nat} (hi : 1 ≤ i) (hb : i ≤ n + 1) :
  Obelisk.foldNext (Obelisk.EqualHalfGrid.atGrid n i) = Obelisk.EqualHalfGrid.atGrid n (i + 1)
-/
#guard_msgs in
#check Obelisk.EqualHalfGrid.atNext

/--
info: 'Obelisk.EqualHalfGrid.atPrev' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EqualHalfGrid.atPrev

/--
info: Obelisk.EqualHalfGrid.atPrev {n i : Nat} (hi : 1 ≤ i) (hb : i ≤ n + 1) :
  Obelisk.foldPrev (Obelisk.EqualHalfGrid.atGrid n i) = Obelisk.EqualHalfGrid.atGrid n (i - 1)
-/
#guard_msgs in
#check Obelisk.EqualHalfGrid.atPrev

/--
info: 'Obelisk.EqualHalfGrid.atQ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EqualHalfGrid.atQ

/--
info: Obelisk.EqualHalfGrid.atQ {n i : Nat} (hb : i ≤ n + 1) :
  Obelisk.foldQ (Obelisk.EqualHalfGrid.atGrid n i) = Obelisk.EqualHalfGrid.w i
-/
#guard_msgs in
#check Obelisk.EqualHalfGrid.atQ

/--
info: 'Obelisk.EqualHalfGrid.row' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EqualHalfGrid.row

/--
info: Obelisk.EqualHalfGrid.row {n : Nat} {f : Obelisk.FoldPattern n} (s : ∀ (i j : Fin (n + 1)), f i j = f j i)
  (c : ∀ (i j : Fin (n + 1)), Obelisk.foldRowAction f i j = Obelisk.foldRowAction f j i) {i j : Nat} (hil : 1 ≤ i)
  (hib : i ≤ n + 1) (hjl : 1 ≤ j) (hjb : j ≤ n + 1) :
  Obelisk.EqualHalfGrid.w i * (Obelisk.EqualHalfGrid.g f (i + 1) j - Obelisk.EqualHalfGrid.g f (i - 1) j) =
    Obelisk.EqualHalfGrid.w j * (Obelisk.EqualHalfGrid.g f i (j + 1) - Obelisk.EqualHalfGrid.g f i (j - 1))
-/
#guard_msgs in
#check Obelisk.EqualHalfGrid.row

/--
info: 'Obelisk.EqualHalfGrid.face' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EqualHalfGrid.face

/--
info: Obelisk.EqualHalfGrid.face {n : Nat} {f : Obelisk.FoldPattern n} (s : ∀ (i j : Fin (n + 1)), f i j = f j i)
  (c : ∀ (i j : Fin (n + 1)), Obelisk.foldRowAction f i j = Obelisk.foldRowAction f j i) {i j : Nat} (hil : 1 ≤ i)
  (hib : i ≤ n) (hjl : 1 ≤ j) (hjb : j ≤ n) :
  (Obelisk.EqualHalfGrid.t i - Obelisk.EqualHalfGrid.t j) * Obelisk.EqualHalfGrid.x f i j +
            Obelisk.EqualHalfGrid.w (i + 1) * Obelisk.EqualHalfGrid.x f (i + 1) j -
          Obelisk.EqualHalfGrid.w i * Obelisk.EqualHalfGrid.x f (i - 1) j -
        Obelisk.EqualHalfGrid.w (j + 1) * Obelisk.EqualHalfGrid.x f i (j + 1) +
      Obelisk.EqualHalfGrid.w j * Obelisk.EqualHalfGrid.x f i (j - 1) =
    0
-/
#guard_msgs in
#check Obelisk.EqualHalfGrid.face

/--
info: 'Obelisk.EqualHalfGrid.g_symm' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EqualHalfGrid.g_symm

/--
info: Obelisk.EqualHalfGrid.g_symm {n : Nat} {f : Obelisk.FoldPattern n} (s : ∀ (i j : Fin (n + 1)), f i j = f j i)
  (i j : Nat) : Obelisk.EqualHalfGrid.g f i j = Obelisk.EqualHalfGrid.g f j i
-/
#guard_msgs in
#check Obelisk.EqualHalfGrid.g_symm

/--
info: 'Obelisk.EqualHalfGrid.diag' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EqualHalfGrid.diag

/--
info: Obelisk.EqualHalfGrid.diag {n : Nat} {f : Obelisk.FoldPattern n}
  (e : ∀ (i : Fin (n + 1)), f (Obelisk.foldNext i) i + f i (Obelisk.foldPrev i) = 2 * f i i)
  (s : ∀ (i j : Fin (n + 1)), f i j = f j i) {i : Nat} (hil : 1 ≤ i) (hib : i ≤ n + 1) :
  Obelisk.EqualHalfGrid.g f i i - Obelisk.EqualHalfGrid.g f (i - 1) i = Obelisk.EqualHalfGrid.d f i
-/
#guard_msgs in
#check Obelisk.EqualHalfGrid.diag

/--
info: 'Obelisk.EqualHalfGrid.xdiag' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EqualHalfGrid.xdiag

/--
info: Obelisk.EqualHalfGrid.xdiag {n : Nat} {f : Obelisk.FoldPattern n}
  (e : ∀ (i : Fin (n + 1)), f (Obelisk.foldNext i) i + f i (Obelisk.foldPrev i) = 2 * f i i)
  (s : ∀ (i j : Fin (n + 1)), f i j = f j i) {i : Nat} (hib : i ≤ n) :
  Obelisk.EqualHalfGrid.x f i i = Obelisk.EqualHalfGrid.d f (i + 1) - Obelisk.EqualHalfGrid.d f i
-/
#guard_msgs in
#check Obelisk.EqualHalfGrid.xdiag

/--
info: 'Obelisk.EqualHalfGrid.adj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EqualHalfGrid.adj

/--
info: Obelisk.EqualHalfGrid.adj {n : Nat} {f : Obelisk.FoldPattern n}
  (e : ∀ (i : Fin (n + 1)), f (Obelisk.foldNext i) i + f i (Obelisk.foldPrev i) = 2 * f i i)
  (s : ∀ (i j : Fin (n + 1)), f i j = f j i)
  (c : ∀ (i j : Fin (n + 1)), Obelisk.foldRowAction f i j = Obelisk.foldRowAction f j i) {i : Nat} (hil : 1 ≤ i)
  (hib : i ≤ n) :
  Obelisk.EqualHalfGrid.w i * Obelisk.EqualHalfGrid.x f (i - 1) i +
      Obelisk.EqualHalfGrid.w (i + 1) * Obelisk.EqualHalfGrid.x f i (i + 1) =
    Obelisk.EqualHalfGrid.t i * (Obelisk.EqualHalfGrid.d f i + Obelisk.EqualHalfGrid.d f (i + 1))
-/
#guard_msgs in
#check Obelisk.EqualHalfGrid.adj

/--
info: def Obelisk.EqualHalfGrid.sum : Nat → (Nat → Rat) → Rat :=
fun (x : Nat) (x_1 : Nat → Rat) =>
  Nat.brecOn (motive := fun (x : Nat) => (Nat → Rat) → Rat) x Obelisk.EqualHalfGrid.sum._f x_1
-/
#guard_msgs in
#print Obelisk.EqualHalfGrid.sum

/--
info: 'Obelisk.EqualHalfGrid.sum_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EqualHalfGrid.sum_congr

/--
info: Obelisk.EqualHalfGrid.sum_congr {n : Nat} {a b : Nat → Rat} (h : ∀ (i : Nat), 1 ≤ i → i ≤ n → a i = b i) :
  Obelisk.EqualHalfGrid.sum n a = Obelisk.EqualHalfGrid.sum n b
-/
#guard_msgs in
#check Obelisk.EqualHalfGrid.sum_congr

/--
info: 'Obelisk.EqualHalfGrid.sum_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EqualHalfGrid.sum_zero

/--
info: Obelisk.EqualHalfGrid.sum_zero (n : Nat) : (Obelisk.EqualHalfGrid.sum n fun (x : Nat) => 0) = 0
-/
#guard_msgs in
#check Obelisk.EqualHalfGrid.sum_zero

/--
info: 'Obelisk.EqualHalfGrid.sum_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EqualHalfGrid.sum_add

/--
info: Obelisk.EqualHalfGrid.sum_add (n : Nat) (a b : Nat → Rat) :
  (Obelisk.EqualHalfGrid.sum n fun (i : Nat) => a i + b i) =
    Obelisk.EqualHalfGrid.sum n a + Obelisk.EqualHalfGrid.sum n b
-/
#guard_msgs in
#check Obelisk.EqualHalfGrid.sum_add

/--
info: 'Obelisk.EqualHalfGrid.sum_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EqualHalfGrid.sum_swap

/--
info: Obelisk.EqualHalfGrid.sum_swap (n m : Nat) (v : Nat → Nat → Rat) :
  (Obelisk.EqualHalfGrid.sum n fun (i : Nat) => Obelisk.EqualHalfGrid.sum m (v i)) =
    Obelisk.EqualHalfGrid.sum m fun (j : Nat) => Obelisk.EqualHalfGrid.sum n fun (i : Nat) => v i j
-/
#guard_msgs in
#check Obelisk.EqualHalfGrid.sum_swap

/--
info: 'Obelisk.EqualHalfGrid.telescope' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EqualHalfGrid.telescope

/--
info: Obelisk.EqualHalfGrid.telescope (n : Nat) (a : Nat → Rat) :
  (Obelisk.EqualHalfGrid.sum n fun (i : Nat) => a i - a (i - 1)) = a n - a 0
-/
#guard_msgs in
#check Obelisk.EqualHalfGrid.telescope

/--
info: 'Obelisk.EqualHalfGrid.skew' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EqualHalfGrid.skew

/--
info: Obelisk.EqualHalfGrid.skew (n : Nat) (a v : Nat → Rat) (h0 : v 0 = 0) (hn : v (n + 1) = 0) :
  (Obelisk.EqualHalfGrid.sum n fun (i : Nat) => v i * (a (i + 1) * v (i + 1) - a i * v (i - 1))) = 0
-/
#guard_msgs in
#check Obelisk.EqualHalfGrid.skew

/--
info: 'Obelisk.EqualHalfGrid.sum_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EqualHalfGrid.sum_neg

/--
info: Obelisk.EqualHalfGrid.sum_neg (n : Nat) (a : Nat → Rat) :
  (Obelisk.EqualHalfGrid.sum n fun (i : Nat) => -a i) = -Obelisk.EqualHalfGrid.sum n a
-/
#guard_msgs in
#check Obelisk.EqualHalfGrid.sum_neg

/--
info: 'Obelisk.EqualHalfGrid.sum_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EqualHalfGrid.sum_nonpos

/--
info: Obelisk.EqualHalfGrid.sum_nonpos {n : Nat} {a : Nat → Rat} (h : ∀ (i : Nat), 1 ≤ i → i ≤ n → a i ≤ 0) :
  Obelisk.EqualHalfGrid.sum n a ≤ 0
-/
#guard_msgs in
#check Obelisk.EqualHalfGrid.sum_nonpos

/--
info: 'Obelisk.EqualHalfGrid.sum_nonpos_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EqualHalfGrid.sum_nonpos_eq

/--
info: Obelisk.EqualHalfGrid.sum_nonpos_eq {n : Nat} {a : Nat → Rat} (h : ∀ (i : Nat), 1 ≤ i → i ≤ n → a i ≤ 0)
  (h0 : Obelisk.EqualHalfGrid.sum n a = 0) {i : Nat} (hil : 1 ≤ i) (hib : i ≤ n) : a i = 0
-/
#guard_msgs in
#check Obelisk.EqualHalfGrid.sum_nonpos_eq

/--
info: 'Obelisk.EqualHalfGrid.sum_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EqualHalfGrid.sum_single

/--
info: Obelisk.EqualHalfGrid.sum_single {n k : Nat} (a : Rat) (hk : 1 ≤ k) :
  (Obelisk.EqualHalfGrid.sum n fun (i : Nat) => if i = k then a else 0) = if k ≤ n then a else 0
-/
#guard_msgs in
#check Obelisk.EqualHalfGrid.sum_single

/--
info: def Obelisk.EqualHalfGrid.y : {n : Nat} → Obelisk.FoldPattern n → Nat → Nat → Rat :=
fun {n : Nat} (f : Obelisk.FoldPattern n) (i j : Nat) => if i < j then Obelisk.EqualHalfGrid.x f i j else 0
-/
#guard_msgs in
#print Obelisk.EqualHalfGrid.y

/--
info: 'Obelisk.EqualHalfGrid.x_halo' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EqualHalfGrid.x_halo

/--
info: Obelisk.EqualHalfGrid.x_halo {n : Nat} (f : Obelisk.FoldPattern n) (i j : Nat) (h : i = 0 ∨ n < i ∨ j = 0 ∨ n < j) :
  Obelisk.EqualHalfGrid.x f i j = 0
-/
#guard_msgs in
#check Obelisk.EqualHalfGrid.x_halo

/--
info: 'Obelisk.EqualHalfGrid.y_halo' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EqualHalfGrid.y_halo

/--
info: Obelisk.EqualHalfGrid.y_halo {n : Nat} (f : Obelisk.FoldPattern n) (i j : Nat) (h : i = 0 ∨ n < i ∨ j = 0 ∨ n < j) :
  Obelisk.EqualHalfGrid.y f i j = 0
-/
#guard_msgs in
#check Obelisk.EqualHalfGrid.y_halo

/--
info: def Obelisk.EqualHalfGrid.B : {n : Nat} → Obelisk.FoldPattern n → Nat → Rat :=
fun {n : Nat} (f : Obelisk.FoldPattern n) (i : Nat) =>
  Obelisk.EqualHalfGrid.w (i + 1) * Obelisk.EqualHalfGrid.y f i (i + 1)
-/
#guard_msgs in
#print Obelisk.EqualHalfGrid.B

/--
info: def Obelisk.EqualHalfGrid.E : {n : Nat} → Obelisk.FoldPattern n → Nat → Nat → Rat :=
fun {n : Nat} (f : Obelisk.FoldPattern n) (i j : Nat) =>
  (Obelisk.EqualHalfGrid.t i - Obelisk.EqualHalfGrid.t j) * Obelisk.EqualHalfGrid.y f i j *
    Obelisk.EqualHalfGrid.y f i j
-/
#guard_msgs in
#print Obelisk.EqualHalfGrid.E

/--
info: def Obelisk.EqualHalfGrid.Ai : {n : Nat} → Obelisk.FoldPattern n → Nat → Nat → Rat :=
fun {n : Nat} (f : Obelisk.FoldPattern n) (i j : Nat) =>
  Obelisk.EqualHalfGrid.y f i j *
    (Obelisk.EqualHalfGrid.w (i + 1) * Obelisk.EqualHalfGrid.y f (i + 1) j -
      Obelisk.EqualHalfGrid.w i * Obelisk.EqualHalfGrid.y f (i - 1) j)
-/
#guard_msgs in
#print Obelisk.EqualHalfGrid.Ai

/--
info: def Obelisk.EqualHalfGrid.Aj : {n : Nat} → Obelisk.FoldPattern n → Nat → Nat → Rat :=
fun {n : Nat} (f : Obelisk.FoldPattern n) (i j : Nat) =>
  Obelisk.EqualHalfGrid.y f i j *
    (Obelisk.EqualHalfGrid.w (j + 1) * Obelisk.EqualHalfGrid.y f i (j + 1) -
      Obelisk.EqualHalfGrid.w j * Obelisk.EqualHalfGrid.y f i (j - 1))
-/
#guard_msgs in
#print Obelisk.EqualHalfGrid.Aj

/--
info: def Obelisk.EqualHalfGrid.border : {n : Nat} → Obelisk.FoldPattern n → Nat → Rat :=
fun {n : Nat} (f : Obelisk.FoldPattern n) (i : Nat) =>
  Obelisk.EqualHalfGrid.B f i * (Obelisk.EqualHalfGrid.d f (i + 2) - Obelisk.EqualHalfGrid.d f i)
-/
#guard_msgs in
#print Obelisk.EqualHalfGrid.border

/--
info: 'Obelisk.EqualHalfGrid.local_energy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EqualHalfGrid.local_energy

/--
info: Obelisk.EqualHalfGrid.local_energy {n : Nat} {f : Obelisk.FoldPattern n}
  (e : ∀ (i : Fin (n + 1)), f (Obelisk.foldNext i) i + f i (Obelisk.foldPrev i) = 2 * f i i)
  (s : ∀ (i j : Fin (n + 1)), f i j = f j i)
  (c : ∀ (i j : Fin (n + 1)), Obelisk.foldRowAction f i j = Obelisk.foldRowAction f j i) {i j : Nat} (hil : 1 ≤ i)
  (hib : i ≤ n) (hjl : 1 ≤ j) (hjb : j ≤ n) :
  (Obelisk.EqualHalfGrid.E f i j + Obelisk.EqualHalfGrid.Ai f i j + -Obelisk.EqualHalfGrid.Aj f i j +
      if j = i + 1 then Obelisk.EqualHalfGrid.border f i else 0) =
    0
-/
#guard_msgs in
#check Obelisk.EqualHalfGrid.local_energy

/--
info: def Obelisk.EqualHalfGrid.rect : Nat → (Nat → Nat → Rat) → Rat :=
fun (n : Nat) (v : Nat → Nat → Rat) => Obelisk.EqualHalfGrid.sum n fun (i : Nat) => Obelisk.EqualHalfGrid.sum n (v i)
-/
#guard_msgs in
#print Obelisk.EqualHalfGrid.rect

/--
info: 'Obelisk.EqualHalfGrid.rect_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EqualHalfGrid.rect_add

/--
info: Obelisk.EqualHalfGrid.rect_add (n : Nat) (a b : Nat → Nat → Rat) :
  (Obelisk.EqualHalfGrid.rect n fun (i j : Nat) => a i j + b i j) =
    Obelisk.EqualHalfGrid.rect n a + Obelisk.EqualHalfGrid.rect n b
-/
#guard_msgs in
#check Obelisk.EqualHalfGrid.rect_add

/--
info: 'Obelisk.EqualHalfGrid.rect_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EqualHalfGrid.rect_neg

/--
info: Obelisk.EqualHalfGrid.rect_neg (n : Nat) (a : Nat → Nat → Rat) :
  (Obelisk.EqualHalfGrid.rect n fun (i j : Nat) => -a i j) = -Obelisk.EqualHalfGrid.rect n a
-/
#guard_msgs in
#check Obelisk.EqualHalfGrid.rect_neg

/--
info: 'Obelisk.EqualHalfGrid.rect_local' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EqualHalfGrid.rect_local

/--
info: Obelisk.EqualHalfGrid.rect_local {n : Nat} {f : Obelisk.FoldPattern n}
  (e : ∀ (i : Fin (n + 1)), f (Obelisk.foldNext i) i + f i (Obelisk.foldPrev i) = 2 * f i i)
  (s : ∀ (i j : Fin (n + 1)), f i j = f j i)
  (c : ∀ (i j : Fin (n + 1)), Obelisk.foldRowAction f i j = Obelisk.foldRowAction f j i) :
  Obelisk.EqualHalfGrid.rect n (Obelisk.EqualHalfGrid.E f) +
      Obelisk.EqualHalfGrid.sum n (Obelisk.EqualHalfGrid.border f) =
    0
-/
#guard_msgs in
#check Obelisk.EqualHalfGrid.rect_local

/--
info: 'Obelisk.EqualHalfGrid.d_ends' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EqualHalfGrid.d_ends

/--
info: Obelisk.EqualHalfGrid.d_ends {n : Nat} {f : Obelisk.FoldPattern n}
  (e : ∀ (i : Fin (n + 1)), f (Obelisk.foldNext i) i + f i (Obelisk.foldPrev i) = 2 * f i i)
  (s : ∀ (i j : Fin (n + 1)), f i j = f j i) : Obelisk.EqualHalfGrid.d f 1 = 0 ∧ Obelisk.EqualHalfGrid.d f (n + 1) = 0
-/
#guard_msgs in
#check Obelisk.EqualHalfGrid.d_ends

/--
info: def Obelisk.EqualHalfGrid.D : {n : Nat} → Obelisk.FoldPattern n → Nat → Rat :=
fun {n : Nat} (f : Obelisk.FoldPattern n) (i : Nat) =>
  (Obelisk.EqualHalfGrid.t (i - 1) - Obelisk.EqualHalfGrid.t i) * Obelisk.EqualHalfGrid.d f i *
    Obelisk.EqualHalfGrid.d f i
-/
#guard_msgs in
#print Obelisk.EqualHalfGrid.D

/--
info: 'Obelisk.EqualHalfGrid.border_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EqualHalfGrid.border_sum

/--
info: Obelisk.EqualHalfGrid.border_sum {n : Nat} {f : Obelisk.FoldPattern n}
  (e : ∀ (i : Fin (n + 1)), f (Obelisk.foldNext i) i + f i (Obelisk.foldPrev i) = 2 * f i i)
  (s : ∀ (i j : Fin (n + 1)), f i j = f j i)
  (c : ∀ (i j : Fin (n + 1)), Obelisk.foldRowAction f i j = Obelisk.foldRowAction f j i) :
  Obelisk.EqualHalfGrid.sum n (Obelisk.EqualHalfGrid.border f) = Obelisk.EqualHalfGrid.sum n (Obelisk.EqualHalfGrid.D f)
-/
#guard_msgs in
#check Obelisk.EqualHalfGrid.border_sum

/--
info: 'Obelisk.EqualHalfGrid.t_strict' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EqualHalfGrid.t_strict

/--
info: Obelisk.EqualHalfGrid.t_strict {i j : Nat} (hil : 1 ≤ i) (h : i < j) :
  Obelisk.EqualHalfGrid.t i < Obelisk.EqualHalfGrid.t j
-/
#guard_msgs in
#check Obelisk.EqualHalfGrid.t_strict

/--
info: 'Obelisk.EqualHalfGrid.energy_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EqualHalfGrid.energy_nonpos

/--
info: Obelisk.EqualHalfGrid.energy_nonpos {a v : Rat} (ha : a ≤ 0) : a * v * v ≤ 0
-/
#guard_msgs in
#check Obelisk.EqualHalfGrid.energy_nonpos

/--
info: 'Obelisk.EqualHalfGrid.energy_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EqualHalfGrid.energy_zero

/--
info: Obelisk.EqualHalfGrid.energy_zero {a v : Rat} (ha : a < 0) (h : a * v * v = 0) : v = 0
-/
#guard_msgs in
#check Obelisk.EqualHalfGrid.energy_zero

/--
info: 'Obelisk.EqualHalfGrid.E_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EqualHalfGrid.E_nonpos

/--
info: Obelisk.EqualHalfGrid.E_nonpos {n : Nat} (f : Obelisk.FoldPattern n) {i j : Nat} (hil : 1 ≤ i) :
  Obelisk.EqualHalfGrid.E f i j ≤ 0
-/
#guard_msgs in
#check Obelisk.EqualHalfGrid.E_nonpos

/--
info: 'Obelisk.EqualHalfGrid.D_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EqualHalfGrid.D_nonpos

/--
info: Obelisk.EqualHalfGrid.D_nonpos {n : Nat} {f : Obelisk.FoldPattern n} (h1 : Obelisk.EqualHalfGrid.d f 1 = 0) {i : Nat}
  (hil : 1 ≤ i) : Obelisk.EqualHalfGrid.D f i ≤ 0
-/
#guard_msgs in
#check Obelisk.EqualHalfGrid.D_nonpos

/--
info: 'Obelisk.EqualHalfGrid.zero_fields' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EqualHalfGrid.zero_fields

/--
info: Obelisk.EqualHalfGrid.zero_fields {n : Nat} {f : Obelisk.FoldPattern n}
  (e : ∀ (i : Fin (n + 1)), f (Obelisk.foldNext i) i + f i (Obelisk.foldPrev i) = 2 * f i i)
  (s : ∀ (i j : Fin (n + 1)), f i j = f j i)
  (c : ∀ (i j : Fin (n + 1)), Obelisk.foldRowAction f i j = Obelisk.foldRowAction f j i) :
  (∀ (i j : Nat), 1 ≤ i → i < j → j ≤ n → Obelisk.EqualHalfGrid.x f i j = 0) ∧
    ∀ (i : Nat), 1 ≤ i → i ≤ n → Obelisk.EqualHalfGrid.d f i = 0
-/
#guard_msgs in
#check Obelisk.EqualHalfGrid.zero_fields

/--
info: 'Obelisk.EqualHalfGrid.first_constant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.EqualHalfGrid.first_constant

/--
info: Obelisk.EqualHalfGrid.first_constant {n : Nat} {f : Obelisk.FoldPattern n}
  (e : ∀ (i : Fin (n + 1)), f (Obelisk.foldNext i) i + f i (Obelisk.foldPrev i) = 2 * f i i)
  (s : ∀ (i j : Fin (n + 1)), f i j = f j i)
  (c : ∀ (i j : Fin (n + 1)), Obelisk.foldRowAction f i j = Obelisk.foldRowAction f j i) (j : Fin (n + 1)) :
  f 0 j = f 0 0
-/
#guard_msgs in
#check Obelisk.EqualHalfGrid.first_constant

/--
info: 'Obelisk.equalHalfFoldKernel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.equalHalfFoldKernel

/--
info: Obelisk.equalHalfFoldKernel (n : Nat) (hn : 1 ≤ n) (f : Obelisk.FoldPattern n)
  (symm : ∀ (i j : Fin (n + 1)), f i j = f j i)
  (safe : ∀ (i j : Fin (n + 1)), j ≤ i → (Obelisk.foldHeatRows f i j).fst = (Obelisk.foldHeatRows f i j).snd) :
  ∃ (c : Rat), ∀ (i j : Fin (n + 1)), f i j = c
-/
#guard_msgs in
#check Obelisk.equalHalfFoldKernel

/-! ## `Obelisk/Readings/FortyFive.lean` -/

/--
info: 'Obelisk.FortyFive.two_ne_zero' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Obelisk.FortyFive.two_ne_zero

/--
info: Obelisk.FortyFive.two_ne_zero {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] : 2 ≠ 0
-/
#guard_msgs in
#check Obelisk.FortyFive.two_ne_zero

/--
info: 'Obelisk.FortyFive.witness_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.FortyFive.witness_ne_zero

/--
info: Obelisk.FortyFive.witness_ne_zero {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (s : α) (hs : s * s = 2) : s ≠ 0
-/
#guard_msgs in
#check Obelisk.FortyFive.witness_ne_zero

/--
info: 'Obelisk.FortyFive.two_div_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.FortyFive.two_div_witness

/--
info: Obelisk.FortyFive.two_div_witness {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (s : α) (hs : s * s = 2) : 2 / s = s
-/
#guard_msgs in
#check Obelisk.FortyFive.two_div_witness

/--
info: 'Obelisk.FortyFive.witness_ne_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.FortyFive.witness_ne_one

/--
info: Obelisk.FortyFive.witness_ne_one {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (s : α) (hs : s * s = 2) : s ≠ 1
-/
#guard_msgs in
#check Obelisk.FortyFive.witness_ne_one

/--
info: 'Obelisk.FortyFive.witness_gt_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.FortyFive.witness_gt_one

/--
info: Obelisk.FortyFive.witness_gt_one {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (s : α) (hs : s * s = 2) (hp : 0 < s) : 1 < s
-/
#guard_msgs in
#check Obelisk.FortyFive.witness_gt_one

/--
info: def Obelisk.FortyFive.interiorShare : {α : Type} → [Lean.Grind.Field α] → α → α :=
fun {α : Type} [Lean.Grind.Field α] (c : α) => 1 - c
-/
#guard_msgs in
#print Obelisk.FortyFive.interiorShare

/--
info: def Obelisk.FortyFive.exteriorShare : {α : Type} → α → α :=
fun {α : Type} (c : α) => c
-/
#guard_msgs in
#print Obelisk.FortyFive.exteriorShare

/--
info: 'Obelisk.FortyFive.hemisphere_split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.FortyFive.hemisphere_split

/--
info: Obelisk.FortyFive.hemisphere_split {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (c : α) :
  Obelisk.FortyFive.interiorShare c + Obelisk.FortyFive.exteriorShare c = 1
-/
#guard_msgs in
#check Obelisk.FortyFive.hemisphere_split

/--
info: 'Obelisk.FortyFive.contact_reflection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.FortyFive.contact_reflection

/--
info: Obelisk.FortyFive.contact_reflection {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (c : α) :
  (Obelisk.FortyFive.interiorShare c - Obelisk.FortyFive.exteriorShare c) /
      (Obelisk.FortyFive.interiorShare c + Obelisk.FortyFive.exteriorShare c) =
    1 - 2 * c
-/
#guard_msgs in
#check Obelisk.FortyFive.contact_reflection

/--
info: 'Obelisk.FortyFive.fortyfive_units' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.FortyFive.fortyfive_units

/--
info: Obelisk.FortyFive.fortyfive_units {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (s c : α) (hs : s * s = 2) (hc : c * s = 1) :
  2 * Obelisk.FortyFive.interiorShare c = 2 - s ∧ 2 * Obelisk.FortyFive.exteriorShare c = s
-/
#guard_msgs in
#check Obelisk.FortyFive.fortyfive_units

/--
info: 'Obelisk.FortyFive.fortyfive_ratio' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.FortyFive.fortyfive_ratio

/--
info: Obelisk.FortyFive.fortyfive_ratio {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (s c : α) (hs : s * s = 2) (hc : c * s = 1) :
  Obelisk.FortyFive.exteriorShare c / Obelisk.FortyFive.interiorShare c = s + 1
-/
#guard_msgs in
#check Obelisk.FortyFive.fortyfive_ratio

/--
info: 'Obelisk.FortyFive.fortyfive_reflection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.FortyFive.fortyfive_reflection

/--
info: Obelisk.FortyFive.fortyfive_reflection {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (s c : α) (hs : s * s = 2) (hc : c * s = 1) :
  (Obelisk.FortyFive.interiorShare c - Obelisk.FortyFive.exteriorShare c) /
        (Obelisk.FortyFive.interiorShare c + Obelisk.FortyFive.exteriorShare c) =
      1 - s ∧
    (Obelisk.FortyFive.exteriorShare c - Obelisk.FortyFive.interiorShare c) /
        (Obelisk.FortyFive.interiorShare c + Obelisk.FortyFive.exteriorShare c) =
      s - 1
-/
#guard_msgs in
#check Obelisk.FortyFive.fortyfive_reflection

/--
info: 'Obelisk.FortyFive.sixty_degree_reflection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.FortyFive.sixty_degree_reflection

/--
info: Obelisk.FortyFive.sixty_degree_reflection {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] :
  (Obelisk.FortyFive.interiorShare (1 / 2) - Obelisk.FortyFive.exteriorShare (1 / 2)) /
      (Obelisk.FortyFive.interiorShare (1 / 2) + Obelisk.FortyFive.exteriorShare (1 / 2)) =
    0
-/
#guard_msgs in
#check Obelisk.FortyFive.sixty_degree_reflection

/--
info: 'Obelisk.FortyFive.smooth_wall' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.FortyFive.smooth_wall

/--
info: Obelisk.FortyFive.smooth_wall {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (Ω : α) (hΩ : Ω ≠ 0) :
  Ω / Ω = 1 ∧ (Ω - Ω) / (Ω + Ω) = 0
-/
#guard_msgs in
#check Obelisk.FortyFive.smooth_wall

/--
info: 'Obelisk.FortyFive.fortyfive_transmission' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.FortyFive.fortyfive_transmission

/--
info: Obelisk.FortyFive.fortyfive_transmission {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (s c : α) (hs : s * s = 2) (hc : c * s = 1) :
  4 * Obelisk.FortyFive.interiorShare c * Obelisk.FortyFive.exteriorShare c = 2 * s - 2
-/
#guard_msgs in
#check Obelisk.FortyFive.fortyfive_transmission

/--
info: def Obelisk.FortyFive.normalTurn : {α : Type} → [Lean.Grind.Field α] → α → α → α :=
fun {α : Type} [Lean.Grind.Field α] (m t : α) => 1 - m / t
-/
#guard_msgs in
#print Obelisk.FortyFive.normalTurn

/--
info: def Obelisk.FortyFive.generatorTurn : {α : Type} → [Lean.Grind.Field α] → α → α :=
fun {α : Type} [Lean.Grind.Field α] (t : α) => 1 - 1 / t
-/
#guard_msgs in
#print Obelisk.FortyFive.generatorTurn

/--
info: 'Obelisk.FortyFive.direction_cosines' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.FortyFive.direction_cosines

/--
info: Obelisk.FortyFive.direction_cosines {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (m t : α) (ht : t ≠ 0)
  (hyp : t * t = 1 + m * m) : (m / t) ^ 2 + (1 / t) ^ 2 = 1
-/
#guard_msgs in
#check Obelisk.FortyFive.direction_cosines

/--
info: 'Obelisk.FortyFive.axles_agree_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.FortyFive.axles_agree_iff

/--
info: Obelisk.FortyFive.axles_agree_iff {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (m t : α) (ht : t ≠ 0) :
  Obelisk.FortyFive.normalTurn m t = Obelisk.FortyFive.generatorTurn t ↔ m = 1
-/
#guard_msgs in
#check Obelisk.FortyFive.axles_agree_iff

/--
info: 'Obelisk.FortyFive.fortyfive_axles' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.FortyFive.fortyfive_axles

/--
info: Obelisk.FortyFive.fortyfive_axles {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (s : α) (hs : s * s = 2) :
  Obelisk.FortyFive.normalTurn 1 s = Obelisk.FortyFive.generatorTurn s ∧ Obelisk.FortyFive.normalTurn 1 s = 1 - 1 / s
-/
#guard_msgs in
#check Obelisk.FortyFive.fortyfive_axles

/--
info: 'Obelisk.FortyFive.normal_axle_alias' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.FortyFive.normal_axle_alias

/--
info: Obelisk.FortyFive.normal_axle_alias {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (s : α) (hs : s * s = 2) :
  1 - 1 / s + 1 / s = 1 ∧ 1 - 1 / s ≠ 1 / s
-/
#guard_msgs in
#check Obelisk.FortyFive.normal_axle_alias

/--
info: 'Obelisk.FortyFive.alias_sine_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.FortyFive.alias_sine_bounds

/--
info: Obelisk.FortyFive.alias_sine_bounds {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (s : α) (hs : s * s = 2) (hp : 0 < s) :
  0 < 1 - 1 / s ∧ 1 - 1 / s < 1
-/
#guard_msgs in
#check Obelisk.FortyFive.alias_sine_bounds

/--
info: 'Obelisk.FortyFive.pos_square_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.FortyFive.pos_square_unique

/--
info: Obelisk.FortyFive.pos_square_unique {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (a b : α) (ha : 0 < a) (hb : 0 < b)
  (h : a * a = b * b) : a = b
-/
#guard_msgs in
#check Obelisk.FortyFive.pos_square_unique

/--
info: 'Obelisk.FortyFive.alias_axles_differ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.FortyFive.alias_axles_differ

/--
info: Obelisk.FortyFive.alias_axles_differ {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (m t s : α) (ht : 0 < t) (hs : s * s = 2)
  (hp : 0 < s) (hyp : t * t = 1 + m * m) (hsi : m / t = 1 - 1 / s) :
  Obelisk.FortyFive.normalTurn m t ≠ Obelisk.FortyFive.generatorTurn t
-/
#guard_msgs in
#check Obelisk.FortyFive.alias_axles_differ

/--
info: 'Obelisk.FortyFive.outer_wall_two_radii' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.FortyFive.outer_wall_two_radii

/--
info: Obelisk.FortyFive.outer_wall_two_radii {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (A C r1 r2 : α) (hr : r1 ≠ r2)
  (h : C + A * r1 = C + A * r2) : A = 0
-/
#guard_msgs in
#check Obelisk.FortyFive.outer_wall_two_radii

/--
info: 'Obelisk.FortyFive.radial_three_radii' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.FortyFive.radial_three_radii

/--
info: Obelisk.FortyFive.radial_three_radii {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (a b c t1 t2 t3 v : α) (h12 : t1 ≠ t2)
  (h13 : t1 ≠ t3) (h23 : t2 ≠ t3) (e1 : a + b * t1 + c * t1 ^ 2 = v) (e2 : a + b * t2 + c * t2 ^ 2 = v)
  (e3 : a + b * t3 + c * t3 ^ 2 = v) : b = 0 ∧ c = 0
-/
#guard_msgs in
#check Obelisk.FortyFive.radial_three_radii

/--
info: def Obelisk.FortyFive.sheetResidual : {α : Type} → [Lean.Grind.Field α] → α → α → α :=
fun {α : Type} [Lean.Grind.Field α] (x y : α) => (x ^ 2 - y ^ 2) / (4 * x ^ 2 * y ^ 2)
-/
#guard_msgs in
#print Obelisk.FortyFive.sheetResidual

/--
info: 'Obelisk.FortyFive.sqrt_chain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.FortyFive.sqrt_chain

/--
info: Obelisk.FortyFive.sqrt_chain {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (φ : α) (hφ : φ ≠ 0) :
  -1 / (2 * φ * φ) * (1 / (2 * φ)) = -1 / (4 * φ * φ * φ)
-/
#guard_msgs in
#check Obelisk.FortyFive.sqrt_chain

/--
info: 'Obelisk.FortyFive.sqrt_potential' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.FortyFive.sqrt_potential

/--
info: Obelisk.FortyFive.sqrt_potential {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (y φ : α) (h : φ * φ = y) (hφ : φ ≠ 0) :
  -1 / (4 * φ * φ * φ) / φ = -1 / (4 * y * y)
-/
#guard_msgs in
#check Obelisk.FortyFive.sqrt_potential

/--
info: 'Obelisk.FortyFive.sheet_potentials' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.FortyFive.sheet_potentials

/--
info: Obelisk.FortyFive.sheet_potentials {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (x y : α) (hx : x ≠ 0) (hy : y ≠ 0) :
  -1 / (4 * x * x) - -1 / (4 * y * y) = Obelisk.FortyFive.sheetResidual x y
-/
#guard_msgs in
#check Obelisk.FortyFive.sheet_potentials

/--
info: 'Obelisk.FortyFive.residual_not_constant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.FortyFive.residual_not_constant

/--
info: Obelisk.FortyFive.residual_not_constant {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (c : α) :
  ¬∀ (x y : α), x ≠ 0 → y ≠ 0 → Obelisk.FortyFive.sheetResidual x y = c
-/
#guard_msgs in
#check Obelisk.FortyFive.residual_not_constant

/--
info: def Obelisk.FortyFive.pairInvariant : {α : Type} → [Lean.Grind.Field α] → α → α → α → α → α :=
fun {α : Type} [Lean.Grind.Field α] (a b x y : α) => a * (x ^ 2 + y ^ 2) - 2 * b * x * y
-/
#guard_msgs in
#print Obelisk.FortyFive.pairInvariant

/--
info: 'Obelisk.FortyFive.pair_invariant_eigen' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.FortyFive.pair_invariant_eigen

/--
info: Obelisk.FortyFive.pair_invariant_eigen {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] (a b x y : α) :
  (a - b) / 2 * (x + y) ^ 2 + (a + b) / 2 * (x - y) ^ 2 = Obelisk.FortyFive.pairInvariant a b x y
-/
#guard_msgs in
#check Obelisk.FortyFive.pair_invariant_eigen

/--
info: def Obelisk.FortyFive.hiddenJet : {α : Type} → [Lean.Grind.Field α] → α → α → α → α → α → α → α :=
fun {α : Type} [Lean.Grind.Field α] (a b x y Fx Fy : α) => a * (x * Fy - y * Fx) + b * (x * Fx - y * Fy)
-/
#guard_msgs in
#print Obelisk.FortyFive.hiddenJet

/--
info: 'Obelisk.FortyFive.invariant_stationary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.FortyFive.invariant_stationary

/--
info: Obelisk.FortyFive.invariant_stationary {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] (a b x y : α) :
  Obelisk.FortyFive.hiddenJet a b x y (2 * a * x - 2 * b * y) (2 * a * y - 2 * b * x) = 0
-/
#guard_msgs in
#check Obelisk.FortyFive.invariant_stationary

/--
info: 'Obelisk.FortyFive.chain_rule' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.FortyFive.chain_rule

/--
info: Obelisk.FortyFive.chain_rule {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] (a b u v Fu Fv : α) :
  Obelisk.FortyFive.hiddenJet a b ((u + v) / 2) ((u - v) / 2) (Fu + Fv) (Fu - Fv) = (a + b) * v * Fu + (b - a) * u * Fv
-/
#guard_msgs in
#check Obelisk.FortyFive.chain_rule

/--
info: 'Obelisk.FortyFive.eigenvalue_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.FortyFive.eigenvalue_scale

/--
info: Obelisk.FortyFive.eigenvalue_scale {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] (a b : α) :
  a + b = 2 * ((a + b) / 2) ∧ b - a = 2 * ((b - a) / 2)
-/
#guard_msgs in
#check Obelisk.FortyFive.eigenvalue_scale

/--
info: 'Obelisk.FortyFive.slope_metric_mirror_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.FortyFive.slope_metric_mirror_iff

/--
info: Obelisk.FortyFive.slope_metric_mirror_iff {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] (k : α) :
  (∀ (x y : α), x ^ 2 + k * y ^ 2 = y ^ 2 + k * x ^ 2) ↔ k = 1
-/
#guard_msgs in
#check Obelisk.FortyFive.slope_metric_mirror_iff

/--
info: def Obelisk.FortyFive.clearedGenerator : {α : Type} → [Lean.Grind.Field α] → α → α → α → α → α → α → α → α :=
fun {α : Type} [Lean.Grind.Field α] (k x y Fx Fy Fxx Fyy : α) => (1 - k) * x * y * (Fxx - Fyy) + k * (x * Fy - y * Fx)
-/
#guard_msgs in
#print Obelisk.FortyFive.clearedGenerator

/--
info: 'Obelisk.FortyFive.generator_at_unit_slope' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.FortyFive.generator_at_unit_slope

/--
info: Obelisk.FortyFive.generator_at_unit_slope {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0]
  (x y Fx Fy Fxx Fyy : α) : Obelisk.FortyFive.clearedGenerator 1 x y Fx Fy Fxx Fyy = x * Fy - y * Fx
-/
#guard_msgs in
#check Obelisk.FortyFive.generator_at_unit_slope

/--
info: 'Obelisk.FortyFive.wave_piece_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.FortyFive.wave_piece_iff

/--
info: Obelisk.FortyFive.wave_piece_iff {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] (k : α) :
  (∀ (ξ η : α), (1 - k) * (ξ ^ 2 - η ^ 2) = 0) ↔ k = 1
-/
#guard_msgs in
#check Obelisk.FortyFive.wave_piece_iff

/--
info: 'Obelisk.FortyFive.radial_quadratic_bulk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.FortyFive.radial_quadratic_bulk

/--
info: Obelisk.FortyFive.radial_quadratic_bulk {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] (k A B x y : α) :
  Obelisk.FortyFive.clearedGenerator k x y (2 * A * x + B * y) (2 * A * y + B * x) (2 * A) (2 * A) =
    k * B * (x ^ 2 - y ^ 2)
-/
#guard_msgs in
#check Obelisk.FortyFive.radial_quadratic_bulk

/--
info: 'Obelisk.FortyFive.radial_quadratic_survives' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.FortyFive.radial_quadratic_survives

/--
info: Obelisk.FortyFive.radial_quadratic_survives {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] (k A x y : α) :
  Obelisk.FortyFive.clearedGenerator k x y (2 * A * x) (2 * A * y) (2 * A) (2 * A) = 0
-/
#guard_msgs in
#check Obelisk.FortyFive.radial_quadratic_survives

/--
info: 'Obelisk.FortyFive.cross_term_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.FortyFive.cross_term_iff

/--
info: Obelisk.FortyFive.cross_term_iff {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] (k B : α) (hk : k ≠ 0) :
  (∀ (x y : α), k * B * (x ^ 2 - y ^ 2) = 0) ↔ B = 0
-/
#guard_msgs in
#check Obelisk.FortyFive.cross_term_iff

/--
info: 'Obelisk.FortyFive.radial_quartic_bulk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.FortyFive.radial_quartic_bulk

/--
info: Obelisk.FortyFive.radial_quartic_bulk {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] (k x y : α) :
  Obelisk.FortyFive.clearedGenerator k x y (4 * x * (x ^ 2 + y ^ 2)) (4 * y * (x ^ 2 + y ^ 2)) (12 * x ^ 2 + 4 * y ^ 2)
      (4 * x ^ 2 + 12 * y ^ 2) =
    (1 - k) * x * y * 8 * (x ^ 2 - y ^ 2)
-/
#guard_msgs in
#check Obelisk.FortyFive.radial_quartic_bulk

/--
info: 'Obelisk.FortyFive.natCast_two_ne_zero' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Obelisk.FortyFive.natCast_two_ne_zero

/--
info: Obelisk.FortyFive.natCast_two_ne_zero {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] : 2 ≠ 0
-/
#guard_msgs in
#check Obelisk.FortyFive.natCast_two_ne_zero

/--
info: 'Obelisk.FortyFive.radial_quartic_not_bulk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.FortyFive.radial_quartic_not_bulk

/--
info: Obelisk.FortyFive.radial_quartic_not_bulk {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] (k : α)
  (hk : k ≠ 1) :
  Obelisk.FortyFive.clearedGenerator k 2 1 (4 * 2 * (2 ^ 2 + 1 ^ 2)) (4 * 1 * (2 ^ 2 + 1 ^ 2)) (12 * 2 ^ 2 + 4 * 1 ^ 2)
      (4 * 2 ^ 2 + 12 * 1 ^ 2) ≠
    0
-/
#guard_msgs in
#check Obelisk.FortyFive.radial_quartic_not_bulk

/--
info: 'Obelisk.FortyFive.pow_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.FortyFive.pow_ne_zero

/--
info: Obelisk.FortyFive.pow_ne_zero {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] {a : α} (ha : a ≠ 0) (n : Nat) :
  a ^ n ≠ 0
-/
#guard_msgs in
#check Obelisk.FortyFive.pow_ne_zero

/--
info: 'Obelisk.FortyFive.weighted_series_of_kernel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.FortyFive.weighted_series_of_kernel

/--
info: Obelisk.FortyFive.weighted_series_of_kernel {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] {A B : α}
  {e : Nat → Nat → α} (h : ∀ (i j : Nat), A * e i (j + 1) = B * e (i + 1) j) (i j : Nat) :
  e i j * A ^ j = e (i + j) 0 * B ^ j
-/
#guard_msgs in
#check Obelisk.FortyFive.weighted_series_of_kernel

/--
info: 'Obelisk.FortyFive.weighted_kernel_of_series' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.FortyFive.weighted_kernel_of_series

/--
info: Obelisk.FortyFive.weighted_kernel_of_series {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] {A B : α}
  (hA : A ≠ 0) {e : Nat → Nat → α} (h : ∀ (i j : Nat), e i j * A ^ j = e (i + j) 0 * B ^ j) (i j : Nat) :
  A * e i (j + 1) = B * e (i + 1) j
-/
#guard_msgs in
#check Obelisk.FortyFive.weighted_kernel_of_series

/--
info: 'Obelisk.FortyFive.weighted_fold_kernel_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.FortyFive.weighted_fold_kernel_iff

/--
info: Obelisk.FortyFive.weighted_fold_kernel_iff {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] {A B : α}
  (hA : A ≠ 0) (e : Nat → Nat → α) :
  (∀ (i j : Nat), A * e i (j + 1) = B * e (i + 1) j) ↔ ∀ (i j : Nat), e i j * A ^ j = e (i + j) 0 * B ^ j
-/
#guard_msgs in
#check Obelisk.FortyFive.weighted_fold_kernel_iff

/-! ## `Obelisk/Readings/MirrorCoupling.lean` -/

/--
info: 'Obelisk.MirrorCoupling.defect_coeff_X' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.MirrorCoupling.defect_coeff_X

/--
info: Obelisk.MirrorCoupling.defect_coeff_X (a m : Rat) :
  (a - 1 / 2) * (a - 3 / 2) + (a - 1 / 2) - m * m = a * (a - 1) + (1 / 4 - m * m)
-/
#guard_msgs in
#check Obelisk.MirrorCoupling.defect_coeff_X

/--
info: 'Obelisk.MirrorCoupling.defect_coeff_Y' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.MirrorCoupling.defect_coeff_Y

/--
info: Obelisk.MirrorCoupling.defect_coeff_Y (b m : Rat) :
  (b + 1 / 2) * (b - 1 / 2) = b * (b - 1) + b - m * m - (1 / 4 - m * m)
-/
#guard_msgs in
#check Obelisk.MirrorCoupling.defect_coeff_Y

/--
info: 'Obelisk.MirrorCoupling.angular_factor_ne_zero' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.MirrorCoupling.angular_factor_ne_zero

/--
info: Obelisk.MirrorCoupling.angular_factor_ne_zero (m : Int) : 4 * (m * m) ≠ 1
-/
#guard_msgs in
#check Obelisk.MirrorCoupling.angular_factor_ne_zero

/--
info: def Obelisk.MirrorCoupling.tau : Rat → Rat × Rat × Rat × Rat → Rat × Rat × Rat × Rat :=
fun (ρ : Rat) (c : Rat × Rat × Rat × Rat) =>
  match c with
  | (gI, nI, gE, nE) => (gE, nE - gE / ρ, gI, nI + gI / ρ)
-/
#guard_msgs in
#print Obelisk.MirrorCoupling.tau

/--
info: 'Obelisk.MirrorCoupling.tau_involutive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.MirrorCoupling.tau_involutive

/--
info: Obelisk.MirrorCoupling.tau_involutive (ρ : Rat) (c : Rat × Rat × Rat × Rat) :
  Obelisk.MirrorCoupling.tau ρ (Obelisk.MirrorCoupling.tau ρ c) = c
-/
#guard_msgs in
#check Obelisk.MirrorCoupling.tau_involutive

/--
info: def Obelisk.MirrorCoupling.shear : Rat → Rat × Rat × Rat × Rat → Rat × Rat × Rat × Rat :=
fun (ρ : Rat) (c : Rat × Rat × Rat × Rat) =>
  match c with
  | (gI, nI, gE, nE) => (gI, nI + gI / (2 * ρ), gE, nE - gE / (2 * ρ))
-/
#guard_msgs in
#print Obelisk.MirrorCoupling.shear

/--
info: def Obelisk.MirrorCoupling.swap : Rat × Rat × Rat × Rat → Rat × Rat × Rat × Rat :=
fun (c : Rat × Rat × Rat × Rat) =>
  match c with
  | (gI, nI, gE, nE) => (gE, nE, gI, nI)
-/
#guard_msgs in
#print Obelisk.MirrorCoupling.swap

/--
info: 'Obelisk.MirrorCoupling.tau_is_swap_after_shear' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.MirrorCoupling.tau_is_swap_after_shear

/--
info: Obelisk.MirrorCoupling.tau_is_swap_after_shear (ρ : Rat) (hρ : ρ ≠ 0) (c : Rat × Rat × Rat × Rat) :
  Obelisk.MirrorCoupling.shear ρ (Obelisk.MirrorCoupling.tau ρ c) =
    Obelisk.MirrorCoupling.swap (Obelisk.MirrorCoupling.shear ρ c)
-/
#guard_msgs in
#check Obelisk.MirrorCoupling.tau_is_swap_after_shear

/--
info: def Obelisk.MirrorCoupling.IsDelta : Rat → Rat × Rat × Rat × Rat → Prop :=
fun (σ : Rat) (c : Rat × Rat × Rat × Rat) => c.fst = c.snd.snd.fst ∧ c.snd.fst + c.snd.snd.snd = σ * c.fst
-/
#guard_msgs in
#print Obelisk.MirrorCoupling.IsDelta

/--
info: 'Obelisk.MirrorCoupling.delta_tau_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.MirrorCoupling.delta_tau_invariant

/--
info: Obelisk.MirrorCoupling.delta_tau_invariant (ρ σ : Rat) (c : Rat × Rat × Rat × Rat)
  (h : Obelisk.MirrorCoupling.IsDelta σ c) : Obelisk.MirrorCoupling.IsDelta σ (Obelisk.MirrorCoupling.tau ρ c)
-/
#guard_msgs in
#check Obelisk.MirrorCoupling.delta_tau_invariant

/--
info: 'Obelisk.MirrorCoupling.sealed_neumann_not_tau_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.MirrorCoupling.sealed_neumann_not_tau_invariant

/--
info: Obelisk.MirrorCoupling.sealed_neumann_not_tau_invariant (ρ : Rat) (hρ : ρ ≠ 0) :
  ¬(Obelisk.MirrorCoupling.tau ρ (1, 0, 1, 0)).snd.fst = 0
-/
#guard_msgs in
#check Obelisk.MirrorCoupling.sealed_neumann_not_tau_invariant

/--
info: def Obelisk.MirrorCoupling.IsDeltaPrime : Rat → Rat × Rat × Rat × Rat → Prop :=
fun (β : Rat) (c : Rat × Rat × Rat × Rat) => c.snd.fst + c.snd.snd.snd = 0 ∧ c.fst - c.snd.snd.fst = β * c.snd.fst
-/
#guard_msgs in
#print Obelisk.MirrorCoupling.IsDeltaPrime

/--
info: 'Obelisk.MirrorCoupling.deltaPrime_not_tau_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.MirrorCoupling.deltaPrime_not_tau_invariant

/--
info: Obelisk.MirrorCoupling.deltaPrime_not_tau_invariant (ρ β : Rat) (hρ : ρ ≠ 0) (hβ : β ≠ 0) :
  Obelisk.MirrorCoupling.IsDeltaPrime β (β, 1, 0, -1) ∧
    ¬Obelisk.MirrorCoupling.IsDeltaPrime β (Obelisk.MirrorCoupling.tau ρ (β, 1, 0, -1))
-/
#guard_msgs in
#check Obelisk.MirrorCoupling.deltaPrime_not_tau_invariant

/-! ## `Obelisk/Readings/PairFold.lean` -/

/--
info: def Obelisk.PairFold.nb : Nat → (Nat → Rat) → Nat → Rat :=
fun (n : Nat) (g : Nat → Rat) (i : Nat) =>
  (if i + 1 < n then g (i + 1) - g i else 0) + if 0 < i then g (i - 1) - g i else 0
-/
#guard_msgs in
#print Obelisk.PairFold.nb

/--
info: def Obelisk.PairFold.prodL : Nat → (Nat → Nat → Rat) → Nat → Nat → Rat :=
fun (n : Nat) (m : Nat → Nat → Rat) (i j : Nat) =>
  Obelisk.PairFold.nb n (fun (a : Nat) => m a j) i + Obelisk.PairFold.nb n (fun (b : Nat) => m i b) j
-/
#guard_msgs in
#print Obelisk.PairFold.prodL

/--
info: def Obelisk.PairFold.fold : (Nat → Nat → Rat) → Nat → Nat → Rat :=
fun (m : Nat → Nat → Rat) (i j : Nat) => if i = j then m i i else m i j + m j i
-/
#guard_msgs in
#print Obelisk.PairFold.fold

/--
info: def Obelisk.PairFold.temp : (Nat → Nat → Rat) → Nat → Nat → Rat :=
fun (M : Nat → Nat → Rat) (i j : Nat) => if i = j then 2 * M i i else M i j
-/
#guard_msgs in
#print Obelisk.PairFold.temp

/--
info: def Obelisk.PairFold.sealedL : Nat → (Nat → Nat → Rat) → Nat → Nat → Rat :=
fun (n : Nat) (M : Nat → Nat → Rat) (i j : Nat) =>
  (((if 0 < i then Obelisk.PairFold.temp M (i - 1) j - Obelisk.PairFold.temp M i j else 0) +
        if i < j then Obelisk.PairFold.temp M (i + 1) j - Obelisk.PairFold.temp M i j else 0) +
      if j + 1 < n then Obelisk.PairFold.temp M i (j + 1) - Obelisk.PairFold.temp M i j else 0) +
    if i < j then Obelisk.PairFold.temp M i (j - 1) - Obelisk.PairFold.temp M i j else 0
-/
#guard_msgs in
#print Obelisk.PairFold.sealedL

/--
info: 'Obelisk.PairFold.fold_intertwines' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.PairFold.fold_intertwines

/--
info: Obelisk.PairFold.fold_intertwines (n : Nat) (m : Nat → Nat → Rat) (i j : Nat) (hij : i ≤ j) (hj : j < n) :
  Obelisk.PairFold.sealedL n (Obelisk.PairFold.fold m) i j = Obelisk.PairFold.fold (Obelisk.PairFold.prodL n m) i j
-/
#guard_msgs in
#check Obelisk.PairFold.fold_intertwines

/--
info: 'Obelisk.PairFold.contact_sectors' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.PairFold.contact_sectors

/--
info: Obelisk.PairFold.contact_sectors (lam kap fE fI : Rat) :
  have jE := lam * fE + kap * (fE - fI);
  have jI := lam * fI + kap * (fI - fE);
  jE + jI = lam * (fE + fI) ∧ jE - jI = (lam + 2 * kap) * (fE - fI)
-/
#guard_msgs in
#check Obelisk.PairFold.contact_sectors

/--
info: 'Obelisk.PairFold.squared_departure_monge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.PairFold.squared_departure_monge

/--
info: Obelisk.PairFold.squared_departure_monge (a1 a2 b1 b2 : Rat) :
  (b2 - a1) ^ 2 + (b1 - a2) ^ 2 - ((b1 - a1) ^ 2 + (b2 - a2) ^ 2) = 2 * (a2 - a1) * (b2 - b1)
-/
#guard_msgs in
#check Obelisk.PairFold.squared_departure_monge

/--
info: 'Obelisk.PairFold.quadratic_split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.PairFold.quadratic_split

/--
info: Obelisk.PairFold.quadratic_split (x y : Rat) :
  x ^ 2 + y ^ 2 = x ^ 2 + y ^ 2 ∧ y ^ 2 - x ^ 2 = (y - x) * (y + x) ∧ (y - x) ^ 2 = x ^ 2 + y ^ 2 - 2 * (x * y)
-/
#guard_msgs in
#check Obelisk.PairFold.quadratic_split

/-! ## `Obelisk/Readings/SealedApex.lean` -/

/--
info: def Obelisk.SealedApex.mode : {α : Type} → [Lean.Grind.Field α] → α → α → α → α :=
fun {α : Type} [Lean.Grind.Field α] (x _y z : α) => x * z
-/
#guard_msgs in
#print Obelisk.SealedApex.mode

/--
info: def Obelisk.SealedApex.wall : {α : Type} → [Lean.Grind.Field α] → α → α → α → α → α :=
fun {α : Type} [Lean.Grind.Field α] (k x y z : α) => x * x + y * y - k * k * z * z
-/
#guard_msgs in
#print Obelisk.SealedApex.wall

/--
info: def Obelisk.SealedApex.linearPart : {α : Type} → [Lean.Grind.Field α] → (α → α) → α :=
fun {α : Type} [Lean.Grind.Field α] (p : α → α) => (p 1 - p (-1)) / 2
-/
#guard_msgs in
#print Obelisk.SealedApex.linearPart

/--
info: def Obelisk.SealedApex.secondPart : {α : Type} → [Lean.Grind.Field α] → (α → α) → α :=
fun {α : Type} [Lean.Grind.Field α] (p : α → α) => p 1 - 2 * p 0 + p (-1)
-/
#guard_msgs in
#print Obelisk.SealedApex.secondPart

/--
info: 'Obelisk.SealedApex.harmonic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SealedApex.harmonic

/--
info: Obelisk.SealedApex.harmonic {α : Type} [Lean.Grind.Field α] (x y z : α) :
  (((Obelisk.SealedApex.secondPart fun (t : α) => Obelisk.SealedApex.mode (x + t) y z) +
        Obelisk.SealedApex.secondPart fun (t : α) => Obelisk.SealedApex.mode x (y + t) z) +
      Obelisk.SealedApex.secondPart fun (t : α) => Obelisk.SealedApex.mode x y (z + t)) =
    0
-/
#guard_msgs in
#check Obelisk.SealedApex.harmonic

/--
info: def Obelisk.SealedApex.flux : {α : Type} → [Lean.Grind.Field α] → α → α → α → α → α :=
fun {α : Type} [Lean.Grind.Field α] (k x y z : α) =>
  (((Obelisk.SealedApex.linearPart fun (t : α) => Obelisk.SealedApex.mode (x + t) y z) *
        Obelisk.SealedApex.linearPart fun (t : α) => Obelisk.SealedApex.wall k (x + t) y z) +
      (Obelisk.SealedApex.linearPart fun (t : α) => Obelisk.SealedApex.mode x (y + t) z) *
        Obelisk.SealedApex.linearPart fun (t : α) => Obelisk.SealedApex.wall k x (y + t) z) +
    (Obelisk.SealedApex.linearPart fun (t : α) => Obelisk.SealedApex.mode x y (z + t)) *
      Obelisk.SealedApex.linearPart fun (t : α) => Obelisk.SealedApex.wall k x y (z + t)
-/
#guard_msgs in
#print Obelisk.SealedApex.flux

/--
info: 'Obelisk.SealedApex.quadratic_coefficients' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SealedApex.quadratic_coefficients

/--
info: Obelisk.SealedApex.quadratic_coefficients {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] (a b c : α) :
  (Obelisk.SealedApex.linearPart fun (t : α) => a + b * t + c * t * t) = b ∧
    (Obelisk.SealedApex.secondPart fun (t : α) => a + b * t + c * t * t) = 2 * c
-/
#guard_msgs in
#check Obelisk.SealedApex.quadratic_coefficients

/--
info: 'Obelisk.SealedApex.flux_value' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SealedApex.flux_value

/--
info: Obelisk.SealedApex.flux_value {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] (k x y z : α) :
  Obelisk.SealedApex.flux k x y z = 2 * x * z * (1 - k * k)
-/
#guard_msgs in
#check Obelisk.SealedApex.flux_value

/--
info: 'Obelisk.SealedApex.sealed_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SealedApex.sealed_iff

/--
info: Obelisk.SealedApex.sealed_iff {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (k : α) (hk : 0 < k) :
  (∀ (x y z : α), 0 < z → Obelisk.SealedApex.wall k x y z = 0 → Obelisk.SealedApex.flux k x y z = 0) ↔ k * k = 1
-/
#guard_msgs in
#check Obelisk.SealedApex.sealed_iff

/--
info: def Obelisk.SealedApex.bulkRow : Rat → Rat → Rat → (Rat → Rat → Rat) → Rat :=
fun (tau r z : Rat) (u : Rat → Rat → Rat) =>
  tau * ((r - 1 / 2) * (u r z - u (r - 1) z) + (r + 1 / 2) * (u r z - u (r + 1) z)) +
      r * (2 * u r z - u r (z - 1) - u r (z + 1)) +
    tau * (r * u r z) / (r * r)
-/
#guard_msgs in
#print Obelisk.SealedApex.bulkRow

/--
info: def Obelisk.SealedApex.sealRow : Rat → Rat → Rat → (Rat → Rat → Rat) → Rat :=
fun (tau r volume : Rat) (u : Rat → Rat → Rat) =>
  tau * (r - 1 / 2) * (u r r - u (r - 1) r) + r * (u r r - u r (r + 1)) + tau * (volume * u r r) / (r * r)
-/
#guard_msgs in
#print Obelisk.SealedApex.sealRow

/--
info: 'Obelisk.SealedApex.bulk_harmonic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SealedApex.bulk_harmonic

/--
info: Obelisk.SealedApex.bulk_harmonic (tau r z : Rat) (hr : 0 < r) :
  (Obelisk.SealedApex.bulkRow tau r z fun (a b : Rat) => a * b) = 0
-/
#guard_msgs in
#check Obelisk.SealedApex.bulk_harmonic

/--
info: 'Obelisk.SealedApex.seal_residual' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SealedApex.seal_residual

/--
info: Obelisk.SealedApex.seal_residual (tau r volume : Rat) (hr : 0 < r) :
  (Obelisk.SealedApex.sealRow tau r volume fun (a b : Rat) => a * b) = tau * ((r - 1 / 2) * r + volume) - r * r
-/
#guard_msgs in
#check Obelisk.SealedApex.seal_residual

/--
info: 'Obelisk.SealedApex.equal_half_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SealedApex.equal_half_diagonal

/--
info: Obelisk.SealedApex.equal_half_diagonal (tau r : Rat) (hr : 0 < r) :
  (Obelisk.SealedApex.sealRow tau r (r / 2) fun (a b : Rat) => a * b) = (tau - 1) * r * r
-/
#guard_msgs in
#check Obelisk.SealedApex.equal_half_diagonal

/--
info: 'Obelisk.SealedApex.triangle_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SealedApex.triangle_diagonal

/--
info: Obelisk.SealedApex.triangle_diagonal (r : Rat) (hr : 0 < r) :
  (Obelisk.SealedApex.sealRow 1 r (r / 2 - 1 / 12) fun (a b : Rat) => a * b) = -1 / 12
-/
#guard_msgs in
#check Obelisk.SealedApex.triangle_diagonal

/--
info: def Obelisk.SealedApex.interiorRow : Nat → Nat → Nat → Bool → (Rat → Rat → Rat) → Rat :=
fun (n i j : Nat) (triangle : Bool) (u : Rat → Rat → Rat) =>
  have r := (↑i : Rat) + 1 / 2;
  have z := (↑j : Rat) + 1 / 2;
  have row :=
    if i = j then Obelisk.SealedApex.sealRow 1 r (if triangle = true then r / 2 - 1 / 12 else r / 2) u
    else Obelisk.SealedApex.bulkRow 1 r z u;
  if j + 1 < n then row else row - r * (u r z - u r (z + 1))
-/
#guard_msgs in
#print Obelisk.SealedApex.interiorRow

/--
info: 'Obelisk.SealedApex.lattice_harmonic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SealedApex.lattice_harmonic

/--
info: Obelisk.SealedApex.lattice_harmonic (n i j : Nat) :
  i ≤ j → ∀ (away : j + 1 < n), (Obelisk.SealedApex.interiorRow n i j false fun (a b : Rat) => a * b) = 0
-/
#guard_msgs in
#check Obelisk.SealedApex.lattice_harmonic

/--
info: 'Obelisk.SealedApex.integrated_lattice_residual' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SealedApex.integrated_lattice_residual

/--
info: Obelisk.SealedApex.integrated_lattice_residual (n i : Nat) (away : i + 1 < n) :
  (Obelisk.SealedApex.interiorRow n i i true fun (a b : Rat) => a * b) = -1 / 12
-/
#guard_msgs in
#check Obelisk.SealedApex.integrated_lattice_residual

/-! ## `Obelisk/Readings/SetpointSignal.lean` -/

/--
info: def Obelisk.coupledTick : {E I P : Type} → (E → P) → (E → E → E) → (E → E) → (I → E) → (I → P → I) → E × I → E × I :=
fun {E I P : Type} (port : E → P) (add : E → E → E) (ext : E → E) (back : I → E) (inside : I → P → I) (s : E × I) =>
  (add (ext s.fst) (back s.snd), inside s.snd (port s.fst))
-/
#guard_msgs in
#print Obelisk.coupledTick

/--
info: def Obelisk.coupledTicks : {S : Type} → (S → S) → Nat → S → S :=
fun {S : Type} (step : S → S) (x : Nat) (x_1 : S) =>
  Nat.brecOn (motive := fun (x : Nat) => S → S) x (Obelisk.coupledTicks._f step) x_1
-/
#guard_msgs in
#print Obelisk.coupledTicks

/--
info: 'Obelisk.setpoint_signal_factors' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.setpoint_signal_factors

/--
info: Obelisk.setpoint_signal_factors {E I P R : Type} (port : E → P) (add : E → E → E) (ext : E → E) (back : I → E)
  (inside : I → P → I) (ext_respects : ∀ (x y : E), port x = port y → port (ext x) = port (ext y))
  (add_respects : ∀ (x y z : E), port x = port y → port (add x z) = port (add y z)) (x y : E) (u : I)
  (equal_port : port x = port y) (n : Nat) (read : P → I → R) :
  have tick := Obelisk.coupledTick port add ext back inside;
  have a := Obelisk.coupledTicks tick n (x, u);
  have b := Obelisk.coupledTicks tick n (y, u);
  read (port a.fst) a.snd = read (port b.fst) b.snd
-/
#guard_msgs in
#check Obelisk.setpoint_signal_factors

/--
info: 'Obelisk.return_after_exterior_reset' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.return_after_exterior_reset

/--
info: Obelisk.return_after_exterior_reset {E I P R : Type} (port : E → P) (add : E → E → E) (ext : E → E) (back : I → E)
  (inside : I → P → I) (ext_respects : ∀ (x y : E), port x = port y → port (ext x) = port (ext y))
  (add_respects : ∀ (x y z : E), port x = port y → port (add x z) = port (add y z)) (x y erased : E) (u : I)
  (equal_port : port x = port y) (writeTicks : Nat) (future : E × I → R) :
  have tick := Obelisk.coupledTick port add ext back inside;
  future (erased, (Obelisk.coupledTicks tick writeTicks (x, u)).snd) =
    future (erased, (Obelisk.coupledTicks tick writeTicks (y, u)).snd)
-/
#guard_msgs in
#check Obelisk.return_after_exterior_reset

/--
info: def Obelisk.weightedSetpointPort : (Nat → Rat) → (Nat → Rat) → Obelisk.Table → Nat → Rat :=
fun (wr wv : Nat → Rat) (s : Obelisk.Table) (k : Nat) =>
  wr k * Obelisk.radialTotal s k + wv k * Obelisk.verticalTotal s k
-/
#guard_msgs in
#print Obelisk.weightedSetpointPort

/--
info: 'Obelisk.weightedSetpointPort_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.weightedSetpointPort_swap

/--
info: Obelisk.weightedSetpointPort_swap (wr wv : Nat → Rat) (a b c d : Nat) (m : Rat) :
  Obelisk.weightedSetpointPort wr wv [(a, c, m), (b, d, m)] = Obelisk.weightedSetpointPort wr wv [(a, d, m), (b, c, m)]
-/
#guard_msgs in
#check Obelisk.weightedSetpointPort_swap

/--
info: 'Obelisk.weightedSetpointPort_contrast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.weightedSetpointPort_contrast

/--
info: Obelisk.weightedSetpointPort_contrast (wr wv : Nat → Rat) (a b c d k : Nat) (m : Rat) :
  Obelisk.weightedSetpointPort wr wv [(a, c, m), (b, d, m)] k -
      Obelisk.weightedSetpointPort wr wv [(a, d, m), (b, c, m)] k =
    0
-/
#guard_msgs in
#check Obelisk.weightedSetpointPort_contrast

/--
info: 'Obelisk.swapped_writes_return_after_reset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.swapped_writes_return_after_reset

/--
info: Obelisk.swapped_writes_return_after_reset {E I R : Type} (encode : Obelisk.Table → E) (port : E → Nat → Rat)
  (wr wv : Nat → Rat) (localPort : ∀ (s : Obelisk.Table), port (encode s) = Obelisk.weightedSetpointPort wr wv s)
  (add : E → E → E) (ext : E → E) (back : I → E) (inside : I → (Nat → Rat) → I)
  (ext_respects : ∀ (x y : E), port x = port y → port (ext x) = port (ext y))
  (add_respects : ∀ (x y z : E), port x = port y → port (add x z) = port (add y z)) (a b c d : Nat) (m : Rat) (u : I)
  (erased : E) (n : Nat) (future : E × I → R) :
  have tick := Obelisk.coupledTick port add ext back inside;
  have x := encode [(a, c, m), (b, d, m)];
  have y := encode [(a, d, m), (b, c, m)];
  future (erased, (Obelisk.coupledTicks tick n (x, u)).snd) = future (erased, (Obelisk.coupledTicks tick n (y, u)).snd)
-/
#guard_msgs in
#check Obelisk.swapped_writes_return_after_reset

/--
info: 'Obelisk.port_respects_of_kernel' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.port_respects_of_kernel

/--
info: Obelisk.port_respects_of_kernel {E P : Type} [Sub E] [Sub P] [Zero P] (port : E → P) (ext : E → E)
  (subzero : ∀ (a b : P), a - b = 0 ↔ a = b) (port_sub : ∀ (a b : E), port (a - b) = port a - port b)
  (ext_sub : ∀ (a b : E), ext (a - b) = ext a - ext b) (kernel : ∀ (a : E), port a = 0 → port (ext a) = 0) (x y : E)
  (eq : port x = port y) : port (ext x) = port (ext y)
-/
#guard_msgs in
#check Obelisk.port_respects_of_kernel

/--
info: 'Obelisk.linear_setpoint_signals_of_kernel' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.linear_setpoint_signals_of_kernel

/--
info: Obelisk.linear_setpoint_signals_of_kernel {E I P R : Type} [Add E] [Sub E] [Add P] [Sub P] [Zero P] (port : E → P)
  (ext : E → E) (back : I → E) (inside : I → P → I) (subzero : ∀ (a b : P), a - b = 0 ↔ a = b)
  (port_add : ∀ (a b : E), port (a + b) = port a + port b) (port_sub : ∀ (a b : E), port (a - b) = port a - port b)
  (ext_sub : ∀ (a b : E), ext (a - b) = ext a - ext b) (kernel : ∀ (a : E), port a = 0 → port (ext a) = 0) (x y : E)
  (u : I) (hp : port x = port y) (n : Nat) (read : P → I → R) :
  have tick := Obelisk.coupledTick port (fun (x1 x2 : E) => x1 + x2) ext back inside;
  have a := Obelisk.coupledTicks tick n (x, u);
  have b := Obelisk.coupledTicks tick n (y, u);
  read (port a.fst) a.snd = read (port b.fst) b.snd
-/
#guard_msgs in
#check Obelisk.linear_setpoint_signals_of_kernel

/--
info: def Obelisk.portPencil : {X Y Z : Type} →
  Rat →
    ((X → Rat) → Z → Rat) →
      ((X → Rat) → X → Rat) →
        ((Y → Rat) → X → Rat) →
          ((Y → Rat) → Y → Rat) → ((Z → Rat) → Y → Rat) → (X → Rat) × (Y → Rat) → (X → Rat) × (Y → Rat) :=
fun {X Y Z : Type} (h : Rat) (port : (X → Rat) → Z → Rat) (ext : (X → Rat) → X → Rat) (back : (Y → Rat) → X → Rat)
    (inside : (Y → Rat) → Y → Rat) (drive : (Z → Rat) → Y → Rat) (s : (X → Rat) × (Y → Rat)) =>
  (fun (x : X) => s.fst x + h * (ext s.fst x - back s.snd x), fun (y : Y) =>
    s.snd y + h * (inside s.snd y + drive (port s.fst) y))
-/
#guard_msgs in
#print Obelisk.portPencil

/--
info: 'Obelisk.cayley_port_hidden' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.cayley_port_hidden

/--
info: Obelisk.cayley_port_hidden {X Y Z : Type} (h : Rat) (port : (X → Rat) → Z → Rat) (ext : (X → Rat) → X → Rat)
  (back : (Y → Rat) → X → Rat) (inside : (Y → Rat) → Y → Rat) (drive : (Z → Rat) → Y → Rat)
  (hb : (back fun (x : Y) => 0) = fun (x : X) => 0) (hi : (inside fun (x : Y) => 0) = fun (x : Y) => 0)
  (hd : (drive fun (x : Z) => 0) = fun (x : Y) => 0)
  (unique :
    ∀ (a b : (X → Rat) × (Y → Rat)),
      Obelisk.portPencil (-h) port ext back inside drive a = Obelisk.portPencil (-h) port ext back inside drive b →
        a = b)
  (e : X → Rat) (dark : port e = fun (x : Z) => 0)
  (exteriorSolve :
    ∀ (v : X → Rat),
      (port v = fun (x : Z) => 0) →
        ∃ (w : X → Rat), (port w = fun (x : Z) => 0) ∧ ∀ (x : X), w x - h * ext w x = v x + h * ext v x)
  (t : (X → Rat) × (Y → Rat))
  (step :
    Obelisk.portPencil (-h) port ext back inside drive t =
      Obelisk.portPencil h port ext back inside drive (e, fun (x : Y) => 0)) :
  (port t.fst = fun (x : Z) => 0) ∧ t.snd = fun (x : Y) => 0
-/
#guard_msgs in
#check Obelisk.cayley_port_hidden

/--
info: 'Obelisk.no_exterior_hidden_solve' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.no_exterior_hidden_solve

/--
info: Obelisk.no_exterior_hidden_solve {X Z : Type} (port : (X → Rat) → Z → Rat) (h : Rat) (v : X → Rat)
  (hv : port v = fun (x : Z) => 0) : ∃ (w : X → Rat), (port w = fun (x : Z) => 0) ∧ ∀ (x : X), w x - h * 0 = v x + h * 0
-/
#guard_msgs in
#check Obelisk.no_exterior_hidden_solve

/--
info: 'Obelisk.cayley_stationary_exterior' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.cayley_stationary_exterior

/--
info: Obelisk.cayley_stationary_exterior {X Y Z : Type} (h : Rat) (port : (X → Rat) → Z → Rat) (back : (Y → Rat) → X → Rat)
  (inside : (Y → Rat) → Y → Rat) (drive : (Z → Rat) → Y → Rat) (hb : (back fun (x : Y) => 0) = fun (x : X) => 0)
  (hi : (inside fun (x : Y) => 0) = fun (x : Y) => 0) (hd : (drive fun (x : Z) => 0) = fun (x : Y) => 0)
  (unique :
    ∀ (a b : (X → Rat) × (Y → Rat)),
      Obelisk.portPencil (-h) port (fun (x : X → Rat) (x_1 : X) => 0) back inside drive a =
          Obelisk.portPencil (-h) port (fun (x : X → Rat) (x_1 : X) => 0) back inside drive b →
        a = b)
  (e : X → Rat) (dark : port e = fun (x : Z) => 0) (t : (X → Rat) × (Y → Rat))
  (step :
    Obelisk.portPencil (-h) port (fun (x : X → Rat) (x_1 : X) => 0) back inside drive t =
      Obelisk.portPencil h port (fun (x : X → Rat) (x_1 : X) => 0) back inside drive (e, fun (x : Y) => 0)) :
  (port t.fst = fun (x : Z) => 0) ∧ t.snd = fun (x : Y) => 0
-/
#guard_msgs in
#check Obelisk.cayley_stationary_exterior

/-! ## `Obelisk/Readings/SmoothFold.lean` -/

/--
info: def Obelisk.squaredFoldDifference : (Nat → Nat → Rat) → Nat → Nat → Rat :=
fun (c : Nat → Nat → Rat) (i j : Nat) => 2 * (c i (j + 1) - c (i + 1) j)
-/
#guard_msgs in
#print Obelisk.squaredFoldDifference

/--
info: 'Obelisk.squared_fold_kernel_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.squared_fold_kernel_iff

/--
info: Obelisk.squared_fold_kernel_iff (c : Nat → Nat → Rat) :
  (∀ (i j : Nat), Obelisk.squaredFoldDifference c i j = 0) ↔ ∀ (i j : Nat), c i j = c (i + j) 0
-/
#guard_msgs in
#check Obelisk.squared_fold_kernel_iff

/--
info: def Obelisk.foldHomogeneous : (Nat → Nat → Rat) → Rat → Rat → Nat → Nat → Nat → Rat :=
fun (c : Nat → Nat → Rat) (u v : Rat) (x x_1 x_2 : Nat) =>
  Nat.brecOn (motive := fun (x : Nat) => Nat → Nat → Rat) x (Obelisk.foldHomogeneous._f c u v) x_1 x_2
-/
#guard_msgs in
#print Obelisk.foldHomogeneous

/--
info: 'Obelisk.smooth_fold_layer_sqDistApex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.smooth_fold_layer_sqDistApex

/--
info: Obelisk.smooth_fold_layer_sqDistApex {Θ : Type} (p : Obelisk.Pt Rat Θ) (c : Nat → Nat → Rat)
  (safe : ∀ (i j : Nat), Obelisk.squaredFoldDifference c i j = 0) (k i j : Nat) :
  Obelisk.foldHomogeneous c ((1 - p.h) ^ 2) (p.r ^ 2) k i j = c (i + j + k) 0 * Obelisk.sqDistApex p ^ k
-/
#guard_msgs in
#check Obelisk.smooth_fold_layer_sqDistApex

/--
info: 'Obelisk.smooth_fold_axis_balance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.smooth_fold_axis_balance

/--
info: Obelisk.smooth_fold_axis_balance (y slope curvature : Rat) :
  2 * slope + (2 * slope + 4 * y ^ 2 * curvature) + 2 * slope = 4 * slope + (2 * slope + 4 * y ^ 2 * curvature)
-/
#guard_msgs in
#check Obelisk.smooth_fold_axis_balance

/-! ## `Obelisk/Readings/NonInvertibility.lean` -/

/--
info: def Obelisk.Sandwich.sumBelow : (Nat → Nat) → Nat → Nat :=
fun (g : Nat → Nat) (x : Nat) => Nat.brecOn x (Obelisk.Sandwich.sumBelow._f g)
-/
#guard_msgs in
#print Obelisk.Sandwich.sumBelow

/--
info: 'Obelisk.Sandwich.sumBelow_ge_first' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Sandwich.sumBelow_ge_first

/--
info: Obelisk.Sandwich.sumBelow_ge_first (g : Nat → Nat) (m : Nat) : g 0 ≤ Obelisk.Sandwich.sumBelow g (m + 1)
-/
#guard_msgs in
#check Obelisk.Sandwich.sumBelow_ge_first

/--
info: 'Obelisk.Sandwich.sumBelow_eq_one_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Sandwich.sumBelow_eq_one_iff

/--
info: Obelisk.Sandwich.sumBelow_eq_one_iff (g : Nat → Nat) (h0 : g 0 = 1) (m : Nat) :
  Obelisk.Sandwich.sumBelow g (m + 1) = 1 ↔ ∀ (c : Nat), 0 < c → c < m + 1 → g c = 0
-/
#guard_msgs in
#check Obelisk.Sandwich.sumBelow_eq_one_iff

/--
info: def Obelisk.Sandwich.FusionRules.pairingDim : Obelisk.Sandwich.FusionRules → Nat → Nat :=
fun (F : Obelisk.Sandwich.FusionRules) (a : Nat) =>
  Obelisk.Sandwich.sumBelow (fun (c : Nat) => F.N a (F.dual a) c * F.N a (F.dual a) c) (F.rank + 1)
-/
#guard_msgs in
#print Obelisk.Sandwich.FusionRules.pairingDim

/--
info: def Obelisk.Sandwich.FusionRules.Invertible : Obelisk.Sandwich.FusionRules → Nat → Prop :=
fun (F : Obelisk.Sandwich.FusionRules) (a : Nat) => ∀ (c : Nat), 0 < c → c ≤ F.rank → F.N a (F.dual a) c = 0
-/
#guard_msgs in
#print Obelisk.Sandwich.FusionRules.Invertible

/--
info: 'Obelisk.Sandwich.pairingDim_eq_one_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Sandwich.pairingDim_eq_one_iff

/--
info: Obelisk.Sandwich.pairingDim_eq_one_iff (F : Obelisk.Sandwich.FusionRules) (a : Nat) (ha : a ≤ F.rank) :
  F.pairingDim a = 1 ↔ F.Invertible a
-/
#guard_msgs in
#check Obelisk.Sandwich.pairingDim_eq_one_iff

/--
info: def Obelisk.Sandwich.isingN : Nat → Nat → Nat → Nat :=
fun (x x_1 x_2 : Nat) =>
  match x, x_1, x_2 with
  | 0, b, c => if b = c then 1 else 0
  | a, 0, c => if a = c then 1 else 0
  | 1, 1, c => if c = 0 ∨ c = 2 then 1 else 0
  | 1, 2, c => if c = 1 then 1 else 0
  | 2, 1, c => if c = 1 then 1 else 0
  | 2, 2, c => if c = 0 then 1 else 0
  | x, x_3, x_4 => 0
-/
#guard_msgs in
#print Obelisk.Sandwich.isingN

/--
info: def Obelisk.Sandwich.ising : Obelisk.Sandwich.FusionRules :=
{ rank := 2, N := Obelisk.Sandwich.isingN, dual := id, unit_once := Obelisk.Sandwich.ising._proof_2 }
-/
#guard_msgs in
#print Obelisk.Sandwich.ising

/--
info: 'Obelisk.Sandwich.ising_pairingDims' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Sandwich.ising_pairingDims

/--
info: Obelisk.Sandwich.ising_pairingDims :
  Obelisk.Sandwich.ising.pairingDim 0 = 1 ∧
    Obelisk.Sandwich.ising.pairingDim 1 = 2 ∧ Obelisk.Sandwich.ising.pairingDim 2 = 1
-/
#guard_msgs in
#check Obelisk.Sandwich.ising_pairingDims

/--
info: 'Obelisk.Sandwich.ising_sigma_not_invertible' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Sandwich.ising_sigma_not_invertible

/--
info: Obelisk.Sandwich.ising_sigma_not_invertible : ¬Obelisk.Sandwich.ising.Invertible 1
-/
#guard_msgs in
#check Obelisk.Sandwich.ising_sigma_not_invertible

/--
info: 'Obelisk.Sandwich.ising_psi_invertible' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Sandwich.ising_psi_invertible

/--
info: Obelisk.Sandwich.ising_psi_invertible : Obelisk.Sandwich.ising.Invertible 2
-/
#guard_msgs in
#check Obelisk.Sandwich.ising_psi_invertible

/-! ## `Obelisk/Readings/Spectator.lean` -/

/--
info: def Obelisk.Sandwich.spectator : {K V U O : Type} →
  Obelisk.Ceiling.Sys K U O → (V → V) → (U → V) → (V → V → V) → Obelisk.Ceiling.Sys (K × V) U O :=
fun {K V U O : Type} (σ : Obelisk.Ceiling.Sys K U O) (stepV : V → V) (injV : U → V) (addV : V → V → V) =>
  { step := fun (x : K × V) => (σ.step x.fst, stepV x.snd), inj := fun (u : U) => (σ.inj u, injV u),
    add := fun (x y : K × V) => (σ.add x.fst y.fst, addV x.snd y.snd), read := fun (x : K × V) => σ.read x.fst }
-/
#guard_msgs in
#print Obelisk.Sandwich.spectator

/--
info: 'Obelisk.Sandwich.spectator_reads' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Obelisk.Sandwich.spectator_reads

/--
info: Obelisk.Sandwich.spectator_reads {K V U O : Type} (σ : Obelisk.Ceiling.Sys K U O) (stepV : V → V) (injV : U → V)
  (addV : V → V → V) (us : List U) (k : K) (v : V) :
  (Obelisk.Sandwich.spectator σ stepV injV addV).read ((Obelisk.Sandwich.spectator σ stepV injV addV).run (k, v) us) =
    σ.read (σ.run k us)
-/
#guard_msgs in
#check Obelisk.Sandwich.spectator_reads

/--
info: 'Obelisk.Sandwich.spectator_blind' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Obelisk.Sandwich.spectator_blind

/--
info: Obelisk.Sandwich.spectator_blind {K V U O : Type} (σ : Obelisk.Ceiling.Sys K U O) (stepV : V → V) (injV : U → V)
  (addV : V → V → V) (us : List U) (k : K) (v v' : V) :
  (Obelisk.Sandwich.spectator σ stepV injV addV).read ((Obelisk.Sandwich.spectator σ stepV injV addV).run (k, v) us) =
    (Obelisk.Sandwich.spectator σ stepV injV addV).read ((Obelisk.Sandwich.spectator σ stepV injV addV).run (k, v') us)
-/
#guard_msgs in
#check Obelisk.Sandwich.spectator_blind

/--
info: def Obelisk.Sandwich.coupled : Obelisk.Ceiling.Sys (Int × Int) Int Int :=
{ step := fun (x : Int × Int) => (x.fst + x.snd, x.snd), inj := fun (u : Int) => (u, 0),
  add := fun (x y : Int × Int) => (x.fst + y.fst, x.snd + y.snd), read := fun (x : Int × Int) => x.fst }
-/
#guard_msgs in
#print Obelisk.Sandwich.coupled

/--
info: 'Obelisk.Sandwich.coupled_sees_pairing' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.Sandwich.coupled_sees_pairing

/--
info: Obelisk.Sandwich.coupled_sees_pairing :
  Obelisk.Sandwich.coupled.read (Obelisk.Sandwich.coupled.run (0, 0) [0]) ≠
    Obelisk.Sandwich.coupled.read (Obelisk.Sandwich.coupled.run (0, 1) [0])
-/
#guard_msgs in
#check Obelisk.Sandwich.coupled_sees_pairing

/-! ## `Obelisk/Readings/SealedJordan.lean` -/

/--
info: def Obelisk.SealedJordan.mode : {α : Type} →
  [inst : Lean.Grind.Field α] → {V : Type} → Obelisk.SealedJordan.Data α V → V → V → α :=
fun {α : Type} [Lean.Grind.Field α] {V : Type} (D : Obelisk.SealedJordan.Data α V) (a x : V) => D.form a (D.mul x x)
-/
#guard_msgs in
#print Obelisk.SealedJordan.mode

/--
info: def Obelisk.SealedJordan.line : {α : Type} →
  [inst : Lean.Grind.Field α] → {V : Type} → Obelisk.SealedJordan.Data α V → V → V → α → V :=
fun {α : Type} [Lean.Grind.Field α] {V : Type} (D : Obelisk.SealedJordan.Data α V) (x h : V) (s : α) =>
  D.add x (D.smul s h)
-/
#guard_msgs in
#print Obelisk.SealedJordan.line

/--
info: 'Obelisk.SealedJordan.form_add_right' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.SealedJordan.form_add_right

/--
info: Obelisk.SealedJordan.form_add_right {α : Type} [Lean.Grind.Field α] {V : Type} (D : Obelisk.SealedJordan.Data α V)
  (x y z : V) : D.form x (D.add y z) = D.form x y + D.form x z
-/
#guard_msgs in
#check Obelisk.SealedJordan.form_add_right

/--
info: 'Obelisk.SealedJordan.form_smul_right' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.SealedJordan.form_smul_right

/--
info: Obelisk.SealedJordan.form_smul_right {α : Type} [Lean.Grind.Field α] {V : Type} (D : Obelisk.SealedJordan.Data α V)
  (c : α) (x z : V) : D.form x (D.smul c z) = c * D.form x z
-/
#guard_msgs in
#check Obelisk.SealedJordan.form_smul_right

/--
info: 'Obelisk.SealedJordan.mul_add_right' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.SealedJordan.mul_add_right

/--
info: Obelisk.SealedJordan.mul_add_right {α : Type} [Lean.Grind.Field α] {V : Type} (D : Obelisk.SealedJordan.Data α V)
  (x y z : V) : D.mul x (D.add y z) = D.add (D.mul x y) (D.mul x z)
-/
#guard_msgs in
#check Obelisk.SealedJordan.mul_add_right

/--
info: 'Obelisk.SealedJordan.mul_smul_right' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.SealedJordan.mul_smul_right

/--
info: Obelisk.SealedJordan.mul_smul_right {α : Type} [Lean.Grind.Field α] {V : Type} (D : Obelisk.SealedJordan.Data α V)
  (c : α) (x z : V) : D.mul x (D.smul c z) = D.smul c (D.mul x z)
-/
#guard_msgs in
#check Obelisk.SealedJordan.mul_smul_right

/--
info: 'Obelisk.SealedJordan.expand' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SealedJordan.expand

/--
info: Obelisk.SealedJordan.expand {α : Type} [Lean.Grind.Field α] {V : Type} (D : Obelisk.SealedJordan.Data α V) (a x h : V)
  (s : α) :
  Obelisk.SealedJordan.mode D a (Obelisk.SealedJordan.line D x h s) =
    Obelisk.SealedJordan.mode D a x + s * (2 * D.form (D.mul a x) h) + s * s * D.form a (D.mul h h)
-/
#guard_msgs in
#check Obelisk.SealedJordan.expand

/--
info: 'Obelisk.SealedJordan.second' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SealedJordan.second

/--
info: Obelisk.SealedJordan.second {α : Type} [Lean.Grind.Field α] {V : Type} (D : Obelisk.SealedJordan.Data α V) (a x h : V) :
  (Obelisk.SealedApex.secondPart fun (s : α) => Obelisk.SealedJordan.mode D a (Obelisk.SealedJordan.line D x h s)) =
    2 * D.form a (D.mul h h)
-/
#guard_msgs in
#check Obelisk.SealedJordan.second

/--
info: def Obelisk.SealedJordan.squares : {α : Type} →
  [inst : Lean.Grind.Field α] → {V : Type} → Obelisk.SealedJordan.Data α V → List (α × V) → V :=
fun {α : Type} [Lean.Grind.Field α] {V : Type} (D : Obelisk.SealedJordan.Data α V) (x : List (α × V)) =>
  List.brecOn x (Obelisk.SealedJordan.squares._f D)
-/
#guard_msgs in
#print Obelisk.SealedJordan.squares

/--
info: def Obelisk.SealedJordan.laplacian : {α : Type} →
  [inst : Lean.Grind.Field α] → {V : Type} → Obelisk.SealedJordan.Data α V → V → V → List (α × V) → α :=
fun {α : Type} [Lean.Grind.Field α] {V : Type} (D : Obelisk.SealedJordan.Data α V) (a x : V) (x_1 : List (α × V)) =>
  List.brecOn x_1 (Obelisk.SealedJordan.laplacian._f D a x)
-/
#guard_msgs in
#print Obelisk.SealedJordan.laplacian

/--
info: 'Obelisk.SealedJordan.laplacian_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SealedJordan.laplacian_eq

/--
info: Obelisk.SealedJordan.laplacian_eq {α : Type} [Lean.Grind.Field α] {V : Type} (D : Obelisk.SealedJordan.Data α V)
  (a x : V) (L : List (α × V)) :
  Obelisk.SealedJordan.laplacian D a x L = 2 * D.form a (Obelisk.SealedJordan.squares D L)
-/
#guard_msgs in
#check Obelisk.SealedJordan.laplacian_eq

/--
info: 'Obelisk.SealedJordan.harmonic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SealedJordan.harmonic

/--
info: Obelisk.SealedJordan.harmonic {α : Type} [Lean.Grind.Field α] {V : Type} (D : Obelisk.SealedJordan.Data α V) (a x : V)
  (L : List (α × V)) (κ : α) (casimir : Obelisk.SealedJordan.squares D L = D.smul κ D.e)
  (traceless : D.form a D.e = 0) : Obelisk.SealedJordan.laplacian D a x L = 0
-/
#guard_msgs in
#check Obelisk.SealedJordan.harmonic

/--
info: def Obelisk.SealedJordan.law : {α : Type} →
  [inst : Lean.Grind.Field α] → {V : Type} → Obelisk.SealedJordan.Data α V → α → α → V → V :=
fun {α : Type} [Lean.Grind.Field α] {V : Type} (D : Obelisk.SealedJordan.Data α V) (r s : α) (y : V) =>
  D.add (D.smul s y) (D.smul ((1 - s) * D.form y D.e / r) D.e)
-/
#guard_msgs in
#print Obelisk.SealedJordan.law

/--
info: 'Obelisk.SealedJordan.law_flux' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SealedJordan.law_flux

/--
info: Obelisk.SealedJordan.law_flux {α : Type} [Lean.Grind.Field α] {V : Type} (D : Obelisk.SealedJordan.Data α V) (r s : α)
  (a x c : V) :
  D.form (Obelisk.SealedJordan.law D r s (D.smul 2 (D.mul a x))) c =
    2 * s * D.form a (D.mul x c) + 2 * (1 - s) / r * D.form a x * D.form D.e c
-/
#guard_msgs in
#check Obelisk.SealedJordan.law_flux

/--
info: 'Obelisk.SealedJordan.gradient' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SealedJordan.gradient

/--
info: Obelisk.SealedJordan.gradient {α : Type} [Lean.Grind.Field α] {V : Type} (D : Obelisk.SealedJordan.Data α V)
  [Lean.Grind.IsCharP α 0] (a x h : V) :
  (Obelisk.SealedApex.linearPart fun (s : α) => Obelisk.SealedJordan.mode D a (Obelisk.SealedJordan.line D x h s)) =
    2 * D.form (D.mul a x) h
-/
#guard_msgs in
#check Obelisk.SealedJordan.gradient

/--
info: 'Obelisk.SealedJordan.flux' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SealedJordan.flux

/--
info: Obelisk.SealedJordan.flux {α : Type} [Lean.Grind.Field α] {V : Type} (D : Obelisk.SealedJordan.Data α V)
  [Lean.Grind.IsCharP α 0] (a x c : V) :
  (Obelisk.SealedApex.linearPart fun (s : α) => Obelisk.SealedJordan.mode D a (Obelisk.SealedJordan.line D x c s)) =
    2 * D.form a (D.mul x c)
-/
#guard_msgs in
#check Obelisk.SealedJordan.flux

/--
info: 'Obelisk.SealedJordan.sealed_of_zero_product' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SealedJordan.sealed_of_zero_product

/--
info: Obelisk.SealedJordan.sealed_of_zero_product {α : Type} [Lean.Grind.Field α] {V : Type}
  (D : Obelisk.SealedJordan.Data α V) [Lean.Grind.IsCharP α 0] (a x c : V) (h : D.mul x c = D.smul 0 c) :
  (Obelisk.SealedApex.linearPart fun (s : α) => Obelisk.SealedJordan.mode D a (Obelisk.SealedJordan.line D x c s)) = 0
-/
#guard_msgs in
#check Obelisk.SealedJordan.sealed_of_zero_product

/--
info: 'Obelisk.SealedJordan.only_unit_law_seals' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SealedJordan.only_unit_law_seals

/--
info: Obelisk.SealedJordan.only_unit_law_seals {α : Type} [Lean.Grind.Field α] {V : Type} (D : Obelisk.SealedJordan.Data α V)
  [Lean.Grind.IsCharP α 0] (r s : α) (a x c : V) (hr : r ≠ 0) (hxc : D.mul x c = D.smul 0 c) (hax : D.form a x ≠ 0)
  (hec : D.form D.e c ≠ 0) : D.form (Obelisk.SealedJordan.law D r s (D.smul 2 (D.mul a x))) c = 0 ↔ s = 1
-/
#guard_msgs in
#check Obelisk.SealedJordan.only_unit_law_seals

/--
info: def Obelisk.SealedJordan.spin3 : {α : Type} → [inst : Lean.Grind.Field α] → Obelisk.SealedJordan.Data α (α × α × α) :=
fun {α : Type} [Lean.Grind.Field α] =>
  {
    add := fun (x x_1 : α × α × α) =>
      match x with
      | (a, b, c) =>
        match x_1 with
        | (a', b', c') => (a + a', b + b', c + c'),
    smul := fun (k : α) (x : α × α × α) =>
      match x with
      | (a, b, c) => (k * a, k * b, k * c),
    mul := fun (x x_1 : α × α × α) =>
      match x with
      | (a, b, c) =>
        match x_1 with
        | (a', b', c') => (a * a' + b * b' + c * c', a * b' + a' * b, a * c' + a' * c),
    form := fun (x x_1 : α × α × α) =>
      match x with
      | (a, b, c) =>
        match x_1 with
        | (a', b', c') => 2 * (a * a' + b * b' + c * c'),
    e := (1, 0, 0), form_add := ⋯, form_smul := ⋯, form_comm := ⋯, mul_comm := ⋯, mul_add := ⋯, mul_smul := ⋯,
    form_assoc := ⋯, mul_e := ⋯ }
-/
#guard_msgs in
#print Obelisk.SealedJordan.spin3

/--
info: 'Obelisk.SealedJordan.spin3_mode' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SealedJordan.spin3_mode

/--
info: Obelisk.SealedJordan.spin3_mode {α : Type} [Lean.Grind.Field α] (t x y : α) :
  Obelisk.SealedJordan.mode Obelisk.SealedJordan.spin3 (0, 1, 0) (t, x, y) = 4 * Obelisk.SealedApex.mode x y t
-/
#guard_msgs in
#check Obelisk.SealedJordan.spin3_mode

/--
info: 'Obelisk.SealedJordan.spin3_casimir' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SealedJordan.spin3_casimir

/--
info: Obelisk.SealedJordan.spin3_casimir {α : Type} [Lean.Grind.Field α] :
  Obelisk.SealedJordan.squares Obelisk.SealedJordan.spin3 [(1 / 2, 1, 0, 0), (1 / 2, 0, 1, 0), (1 / 2, 0, 0, 1)] =
    Obelisk.SealedJordan.spin3.smul (3 / 2) Obelisk.SealedJordan.spin3.e
-/
#guard_msgs in
#check Obelisk.SealedJordan.spin3_casimir

/--
info: 'Obelisk.SealedJordan.spin3_wall_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SealedJordan.spin3_wall_pair

/--
info: Obelisk.SealedJordan.spin3_wall_pair {α : Type} [Lean.Grind.Field α] (t x y : α) (wall : t * t = x * x + y * y) :
  Obelisk.SealedJordan.spin3.form (t, x, y) (t, -x, -y) = 0 ∧
    Obelisk.SealedJordan.spin3.mul (t, x, y) (t, -x, -y) = Obelisk.SealedJordan.spin3.smul 0 (t, -x, -y)
-/
#guard_msgs in
#check Obelisk.SealedJordan.spin3_wall_pair

/--
info: 'Obelisk.SealedJordan.spin3_harmonic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SealedJordan.spin3_harmonic

/--
info: Obelisk.SealedJordan.spin3_harmonic {α : Type} [Lean.Grind.Field α] (a₁ a₂ : α) (p : α × α × α) :
  Obelisk.SealedJordan.laplacian Obelisk.SealedJordan.spin3 (0, a₁, a₂) p
      [(1 / 2, 1, 0, 0), (1 / 2, 0, 1, 0), (1 / 2, 0, 0, 1)] =
    0
-/
#guard_msgs in
#check Obelisk.SealedJordan.spin3_harmonic

/--
info: 'Obelisk.SealedJordan.spin3_sealed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SealedJordan.spin3_sealed

/--
info: Obelisk.SealedJordan.spin3_sealed {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] (a₁ a₂ t x y : α)
  (wall : t * t = x * x + y * y) :
  (Obelisk.SealedApex.linearPart fun (s : α) =>
      Obelisk.SealedJordan.mode Obelisk.SealedJordan.spin3 (0, a₁, a₂)
        (Obelisk.SealedJordan.line Obelisk.SealedJordan.spin3 (t, x, y) (t, -x, -y) s)) =
    0
-/
#guard_msgs in
#check Obelisk.SealedJordan.spin3_sealed

/--
info: def Obelisk.SealedJordan.Lorentz.dot : {α : Type} → [Lean.Grind.Field α] → List α → List α → α :=
fun {α : Type} [Lean.Grind.Field α] (x x_1 : List α) =>
  List.brecOn (motive := fun (x : List α) => List α → α) x Obelisk.SealedJordan.Lorentz.dot._f x_1
-/
#guard_msgs in
#print Obelisk.SealedJordan.Lorentz.dot

/--
info: def Obelisk.SealedJordan.Lorentz.bump : {α : Type} → [Lean.Grind.Field α] → List α → Nat → α → List α :=
fun {α : Type} [Lean.Grind.Field α] (x : List α) (x_1 : Nat) (x_2 : α) =>
  List.brecOn (motive := fun (x : List α) => Nat → α → List α) x Obelisk.SealedJordan.Lorentz.bump._f x_1 x_2
-/
#guard_msgs in
#print Obelisk.SealedJordan.Lorentz.bump

/--
info: def Obelisk.SealedJordan.Lorentz.sumTo : {α : Type} → [Lean.Grind.Field α] → Nat → (Nat → α) → α :=
fun {α : Type} [Lean.Grind.Field α] (x : Nat) (x_1 : Nat → α) =>
  Nat.brecOn (motive := fun (x : Nat) => (Nat → α) → α) x Obelisk.SealedJordan.Lorentz.sumTo._f x_1
-/
#guard_msgs in
#print Obelisk.SealedJordan.Lorentz.sumTo

/--
info: def Obelisk.SealedJordan.Lorentz.unit : {α : Type} → [Lean.Grind.Field α] → Nat → Nat → List α :=
fun {α : Type} [Lean.Grind.Field α] (x x_1 : Nat) =>
  Nat.brecOn (motive := fun (x : Nat) => Nat → List α) x Obelisk.SealedJordan.Lorentz.unit._f x_1
-/
#guard_msgs in
#print Obelisk.SealedJordan.Lorentz.unit

/--
info: def Obelisk.SealedJordan.Lorentz.mode : {α : Type} → [Lean.Grind.Field α] → List α → α → List α → α :=
fun {α : Type} [Lean.Grind.Field α] (a : List α) (t : α) (v : List α) => t * Obelisk.SealedJordan.Lorentz.dot a v
-/
#guard_msgs in
#print Obelisk.SealedJordan.Lorentz.mode

/--
info: def Obelisk.SealedJordan.Lorentz.wall : {α : Type} → [Lean.Grind.Field α] → α → α → List α → α :=
fun {α : Type} [Lean.Grind.Field α] (k t : α) (v : List α) => Obelisk.SealedJordan.Lorentz.dot v v - k * k * t * t
-/
#guard_msgs in
#print Obelisk.SealedJordan.Lorentz.wall

/--
info: def Obelisk.SealedJordan.Lorentz.flux : {α : Type} →
  [Lean.Grind.Field α] → (α → List α → α) → (α → List α → α) → α → List α → α :=
fun {α : Type} [Lean.Grind.Field α] (p q : α → List α → α) (t : α) (v : List α) =>
  ((Obelisk.SealedApex.linearPart fun (s : α) => p (t + s) v) *
      Obelisk.SealedApex.linearPart fun (s : α) => q (t + s) v) +
    Obelisk.SealedJordan.Lorentz.sumTo v.length fun (i : Nat) =>
      (Obelisk.SealedApex.linearPart fun (s : α) => p t (Obelisk.SealedJordan.Lorentz.bump v i s)) *
        Obelisk.SealedApex.linearPart fun (s : α) => q t (Obelisk.SealedJordan.Lorentz.bump v i s)
-/
#guard_msgs in
#print Obelisk.SealedJordan.Lorentz.flux

/--
info: def Obelisk.SealedJordan.Lorentz.entry : {α : Type} → [Lean.Grind.Field α] → List α → List α → Nat → α :=
fun {α : Type} [Lean.Grind.Field α] (x x_1 : List α) (x_2 : Nat) =>
  List.brecOn (motive := fun (x : List α) => List α → Nat → α) x Obelisk.SealedJordan.Lorentz.entry._f x_1 x_2
-/
#guard_msgs in
#print Obelisk.SealedJordan.Lorentz.entry

/--
info: 'Obelisk.SealedJordan.Lorentz.dot_nil' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Obelisk.SealedJordan.Lorentz.dot_nil

/--
info: Obelisk.SealedJordan.Lorentz.dot_nil {α : Type} [Lean.Grind.Field α] (a : List α) :
  Obelisk.SealedJordan.Lorentz.dot a [] = 0
-/
#guard_msgs in
#check Obelisk.SealedJordan.Lorentz.dot_nil

/--
info: 'Obelisk.SealedJordan.Lorentz.dot_bump' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SealedJordan.Lorentz.dot_bump

/--
info: Obelisk.SealedJordan.Lorentz.dot_bump {α : Type} [Lean.Grind.Field α] (a v : List α) (i : Nat) (s : α) :
  Obelisk.SealedJordan.Lorentz.dot a (Obelisk.SealedJordan.Lorentz.bump v i s) =
    Obelisk.SealedJordan.Lorentz.dot a v + s * Obelisk.SealedJordan.Lorentz.entry a v i
-/
#guard_msgs in
#check Obelisk.SealedJordan.Lorentz.dot_bump

/--
info: 'Obelisk.SealedJordan.Lorentz.second_depth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SealedJordan.Lorentz.second_depth

/--
info: Obelisk.SealedJordan.Lorentz.second_depth {α : Type} [Lean.Grind.Field α] (a v : List α) (t : α) :
  (Obelisk.SealedApex.secondPart fun (s : α) => Obelisk.SealedJordan.Lorentz.mode a (t + s) v) = 0
-/
#guard_msgs in
#check Obelisk.SealedJordan.Lorentz.second_depth

/--
info: 'Obelisk.SealedJordan.Lorentz.second_horizontal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SealedJordan.Lorentz.second_horizontal

/--
info: Obelisk.SealedJordan.Lorentz.second_horizontal {α : Type} [Lean.Grind.Field α] (a v : List α) (t : α) (i : Nat) :
  (Obelisk.SealedApex.secondPart fun (s : α) =>
      Obelisk.SealedJordan.Lorentz.mode a t (Obelisk.SealedJordan.Lorentz.bump v i s)) =
    0
-/
#guard_msgs in
#check Obelisk.SealedJordan.Lorentz.second_horizontal

/--
info: 'Obelisk.SealedJordan.Lorentz.length_unit' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Obelisk.SealedJordan.Lorentz.length_unit

/--
info: Obelisk.SealedJordan.Lorentz.length_unit {α : Type} [Lean.Grind.Field α] (n j : Nat) :
  (Obelisk.SealedJordan.Lorentz.unit n j).length = n
-/
#guard_msgs in
#check Obelisk.SealedJordan.Lorentz.length_unit

/--
info: 'Obelisk.SealedJordan.Lorentz.dot_zeros' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SealedJordan.Lorentz.dot_zeros

/--
info: Obelisk.SealedJordan.Lorentz.dot_zeros {α : Type} [Lean.Grind.Field α] (a : List α) (n : Nat) :
  Obelisk.SealedJordan.Lorentz.dot a (List.replicate n 0) = 0
-/
#guard_msgs in
#check Obelisk.SealedJordan.Lorentz.dot_zeros

/--
info: 'Obelisk.SealedJordan.Lorentz.dot_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SealedJordan.Lorentz.dot_unit

/--
info: Obelisk.SealedJordan.Lorentz.dot_unit {α : Type} [Lean.Grind.Field α] (a : List α) (n j : Nat) (hj : j < n) :
  Obelisk.SealedJordan.Lorentz.dot a (Obelisk.SealedJordan.Lorentz.unit n j) = a.getD j 0
-/
#guard_msgs in
#check Obelisk.SealedJordan.Lorentz.dot_unit

/--
info: 'Obelisk.SealedJordan.Lorentz.dot_unit_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SealedJordan.Lorentz.dot_unit_self

/--
info: Obelisk.SealedJordan.Lorentz.dot_unit_self {α : Type} [Lean.Grind.Field α] (n j : Nat) (hj : j < n) :
  Obelisk.SealedJordan.Lorentz.dot (Obelisk.SealedJordan.Lorentz.unit n j) (Obelisk.SealedJordan.Lorentz.unit n j) = 1
-/
#guard_msgs in
#check Obelisk.SealedJordan.Lorentz.dot_unit_self

/--
info: 'Obelisk.SealedJordan.Lorentz.index_of_entry' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Obelisk.SealedJordan.Lorentz.index_of_entry

/--
info: Obelisk.SealedJordan.Lorentz.index_of_entry {α : Type} [Lean.Grind.Field α] (a : List α) (j : Nat)
  (hj : a.getD j 0 ≠ 0) : j < a.length
-/
#guard_msgs in
#check Obelisk.SealedJordan.Lorentz.index_of_entry

/--
info: 'Obelisk.SealedJordan.Lorentz.dot_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SealedJordan.Lorentz.dot_scale

/--
info: Obelisk.SealedJordan.Lorentz.dot_scale {α : Type} [Lean.Grind.Field α] (a v : List α) (c : α) :
  Obelisk.SealedJordan.Lorentz.dot a (List.map (fun (x : α) => c * x) v) = c * Obelisk.SealedJordan.Lorentz.dot a v
-/
#guard_msgs in
#check Obelisk.SealedJordan.Lorentz.dot_scale

/--
info: 'Obelisk.SealedJordan.Lorentz.dot_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SealedJordan.Lorentz.dot_comm

/--
info: Obelisk.SealedJordan.Lorentz.dot_comm {α : Type} [Lean.Grind.Field α] (a v : List α) :
  Obelisk.SealedJordan.Lorentz.dot a v = Obelisk.SealedJordan.Lorentz.dot v a
-/
#guard_msgs in
#check Obelisk.SealedJordan.Lorentz.dot_comm

/--
info: 'Obelisk.SealedJordan.Lorentz.horizontal_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SealedJordan.Lorentz.horizontal_sum

/--
info: Obelisk.SealedJordan.Lorentz.horizontal_sum {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] (a v : List α)
  (k t : α) :
  (Obelisk.SealedJordan.Lorentz.sumTo v.length fun (i : Nat) =>
      (Obelisk.SealedApex.linearPart fun (s : α) =>
          Obelisk.SealedJordan.Lorentz.mode a t (Obelisk.SealedJordan.Lorentz.bump v i s)) *
        Obelisk.SealedApex.linearPart fun (s : α) =>
          Obelisk.SealedJordan.Lorentz.wall k t (Obelisk.SealedJordan.Lorentz.bump v i s)) =
    2 * t * Obelisk.SealedJordan.Lorentz.dot a v
-/
#guard_msgs in
#check Obelisk.SealedJordan.Lorentz.horizontal_sum

/--
info: 'Obelisk.SealedJordan.Lorentz.flux_value' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SealedJordan.Lorentz.flux_value

/--
info: Obelisk.SealedJordan.Lorentz.flux_value {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] (a v : List α)
  (k t : α) :
  Obelisk.SealedJordan.Lorentz.flux (Obelisk.SealedJordan.Lorentz.mode a) (Obelisk.SealedJordan.Lorentz.wall k) t v =
    2 * t * Obelisk.SealedJordan.Lorentz.dot a v * (1 - k * k)
-/
#guard_msgs in
#check Obelisk.SealedJordan.Lorentz.flux_value

/--
info: 'Obelisk.SealedJordan.Lorentz.three_dimensions' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SealedJordan.Lorentz.three_dimensions

/--
info: Obelisk.SealedJordan.Lorentz.three_dimensions {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] (k x y z : α) :
  Obelisk.SealedJordan.Lorentz.flux (Obelisk.SealedJordan.Lorentz.mode [1, 0]) (Obelisk.SealedJordan.Lorentz.wall k) z
      [x, y] =
    Obelisk.SealedApex.flux k x y z
-/
#guard_msgs in
#check Obelisk.SealedJordan.Lorentz.three_dimensions

/--
info: 'Obelisk.SealedJordan.Lorentz.sealed_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SealedJordan.Lorentz.sealed_iff

/--
info: Obelisk.SealedJordan.Lorentz.sealed_iff {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (a : List α) (j : Nat) (hj : a.getD j 0 ≠ 0)
  (k : α) (hk : 0 < k) :
  (∀ (t : α) (v : List α),
      v.length = a.length →
        0 < t →
          Obelisk.SealedJordan.Lorentz.wall k t v = 0 →
            Obelisk.SealedJordan.Lorentz.flux (Obelisk.SealedJordan.Lorentz.mode a)
                (Obelisk.SealedJordan.Lorentz.wall k) t v =
              0) ↔
    k * k = 1
-/
#guard_msgs in
#check Obelisk.SealedJordan.Lorentz.sealed_iff

/--
info: def Obelisk.SealedJordan.Sym.msum : {α : Type} → [Lean.Grind.Field α] → Nat → (Nat → α) → α :=
fun {α : Type} [Lean.Grind.Field α] (x : Nat) (x_1 : Nat → α) =>
  Nat.brecOn (motive := fun (x : Nat) => (Nat → α) → α) x Obelisk.SealedJordan.Sym.msum._f x_1
-/
#guard_msgs in
#print Obelisk.SealedJordan.Sym.msum

/--
info: 'Obelisk.SealedJordan.Sym.msum_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SealedJordan.Sym.msum_add

/--
info: Obelisk.SealedJordan.Sym.msum_add {α : Type} [Lean.Grind.Field α] (n : Nat) (f g : Nat → α) :
  (Obelisk.SealedJordan.Sym.msum n fun (k : Nat) => f k + g k) =
    Obelisk.SealedJordan.Sym.msum n f + Obelisk.SealedJordan.Sym.msum n g
-/
#guard_msgs in
#check Obelisk.SealedJordan.Sym.msum_add

/--
info: 'Obelisk.SealedJordan.Sym.msum_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SealedJordan.Sym.msum_single

/--
info: Obelisk.SealedJordan.Sym.msum_single {α : Type} [Lean.Grind.Field α] (n m : Nat) (c : α) :
  (Obelisk.SealedJordan.Sym.msum n fun (k : Nat) => if k = m then c else 0) = if m < n then c else 0
-/
#guard_msgs in
#check Obelisk.SealedJordan.Sym.msum_single

/--
info: def Obelisk.SealedJordan.Sym.mmul : {α : Type} →
  [Lean.Grind.Field α] → Nat → (Nat → Nat → α) → (Nat → Nat → α) → Nat → Nat → α :=
fun {α : Type} [Lean.Grind.Field α] (n : Nat) (X Y : Nat → Nat → α) (i j : Nat) =>
  Obelisk.SealedJordan.Sym.msum n fun (k : Nat) => X i k * Y k j
-/
#guard_msgs in
#print Obelisk.SealedJordan.Sym.mmul

/--
info: def Obelisk.SealedJordan.Sym.jmul : {α : Type} →
  [Lean.Grind.Field α] → Nat → (Nat → Nat → α) → (Nat → Nat → α) → Nat → Nat → α :=
fun {α : Type} [Lean.Grind.Field α] (n : Nat) (X Y : Nat → Nat → α) (i j : Nat) =>
  (Obelisk.SealedJordan.Sym.mmul n X Y i j + Obelisk.SealedJordan.Sym.mmul n Y X i j) / 2
-/
#guard_msgs in
#print Obelisk.SealedJordan.Sym.jmul

/--
info: def Obelisk.SealedJordan.Sym.E : {α : Type} → [Lean.Grind.Field α] → Nat → Nat → Nat → Nat → α :=
fun {α : Type} [Lean.Grind.Field α] (p q k l : Nat) => if k = p ∧ l = q then 1 else 0
-/
#guard_msgs in
#print Obelisk.SealedJordan.Sym.E

/--
info: 'Obelisk.SealedJordan.Sym.mmul_E' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SealedJordan.Sym.mmul_E

/--
info: Obelisk.SealedJordan.Sym.mmul_E {α : Type} [Lean.Grind.Field α] (n p q u v k l : Nat) :
  Obelisk.SealedJordan.Sym.mmul n (Obelisk.SealedJordan.Sym.E p q) (Obelisk.SealedJordan.Sym.E u v) k l =
    if k = p ∧ l = v ∧ q = u ∧ q < n then 1 else 0
-/
#guard_msgs in
#check Obelisk.SealedJordan.Sym.mmul_E

/--
info: 'Obelisk.SealedJordan.Sym.msum_congr' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SealedJordan.Sym.msum_congr

/--
info: Obelisk.SealedJordan.Sym.msum_congr {α : Type} [Lean.Grind.Field α] (n : Nat) (f g : Nat → α)
  (h : ∀ (i : Nat), i < n → f i = g i) : Obelisk.SealedJordan.Sym.msum n f = Obelisk.SealedJordan.Sym.msum n g
-/
#guard_msgs in
#check Obelisk.SealedJordan.Sym.msum_congr

/--
info: def Obelisk.SealedJordan.Sym.num : {α : Type} → [Lean.Grind.Field α] → Nat → α :=
fun {α : Type} [Lean.Grind.Field α] (x : Nat) => Nat.brecOn x Obelisk.SealedJordan.Sym.num._f
-/
#guard_msgs in
#print Obelisk.SealedJordan.Sym.num

/--
info: 'Obelisk.SealedJordan.Sym.msum_const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SealedJordan.Sym.msum_const

/--
info: Obelisk.SealedJordan.Sym.msum_const {α : Type} [Lean.Grind.Field α] (n : Nat) (c : α) :
  (Obelisk.SealedJordan.Sym.msum n fun (x : Nat) => c) = Obelisk.SealedJordan.Sym.num n * c
-/
#guard_msgs in
#check Obelisk.SealedJordan.Sym.msum_const

/--
info: 'Obelisk.SealedJordan.Sym.msum_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SealedJordan.Sym.msum_smul

/--
info: Obelisk.SealedJordan.Sym.msum_smul {α : Type} [Lean.Grind.Field α] (n : Nat) (c : α) (f : Nat → α) :
  (Obelisk.SealedJordan.Sym.msum n fun (k : Nat) => c * f k) = c * Obelisk.SealedJordan.Sym.msum n f
-/
#guard_msgs in
#check Obelisk.SealedJordan.Sym.msum_smul

/--
info: def Obelisk.SealedJordan.Sym.B : {α : Type} → [Lean.Grind.Field α] → Nat → Nat → Nat → Nat → α :=
fun {α : Type} [Lean.Grind.Field α] (p q k l : Nat) =>
  Obelisk.SealedJordan.Sym.E p q k l + Obelisk.SealedJordan.Sym.E q p k l
-/
#guard_msgs in
#print Obelisk.SealedJordan.Sym.B

/--
info: 'Obelisk.SealedJordan.Sym.jmul_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SealedJordan.Sym.jmul_self

/--
info: Obelisk.SealedJordan.Sym.jmul_self {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] (n : Nat)
  (X : Nat → Nat → α) (k l : Nat) : Obelisk.SealedJordan.Sym.jmul n X X k l = Obelisk.SealedJordan.Sym.mmul n X X k l
-/
#guard_msgs in
#check Obelisk.SealedJordan.Sym.jmul_self

/--
info: 'Obelisk.SealedJordan.Sym.diag_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SealedJordan.Sym.diag_square

/--
info: Obelisk.SealedJordan.Sym.diag_square {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] (n i k l : Nat)
  (hi : i < n) :
  Obelisk.SealedJordan.Sym.jmul n (Obelisk.SealedJordan.Sym.E i i) (Obelisk.SealedJordan.Sym.E i i) k l =
    Obelisk.SealedJordan.Sym.E i i k l
-/
#guard_msgs in
#check Obelisk.SealedJordan.Sym.diag_square

/--
info: 'Obelisk.SealedJordan.Sym.off_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SealedJordan.Sym.off_square

/--
info: Obelisk.SealedJordan.Sym.off_square {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] (n i j k l : Nat)
  (hi : i < n) (hj : j < n) (hij : i ≠ j) :
  Obelisk.SealedJordan.Sym.jmul n (Obelisk.SealedJordan.Sym.B i j) (Obelisk.SealedJordan.Sym.B i j) k l =
    Obelisk.SealedJordan.Sym.E i i k l + Obelisk.SealedJordan.Sym.E j j k l
-/
#guard_msgs in
#check Obelisk.SealedJordan.Sym.off_square

/--
info: 'Obelisk.SealedJordan.Sym.diag_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SealedJordan.Sym.diag_sum

/--
info: Obelisk.SealedJordan.Sym.diag_sum {α : Type} [Lean.Grind.Field α] (n k l : Nat) :
  (Obelisk.SealedJordan.Sym.msum n fun (i : Nat) => Obelisk.SealedJordan.Sym.E i i k l) = if k = l ∧ k < n then 1 else 0
-/
#guard_msgs in
#check Obelisk.SealedJordan.Sym.diag_sum

/--
info: 'Obelisk.SealedJordan.Sym.pair_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SealedJordan.Sym.pair_sum

/--
info: Obelisk.SealedJordan.Sym.pair_sum {α : Type} [Lean.Grind.Field α] (n k l : Nat) :
  (Obelisk.SealedJordan.Sym.msum n fun (j : Nat) =>
      Obelisk.SealedJordan.Sym.msum j fun (i : Nat) =>
        Obelisk.SealedJordan.Sym.E i i k l + Obelisk.SealedJordan.Sym.E j j k l) =
    Obelisk.SealedJordan.Sym.num (n - 1) * if k = l ∧ k < n then 1 else 0
-/
#guard_msgs in
#check Obelisk.SealedJordan.Sym.pair_sum

/--
info: 'Obelisk.SealedJordan.Sym.off_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SealedJordan.Sym.off_sum

/--
info: Obelisk.SealedJordan.Sym.off_sum {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] (n j k l : Nat) (hj : j < n) :
  (Obelisk.SealedJordan.Sym.msum j fun (i : Nat) =>
      1 / 2 * Obelisk.SealedJordan.Sym.jmul n (Obelisk.SealedJordan.Sym.B i j) (Obelisk.SealedJordan.Sym.B i j) k l) =
    1 / 2 *
      Obelisk.SealedJordan.Sym.msum j fun (i : Nat) =>
        Obelisk.SealedJordan.Sym.E i i k l + Obelisk.SealedJordan.Sym.E j j k l
-/
#guard_msgs in
#check Obelisk.SealedJordan.Sym.off_sum

/--
info: def Obelisk.SealedJordan.Sym.tr : {α : Type} → [Lean.Grind.Field α] → Nat → (Nat → Nat → α) → α :=
fun {α : Type} [Lean.Grind.Field α] (n : Nat) (X : Nat → Nat → α) =>
  Obelisk.SealedJordan.Sym.msum n fun (k : Nat) => X k k
-/
#guard_msgs in
#print Obelisk.SealedJordan.Sym.tr

/--
info: 'Obelisk.SealedJordan.Sym.tr_E' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SealedJordan.Sym.tr_E

/--
info: Obelisk.SealedJordan.Sym.tr_E {α : Type} [Lean.Grind.Field α] (n i : Nat) (hi : i < n) :
  Obelisk.SealedJordan.Sym.tr n (Obelisk.SealedJordan.Sym.E i i) = 1
-/
#guard_msgs in
#check Obelisk.SealedJordan.Sym.tr_E

/--
info: 'Obelisk.SealedJordan.Sym.norms' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SealedJordan.Sym.norms

/--
info: Obelisk.SealedJordan.Sym.norms {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] (n i j : Nat) (hi : i < n)
  (hj : j < n) (hij : i ≠ j) :
  Obelisk.SealedJordan.Sym.tr n
        (Obelisk.SealedJordan.Sym.jmul n (Obelisk.SealedJordan.Sym.E i i) (Obelisk.SealedJordan.Sym.E i i)) =
      1 ∧
    Obelisk.SealedJordan.Sym.tr n
        (Obelisk.SealedJordan.Sym.jmul n (Obelisk.SealedJordan.Sym.B i j) (Obelisk.SealedJordan.Sym.B i j)) =
      2
-/
#guard_msgs in
#check Obelisk.SealedJordan.Sym.norms

/--
info: 'Obelisk.SealedJordan.Sym.casimir' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SealedJordan.Sym.casimir

/--
info: Obelisk.SealedJordan.Sym.casimir {α : Type} [Lean.Grind.Field α] [Lean.Grind.IsCharP α 0] (n k l : Nat) :
  ((Obelisk.SealedJordan.Sym.msum n fun (i : Nat) =>
        Obelisk.SealedJordan.Sym.jmul n (Obelisk.SealedJordan.Sym.E i i) (Obelisk.SealedJordan.Sym.E i i) k l) +
      Obelisk.SealedJordan.Sym.msum n fun (j : Nat) =>
        Obelisk.SealedJordan.Sym.msum j fun (i : Nat) =>
          1 / 2 *
            Obelisk.SealedJordan.Sym.jmul n (Obelisk.SealedJordan.Sym.B i j) (Obelisk.SealedJordan.Sym.B i j) k l) =
    if k = l ∧ k < n then (Obelisk.SealedJordan.Sym.num n + 1) / 2 else 0
-/
#guard_msgs in
#check Obelisk.SealedJordan.Sym.casimir

/-! ## `Obelisk/Readings/PermanentLevel.lean` -/

/--
info: def Obelisk.PermanentCone.perm2 : {α : Type} → [Lean.Grind.CommRing α] → α → α → α → α → α :=
fun {α : Type} [Lean.Grind.CommRing α] (a b c d : α) => a * d + b * c
-/
#guard_msgs in
#print Obelisk.PermanentCone.perm2

/--
info: def Obelisk.PermanentCone.perm3 : {α : Type} → [Lean.Grind.CommRing α] → α → α → α → α → α → α → α → α → α → α :=
fun {α : Type} [Lean.Grind.CommRing α] (a b c d e f g h k : α) =>
  a * e * k + a * f * h + b * d * k + b * f * g + c * d * h + c * e * g
-/
#guard_msgs in
#print Obelisk.PermanentCone.perm3

/--
info: def Obelisk.PermanentCone.sigma2_3 : {α : Type} → [Lean.Grind.CommRing α] → α → α → α → α → α → α → α → α → α → α :=
fun {α : Type} [Lean.Grind.CommRing α] (a b c d e f g h k : α) =>
  Obelisk.PermanentCone.perm2 a b d e + Obelisk.PermanentCone.perm2 a c d f + Obelisk.PermanentCone.perm2 b c e f +
              Obelisk.PermanentCone.perm2 a b g h +
            Obelisk.PermanentCone.perm2 a c g k +
          Obelisk.PermanentCone.perm2 b c h k +
        Obelisk.PermanentCone.perm2 d e g h +
      Obelisk.PermanentCone.perm2 d f g k +
    Obelisk.PermanentCone.perm2 e f h k
-/
#guard_msgs in
#print Obelisk.PermanentCone.sigma2_3

/--
info: 'Obelisk.PermanentCone.perm2_expand' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.PermanentCone.perm2_expand

/--
info: Obelisk.PermanentCone.perm2_expand {α : Type} [Lean.Grind.CommRing α] (s a b c d : α) :
  Obelisk.PermanentCone.perm2 (1 + s * a) (1 + s * b) (1 + s * c) (1 + s * d) =
    2 + s * (a + b + c + d) + s ^ 2 * Obelisk.PermanentCone.perm2 a b c d
-/
#guard_msgs in
#check Obelisk.PermanentCone.perm2_expand

/--
info: 'Obelisk.PermanentCone.perm3_expand' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.PermanentCone.perm3_expand

/--
info: Obelisk.PermanentCone.perm3_expand {α : Type} [Lean.Grind.CommRing α] (s a b c d e f g h k : α) :
  Obelisk.PermanentCone.perm3 (1 + s * a) (1 + s * b) (1 + s * c) (1 + s * d) (1 + s * e) (1 + s * f) (1 + s * g)
      (1 + s * h) (1 + s * k) =
    6 + 2 * s * (a + b + c + d + e + f + g + h + k) + s ^ 2 * Obelisk.PermanentCone.sigma2_3 a b c d e f g h k +
      s ^ 3 * Obelisk.PermanentCone.perm3 a b c d e f g h k
-/
#guard_msgs in
#check Obelisk.PermanentCone.perm3_expand

/--
info: def Obelisk.PermanentCone.balanced : {α : Type} → [Lean.Grind.CommRing α] → α → α → α → α × α × α × α :=
fun {α : Type} [Lean.Grind.CommRing α] (D u v : α) => (D + u + v, -D + u - v, -D - u + v, D - u - v)
-/
#guard_msgs in
#print Obelisk.PermanentCone.balanced

/--
info: def Obelisk.PermanentCone.blockDet : {α : Type} → [Lean.Grind.CommRing α] → α → α → α → α :=
fun {α : Type} [Lean.Grind.CommRing α] (D u v : α) => (D + u) * (D - u) - v * v
-/
#guard_msgs in
#print Obelisk.PermanentCone.blockDet

/--
info: 'Obelisk.PermanentCone.balanced_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.PermanentCone.balanced_sum

/--
info: Obelisk.PermanentCone.balanced_sum {α : Type} [Lean.Grind.CommRing α] (D u v : α) :
  have t := Obelisk.PermanentCone.balanced D u v;
  t.fst + t.snd.fst + t.snd.snd.fst + t.snd.snd.snd = 0
-/
#guard_msgs in
#check Obelisk.PermanentCone.balanced_sum

/--
info: 'Obelisk.PermanentCone.balanced_sigma2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.PermanentCone.balanced_sigma2

/--
info: Obelisk.PermanentCone.balanced_sigma2 {α : Type} [Lean.Grind.CommRing α] (D u v : α) :
  have t := Obelisk.PermanentCone.balanced D u v;
  Obelisk.PermanentCone.perm2 t.fst t.snd.fst t.snd.snd.fst t.snd.snd.snd = 2 * Obelisk.PermanentCone.blockDet D u v ∧
    Obelisk.PermanentCone.blockDet D u v = D ^ 2 - (u ^ 2 + v ^ 2)
-/
#guard_msgs in
#check Obelisk.PermanentCone.balanced_sigma2

/--
info: 'Obelisk.PermanentCone.balanced_level_expansion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.PermanentCone.balanced_level_expansion

/--
info: Obelisk.PermanentCone.balanced_level_expansion {α : Type} [Lean.Grind.CommRing α] (s D u v : α) :
  have t := Obelisk.PermanentCone.balanced D u v;
  Obelisk.PermanentCone.perm2 (1 + s * t.fst) (1 + s * t.snd.fst) (1 + s * t.snd.snd.fst) (1 + s * t.snd.snd.snd) =
    2 + 2 * s ^ 2 * Obelisk.PermanentCone.blockDet D u v
-/
#guard_msgs in
#check Obelisk.PermanentCone.balanced_level_expansion

/--
info: 'Obelisk.PermanentCone.traceless_block_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.PermanentCone.traceless_block_square

/--
info: Obelisk.PermanentCone.traceless_block_square {α : Type} [Lean.Grind.CommRing α] (u v : α) :
  u * u + v * v = u ^ 2 + v ^ 2 ∧ u * v + v * -u = 0 ∧ v * v + -u * -u = u ^ 2 + v ^ 2
-/
#guard_msgs in
#check Obelisk.PermanentCone.traceless_block_square

/--
info: 'Obelisk.PermanentCone.sigma2_three_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.PermanentCone.sigma2_three_identity

/--
info: Obelisk.PermanentCone.sigma2_three_identity {α : Type} [Lean.Grind.CommRing α] (a b c d e f g h k : α) :
  2 * Obelisk.PermanentCone.sigma2_3 a b c d e f g h k =
    (a + b + c + d + e + f + g + h + k) ^ 2 - ((a + b + c) ^ 2 + (d + e + f) ^ 2 + (g + h + k) ^ 2) -
        ((a + d + g) ^ 2 + (b + e + h) ^ 2 + (c + f + k) ^ 2) +
      (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 + f ^ 2 + g ^ 2 + h ^ 2 + k ^ 2)
-/
#guard_msgs in
#check Obelisk.PermanentCone.sigma2_three_identity

/--
info: 'Obelisk.PermanentCone.centered_sigma2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.PermanentCone.centered_sigma2

/--
info: Obelisk.PermanentCone.centered_sigma2 {α : Type} [Lean.Grind.CommRing α] (a b c d e f g h k : α) (r1 : a + b + c = 0)
  (r2 : d + e + f = 0) (r3 : g + h + k = 0) (c1 : a + d + g = 0) (c2 : b + e + h = 0) (_c3 : c + f + k = 0) :
  2 * Obelisk.PermanentCone.sigma2_3 a b c d e f g h k =
    a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 + f ^ 2 + g ^ 2 + h ^ 2 + k ^ 2
-/
#guard_msgs in
#check Obelisk.PermanentCone.centered_sigma2

/--
info: 'Obelisk.PermanentCone.balanced_level_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.PermanentCone.balanced_level_iff

/--
info: Obelisk.PermanentCone.balanced_level_iff {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (D u v : α) :
  (∀ (s : α),
      have t := Obelisk.PermanentCone.balanced D u v;
      Obelisk.PermanentCone.perm2 (1 + s * t.fst) (1 + s * t.snd.fst) (1 + s * t.snd.snd.fst) (1 + s * t.snd.snd.snd) =
        2) ↔
    D ^ 2 = u ^ 2 + v ^ 2
-/
#guard_msgs in
#check Obelisk.PermanentCone.balanced_level_iff

/--
info: 'Obelisk.PermanentCone.real_centered_level_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.PermanentCone.real_centered_level_zero

/--
info: Obelisk.PermanentCone.real_centered_level_zero {α : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (a b c d e f g h k : α) (r1 : a + b + c = 0) (r2 : d + e + f = 0)
  (r3 : g + h + k = 0) (c1 : a + d + g = 0) (c2 : b + e + h = 0) (c3 : c + f + k = 0)
  (q : Obelisk.PermanentCone.sigma2_3 a b c d e f g h k = 0) :
  a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 ∧ g = 0 ∧ h = 0 ∧ k = 0
-/
#guard_msgs in
#check Obelisk.PermanentCone.real_centered_level_zero

/--
info: 'Obelisk.PermanentCone.complex_centered_line' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.PermanentCone.complex_centered_line

/--
info: Obelisk.PermanentCone.complex_centered_line {α : Type} [Lean.Grind.CommRing α] (i s : α) (hi : i * i = -1) :
  Obelisk.PermanentCone.perm3 (1 + s * 0) (1 + s * (1 + i)) (1 + s * (-1 - i)) (1 + s * (1 - i)) (1 + s * -1)
      (1 + s * i) (1 + s * (-1 + i)) (1 + s * -i) (1 + s * 1) =
    6
-/
#guard_msgs in
#check Obelisk.PermanentCone.complex_centered_line

/-! ## `Obelisk/Readings/Walk.lean` -/

/--
info: @[reducible] def Obelisk.Amt : Type :=
Nat → Rat × Rat
-/
#guard_msgs in
#print Obelisk.Amt

/--
info: def Obelisk.walkInit : Rat → Rat → Obelisk.Amt :=
fun (pD pX : Rat) (k : Nat) => if k = 1 then (pD, 0) else if k = 0 then (0, pX) else (0, 0)
-/
#guard_msgs in
#print Obelisk.walkInit

/--
info: def Obelisk.walkStep : Rat → Obelisk.Amt → Obelisk.Amt :=
fun (a : Rat) (u : Obelisk.Amt) (k : Nat) =>
  (if k = 0 then 0 else (1 - a) * (u (k - 1)).fst + a * (u (k - 1)).snd, (1 - a) * (u k).snd + a * (u k).fst)
-/
#guard_msgs in
#print Obelisk.walkStep

/--
info: def Obelisk.walk : Rat → Rat → Rat → Nat → Obelisk.Amt :=
fun (a pD pX : Rat) (x : Nat) => Nat.brecOn x (Obelisk.walk._f a pD pX)
-/
#guard_msgs in
#print Obelisk.walk

/--
info: def Obelisk.tot : Obelisk.Amt → Nat → Rat :=
fun (u : Obelisk.Amt) (k : Nat) => (u k).fst + (u k).snd
-/
#guard_msgs in
#print Obelisk.tot

/--
info: def Obelisk.kappa : Rat → Rat → Rat → Nat → Nat → Rat :=
fun (a pD pX : Rat) (d : Nat) =>
  match (motive := Nat → Nat → Rat) d with
  | 0 => fun (m : Nat) => if m = 0 then pD + pX else 0
  | t.succ => Obelisk.tot (Obelisk.walk a pD pX t)
-/
#guard_msgs in
#print Obelisk.kappa

/--
info: 'Obelisk.walk_support' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.walk_support

/--
info: Obelisk.walk_support (a pD pX : Rat) (t k : Nat) (hk : t + 1 < k) : Obelisk.walk a pD pX t k = (0, 0)
-/
#guard_msgs in
#check Obelisk.walk_support

/--
info: 'Obelisk.kappa_support' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.kappa_support

/--
info: Obelisk.kappa_support (a pD pX : Rat) (d m : Nat) (hm : d < m) : Obelisk.kappa a pD pX d m = 0
-/
#guard_msgs in
#check Obelisk.kappa_support

/--
info: 'Obelisk.walkStep_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.walkStep_mass

/--
info: Obelisk.walkStep_mass (a : Rat) (u : Obelisk.Amt) (n : Nat) :
  Obelisk.sumTo (n + 1) (Obelisk.tot (Obelisk.walkStep a u)) =
    Obelisk.sumTo n (Obelisk.tot u) + ((1 - a) * (u n).snd + a * (u n).fst)
-/
#guard_msgs in
#check Obelisk.walkStep_mass

/--
info: 'Obelisk.walk_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.walk_mass

/--
info: Obelisk.walk_mass (a pD pX : Rat) (t : Nat) : Obelisk.sumTo (t + 2) (Obelisk.tot (Obelisk.walk a pD pX t)) = pD + pX
-/
#guard_msgs in
#check Obelisk.walk_mass

/--
info: 'Obelisk.kappa_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.kappa_sum

/--
info: Obelisk.kappa_sum (a pD pX : Rat) (d : Nat) : Obelisk.sumTo (d + 1) (Obelisk.kappa a pD pX d) = pD + pX
-/
#guard_msgs in
#check Obelisk.kappa_sum

/--
info: 'Obelisk.kappa_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.kappa_ne_zero

/--
info: Obelisk.kappa_ne_zero (a pD pX : Rat) (hp : pD + pX ≠ 0) (d : Nat) : ∃ (m : Nat), m ≤ d ∧ Obelisk.kappa a pD pX d m ≠ 0
-/
#guard_msgs in
#check Obelisk.kappa_ne_zero

/--
info: def Obelisk.arrivalBy : (Nat → Nat → Rat) → (Nat → Nat → Rat) → Nat → Nat → Rat :=
fun (κ e : Nat → Nat → Rat) (k s : Nat) => Obelisk.sumTo (k + 1) fun (i : Nat) => κ s (k - i) * e i (i + s)
-/
#guard_msgs in
#print Obelisk.arrivalBy

/--
info: def Obelisk.unitCell : Nat → Nat → Nat → Nat → Rat :=
fun (i j x y : Nat) => if x = i ∧ y = j then 1 else 0
-/
#guard_msgs in
#print Obelisk.unitCell

/--
info: 'Obelisk.walk_arrival_outside' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.walk_arrival_outside

/--
info: Obelisk.walk_arrival_outside (a pD pX : Rat) (i j k s : Nat) (h : s ≠ j - i ∨ k < i ∨ j < k) :
  Obelisk.arrivalBy (Obelisk.kappa a pD pX) (Obelisk.unitCell i j) k s = 0
-/
#guard_msgs in
#check Obelisk.walk_arrival_outside

/--
info: 'Obelisk.table_arrival_steps_differ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.table_arrival_steps_differ

/--
info: Obelisk.table_arrival_steps_differ (a pD pX : Rat) :
  Obelisk.arrivalBy (Obelisk.kappa a pD pX) (Obelisk.ofTable Obelisk.prepI) 2 0 = 0 ∧
    Obelisk.arrivalBy (Obelisk.kappa a pD pX) (Obelisk.ofTable Obelisk.prepII) 2 0 = (pD + pX) / 2
-/
#guard_msgs in
#check Obelisk.table_arrival_steps_differ

/--
info: 'Obelisk.table_told_apart_by_arrivals' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.table_told_apart_by_arrivals

/--
info: Obelisk.table_told_apart_by_arrivals (a pD pX : Rat) (hp : pD + pX ≠ 0) :
  ∃ (k : Nat),
    ∃ (s : Nat),
      Obelisk.arrivalBy (Obelisk.kappa a pD pX) (Obelisk.ofTable Obelisk.prepI) k s ≠
        Obelisk.arrivalBy (Obelisk.kappa a pD pX) (Obelisk.ofTable Obelisk.prepII) k s
-/
#guard_msgs in
#check Obelisk.table_told_apart_by_arrivals

/--
info: 'Obelisk.exists_first_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.exists_first_nonzero

/--
info: Obelisk.exists_first_nonzero (κ : Nat → Rat) (h : ∃ (m : Nat), κ m ≠ 0) :
  ∃ (m₀ : Nat), κ m₀ ≠ 0 ∧ ∀ (m : Nat), m < m₀ → κ m = 0
-/
#guard_msgs in
#check Obelisk.exists_first_nonzero

/--
info: 'Obelisk.arrivalBy_recovers_table' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.arrivalBy_recovers_table

/--
info: Obelisk.arrivalBy_recovers_table (κ : Nat → Nat → Rat) (hκ : ∀ (s : Nat), ∃ (m : Nat), κ s m ≠ 0)
  (e e' : Nat → Nat → Rat) (h : ∀ (k s : Nat), Obelisk.arrivalBy κ e k s = Obelisk.arrivalBy κ e' k s) (i j : Nat) :
  i ≤ j → e i j = e' i j
-/
#guard_msgs in
#check Obelisk.arrivalBy_recovers_table

/--
info: 'Obelisk.walk_arrival_recovers_table' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.walk_arrival_recovers_table

/--
info: Obelisk.walk_arrival_recovers_table (a pD pX : Rat) (hp : pD + pX ≠ 0) (e e' : Nat → Nat → Rat)
  (h :
    ∀ (k s : Nat), Obelisk.arrivalBy (Obelisk.kappa a pD pX) e k s = Obelisk.arrivalBy (Obelisk.kappa a pD pX) e' k s)
  (i j : Nat) : i ≤ j → e i j = e' i j
-/
#guard_msgs in
#check Obelisk.walk_arrival_recovers_table

/--
info: 'Obelisk.walk_arrival_blind_when_shares_cancel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.walk_arrival_blind_when_shares_cancel

/--
info: Obelisk.walk_arrival_blind_when_shares_cancel (a pD pX : Rat) (hp : pD + pX = 0) (k s : Nat) :
  Obelisk.arrivalBy (Obelisk.kappa a pD pX) (Obelisk.unitCell 0 0) k s =
    Obelisk.arrivalBy (Obelisk.kappa a pD pX) (fun (x x_1 : Nat) => 0) k s
-/
#guard_msgs in
#check Obelisk.walk_arrival_blind_when_shares_cancel

/-! ## `Obelisk/Readings/SlopeMetric.lean` -/

/--
info: def Obelisk.Slope.distanceSq : {α Θ : Type} → [Lean.Grind.CommRing α] → Obelisk.Pt α Θ → Obelisk.Pt α Θ → α :=
fun {α Θ : Type} [Lean.Grind.CommRing α] (p q : Obelisk.Pt α Θ) => (p.r - q.r) ^ 2 + (p.h - q.h) ^ 2
-/
#guard_msgs in
#print Obelisk.Slope.distanceSq

/--
info: 'Obelisk.Slope.isometry_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Slope.isometry_iff

/--
info: Obelisk.Slope.isometry_iff {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (m k : α) (hm : 0 < m) (inv : m * k = 1) (θ : Θ) :
  (∀ (p q : Obelisk.Pt α Θ),
      Obelisk.Slope.distanceSq (Obelisk.Slope.slopeSwap m k p) (Obelisk.Slope.slopeSwap m k q) =
        Obelisk.Slope.distanceSq p q) ↔
    m = 1
-/
#guard_msgs in
#check Obelisk.Slope.isometry_iff

/--
info: def Obelisk.Slope.reflected : {α Θ : Type} → [Lean.Grind.CommRing α] → α → Obelisk.Pt α Θ → Obelisk.Pt α Θ → Prop :=
fun {α Θ : Type} [Lean.Grind.CommRing α] (m : α) (p q : Obelisk.Pt α Θ) =>
  q.θ = p.θ ∧ p.r + q.r = m * (2 - p.h - q.h) ∧ -m * (p.r - q.r) + (p.h - q.h) = 0
-/
#guard_msgs in
#print Obelisk.Slope.reflected

/--
info: 'Obelisk.Slope.reflection_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Slope.reflection_iff

/--
info: Obelisk.Slope.reflection_iff {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (m k : α) (hm : 0 < m) (inv : m * k = 1) (θ : Θ) :
  (∀ (p : Obelisk.Pt α Θ), Obelisk.Slope.reflected m p (Obelisk.Slope.slopeSwap m k p)) ↔ m = 1
-/
#guard_msgs in
#check Obelisk.Slope.reflection_iff

/--
info: 'Obelisk.Slope.projections_on_one_line' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Slope.projections_on_one_line

/--
info: Obelisk.Slope.projections_on_one_line {α Θ : Type} [Lean.Grind.CommRing α] (m k : α) (inv : m * k = 1)
  (p : Obelisk.Pt α Θ) :
  k * (Obelisk.Slope.radial m p).r + (Obelisk.Slope.radial m p).h = 1 ∧
    k * (Obelisk.Slope.vertical k p).r + (Obelisk.Slope.vertical k p).h = 1
-/
#guard_msgs in
#check Obelisk.Slope.projections_on_one_line

/--
info: 'Obelisk.Slope.arms_orthogonal_any_slope' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Slope.arms_orthogonal_any_slope

/--
info: Obelisk.Slope.arms_orthogonal_any_slope {α Θ : Type} [Lean.Grind.CommRing α] (m k : α) (p : Obelisk.Pt α Θ) :
  (p.r - (Obelisk.Slope.radial m p).r) * (p.r - (Obelisk.Slope.vertical k p).r) +
      (p.h - (Obelisk.Slope.radial m p).h) * (p.h - (Obelisk.Slope.vertical k p).h) =
    0
-/
#guard_msgs in
#check Obelisk.Slope.arms_orthogonal_any_slope

/--
info: 'Obelisk.Slope.projections_at_unit_slope' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Slope.projections_at_unit_slope

/--
info: Obelisk.Slope.projections_at_unit_slope {α Θ : Type} [Lean.Grind.CommRing α] (p : Obelisk.Pt α Θ) :
  Obelisk.Slope.radial 1 p = Obelisk.radialSetpoint p ∧ Obelisk.Slope.vertical 1 p = Obelisk.verticalSetpoint p
-/
#guard_msgs in
#check Obelisk.Slope.projections_at_unit_slope

/--
info: 'Obelisk.Slope.one_fortyfive_rule' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Slope.one_fortyfive_rule

/--
info: Obelisk.Slope.one_fortyfive_rule {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α] [Std.IsLinearOrder α]
  [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (m k : α) (hm : 0 < m) (hk : 0 < k) (inv : m * k = 1) (θ : Θ) :
  ((∀ (p : Obelisk.Pt α Θ),
        Obelisk.Slope.cell m k p → p.r - (Obelisk.Slope.radial m p).r = p.h - (Obelisk.Slope.vertical k p).h) ↔
      m = 1) ∧
    ((∀ (p : Obelisk.Pt α Θ), Obelisk.Slope.cell m k p ↔ Obelisk.IsCell p) ↔ m = 1) ∧
      ((∀ (p q : Obelisk.Pt α Θ),
            Obelisk.Slope.distanceSq (Obelisk.Slope.slopeSwap m k p) (Obelisk.Slope.slopeSwap m k q) =
              Obelisk.Slope.distanceSq p q) ↔
          m = 1) ∧
        ((∀ (p : Obelisk.Pt α Θ), Obelisk.Slope.reflected m p (Obelisk.Slope.slopeSwap m k p)) ↔ m = 1)
-/
#guard_msgs in
#check Obelisk.Slope.one_fortyfive_rule

/--
info: def Obelisk.Slope.foldedRatio : {Θ : Type} → Rat → Obelisk.Pt Rat Θ → Rat :=
fun {Θ : Type} (k : Rat) (p : Obelisk.Pt Rat Θ) => min (1 - p.h) (k * p.r) / max (1 - p.h) (k * p.r)
-/
#guard_msgs in
#print Obelisk.Slope.foldedRatio

/--
info: 'Obelisk.Slope.slopeSwap_preserves_ratio' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Slope.slopeSwap_preserves_ratio

/--
info: Obelisk.Slope.slopeSwap_preserves_ratio {Θ : Type} (m k : Rat) (inv : m * k = 1) (p : Obelisk.Pt Rat Θ) :
  Obelisk.Slope.foldedRatio k (Obelisk.Slope.slopeSwap m k p) = Obelisk.Slope.foldedRatio k p
-/
#guard_msgs in
#check Obelisk.Slope.slopeSwap_preserves_ratio

/--
info: def Obelisk.Slope.reflectLine : {Θ : Type} → Rat → Obelisk.Pt Rat Θ → Obelisk.Pt Rat Θ :=
fun {Θ : Type} (m : Rat) (p : Obelisk.Pt Rat Θ) =>
  have δ := (p.r - m * (1 - p.h)) / (1 + m ^ 2);
  { r := p.r - 2 * δ, θ := p.θ, h := p.h - 2 * m * δ }
-/
#guard_msgs in
#print Obelisk.Slope.reflectLine

/--
info: 'Obelisk.Slope.reflected_iff_eq_reflectLine' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Slope.reflected_iff_eq_reflectLine

/--
info: Obelisk.Slope.reflected_iff_eq_reflectLine {Θ : Type} (m : Rat) (p q : Obelisk.Pt Rat Θ) :
  Obelisk.Slope.reflected m p q ↔ q = Obelisk.Slope.reflectLine m p
-/
#guard_msgs in
#check Obelisk.Slope.reflected_iff_eq_reflectLine

/--
info: 'Obelisk.Slope.slopeSwap_eq_reflectLine_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Slope.slopeSwap_eq_reflectLine_iff

/--
info: Obelisk.Slope.slopeSwap_eq_reflectLine_iff {Θ : Type} (m k : Rat) (hm : 0 < m) (inv : m * k = 1) (θ : Θ) :
  (∀ (p : Obelisk.Pt Rat Θ), Obelisk.Slope.slopeSwap m k p = Obelisk.Slope.reflectLine m p) ↔ m = 1
-/
#guard_msgs in
#check Obelisk.Slope.slopeSwap_eq_reflectLine_iff

/--
info: def Obelisk.Slope.signedSlice : Rat → Rat → Rat → Prop :=
fun (m r D : Rat) => 0 ≤ D ∧ -(m * D) ≤ r ∧ r ≤ m * D
-/
#guard_msgs in
#print Obelisk.Slope.signedSlice

/--
info: def Obelisk.Slope.dualSlice : Rat → Rat → Rat → Rat → Prop :=
fun (c m s E : Rat) => ∀ (r D : Rat), Obelisk.Slope.signedSlice m r D → 0 ≤ r * s + c * D * E
-/
#guard_msgs in
#print Obelisk.Slope.dualSlice

/--
info: 'Obelisk.Slope.cone_iff_signedSlice' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Slope.cone_iff_signedSlice

/--
info: Obelisk.Slope.cone_iff_signedSlice {Θ : Type} (m : Rat) (hm : 0 < m) (p : Obelisk.Pt Rat Θ) (hr : 0 ≤ p.r) :
  Obelisk.Slope.cone m p ↔ 0 ≤ p.h ∧ Obelisk.Slope.signedSlice m p.r (1 - p.h)
-/
#guard_msgs in
#check Obelisk.Slope.cone_iff_signedSlice

/--
info: 'Obelisk.Slope.dual_signed_slice' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Slope.dual_signed_slice

/--
info: Obelisk.Slope.dual_signed_slice (c m : Rat) (hc : 0 < c) (hm : 0 < m) (s E : Rat) :
  Obelisk.Slope.dualSlice c m s E ↔ Obelisk.Slope.signedSlice (c / m) s E
-/
#guard_msgs in
#check Obelisk.Slope.dual_signed_slice

/--
info: 'Obelisk.Slope.signed_slice_self_dual_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Slope.signed_slice_self_dual_iff

/--
info: Obelisk.Slope.signed_slice_self_dual_iff (c m : Rat) (hc : 0 < c) (hm : 0 < m) :
  (∀ (r D : Rat), Obelisk.Slope.dualSlice c m r D ↔ Obelisk.Slope.signedSlice m r D) ↔ m ^ 2 = c
-/
#guard_msgs in
#check Obelisk.Slope.signed_slice_self_dual_iff

/--
info: 'Obelisk.Slope.euclidean_slice_self_dual_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Slope.euclidean_slice_self_dual_iff

/--
info: Obelisk.Slope.euclidean_slice_self_dual_iff (m : Rat) (hm : 0 < m) :
  (∀ (r D : Rat), Obelisk.Slope.dualSlice 1 m r D ↔ Obelisk.Slope.signedSlice m r D) ↔ m = 1
-/
#guard_msgs in
#check Obelisk.Slope.euclidean_slice_self_dual_iff

/--
info: 'Obelisk.Slope.one_fortyfive_rule_rat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Slope.one_fortyfive_rule_rat

/--
info: Obelisk.Slope.one_fortyfive_rule_rat {Θ : Type} (m : Rat) (hm : 0 < m) (θ : Θ) :
  ((∀ (p : Obelisk.Pt Rat Θ),
        Obelisk.Slope.cell m m⁻¹ p → p.r - (Obelisk.Slope.radial m p).r = p.h - (Obelisk.Slope.vertical m⁻¹ p).h) ↔
      m = 1) ∧
    ((∀ (p : Obelisk.Pt Rat Θ), Obelisk.Slope.slopeSwap m m⁻¹ p = Obelisk.Slope.reflectLine m p) ↔ m = 1) ∧
      ((∀ (r D : Rat), Obelisk.Slope.dualSlice 1 m r D ↔ Obelisk.Slope.signedSlice m r D) ↔ m = 1)
-/
#guard_msgs in
#check Obelisk.Slope.one_fortyfive_rule_rat
