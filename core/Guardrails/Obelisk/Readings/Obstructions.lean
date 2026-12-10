import Obelisk.Readings.Obstructions

/-! # Guard entries for `Obelisk.Readings.Obstructions`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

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

/-! ## Obelisk.Readings.Obstructions — `Obelisk/Readings/Obstructions.lean` -/

/--
info: structure Obelisk.Cart (α : Type) : Type
number of parameters: 1
fields:
  Obelisk.Cart.u : α
  Obelisk.Cart.v : α
  Obelisk.Cart.h : α
constructor:
  Obelisk.Cart.mk {α : Type} (u v h : α) : Obelisk.Cart α
-/
#guard_msgs in
#print Obelisk.Cart
