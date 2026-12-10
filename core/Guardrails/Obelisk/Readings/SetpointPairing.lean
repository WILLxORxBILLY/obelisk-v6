import Obelisk.Readings.SetpointPairing

/-! # Guard entries for `Obelisk.Readings.SetpointPairing`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## `Obelisk/Readings/SetpointPairing.lean` -/

/--
info: @[reducible] def Obelisk.SetpointPairing.Prep : Type → Type :=
fun (α : Type) => List (α × α)
-/
#guard_msgs in
#print Obelisk.SetpointPairing.Prep

/--
info: def Obelisk.SetpointPairing.radialRecord : {α : Type} → Obelisk.SetpointPairing.Prep α → List α :=
fun {α : Type} (P : Obelisk.SetpointPairing.Prep α) => List.map Prod.fst P
-/
#guard_msgs in
#print Obelisk.SetpointPairing.radialRecord

/--
info: def Obelisk.SetpointPairing.verticalRecord : {α : Type} → Obelisk.SetpointPairing.Prep α → List α :=
fun {α : Type} (P : Obelisk.SetpointPairing.Prep α) => List.map Prod.snd P
-/
#guard_msgs in
#print Obelisk.SetpointPairing.verticalRecord

/--
info: def Obelisk.SetpointPairing.prepP : {α : Type} → α → α → α → α → Obelisk.SetpointPairing.Prep α :=
fun {α : Type} (a b c d : α) => [(a, c), (b, d)]
-/
#guard_msgs in
#print Obelisk.SetpointPairing.prepP

/--
info: def Obelisk.SetpointPairing.prepQ : {α : Type} → α → α → α → α → Obelisk.SetpointPairing.Prep α :=
fun {α : Type} (a b c d : α) => [(a, d), (b, c)]
-/
#guard_msgs in
#print Obelisk.SetpointPairing.prepQ

/--
info: 'Obelisk.SetpointPairing.setpoint_pairing_without_labels' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SetpointPairing.setpoint_pairing_without_labels

/--
info: Obelisk.SetpointPairing.setpoint_pairing_without_labels {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (a b c d : α) (θ : Θ) (h0 : 0 < a)
  (hab : a < b) (hbc : b < c) (hcd : c < d) (hd : d ≤ 1) :
  (∀ (e : α × α), e ∈ Obelisk.SetpointPairing.prepP a b c d → Obelisk.IsCell (Obelisk.ofPair e.fst e.snd θ)) ∧
    (∀ (e : α × α), e ∈ Obelisk.SetpointPairing.prepQ a b c d → Obelisk.IsCell (Obelisk.ofPair e.fst e.snd θ)) ∧
      Obelisk.SetpointPairing.radialRecord (Obelisk.SetpointPairing.prepP a b c d) =
          Obelisk.SetpointPairing.radialRecord (Obelisk.SetpointPairing.prepQ a b c d) ∧
        (Obelisk.SetpointPairing.verticalRecord (Obelisk.SetpointPairing.prepP a b c d)).Perm
            (Obelisk.SetpointPairing.verticalRecord (Obelisk.SetpointPairing.prepQ a b c d)) ∧
          (a, c) ∈ Obelisk.SetpointPairing.prepP a b c d ∧
            ¬(a, c) ∈ Obelisk.SetpointPairing.prepQ a b c d ∧
              ¬List.Perm (Obelisk.SetpointPairing.prepP a b c d) (Obelisk.SetpointPairing.prepQ a b c d)
-/
#guard_msgs in
#check Obelisk.SetpointPairing.setpoint_pairing_without_labels

/--
info: 'Obelisk.SetpointPairing.interleaved_cell_not_admissible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.SetpointPairing.interleaved_cell_not_admissible

/--
info: Obelisk.SetpointPairing.interleaved_cell_not_admissible {α Θ : Type} [Lean.Grind.CommRing α] [LE α] [LT α]
  [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [Lean.Grind.OrderedRing α] (b c : α) (θ : Θ) (hcb : c < b) :
  ¬Obelisk.IsCell (Obelisk.ofPair b c θ)
-/
#guard_msgs in
#check Obelisk.SetpointPairing.interleaved_cell_not_admissible
