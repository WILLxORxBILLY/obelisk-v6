import Obelisk.Readings.Games.Linking

/-! # Guard entries for `Obelisk.Readings.Games.Linking`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## Obelisk.Readings.Games.Linking — `Obelisk/Readings/Games/Linking.lean` -/

/--
info: inductive Obelisk.Games.Contact : Type
number of parameters: 0
constructors:
Obelisk.Games.Contact.shared : Obelisk.Games.Contact
Obelisk.Games.Contact.linked : Obelisk.Games.Contact
Obelisk.Games.Contact.unlinked : Obelisk.Games.Contact
-/
#guard_msgs in
#print Obelisk.Games.Contact

/--
info: def Obelisk.Games.contact : Obelisk.ExteriorField.Excitation Rat →
  Obelisk.ExteriorField.Excitation Rat → Obelisk.Games.Contact :=
fun (E F : Obelisk.ExteriorField.Excitation Rat) =>
  if Obelisk.SharedPorts.resultant E F = 0 then Obelisk.Games.Contact.shared
  else if Obelisk.SharedPorts.resultant E F < 0 then Obelisk.Games.Contact.linked else Obelisk.Games.Contact.unlinked
-/
#guard_msgs in
#print Obelisk.Games.contact

/--
info: 'Obelisk.Games.contact_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.contact_symm

/--
info: Obelisk.Games.contact_symm (E F : Obelisk.ExteriorField.Excitation Rat) :
  Obelisk.Games.contact F E = Obelisk.Games.contact E F
-/
#guard_msgs in
#check Obelisk.Games.contact_symm

/--
info: 'Obelisk.Games.contact_shared_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.contact_shared_iff

/--
info: Obelisk.Games.contact_shared_iff (E F : Obelisk.ExteriorField.Excitation Rat) :
  Obelisk.Games.contact E F = Obelisk.Games.Contact.shared ↔ Obelisk.SharedPorts.Shares E F
-/
#guard_msgs in
#check Obelisk.Games.contact_shared_iff

/--
info: 'Obelisk.Games.contact_linked_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.contact_linked_iff

/--
info: Obelisk.Games.contact_linked_iff (E F : Obelisk.ExteriorField.Excitation Rat) :
  Obelisk.Games.contact E F = Obelisk.Games.Contact.linked ↔ Obelisk.SharedPorts.Linked E F
-/
#guard_msgs in
#check Obelisk.Games.contact_linked_iff

/--
info: 'Obelisk.Games.contact_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.contact_self

/--
info: Obelisk.Games.contact_self (E : Obelisk.ExteriorField.Excitation Rat) :
  Obelisk.Games.contact E E = Obelisk.Games.Contact.shared
-/
#guard_msgs in
#check Obelisk.Games.contact_self

/--
info: def Obelisk.Games.contactTable : (Obelisk.Games.Contact → Rat) →
  (Nat → Obelisk.ExteriorField.Excitation Rat) → Obelisk.Games.Table Nat Rat :=
fun (f : Obelisk.Games.Contact → Rat) (pop : Nat → Obelisk.ExteriorField.Excitation Rat) (i j : Nat) =>
  f (Obelisk.Games.contact (pop i) (pop j))
-/
#guard_msgs in
#print Obelisk.Games.contactTable

/--
info: 'Obelisk.Games.contactTable_commonInterest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.contactTable_commonInterest

/--
info: Obelisk.Games.contactTable_commonInterest (f : Obelisk.Games.Contact → Rat)
  (pop : Nat → Obelisk.ExteriorField.Excitation Rat) : Obelisk.Games.CommonInterest (Obelisk.Games.contactTable f pop)
-/
#guard_msgs in
#check Obelisk.Games.contactTable_commonInterest

/--
info: 'Obelisk.Games.contactTable_zeroSum_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.contactTable_zeroSum_iff

/--
info: Obelisk.Games.contactTable_zeroSum_iff (f : Obelisk.Games.Contact → Rat)
  (pop : Nat → Obelisk.ExteriorField.Excitation Rat) :
  Obelisk.Games.ZeroSum (Obelisk.Games.contactTable f pop) ↔ ∀ (i j : Nat), Obelisk.Games.contactTable f pop i j = 0
-/
#guard_msgs in
#check Obelisk.Games.contactTable_zeroSum_iff

/--
info: 'Obelisk.Games.pay_swapFixed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.pay_swapFixed

/--
info: Obelisk.Games.pay_swapFixed (s t q r : Rat) :
  Obelisk.Games.pay { a := s, b := t, c := t, d := s } q r - Obelisk.Games.pay { a := s, b := t, c := t, d := s } r r =
    (q - r) * ((r + r - 1) * (s - t))
-/
#guard_msgs in
#check Obelisk.Games.pay_swapFixed

/--
info: 'Obelisk.Games.swapFixed_ess_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.swapFixed_ess_iff

/--
info: Obelisk.Games.swapFixed_ess_iff (s t h : Rat) (hh : h + h = 1) :
  Obelisk.Games.IsESS { a := s, b := t, c := t, d := s } h ↔ s < t
-/
#guard_msgs in
#check Obelisk.Games.swapFixed_ess_iff

/--
info: 'Obelisk.Games.pair_contact_ess_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.pair_contact_ess_iff

/--
info: Obelisk.Games.pair_contact_ess_iff (f : Obelisk.Games.Contact → Rat) (E F : Obelisk.ExteriorField.Excitation Rat)
  (h : Rat) (hh : h + h = 1) :
  Obelisk.Games.IsESS
      { a := f (Obelisk.Games.contact E E), b := f (Obelisk.Games.contact E F), c := f (Obelisk.Games.contact F E),
        d := f (Obelisk.Games.contact F F) }
      h ↔
    f Obelisk.Games.Contact.shared < f (Obelisk.Games.contact E F)
-/
#guard_msgs in
#check Obelisk.Games.pair_contact_ess_iff

/--
info: 'Obelisk.Games.orientation_free_field' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Games.orientation_free_field

/--
info: Obelisk.Games.orientation_free_field {P : Type} [DecidableEq P] (m : Nat) (a b : Nat → P) (κ x : Nat → Rat) (i : Nat) :
  x i * (1 - x i) * (Obelisk.Games.ecost m a b x i (b i) - κ i - (Obelisk.Games.ecost m a b x i (a i) - κ i)) =
    Obelisk.Games.rep m a b x i
-/
#guard_msgs in
#check Obelisk.Games.orientation_free_field
