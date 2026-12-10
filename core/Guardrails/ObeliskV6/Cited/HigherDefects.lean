import ObeliskV6.Cited.HigherDefects

/-! # Guard entries for `ObeliskV6.Cited.HigherDefects`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Cited.HigherDefects — `core/ObeliskV6/Cited/HigherDefects.lean` -/

/--
info: def ObeliskV6.Cited.HigherDefects.TYClassification : Prop → (Bool → Prop) → Prop :=
fun (chiOK : Prop) (exists_ : Bool → Prop) => chiOK → ∀ (ε : Bool), exists_ ε
-/
#guard_msgs in
#print ObeliskV6.Cited.HigherDefects.TYClassification

/--
info: def ObeliskV6.Cited.HigherDefects.dualityDegreeOK : Nat → Nat → Bool :=
fun (d q : Nat) => 2 * q + 2 == d
-/
#guard_msgs in
#print ObeliskV6.Cited.HigherDefects.dualityDegreeOK

/--
info: 'ObeliskV6.Cited.HigherDefects.zero_form_in_four' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Cited.HigherDefects.zero_form_in_four

/--
info: ObeliskV6.Cited.HigherDefects.zero_form_in_four : ObeliskV6.Cited.HigherDefects.dualityDegreeOK 4 0 = false
-/
#guard_msgs in
#check ObeliskV6.Cited.HigherDefects.zero_form_in_four

/--
info: 'ObeliskV6.Cited.HigherDefects.one_form_in_four' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Cited.HigherDefects.one_form_in_four

/--
info: ObeliskV6.Cited.HigherDefects.one_form_in_four : ObeliskV6.Cited.HigherDefects.dualityDegreeOK 4 1 = true
-/
#guard_msgs in
#check ObeliskV6.Cited.HigherDefects.one_form_in_four

/--
info: 'ObeliskV6.Cited.HigherDefects.zero_form_in_two' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Cited.HigherDefects.zero_form_in_two

/--
info: ObeliskV6.Cited.HigherDefects.zero_form_in_two : ObeliskV6.Cited.HigherDefects.dualityDegreeOK 2 0 = true
-/
#guard_msgs in
#check ObeliskV6.Cited.HigherDefects.zero_form_in_two

/--
info: def ObeliskV6.Cited.HigherDefects.higherGaugingAllowed : Nat → Nat → Bool :=
fun (p q : Nat) => decide (p ≤ q + 1)
-/
#guard_msgs in
#print ObeliskV6.Cited.HigherDefects.higherGaugingAllowed

/--
info: 'ObeliskV6.Cited.HigherDefects.zero_form_on_codim_one' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Cited.HigherDefects.zero_form_on_codim_one

/--
info: ObeliskV6.Cited.HigherDefects.zero_form_on_codim_one : ObeliskV6.Cited.HigherDefects.higherGaugingAllowed 1 0 = true
-/
#guard_msgs in
#check ObeliskV6.Cited.HigherDefects.zero_form_on_codim_one
