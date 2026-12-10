import ObeliskV6.Cited.CausalFermion

/-! # Guard entries for `ObeliskV6.Cited.CausalFermion`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Cited.CausalFermion — `core/ObeliskV6/Cited/CausalFermion.lean` -/

/--
info: def ObeliskV6.Cited.CausalFermion.lagrangian : Nat → List Rat → Rat :=
fun (n : Nat) (a : List Rat) => (List.map (fun (x : Rat) => x * x) a).sum - a.sum * a.sum / (2 * (↑n : Rat))
-/
#guard_msgs in
#print ObeliskV6.Cited.CausalFermion.lagrangian

/--
info: def ObeliskV6.Cited.CausalFermion.Spacelike : List Rat → Prop :=
fun (a : List Rat) => ∀ (x : Rat), x ∈ a → ∀ (y : Rat), y ∈ a → x = y
-/
#guard_msgs in
#print ObeliskV6.Cited.CausalFermion.Spacelike

/--
info: def ObeliskV6.Cited.CausalFermion.Timelike : Prop → List Rat → Prop :=
fun (allReal : Prop) (a : List Rat) => ¬ObeliskV6.Cited.CausalFermion.Spacelike a ∧ allReal
-/
#guard_msgs in
#print ObeliskV6.Cited.CausalFermion.Timelike

/--
info: def ObeliskV6.Cited.CausalFermion.Lightlike : Prop → List Rat → Prop :=
fun (allReal : Prop) (a : List Rat) => ¬ObeliskV6.Cited.CausalFermion.Spacelike a ∧ ¬allReal
-/
#guard_msgs in
#print ObeliskV6.Cited.CausalFermion.Lightlike
