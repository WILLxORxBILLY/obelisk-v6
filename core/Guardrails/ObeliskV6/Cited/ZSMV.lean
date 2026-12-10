import ObeliskV6.Cited.ZSMV

/-! # Guard entries for `ObeliskV6.Cited.ZSMV`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Cited.ZSMV — `ObeliskV6/Cited/ZSMV.lean` -/

/--
info: def ObeliskV6.Cited.ZSMV.Eq_4_4 : Nat → (Nat → Nat) → (Nat → Rat) → Prop :=
fun (size : Nat) (dsq : Nat → Nat) (e : Nat → Rat) =>
  ∀ (a : Nat), a < size → e a = (↑(List.map dsq (List.range size)).sum : Rat) / (↑(dsq a) : Rat)
-/
#guard_msgs in
#print ObeliskV6.Cited.ZSMV.Eq_4_4
