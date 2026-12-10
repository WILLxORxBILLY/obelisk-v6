import ObeliskV6.Cocycles.Loop

/-! # Guard entries for `ObeliskV6.Cocycles.Loop`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## Cocycles: the coboundary and the loop sum — `ObeliskV6/Cocycles/Loop.lean` -/

/--
info: def ObeliskV6.Cocycles.cob : {α : Type} →
  [Lean.Grind.CommRing α] → {n : Nat} → (Fin n → Fin n → α) → Fin n → Fin n → Fin n → α :=
fun {α : Type} [Lean.Grind.CommRing α] {n : Nat} (β : Fin n → Fin n → α) (a b c : Fin n) =>
  β b c - β (a + b) c + β a (b + c) - β a b
-/
#guard_msgs in
#print ObeliskV6.Cocycles.cob

/--
info: def ObeliskV6.Cocycles.loop : {α : Type} →
  [Lean.Grind.CommRing α] → {n : Nat} → (Fin n → Fin n → Fin n → α) → Fin n → Fin n → α :=
fun {α : Type} [Lean.Grind.CommRing α] {n : Nat} (f : Fin n → Fin n → Fin n → α) (a c : Fin n) =>
  ObeliskV6.Sums.fsum n fun (b : Fin n) => f a b c
-/
#guard_msgs in
#print ObeliskV6.Cocycles.loop

/--
info: 'ObeliskV6.Cocycles.loop_kills_coboundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.loop_kills_coboundary

/--
info: ObeliskV6.Cocycles.loop_kills_coboundary {α : Type} [Lean.Grind.CommRing α] {n : Nat} (β : Fin n → Fin n → α)
  (a c : Fin n) : ObeliskV6.Cocycles.loop (ObeliskV6.Cocycles.cob β) a c = 0
-/
#guard_msgs in
#check ObeliskV6.Cocycles.loop_kills_coboundary
