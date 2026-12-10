import ObeliskV6.Cocycles.SpinRing

/-! # Guard entries for `ObeliskV6.Cocycles.SpinRing`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Cocycles.SpinRing — `ObeliskV6/Cocycles/SpinRing.lean` -/

/--
info: def ObeliskV6.Cocycles.SpinRing.xorTo : (Nat → Bool) → Nat → Bool :=
fun (e : Nat → Bool) (x : Nat) => Nat.brecOn x (ObeliskV6.Cocycles.SpinRing.xorTo._f e)
-/
#guard_msgs in
#print ObeliskV6.Cocycles.SpinRing.xorTo

/--
info: def ObeliskV6.Cocycles.SpinRing.prefixPot : (Nat → Bool) → Nat → Bool :=
fun (e : Nat → Bool) (i : Nat) => ObeliskV6.Cocycles.SpinRing.xorTo e i
-/
#guard_msgs in
#print ObeliskV6.Cocycles.SpinRing.prefixPot

/--
info: 'ObeliskV6.Cocycles.SpinRing.path_one' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.SpinRing.path_one

/--
info: ObeliskV6.Cocycles.SpinRing.path_one (e : Nat → Bool) (m : Nat) :
  ∃ (v : Nat → Bool), ∀ (i : Nat), i + 1 < m → e i = (v i ^^ v (i + 1))
-/
#guard_msgs in
#check ObeliskV6.Cocycles.SpinRing.path_one

/--
info: def ObeliskV6.Cocycles.SpinRing.holonomy : (Nat → Bool) → Nat → Bool :=
fun (e : Nat → Bool) (m : Nat) => ObeliskV6.Cocycles.SpinRing.xorTo e m
-/
#guard_msgs in
#print ObeliskV6.Cocycles.SpinRing.holonomy

/--
info: def ObeliskV6.Cocycles.SpinRing.RingCoboundary : (Nat → Bool) → Nat → Prop :=
fun (e : Nat → Bool) (m : Nat) => ∃ (v : Nat → Bool), ∀ (i : Nat), i < m → e i = (v i ^^ v ((i + 1) % m))
-/
#guard_msgs in
#print ObeliskV6.Cocycles.SpinRing.RingCoboundary

/--
info: 'ObeliskV6.Cocycles.SpinRing.xorTo_telescope' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.SpinRing.xorTo_telescope

/--
info: ObeliskV6.Cocycles.SpinRing.xorTo_telescope (v : Nat → Bool) (k : Nat) :
  ObeliskV6.Cocycles.SpinRing.xorTo (fun (i : Nat) => v i ^^ v (i + 1)) k = (v 0 ^^ v k)
-/
#guard_msgs in
#check ObeliskV6.Cocycles.SpinRing.xorTo_telescope

/--
info: 'ObeliskV6.Cocycles.SpinRing.xorTo_congr' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.SpinRing.xorTo_congr

/--
info: ObeliskV6.Cocycles.SpinRing.xorTo_congr (e f : Nat → Bool) (k : Nat) :
  (∀ (i : Nat), i < k → e i = f i) → ObeliskV6.Cocycles.SpinRing.xorTo e k = ObeliskV6.Cocycles.SpinRing.xorTo f k
-/
#guard_msgs in
#check ObeliskV6.Cocycles.SpinRing.xorTo_congr

/--
info: 'ObeliskV6.Cocycles.SpinRing.xorTo_xor' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.SpinRing.xorTo_xor

/--
info: ObeliskV6.Cocycles.SpinRing.xorTo_xor (e f : Nat → Bool) (k : Nat) :
  ObeliskV6.Cocycles.SpinRing.xorTo (fun (i : Nat) => e i ^^ f i) k =
    (ObeliskV6.Cocycles.SpinRing.xorTo e k ^^ ObeliskV6.Cocycles.SpinRing.xorTo f k)
-/
#guard_msgs in
#check ObeliskV6.Cocycles.SpinRing.xorTo_xor

/--
info: 'ObeliskV6.Cocycles.SpinRing.ring_coboundary_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.SpinRing.ring_coboundary_iff

/--
info: ObeliskV6.Cocycles.SpinRing.ring_coboundary_iff (e : Nat → Bool) (m : Nat) (hm : 0 < m) :
  ObeliskV6.Cocycles.SpinRing.RingCoboundary e m ↔ ObeliskV6.Cocycles.SpinRing.holonomy e m = false
-/
#guard_msgs in
#check ObeliskV6.Cocycles.SpinRing.ring_coboundary_iff

/--
info: 'ObeliskV6.Cocycles.SpinRing.ring_same_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.SpinRing.ring_same_iff

/--
info: ObeliskV6.Cocycles.SpinRing.ring_same_iff (e f : Nat → Bool) (m : Nat) (hm : 0 < m) :
  ObeliskV6.Cocycles.SpinRing.RingCoboundary (fun (i : Nat) => e i ^^ f i) m ↔
    ObeliskV6.Cocycles.SpinRing.holonomy e m = ObeliskV6.Cocycles.SpinRing.holonomy f m
-/
#guard_msgs in
#check ObeliskV6.Cocycles.SpinRing.ring_same_iff

/--
info: def ObeliskV6.Cocycles.SpinRing.marked : Nat → Bool :=
fun (i : Nat) => i == 0
-/
#guard_msgs in
#print ObeliskV6.Cocycles.SpinRing.marked

/--
info: 'ObeliskV6.Cocycles.SpinRing.ring_two' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.SpinRing.ring_two

/--
info: ObeliskV6.Cocycles.SpinRing.ring_two (m : Nat) (hm : 0 < m) :
  ObeliskV6.Cocycles.SpinRing.holonomy (fun (x : Nat) => false) m = false ∧
    ObeliskV6.Cocycles.SpinRing.holonomy ObeliskV6.Cocycles.SpinRing.marked m = true
-/
#guard_msgs in
#check ObeliskV6.Cocycles.SpinRing.ring_two

/--
info: 'ObeliskV6.Cocycles.SpinRing.sum_over_structures' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Cocycles.SpinRing.sum_over_structures

/--
info: ObeliskV6.Cocycles.SpinRing.sum_over_structures (g : Bool → Int) (s : Bool) :
  g (false ^^ s) + g (true ^^ s) = g false + g true
-/
#guard_msgs in
#check ObeliskV6.Cocycles.SpinRing.sum_over_structures
