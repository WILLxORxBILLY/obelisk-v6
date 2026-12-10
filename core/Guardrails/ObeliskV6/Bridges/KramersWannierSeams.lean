import ObeliskV6.Bridges.KramersWannierSeams

/-! # Guard entries for `ObeliskV6.Bridges.KramersWannierSeams`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.KramersWannierSeams — `ObeliskV6/Bridges/KramersWannierSeams.lean` -/

/--
info: def ObeliskV6.Bridges.KramersWannierSeams.Z : (Nat → Bool) → Nat → Bool :=
fun (X : Nat → Bool) (x : Nat) => Nat.brecOn x (ObeliskV6.Bridges.KramersWannierSeams.Z._f X)
-/
#guard_msgs in
#print ObeliskV6.Bridges.KramersWannierSeams.Z

/--
info: def ObeliskV6.Bridges.KramersWannierSeams.U : (Nat → Bool) → Nat → Nat → Bool :=
fun (X : Nat → Bool) (a b : Nat) =>
  ObeliskV6.Bridges.KramersWannierSeams.Z X a ^^ ObeliskV6.Bridges.KramersWannierSeams.Z X b
-/
#guard_msgs in
#print ObeliskV6.Bridges.KramersWannierSeams.U

/--
info: 'ObeliskV6.Bridges.KramersWannierSeams.seam_is_coboundary' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.KramersWannierSeams.seam_is_coboundary

/--
info: ObeliskV6.Bridges.KramersWannierSeams.seam_is_coboundary (X : Nat → Bool) (i : Nat) :
  X i = (ObeliskV6.Bridges.KramersWannierSeams.Z X i ^^ ObeliskV6.Bridges.KramersWannierSeams.Z X (i + 1))
-/
#guard_msgs in
#check ObeliskV6.Bridges.KramersWannierSeams.seam_is_coboundary

/--
info: def ObeliskV6.Bridges.KramersWannierSeams.seamXor : (Nat → Bool) → Nat → Nat → Bool :=
fun (X : Nat → Bool) (a x : Nat) => Nat.brecOn x (ObeliskV6.Bridges.KramersWannierSeams.seamXor._f X a)
-/
#guard_msgs in
#print ObeliskV6.Bridges.KramersWannierSeams.seamXor

/--
info: 'ObeliskV6.Bridges.KramersWannierSeams.interval_endpoints' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.KramersWannierSeams.interval_endpoints

/--
info: ObeliskV6.Bridges.KramersWannierSeams.interval_endpoints (X : Nat → Bool) (a m : Nat) :
  ObeliskV6.Bridges.KramersWannierSeams.seamXor X a m =
    (ObeliskV6.Bridges.KramersWannierSeams.Z X a ^^ ObeliskV6.Bridges.KramersWannierSeams.Z X (a + m))
-/
#guard_msgs in
#check ObeliskV6.Bridges.KramersWannierSeams.interval_endpoints

/--
info: 'ObeliskV6.Bridges.KramersWannierSeams.interval_field_flat' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.KramersWannierSeams.interval_field_flat

/--
info: ObeliskV6.Bridges.KramersWannierSeams.interval_field_flat (X : Nat → Bool) (n i j k : Nat) :
  i < n →
    j < n →
      k < n →
        (ObeliskV6.Bridges.KramersWannierSeams.U X i j ^^ ObeliskV6.Bridges.KramersWannierSeams.U X j k ^^
            ObeliskV6.Bridges.KramersWannierSeams.U X k i) =
          false
-/
#guard_msgs in
#check ObeliskV6.Bridges.KramersWannierSeams.interval_field_flat

/--
info: 'ObeliskV6.Bridges.KramersWannierSeams.interval_field_coboundary' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.KramersWannierSeams.interval_field_coboundary

/--
info: ObeliskV6.Bridges.KramersWannierSeams.interval_field_coboundary (X : Nat → Bool) (n : Nat) :
  ∃ (v : Nat → Bool), ∀ (i j : Nat), i < n → j < n → ObeliskV6.Bridges.KramersWannierSeams.U X i j = (v i ^^ v j)
-/
#guard_msgs in
#check ObeliskV6.Bridges.KramersWannierSeams.interval_field_coboundary

/--
info: 'ObeliskV6.Bridges.KramersWannierSeams.seam_of_prefix' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.KramersWannierSeams.seam_of_prefix

/--
info: ObeliskV6.Bridges.KramersWannierSeams.seam_of_prefix (X Y : Nat → Bool)
  (h : ∀ (j : Nat), ObeliskV6.Bridges.KramersWannierSeams.Z X j = ObeliskV6.Bridges.KramersWannierSeams.Z Y j)
  (i : Nat) : X i = Y i
-/
#guard_msgs in
#check ObeliskV6.Bridges.KramersWannierSeams.seam_of_prefix

/--
info: 'ObeliskV6.Bridges.KramersWannierSeams.prefix_injective' depends on axioms: [Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.KramersWannierSeams.prefix_injective

/--
info: ObeliskV6.Bridges.KramersWannierSeams.prefix_injective (X Y : Nat → Bool)
  (h : ObeliskV6.Bridges.KramersWannierSeams.Z X = ObeliskV6.Bridges.KramersWannierSeams.Z Y) : X = Y
-/
#guard_msgs in
#check ObeliskV6.Bridges.KramersWannierSeams.prefix_injective

/--
info: 'ObeliskV6.Bridges.KramersWannierSeams.prefix_surjective' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.KramersWannierSeams.prefix_surjective

/--
info: ObeliskV6.Bridges.KramersWannierSeams.prefix_surjective (W : Nat → Bool) (h0 : W 0 = false) (j : Nat) :
  ObeliskV6.Bridges.KramersWannierSeams.Z (fun (i : Nat) => W i ^^ W (i + 1)) j = W j
-/
#guard_msgs in
#check ObeliskV6.Bridges.KramersWannierSeams.prefix_surjective

/--
info: def ObeliskV6.Bridges.KramersWannierSeams.Xop : Nat → Nat → Nat → Int :=
fun (j s' s : Nat) => if s' = s ^^^ 2 ^ j then 1 else 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.KramersWannierSeams.Xop

/--
info: def ObeliskV6.Bridges.KramersWannierSeams.ZZop : Nat → Nat → Nat → Nat → Int :=
fun (N j s' s : Nat) =>
  if s' = s then
    if (ObeliskV6.Fusion.KramersWannier.bit s j + ObeliskV6.Fusion.KramersWannier.bit s ((j + 1) % N)) % 2 = 0 then 1
    else -1
  else 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.KramersWannierSeams.ZZop

/--
info: 'ObeliskV6.Bridges.KramersWannierSeams.intertwine_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.KramersWannierSeams.intertwine_three

/--
info: ObeliskV6.Bridges.KramersWannierSeams.intertwine_three :
  ((List.range 3).all fun (j : Nat) =>
      ObeliskV6.Fusion.KramersWannier.allEq 8
        (ObeliskV6.Fusion.KramersWannier.mul 8 (ObeliskV6.Bridges.KramersWannierSeams.Xop j)
          (ObeliskV6.Fusion.KramersWannier.D 3))
        (ObeliskV6.Fusion.KramersWannier.mul 8 (ObeliskV6.Fusion.KramersWannier.D 3)
          (ObeliskV6.Bridges.KramersWannierSeams.ZZop 3 j))) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.KramersWannierSeams.intertwine_three

/--
info: 'ObeliskV6.Bridges.KramersWannierSeams.intertwine_four' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.KramersWannierSeams.intertwine_four

/--
info: ObeliskV6.Bridges.KramersWannierSeams.intertwine_four :
  ((List.range 4).all fun (j : Nat) =>
      ObeliskV6.Fusion.KramersWannier.allEq 16
        (ObeliskV6.Fusion.KramersWannier.mul 16 (ObeliskV6.Bridges.KramersWannierSeams.Xop j)
          (ObeliskV6.Fusion.KramersWannier.D 4))
        (ObeliskV6.Fusion.KramersWannier.mul 16 (ObeliskV6.Fusion.KramersWannier.D 4)
          (ObeliskV6.Bridges.KramersWannierSeams.ZZop 4 j))) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.KramersWannierSeams.intertwine_four
