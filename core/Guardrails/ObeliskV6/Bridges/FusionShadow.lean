import ObeliskV6.Bridges.FusionShadow

/-! # Guard entries for `ObeliskV6.Bridges.FusionShadow`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.FusionShadow — `ObeliskV6/Bridges/FusionShadow.lean` -/

/--
info: 'ObeliskV6.Bridges.FusionShadow.no_return_of_kernel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.FusionShadow.no_return_of_kernel

/--
info: ObeliskV6.Bridges.FusionShadow.no_return_of_kernel (n : Nat) (A : Obelisk.Readings.Dynamics.ChanceTable) (v : Nat → Rat)
  (k : Nat) (hk : k < n) (hv : v k ≠ 0) (hA : ∀ (i : Nat), i < n → (Obelisk.sumTo n fun (j : Nat) => A i j * v j) = 0) :
  ¬∃ (K : Obelisk.Readings.Dynamics.ChanceTable), Obelisk.Readings.Dynamics.Joins n K A Obelisk.Readings.Dynamics.idT
-/
#guard_msgs in
#check ObeliskV6.Bridges.FusionShadow.no_return_of_kernel

/--
info: def ObeliskV6.Bridges.FusionShadow.charCheck : ObeliskV6.Fusion.FusionRing → (Nat → Nat → Int) → Bool :=
fun (F : ObeliskV6.Fusion.FusionRing) (chi : Nat → Nat → Int) =>
  (List.range F.size).all fun (k : Nat) =>
    (List.range F.size).all fun (a : Nat) =>
      (List.range F.size).all fun (b : Nat) =>
        chi k a * chi k b ==
          List.foldl (fun (acc : Int) (c : Nat) => acc + (↑(F.N a b c) : Int) * chi k c) 0 (List.range F.size)
-/
#guard_msgs in
#print ObeliskV6.Bridges.FusionShadow.charCheck

/--
info: def ObeliskV6.Bridges.FusionShadow.orthCheck : Nat → (Nat → Nat → Int) → Bool :=
fun (n : Nat) (chi : Nat → Nat → Int) =>
  (List.range n).all fun (k : Nat) =>
    (List.range n).all fun (l : Nat) =>
      k == l || List.foldl (fun (acc : Int) (a : Nat) => acc + chi k a * chi l a) 0 (List.range n) == 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.FusionShadow.orthCheck

/--
info: def ObeliskV6.Bridges.FusionShadow.normSq : Nat → (Nat → Nat → Int) → Nat → Int :=
fun (n : Nat) (chi : Nat → Nat → Int) (k : Nat) =>
  List.foldl (fun (acc : Int) (a : Nat) => acc + chi k a * chi k a) 0 (List.range n)
-/
#guard_msgs in
#print ObeliskV6.Bridges.FusionShadow.normSq

/--
info: def ObeliskV6.Bridges.FusionShadow.shadow : Nat → (Nat → Nat → Int) → Obelisk.Readings.Dynamics.ChanceTable :=
fun (n : Nat) (chi : Nat → Nat → Int) (a k : Nat) =>
  (↑(chi k a * chi k a) : Rat) / (↑(ObeliskV6.Bridges.FusionShadow.normSq n chi k) : Rat)
-/
#guard_msgs in
#print ObeliskV6.Bridges.FusionShadow.shadow

/--
info: def ObeliskV6.Bridges.FusionShadow.shadowProcess : Nat →
  (Nat → Nat → Int) → Nat → Obelisk.Readings.Dynamics.ChanceTable :=
fun (n : Nat) (chi : Nat → Nat → Int) (x : Nat) =>
  match x with
  | 1 => ObeliskV6.Bridges.FusionShadow.shadow n chi
  | x => Obelisk.Readings.Dynamics.idT
-/
#guard_msgs in
#print ObeliskV6.Bridges.FusionShadow.shadowProcess

/--
info: def ObeliskV6.Bridges.FusionShadow.repS3Chi : Nat → Nat → Int :=
fun (x x_1 : Nat) =>
  match x, x_1 with
  | 0, a => if a = 2 then 2 else 1
  | 1, a => if a = 0 then 1 else if a = 1 then -1 else 0
  | x, a => if a = 2 then -1 else 1
-/
#guard_msgs in
#print ObeliskV6.Bridges.FusionShadow.repS3Chi

/--
info: 'ObeliskV6.Bridges.FusionShadow.repS3_chars' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.FusionShadow.repS3_chars

/--
info: ObeliskV6.Bridges.FusionShadow.repS3_chars :
  ObeliskV6.Bridges.FusionShadow.charCheck ObeliskV6.Fusion.repS3 ObeliskV6.Bridges.FusionShadow.repS3Chi = true
-/
#guard_msgs in
#check ObeliskV6.Bridges.FusionShadow.repS3_chars

/--
info: 'ObeliskV6.Bridges.FusionShadow.repS3_orth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.FusionShadow.repS3_orth

/--
info: ObeliskV6.Bridges.FusionShadow.repS3_orth :
  ObeliskV6.Bridges.FusionShadow.orthCheck 3 ObeliskV6.Bridges.FusionShadow.repS3Chi = true
-/
#guard_msgs in
#check ObeliskV6.Bridges.FusionShadow.repS3_orth

/--
info: 'ObeliskV6.Bridges.FusionShadow.repS3_shadow_stochastic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.FusionShadow.repS3_shadow_stochastic

/--
info: ObeliskV6.Bridges.FusionShadow.repS3_shadow_stochastic :
  Obelisk.Readings.Dynamics.Stochastic 3
    (ObeliskV6.Bridges.FusionShadow.shadow 3 ObeliskV6.Bridges.FusionShadow.repS3Chi)
-/
#guard_msgs in
#check ObeliskV6.Bridges.FusionShadow.repS3_shadow_stochastic

/--
info: 'ObeliskV6.Bridges.FusionShadow.repS3_shadow_kernel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.FusionShadow.repS3_shadow_kernel

/--
info: ObeliskV6.Bridges.FusionShadow.repS3_shadow_kernel (i : Nat) :
  i < 3 →
    (Obelisk.sumTo 3 fun (j : Nat) =>
        ObeliskV6.Bridges.FusionShadow.shadow 3 ObeliskV6.Bridges.FusionShadow.repS3Chi i j * if j = 2 then -2 else 1) =
      0
-/
#guard_msgs in
#check ObeliskV6.Bridges.FusionShadow.repS3_shadow_kernel

/--
info: 'ObeliskV6.Bridges.FusionShadow.repS3_shadow_indivisible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.FusionShadow.repS3_shadow_indivisible

/--
info: ObeliskV6.Bridges.FusionShadow.repS3_shadow_indivisible :
  Obelisk.Readings.Dynamics.Indivisible 3
    (ObeliskV6.Bridges.FusionShadow.shadowProcess 3 ObeliskV6.Bridges.FusionShadow.repS3Chi)
-/
#guard_msgs in
#check ObeliskV6.Bridges.FusionShadow.repS3_shadow_indivisible

/--
info: def ObeliskV6.Bridges.FusionShadow.tyKleinChi : Nat → Nat → Int :=
fun (x x_1 : Nat) =>
  match x, x_1 with
  | 0, a => if a = 4 then 2 else 1
  | 1, a => if a = 4 then -2 else 1
  | 2, a => if a = 4 then 0 else if a = 1 ∨ a = 3 then -1 else 1
  | 3, a => if a = 4 then 0 else if a = 2 ∨ a = 3 then -1 else 1
  | x, a => if a = 4 then 0 else if a = 1 ∨ a = 2 then -1 else 1
-/
#guard_msgs in
#print ObeliskV6.Bridges.FusionShadow.tyKleinChi

/--
info: 'ObeliskV6.Bridges.FusionShadow.tyKlein_chars' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.FusionShadow.tyKlein_chars

/--
info: ObeliskV6.Bridges.FusionShadow.tyKlein_chars :
  ObeliskV6.Bridges.FusionShadow.charCheck ObeliskV6.Fusion.tyKlein ObeliskV6.Bridges.FusionShadow.tyKleinChi = true
-/
#guard_msgs in
#check ObeliskV6.Bridges.FusionShadow.tyKlein_chars

/--
info: 'ObeliskV6.Bridges.FusionShadow.tyKlein_orth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.FusionShadow.tyKlein_orth

/--
info: ObeliskV6.Bridges.FusionShadow.tyKlein_orth :
  ObeliskV6.Bridges.FusionShadow.orthCheck 5 ObeliskV6.Bridges.FusionShadow.tyKleinChi = true
-/
#guard_msgs in
#check ObeliskV6.Bridges.FusionShadow.tyKlein_orth

/--
info: 'ObeliskV6.Bridges.FusionShadow.tyKlein_shadow_stochastic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.FusionShadow.tyKlein_shadow_stochastic

/--
info: ObeliskV6.Bridges.FusionShadow.tyKlein_shadow_stochastic :
  Obelisk.Readings.Dynamics.Stochastic 5
    (ObeliskV6.Bridges.FusionShadow.shadow 5 ObeliskV6.Bridges.FusionShadow.tyKleinChi)
-/
#guard_msgs in
#check ObeliskV6.Bridges.FusionShadow.tyKlein_shadow_stochastic

/--
info: 'ObeliskV6.Bridges.FusionShadow.tyKlein_shadow_indivisible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.FusionShadow.tyKlein_shadow_indivisible

/--
info: ObeliskV6.Bridges.FusionShadow.tyKlein_shadow_indivisible :
  Obelisk.Readings.Dynamics.Indivisible 5
    (ObeliskV6.Bridges.FusionShadow.shadowProcess 5 ObeliskV6.Bridges.FusionShadow.tyKleinChi)
-/
#guard_msgs in
#check ObeliskV6.Bridges.FusionShadow.tyKlein_shadow_indivisible
