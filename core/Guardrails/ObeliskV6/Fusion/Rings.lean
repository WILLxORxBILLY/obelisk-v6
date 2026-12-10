import ObeliskV6.Fusion.Rings

/-! # Guard entries for `ObeliskV6.Fusion.Rings`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Fusion.Rings — `ObeliskV6/Fusion/Rings.lean` -/

/--
info: def ObeliskV6.Fusion.sumTo : (Nat → Nat) → Nat → Nat :=
fun (f : Nat → Nat) (x : Nat) => Nat.brecOn x (ObeliskV6.Fusion.sumTo._f f)
-/
#guard_msgs in
#print ObeliskV6.Fusion.sumTo

/--
info: def ObeliskV6.Fusion.allTo : Nat → (Nat → Bool) → Bool :=
fun (m : Nat) (p : Nat → Bool) => (List.range m).all p
-/
#guard_msgs in
#print ObeliskV6.Fusion.allTo

/--
info: 'ObeliskV6.Fusion.allTo_spec' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.allTo_spec

/--
info: ObeliskV6.Fusion.allTo_spec {m : Nat} {p : Nat → Bool} (h : ObeliskV6.Fusion.allTo m p = true) {i : Nat} (hi : i < m) :
  p i = true
-/
#guard_msgs in
#check ObeliskV6.Fusion.allTo_spec

/--
info: 'ObeliskV6.Fusion.allTo_intro' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.allTo_intro

/--
info: ObeliskV6.Fusion.allTo_intro {m : Nat} {p : Nat → Bool} (h : ∀ (i : Nat), i < m → p i = true) :
  ObeliskV6.Fusion.allTo m p = true
-/
#guard_msgs in
#check ObeliskV6.Fusion.allTo_intro

/--
info: 'ObeliskV6.Fusion.sumTo_congr' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.sumTo_congr

/--
info: ObeliskV6.Fusion.sumTo_congr (f g : Nat → Nat) (m : Nat) :
  (∀ (i : Nat), i < m → f i = g i) → ObeliskV6.Fusion.sumTo f m = ObeliskV6.Fusion.sumTo g m
-/
#guard_msgs in
#check ObeliskV6.Fusion.sumTo_congr

/--
info: 'ObeliskV6.Fusion.sumTo_eq_one_of_single' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.sumTo_eq_one_of_single

/--
info: ObeliskV6.Fusion.sumTo_eq_one_of_single (f : Nat → Nat) (j : Nat) (hf : f j = 1) (h0 : ∀ (i : Nat), i ≠ j → f i = 0)
  (m : Nat) : j < m → ObeliskV6.Fusion.sumTo f m = 1
-/
#guard_msgs in
#check ObeliskV6.Fusion.sumTo_eq_one_of_single

/--
info: structure ObeliskV6.Fusion.Table : Type
number of parameters: 0
fields:
  ObeliskV6.Fusion.Table.size : Nat
  ObeliskV6.Fusion.Table.N : Nat → Nat → Nat → Nat
  ObeliskV6.Fusion.Table.dual : Nat → Nat
constructor:
  ObeliskV6.Fusion.Table.mk (size : Nat) (N : Nat → Nat → Nat → Nat) (dual : Nat → Nat) : ObeliskV6.Fusion.Table
-/
#guard_msgs in
#print ObeliskV6.Fusion.Table

/--
info: def ObeliskV6.Fusion.Table.unitCheck : ObeliskV6.Fusion.Table → Bool :=
fun (T : ObeliskV6.Fusion.Table) =>
  ObeliskV6.Fusion.allTo T.size fun (a : Nat) =>
    ObeliskV6.Fusion.allTo T.size fun (b : Nat) =>
      (T.N 0 a b == if a = b then 1 else 0) && T.N a 0 b == if a = b then 1 else 0
-/
#guard_msgs in
#print ObeliskV6.Fusion.Table.unitCheck

/--
info: def ObeliskV6.Fusion.Table.dualCheck : ObeliskV6.Fusion.Table → Bool :=
fun (T : ObeliskV6.Fusion.Table) =>
  ObeliskV6.Fusion.allTo T.size fun (a : Nat) => decide (T.dual a < T.size) && T.dual (T.dual a) == a
-/
#guard_msgs in
#print ObeliskV6.Fusion.Table.dualCheck

/--
info: def ObeliskV6.Fusion.Table.basedCheck : ObeliskV6.Fusion.Table → Bool :=
fun (T : ObeliskV6.Fusion.Table) =>
  ObeliskV6.Fusion.allTo T.size fun (a : Nat) =>
    ObeliskV6.Fusion.allTo T.size fun (b : Nat) => T.N a b 0 == if b = T.dual a then 1 else 0
-/
#guard_msgs in
#print ObeliskV6.Fusion.Table.basedCheck

/--
info: def ObeliskV6.Fusion.Table.assocCheck : ObeliskV6.Fusion.Table → Bool :=
fun (T : ObeliskV6.Fusion.Table) =>
  ObeliskV6.Fusion.allTo T.size fun (a : Nat) =>
    ObeliskV6.Fusion.allTo T.size fun (b : Nat) =>
      ObeliskV6.Fusion.allTo T.size fun (c : Nat) =>
        ObeliskV6.Fusion.allTo T.size fun (d : Nat) =>
          ObeliskV6.Fusion.sumTo (fun (e : Nat) => T.N a b e * T.N e c d) T.size ==
            ObeliskV6.Fusion.sumTo (fun (e : Nat) => T.N b c e * T.N a e d) T.size
-/
#guard_msgs in
#print ObeliskV6.Fusion.Table.assocCheck

/--
info: def ObeliskV6.Fusion.Table.frobCheck : ObeliskV6.Fusion.Table → Bool :=
fun (T : ObeliskV6.Fusion.Table) =>
  ObeliskV6.Fusion.allTo T.size fun (a : Nat) =>
    ObeliskV6.Fusion.allTo T.size fun (b : Nat) =>
      ObeliskV6.Fusion.allTo T.size fun (c : Nat) => T.N a b c == T.N (T.dual a) c b
-/
#guard_msgs in
#print ObeliskV6.Fusion.Table.frobCheck

/--
info: structure ObeliskV6.Fusion.FusionRing : Type
number of parameters: 0
parents:
  ObeliskV6.Fusion.FusionRing.toTable : ObeliskV6.Fusion.Table
fields:
  ObeliskV6.Fusion.Table.size : Nat
  ObeliskV6.Fusion.Table.N : Nat → Nat → Nat → Nat
  ObeliskV6.Fusion.Table.dual : Nat → Nat
  ObeliskV6.Fusion.FusionRing.size_pos : 0 < self.size
  ObeliskV6.Fusion.FusionRing.unit_ok : self.unitCheck = true
  ObeliskV6.Fusion.FusionRing.dual_ok : self.dualCheck = true
  ObeliskV6.Fusion.FusionRing.based_ok : self.basedCheck = true
  ObeliskV6.Fusion.FusionRing.assoc_ok : self.assocCheck = true
  ObeliskV6.Fusion.FusionRing.frob_ok : self.frobCheck = true
constructor:
  ObeliskV6.Fusion.FusionRing.mk (toTable : ObeliskV6.Fusion.Table) (size_pos : 0 < toTable.size)
    (unit_ok : toTable.unitCheck = true) (dual_ok : toTable.dualCheck = true) (based_ok : toTable.basedCheck = true)
    (assoc_ok : toTable.assocCheck = true) (frob_ok : toTable.frobCheck = true) : ObeliskV6.Fusion.FusionRing
field notation resolution order:
  ObeliskV6.Fusion.FusionRing, ObeliskV6.Fusion.Table
-/
#guard_msgs in
#print ObeliskV6.Fusion.FusionRing

/--
info: 'ObeliskV6.Fusion.FusionRing.unit_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.FusionRing.unit_left

/--
info: ObeliskV6.Fusion.FusionRing.unit_left (F : ObeliskV6.Fusion.FusionRing) {a b : Nat} (ha : a < F.size)
  (hb : b < F.size) : F.N 0 a b = if a = b then 1 else 0
-/
#guard_msgs in
#check ObeliskV6.Fusion.FusionRing.unit_left

/--
info: 'ObeliskV6.Fusion.FusionRing.unit_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.FusionRing.unit_right

/--
info: ObeliskV6.Fusion.FusionRing.unit_right (F : ObeliskV6.Fusion.FusionRing) {a b : Nat} (ha : a < F.size)
  (hb : b < F.size) : F.N a 0 b = if a = b then 1 else 0
-/
#guard_msgs in
#check ObeliskV6.Fusion.FusionRing.unit_right

/--
info: 'ObeliskV6.Fusion.FusionRing.dual_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.FusionRing.dual_lt

/--
info: ObeliskV6.Fusion.FusionRing.dual_lt (F : ObeliskV6.Fusion.FusionRing) {a : Nat} (ha : a < F.size) : F.dual a < F.size
-/
#guard_msgs in
#check ObeliskV6.Fusion.FusionRing.dual_lt

/--
info: 'ObeliskV6.Fusion.FusionRing.dual_dual' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.FusionRing.dual_dual

/--
info: ObeliskV6.Fusion.FusionRing.dual_dual (F : ObeliskV6.Fusion.FusionRing) {a : Nat} (ha : a < F.size) :
  F.dual (F.dual a) = a
-/
#guard_msgs in
#check ObeliskV6.Fusion.FusionRing.dual_dual

/--
info: 'ObeliskV6.Fusion.FusionRing.based' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.FusionRing.based

/--
info: ObeliskV6.Fusion.FusionRing.based (F : ObeliskV6.Fusion.FusionRing) {a b : Nat} (ha : a < F.size) (hb : b < F.size) :
  F.N a b 0 = if b = F.dual a then 1 else 0
-/
#guard_msgs in
#check ObeliskV6.Fusion.FusionRing.based

/--
info: 'ObeliskV6.Fusion.FusionRing.assoc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.FusionRing.assoc

/--
info: ObeliskV6.Fusion.FusionRing.assoc (F : ObeliskV6.Fusion.FusionRing) {a b c d : Nat} (ha : a < F.size) (hb : b < F.size)
  (hc : c < F.size) (hd : d < F.size) :
  ObeliskV6.Fusion.sumTo (fun (e : Nat) => F.N a b e * F.N e c d) F.size =
    ObeliskV6.Fusion.sumTo (fun (e : Nat) => F.N b c e * F.N a e d) F.size
-/
#guard_msgs in
#check ObeliskV6.Fusion.FusionRing.assoc

/--
info: 'ObeliskV6.Fusion.FusionRing.frob' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.FusionRing.frob

/--
info: ObeliskV6.Fusion.FusionRing.frob (F : ObeliskV6.Fusion.FusionRing) {a b c : Nat} (ha : a < F.size) (hb : b < F.size)
  (hc : c < F.size) : F.N a b c = F.N (F.dual a) c b
-/
#guard_msgs in
#check ObeliskV6.Fusion.FusionRing.frob

/--
info: def ObeliskV6.Fusion.FusionRing.outcomes : ObeliskV6.Fusion.FusionRing → Nat → Nat → Nat :=
fun (F : ObeliskV6.Fusion.FusionRing) (a b : Nat) => ObeliskV6.Fusion.sumTo (F.N a b) F.size
-/
#guard_msgs in
#print ObeliskV6.Fusion.FusionRing.outcomes

/--
info: def ObeliskV6.Fusion.FusionRing.Invertible : ObeliskV6.Fusion.FusionRing → Nat → Prop :=
fun (F : ObeliskV6.Fusion.FusionRing) (a : Nat) => F.outcomes a (F.dual a) = 1
-/
#guard_msgs in
#print ObeliskV6.Fusion.FusionRing.Invertible

/--
info: 'ObeliskV6.Fusion.FusionRing.unit_once' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.FusionRing.unit_once

/--
info: ObeliskV6.Fusion.FusionRing.unit_once (F : ObeliskV6.Fusion.FusionRing) {a : Nat} (ha : a < F.size) :
  F.N a (F.dual a) 0 = 1
-/
#guard_msgs in
#check ObeliskV6.Fusion.FusionRing.unit_once

/--
info: 'ObeliskV6.Fusion.FusionRing.invertible_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.FusionRing.invertible_iff

/--
info: ObeliskV6.Fusion.FusionRing.invertible_iff (F : ObeliskV6.Fusion.FusionRing) {a : Nat} (ha : a < F.size) :
  F.Invertible a ↔ ∀ (c : Nat), 0 < c → c < F.size → F.N a (F.dual a) c = 0
-/
#guard_msgs in
#check ObeliskV6.Fusion.FusionRing.invertible_iff

/--
info: 'ObeliskV6.Fusion.FusionRing.unit_invertible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.FusionRing.unit_invertible

/--
info: ObeliskV6.Fusion.FusionRing.unit_invertible (F : ObeliskV6.Fusion.FusionRing) : F.Invertible 0
-/
#guard_msgs in
#check ObeliskV6.Fusion.FusionRing.unit_invertible

/--
info: def ObeliskV6.Fusion.vecTable : Nat → ObeliskV6.Fusion.Table :=
fun (n : Nat) =>
  { size := n, N := fun (a b c : Nat) => if (a + b) % n = c then 1 else 0, dual := fun (a : Nat) => (n - a) % n }
-/
#guard_msgs in
#print ObeliskV6.Fusion.vecTable

/--
info: def ObeliskV6.Fusion.tyTable : Nat → ObeliskV6.Fusion.Table :=
fun (n : Nat) =>
  { size := n + 1,
    N := fun (a b c : Nat) =>
      if a < n ∧ b < n then if c = (a + b) % n then 1 else 0
      else if a < n ∨ b < n then if c = n then 1 else 0 else if c < n then 1 else 0,
    dual := fun (a : Nat) => if a < n then (n - a) % n else n }
-/
#guard_msgs in
#print ObeliskV6.Fusion.tyTable

/--
info: def ObeliskV6.Fusion.tyKleinTable : ObeliskV6.Fusion.Table :=
{ size := 5,
  N := fun (a b c : Nat) =>
    if a < 4 ∧ b < 4 then if c = a ^^^ b then 1 else 0
    else if a < 4 ∨ b < 4 then if c = 4 then 1 else 0 else if c < 4 then 1 else 0,
  dual := fun (a : Nat) => a }
-/
#guard_msgs in
#print ObeliskV6.Fusion.tyKleinTable

/--
info: def ObeliskV6.Fusion.isingTable : ObeliskV6.Fusion.Table :=
{ size := 3,
  N := fun (a b c : Nat) =>
    if a = 0 then if b = c then 1 else 0
    else
      if b = 0 then if a = c then 1 else 0
      else
        if a = 1 ∧ b = 1 then if c = 0 then 1 else 0
        else if a = 2 ∧ b = 2 then if c = 2 then 0 else 1 else if c = 2 then 1 else 0,
  dual := fun (a : Nat) => a }
-/
#guard_msgs in
#print ObeliskV6.Fusion.isingTable

/--
info: def ObeliskV6.Fusion.fibTable : ObeliskV6.Fusion.Table :=
{ size := 2,
  N := fun (a b c : Nat) => if a = 0 then if b = c then 1 else 0 else if b = 0 then if a = c then 1 else 0 else 1,
  dual := fun (a : Nat) => a }
-/
#guard_msgs in
#print ObeliskV6.Fusion.fibTable

/--
info: def ObeliskV6.Fusion.repS3Table : ObeliskV6.Fusion.Table :=
{ size := 3,
  N := fun (a b c : Nat) =>
    if a = 0 then if b = c then 1 else 0
    else
      if b = 0 then if a = c then 1 else 0
      else if a = 1 ∧ b = 1 then if c = 0 then 1 else 0 else if a = 2 ∧ b = 2 then 1 else if c = 2 then 1 else 0,
  dual := fun (a : Nat) => a }
-/
#guard_msgs in
#print ObeliskV6.Fusion.repS3Table

/--
info: def ObeliskV6.Fusion.FusionRing.ofChecks : (T : ObeliskV6.Fusion.Table) →
  0 < T.size →
    T.unitCheck = true →
      T.dualCheck = true →
        T.basedCheck = true → T.assocCheck = true → T.frobCheck = true → ObeliskV6.Fusion.FusionRing :=
fun (T : ObeliskV6.Fusion.Table) (h0 : 0 < T.size) (h1 : T.unitCheck = true) (h2 : T.dualCheck = true)
    (h3 : T.basedCheck = true) (h4 : T.assocCheck = true) (h5 : T.frobCheck = true) =>
  { toTable := T, size_pos := h0, unit_ok := h1, dual_ok := h2, based_ok := h3, assoc_ok := h4, frob_ok := h5 }
-/
#guard_msgs in
#print ObeliskV6.Fusion.FusionRing.ofChecks

/--
info: def ObeliskV6.Fusion.vec1 : ObeliskV6.Fusion.FusionRing :=
ObeliskV6.Fusion.FusionRing.ofChecks (ObeliskV6.Fusion.vecTable 1) ObeliskV6.Fusion.vec1._proof_1
  ObeliskV6.Fusion.vec1._proof_2 ObeliskV6.Fusion.vec1._proof_3 ObeliskV6.Fusion.vec1._proof_4
  ObeliskV6.Fusion.vec1._proof_5 ObeliskV6.Fusion.vec1._proof_6
-/
#guard_msgs in
#print ObeliskV6.Fusion.vec1

/--
info: def ObeliskV6.Fusion.vec2 : ObeliskV6.Fusion.FusionRing :=
ObeliskV6.Fusion.FusionRing.ofChecks (ObeliskV6.Fusion.vecTable 2) ObeliskV6.Fusion.vec2._proof_1
  ObeliskV6.Fusion.vec2._proof_2 ObeliskV6.Fusion.vec2._proof_3 ObeliskV6.Fusion.vec2._proof_4
  ObeliskV6.Fusion.vec2._proof_5 ObeliskV6.Fusion.vec2._proof_6
-/
#guard_msgs in
#print ObeliskV6.Fusion.vec2

/--
info: def ObeliskV6.Fusion.vec3 : ObeliskV6.Fusion.FusionRing :=
ObeliskV6.Fusion.FusionRing.ofChecks (ObeliskV6.Fusion.vecTable 3) ObeliskV6.Fusion.vec3._proof_1
  ObeliskV6.Fusion.vec3._proof_2 ObeliskV6.Fusion.vec3._proof_3 ObeliskV6.Fusion.vec3._proof_4
  ObeliskV6.Fusion.vec3._proof_5 ObeliskV6.Fusion.vec3._proof_6
-/
#guard_msgs in
#print ObeliskV6.Fusion.vec3

/--
info: def ObeliskV6.Fusion.vec4 : ObeliskV6.Fusion.FusionRing :=
ObeliskV6.Fusion.FusionRing.ofChecks (ObeliskV6.Fusion.vecTable 4) ObeliskV6.Fusion.vec4._proof_1
  ObeliskV6.Fusion.vec4._proof_2 ObeliskV6.Fusion.vec4._proof_3 ObeliskV6.Fusion.vec4._proof_4
  ObeliskV6.Fusion.vec4._proof_5 ObeliskV6.Fusion.vec4._proof_6
-/
#guard_msgs in
#print ObeliskV6.Fusion.vec4

/--
info: def ObeliskV6.Fusion.vec5 : ObeliskV6.Fusion.FusionRing :=
ObeliskV6.Fusion.FusionRing.ofChecks (ObeliskV6.Fusion.vecTable 5) ObeliskV6.Fusion.vec5._proof_1
  ObeliskV6.Fusion.vec5._proof_2 ObeliskV6.Fusion.vec5._proof_3 ObeliskV6.Fusion.vec5._proof_4
  ObeliskV6.Fusion.vec5._proof_5 ObeliskV6.Fusion.vec5._proof_6
-/
#guard_msgs in
#print ObeliskV6.Fusion.vec5

/--
info: def ObeliskV6.Fusion.ty1 : ObeliskV6.Fusion.FusionRing :=
ObeliskV6.Fusion.FusionRing.ofChecks (ObeliskV6.Fusion.tyTable 1) ObeliskV6.Fusion.ty1._proof_1
  ObeliskV6.Fusion.ty1._proof_2 ObeliskV6.Fusion.ty1._proof_3 ObeliskV6.Fusion.ty1._proof_4
  ObeliskV6.Fusion.ty1._proof_5 ObeliskV6.Fusion.ty1._proof_6
-/
#guard_msgs in
#print ObeliskV6.Fusion.ty1

/--
info: def ObeliskV6.Fusion.ty2 : ObeliskV6.Fusion.FusionRing :=
ObeliskV6.Fusion.FusionRing.ofChecks (ObeliskV6.Fusion.tyTable 2) ObeliskV6.Fusion.ty2._proof_1
  ObeliskV6.Fusion.ty2._proof_2 ObeliskV6.Fusion.ty2._proof_3 ObeliskV6.Fusion.ty2._proof_4
  ObeliskV6.Fusion.ty2._proof_5 ObeliskV6.Fusion.ty2._proof_6
-/
#guard_msgs in
#print ObeliskV6.Fusion.ty2

/--
info: def ObeliskV6.Fusion.ty3 : ObeliskV6.Fusion.FusionRing :=
ObeliskV6.Fusion.FusionRing.ofChecks (ObeliskV6.Fusion.tyTable 3) ObeliskV6.Fusion.ty3._proof_1
  ObeliskV6.Fusion.ty3._proof_2 ObeliskV6.Fusion.ty3._proof_3 ObeliskV6.Fusion.ty3._proof_4
  ObeliskV6.Fusion.ty3._proof_5 ObeliskV6.Fusion.ty3._proof_6
-/
#guard_msgs in
#print ObeliskV6.Fusion.ty3

/--
info: def ObeliskV6.Fusion.ty4 : ObeliskV6.Fusion.FusionRing :=
ObeliskV6.Fusion.FusionRing.ofChecks (ObeliskV6.Fusion.tyTable 4) ObeliskV6.Fusion.ty4._proof_1
  ObeliskV6.Fusion.ty4._proof_2 ObeliskV6.Fusion.ty4._proof_3 ObeliskV6.Fusion.ty4._proof_4
  ObeliskV6.Fusion.ty4._proof_5 ObeliskV6.Fusion.ty4._proof_6
-/
#guard_msgs in
#print ObeliskV6.Fusion.ty4

/--
info: def ObeliskV6.Fusion.ty5 : ObeliskV6.Fusion.FusionRing :=
ObeliskV6.Fusion.FusionRing.ofChecks (ObeliskV6.Fusion.tyTable 5) ObeliskV6.Fusion.ty5._proof_1
  ObeliskV6.Fusion.ty5._proof_2 ObeliskV6.Fusion.ty5._proof_3 ObeliskV6.Fusion.ty5._proof_4
  ObeliskV6.Fusion.ty5._proof_5 ObeliskV6.Fusion.ty5._proof_6
-/
#guard_msgs in
#print ObeliskV6.Fusion.ty5

/--
info: def ObeliskV6.Fusion.tyKlein : ObeliskV6.Fusion.FusionRing :=
ObeliskV6.Fusion.FusionRing.ofChecks ObeliskV6.Fusion.tyKleinTable ObeliskV6.Fusion.tyKlein._proof_1
  ObeliskV6.Fusion.tyKlein._proof_2 ObeliskV6.Fusion.tyKlein._proof_3 ObeliskV6.Fusion.tyKlein._proof_4
  ObeliskV6.Fusion.tyKlein._proof_5 ObeliskV6.Fusion.tyKlein._proof_6
-/
#guard_msgs in
#print ObeliskV6.Fusion.tyKlein

/--
info: def ObeliskV6.Fusion.ising : ObeliskV6.Fusion.FusionRing :=
ObeliskV6.Fusion.FusionRing.ofChecks ObeliskV6.Fusion.isingTable ObeliskV6.Fusion.ising._proof_1
  ObeliskV6.Fusion.ising._proof_2 ObeliskV6.Fusion.ising._proof_3 ObeliskV6.Fusion.ising._proof_4
  ObeliskV6.Fusion.ising._proof_5 ObeliskV6.Fusion.ising._proof_6
-/
#guard_msgs in
#print ObeliskV6.Fusion.ising

/--
info: def ObeliskV6.Fusion.fib : ObeliskV6.Fusion.FusionRing :=
ObeliskV6.Fusion.FusionRing.ofChecks ObeliskV6.Fusion.fibTable ObeliskV6.Fusion.fib._proof_1
  ObeliskV6.Fusion.fib._proof_2 ObeliskV6.Fusion.fib._proof_3 ObeliskV6.Fusion.fib._proof_4
  ObeliskV6.Fusion.fib._proof_5 ObeliskV6.Fusion.fib._proof_6
-/
#guard_msgs in
#print ObeliskV6.Fusion.fib

/--
info: def ObeliskV6.Fusion.repS3 : ObeliskV6.Fusion.FusionRing :=
ObeliskV6.Fusion.FusionRing.ofChecks ObeliskV6.Fusion.repS3Table ObeliskV6.Fusion.repS3._proof_1
  ObeliskV6.Fusion.repS3._proof_2 ObeliskV6.Fusion.repS3._proof_3 ObeliskV6.Fusion.repS3._proof_4
  ObeliskV6.Fusion.repS3._proof_5 ObeliskV6.Fusion.repS3._proof_6
-/
#guard_msgs in
#print ObeliskV6.Fusion.repS3

/--
info: 'ObeliskV6.Fusion.vec_all_invertible' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.vec_all_invertible

/--
info: ObeliskV6.Fusion.vec_all_invertible :
  (∀ (a : Nat), a < 1 → ObeliskV6.Fusion.vec1.Invertible a) ∧
    (∀ (a : Nat), a < 2 → ObeliskV6.Fusion.vec2.Invertible a) ∧
      (∀ (a : Nat), a < 3 → ObeliskV6.Fusion.vec3.Invertible a) ∧
        (∀ (a : Nat), a < 4 → ObeliskV6.Fusion.vec4.Invertible a) ∧
          ∀ (a : Nat), a < 5 → ObeliskV6.Fusion.vec5.Invertible a
-/
#guard_msgs in
#check ObeliskV6.Fusion.vec_all_invertible

/--
info: 'ObeliskV6.Fusion.ty_line_not_invertible' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.ty_line_not_invertible

/--
info: ObeliskV6.Fusion.ty_line_not_invertible :
  ObeliskV6.Fusion.ty1.Invertible 0 ∧
    ObeliskV6.Fusion.ty1.Invertible 1 ∧
      (∀ (a : Nat), a < 2 → ObeliskV6.Fusion.ty2.Invertible a) ∧
        ¬ObeliskV6.Fusion.ty2.Invertible 2 ∧
          (∀ (a : Nat), a < 3 → ObeliskV6.Fusion.ty3.Invertible a) ∧
            ¬ObeliskV6.Fusion.ty3.Invertible 3 ∧
              (∀ (a : Nat), a < 4 → ObeliskV6.Fusion.ty4.Invertible a) ∧
                ¬ObeliskV6.Fusion.ty4.Invertible 4 ∧
                  (∀ (a : Nat), a < 5 → ObeliskV6.Fusion.ty5.Invertible a) ∧ ¬ObeliskV6.Fusion.ty5.Invertible 5
-/
#guard_msgs in
#check ObeliskV6.Fusion.ty_line_not_invertible

/--
info: 'ObeliskV6.Fusion.ty_line_square_count' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.ty_line_square_count

/--
info: ObeliskV6.Fusion.ty_line_square_count :
  ObeliskV6.Fusion.ty1.outcomes 1 1 = 1 ∧
    ObeliskV6.Fusion.ty2.outcomes 2 2 = 2 ∧
      ObeliskV6.Fusion.ty3.outcomes 3 3 = 3 ∧
        ObeliskV6.Fusion.ty4.outcomes 4 4 = 4 ∧ ObeliskV6.Fusion.ty5.outcomes 5 5 = 5
-/
#guard_msgs in
#check ObeliskV6.Fusion.ty_line_square_count

/--
info: 'ObeliskV6.Fusion.tyKlein_line' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.tyKlein_line

/--
info: ObeliskV6.Fusion.tyKlein_line :
  (∀ (a : Nat), a < 4 → ObeliskV6.Fusion.tyKlein.Invertible a) ∧
    ¬ObeliskV6.Fusion.tyKlein.Invertible 4 ∧
      ObeliskV6.Fusion.tyKlein.N 4 4 0 = 1 ∧
        ObeliskV6.Fusion.tyKlein.N 4 4 1 = 1 ∧
          ObeliskV6.Fusion.tyKlein.N 4 4 2 = 1 ∧
            ObeliskV6.Fusion.tyKlein.N 4 4 3 = 1 ∧
              ObeliskV6.Fusion.tyKlein.N 4 4 4 = 0 ∧ ObeliskV6.Fusion.tyKlein.outcomes 4 4 = 4
-/
#guard_msgs in
#check ObeliskV6.Fusion.tyKlein_line

/--
info: 'ObeliskV6.Fusion.fib_tau_not_invertible' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.fib_tau_not_invertible

/--
info: ObeliskV6.Fusion.fib_tau_not_invertible : ObeliskV6.Fusion.fib.Invertible 0 ∧ ¬ObeliskV6.Fusion.fib.Invertible 1
-/
#guard_msgs in
#check ObeliskV6.Fusion.fib_tau_not_invertible

/--
info: 'ObeliskV6.Fusion.repS3_std_not_invertible' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.repS3_std_not_invertible

/--
info: ObeliskV6.Fusion.repS3_std_not_invertible :
  ObeliskV6.Fusion.repS3.Invertible 0 ∧ ObeliskV6.Fusion.repS3.Invertible 1 ∧ ¬ObeliskV6.Fusion.repS3.Invertible 2
-/
#guard_msgs in
#check ObeliskV6.Fusion.repS3_std_not_invertible

/--
info: 'ObeliskV6.Fusion.ising_N_not_invertible' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.ising_N_not_invertible

/--
info: ObeliskV6.Fusion.ising_N_not_invertible :
  ObeliskV6.Fusion.ising.Invertible 0 ∧ ObeliskV6.Fusion.ising.Invertible 1 ∧ ¬ObeliskV6.Fusion.ising.Invertible 2
-/
#guard_msgs in
#check ObeliskV6.Fusion.ising_N_not_invertible

/--
info: 'ObeliskV6.Fusion.ising_eq_ty' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.ising_eq_ty

/--
info: ObeliskV6.Fusion.ising_eq_ty (a : Nat) :
  a < 3 → ∀ (b : Nat), b < 3 → ∀ (c : Nat), c < 3 → ObeliskV6.Fusion.ising.N a b c = ObeliskV6.Fusion.ty2.N a b c
-/
#guard_msgs in
#check ObeliskV6.Fusion.ising_eq_ty

/--
info: def ObeliskV6.Fusion.isingLabel : ObeliskV6.Fusion.Ising.L → Nat :=
fun (x : ObeliskV6.Fusion.Ising.L) =>
  match x with
  | ObeliskV6.Fusion.Ising.L.one => 0
  | ObeliskV6.Fusion.Ising.L.eta => 1
  | ObeliskV6.Fusion.Ising.L.N => 2
-/
#guard_msgs in
#print ObeliskV6.Fusion.isingLabel

/--
info: 'ObeliskV6.Fusion.ising_agrees' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.ising_agrees

/--
info: ObeliskV6.Fusion.ising_agrees (x y z : ObeliskV6.Fusion.Ising.L) :
  ObeliskV6.Fusion.Ising.fus x y z =
    ObeliskV6.Fusion.ising.N (ObeliskV6.Fusion.isingLabel x) (ObeliskV6.Fusion.isingLabel y)
      (ObeliskV6.Fusion.isingLabel z)
-/
#guard_msgs in
#check ObeliskV6.Fusion.ising_agrees

/--
info: 'ObeliskV6.Fusion.fib_tau_in_square' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Fusion.fib_tau_in_square

/--
info: ObeliskV6.Fusion.fib_tau_in_square : ObeliskV6.Fusion.fib.N 1 1 1 = 1
-/
#guard_msgs in
#check ObeliskV6.Fusion.fib_tau_in_square
