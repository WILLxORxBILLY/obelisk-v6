import ObeliskV6.Bridges.Information.EntropicOrder

/-! # Guard entries for `ObeliskV6.Bridges.Information.EntropicOrder`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.Information.EntropicOrder — `ObeliskV6/Bridges/Information/EntropicOrder.lean` -/

/--
info: def ObeliskV6.Bridges.Information.EntropicOrder.dim : Nat → (Nat → Nat) → Nat :=
fun (size : Nat) (dsq : Nat → Nat) => (List.map dsq (List.range size)).sum
-/
#guard_msgs in
#print ObeliskV6.Bridges.Information.EntropicOrder.dim

/--
info: 'ObeliskV6.Bridges.Information.EntropicOrder.le_dim' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.EntropicOrder.le_dim

/--
info: ObeliskV6.Bridges.Information.EntropicOrder.le_dim (dsq : Nat → Nat) {size a : Nat} (ha : a < size) :
  dsq a ≤ ObeliskV6.Bridges.Information.EntropicOrder.dim size dsq
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.EntropicOrder.le_dim

/--
info: 'ObeliskV6.Bridges.Information.EntropicOrder.dim_all_one' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.EntropicOrder.dim_all_one

/--
info: ObeliskV6.Bridges.Information.EntropicOrder.dim_all_one (dsq : Nat → Nat) (size : Nat)
  (h : ∀ (a : Nat), a < size → dsq a = 1) : ObeliskV6.Bridges.Information.EntropicOrder.dim size dsq = size
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.EntropicOrder.dim_all_one

/--
info: 'ObeliskV6.Bridges.Information.EntropicOrder.const_iff_all_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.EntropicOrder.const_iff_all_one

/--
info: ObeliskV6.Bridges.Information.EntropicOrder.const_iff_all_one (size : Nat) (hs : 0 < size) (dsq : Nat → Nat)
  (h1 : dsq 0 = 1) (hpos : ∀ (a : Nat), a < size → 0 < dsq a) (e : Nat → Rat)
  (he : ObeliskV6.Cited.ZSMV.Eq_4_4 size dsq e) :
  (∀ (a : Nat), a < size → e a = e 0) ↔ ∀ (a : Nat), a < size → dsq a = 1
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.EntropicOrder.const_iff_all_one

/--
info: 'ObeliskV6.Bridges.Information.EntropicOrder.pointed_values' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.EntropicOrder.pointed_values

/--
info: ObeliskV6.Bridges.Information.EntropicOrder.pointed_values (size : Nat) (dsq : Nat → Nat)
  (h : ∀ (a : Nat), a < size → dsq a = 1) (e : Nat → Rat) (he : ObeliskV6.Cited.ZSMV.Eq_4_4 size dsq e) (a : Nat) :
  a < size → e a = (↑size : Rat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.EntropicOrder.pointed_values

/--
info: def ObeliskV6.Bridges.Information.EntropicOrder.isingDsq : Nat → Nat :=
fun (x : Nat) =>
  match x with
  | 2 => 2
  | x => 1
-/
#guard_msgs in
#print ObeliskV6.Bridges.Information.EntropicOrder.isingDsq

/--
info: 'ObeliskV6.Bridges.Information.EntropicOrder.isingDsq_agrees' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.EntropicOrder.isingDsq_agrees

/--
info: ObeliskV6.Bridges.Information.EntropicOrder.isingDsq_agrees :
  ObeliskV6.Bridges.Information.EntropicOrder.isingDsq 0 = ObeliskV6.Fusion.Ising.dsq ObeliskV6.Fusion.Ising.L.one ∧
    ObeliskV6.Bridges.Information.EntropicOrder.isingDsq 1 = ObeliskV6.Fusion.Ising.dsq ObeliskV6.Fusion.Ising.L.eta ∧
      ObeliskV6.Bridges.Information.EntropicOrder.isingDsq 2 = ObeliskV6.Fusion.Ising.dsq ObeliskV6.Fusion.Ising.L.N
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.EntropicOrder.isingDsq_agrees

/--
info: 'ObeliskV6.Bridges.Information.EntropicOrder.ising_values' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.EntropicOrder.ising_values

/--
info: ObeliskV6.Bridges.Information.EntropicOrder.ising_values (e : Nat → Rat)
  (he :
    ObeliskV6.Cited.ZSMV.Eq_4_4 ObeliskV6.Fusion.ising.size ObeliskV6.Bridges.Information.EntropicOrder.isingDsq e) :
  e 0 = 4 ∧ e 1 = 4 ∧ e 2 = 2
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.EntropicOrder.ising_values

/--
info: 'ObeliskV6.Bridges.Information.EntropicOrder.ising_dsq_one_iff' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.EntropicOrder.ising_dsq_one_iff

/--
info: ObeliskV6.Bridges.Information.EntropicOrder.ising_dsq_one_iff (a : Nat) :
  a < ObeliskV6.Fusion.ising.size →
    (ObeliskV6.Bridges.Information.EntropicOrder.isingDsq a = 1 ↔ ObeliskV6.Fusion.ising.Invertible a)
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.EntropicOrder.ising_dsq_one_iff

/--
info: 'ObeliskV6.Bridges.Information.EntropicOrder.ising_const_iff_invertible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.EntropicOrder.ising_const_iff_invertible

/--
info: ObeliskV6.Bridges.Information.EntropicOrder.ising_const_iff_invertible (e : Nat → Rat)
  (he :
    ObeliskV6.Cited.ZSMV.Eq_4_4 ObeliskV6.Fusion.ising.size ObeliskV6.Bridges.Information.EntropicOrder.isingDsq e) :
  (∀ (a : Nat), a < ObeliskV6.Fusion.ising.size → e a = e 0) ↔
    ∀ (a : Nat), a < ObeliskV6.Fusion.ising.size → ObeliskV6.Fusion.ising.Invertible a
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.EntropicOrder.ising_const_iff_invertible

/--
info: 'ObeliskV6.Bridges.Information.EntropicOrder.ising_not_const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.EntropicOrder.ising_not_const

/--
info: ObeliskV6.Bridges.Information.EntropicOrder.ising_not_const (e : Nat → Rat)
  (he :
    ObeliskV6.Cited.ZSMV.Eq_4_4 ObeliskV6.Fusion.ising.size ObeliskV6.Bridges.Information.EntropicOrder.isingDsq e) :
  e 2 ≠ e 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.EntropicOrder.ising_not_const

/--
info: def ObeliskV6.Bridges.Information.EntropicOrder.repS3Dsq : Nat → Nat :=
fun (x : Nat) =>
  match x with
  | 2 => 4
  | x => 1
-/
#guard_msgs in
#print ObeliskV6.Bridges.Information.EntropicOrder.repS3Dsq

/--
info: 'ObeliskV6.Bridges.Information.EntropicOrder.repS3_dims_respect' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.EntropicOrder.repS3_dims_respect

/--
info: ObeliskV6.Bridges.Information.EntropicOrder.repS3_dims_respect (a : Nat) :
  a < 3 →
    ∀ (b : Nat),
      b < 3 →
        ((if a = 2 then 2 else 1) * if b = 2 then 2 else 1) =
          ObeliskV6.Fusion.sumTo (fun (c : Nat) => ObeliskV6.Fusion.repS3.N a b c * if c = 2 then 2 else 1) 3
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.EntropicOrder.repS3_dims_respect

/--
info: 'ObeliskV6.Bridges.Information.EntropicOrder.repS3_values' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.EntropicOrder.repS3_values

/--
info: ObeliskV6.Bridges.Information.EntropicOrder.repS3_values (e : Nat → Rat)
  (he :
    ObeliskV6.Cited.ZSMV.Eq_4_4 ObeliskV6.Fusion.repS3.size ObeliskV6.Bridges.Information.EntropicOrder.repS3Dsq e) :
  e 0 = 6 ∧ e 1 = 6 ∧ e 2 = 3 / 2
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.EntropicOrder.repS3_values

/--
info: 'ObeliskV6.Bridges.Information.EntropicOrder.repS3_dsq_one_iff' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.EntropicOrder.repS3_dsq_one_iff

/--
info: ObeliskV6.Bridges.Information.EntropicOrder.repS3_dsq_one_iff (a : Nat) :
  a < ObeliskV6.Fusion.repS3.size →
    (ObeliskV6.Bridges.Information.EntropicOrder.repS3Dsq a = 1 ↔ ObeliskV6.Fusion.repS3.Invertible a)
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.EntropicOrder.repS3_dsq_one_iff

/--
info: 'ObeliskV6.Bridges.Information.EntropicOrder.repS3_const_iff_invertible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.EntropicOrder.repS3_const_iff_invertible

/--
info: ObeliskV6.Bridges.Information.EntropicOrder.repS3_const_iff_invertible (e : Nat → Rat)
  (he :
    ObeliskV6.Cited.ZSMV.Eq_4_4 ObeliskV6.Fusion.repS3.size ObeliskV6.Bridges.Information.EntropicOrder.repS3Dsq e) :
  (∀ (a : Nat), a < ObeliskV6.Fusion.repS3.size → e a = e 0) ↔
    ∀ (a : Nat), a < ObeliskV6.Fusion.repS3.size → ObeliskV6.Fusion.repS3.Invertible a
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.EntropicOrder.repS3_const_iff_invertible
