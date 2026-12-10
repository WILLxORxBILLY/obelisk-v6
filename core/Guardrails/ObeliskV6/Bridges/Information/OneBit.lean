import ObeliskV6.Bridges.Information.OneBit

/-! # Guard entries for `ObeliskV6.Bridges.Information.OneBit`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.Information.OneBit — `core/ObeliskV6/Bridges/Information/OneBit.lean` -/

/--
info: def ObeliskV6.Bridges.Information.OneBit.lsum : List Rat → (Rat → Rat) → Rat :=
fun (l : List Rat) (f : Rat → Rat) => (List.map f l).sum
-/
#guard_msgs in
#print ObeliskV6.Bridges.Information.OneBit.lsum

/--
info: 'ObeliskV6.Bridges.Information.OneBit.lsum_cons' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.OneBit.lsum_cons

/--
info: ObeliskV6.Bridges.Information.OneBit.lsum_cons (a : Rat) (l : List Rat) (f : Rat → Rat) :
  ObeliskV6.Bridges.Information.OneBit.lsum (a :: l) f = f a + ObeliskV6.Bridges.Information.OneBit.lsum l f
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.OneBit.lsum_cons

/--
info: 'ObeliskV6.Bridges.Information.OneBit.lsum_nil' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.OneBit.lsum_nil

/--
info: ObeliskV6.Bridges.Information.OneBit.lsum_nil (f : Rat → Rat) : ObeliskV6.Bridges.Information.OneBit.lsum [] f = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.OneBit.lsum_nil

/--
info: 'ObeliskV6.Bridges.Information.OneBit.lsum_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.OneBit.lsum_nonneg

/--
info: ObeliskV6.Bridges.Information.OneBit.lsum_nonneg {l : List Rat} {f : Rat → Rat} (h : ∀ (a : Rat), a ∈ l → 0 ≤ f a) :
  0 ≤ ObeliskV6.Bridges.Information.OneBit.lsum l f
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.OneBit.lsum_nonneg

/--
info: structure ObeliskV6.Bridges.Information.OneBit.Law : Type
number of parameters: 0
fields:
  ObeliskV6.Bridges.Information.OneBit.Law.atoms : List Rat
  ObeliskV6.Bridges.Information.OneBit.Law.w : Rat → Rat
  ObeliskV6.Bridges.Information.OneBit.Law.nodup : self.atoms.Nodup
  ObeliskV6.Bridges.Information.OneBit.Law.nonneg : ∀ (u : Rat), 0 ≤ self.w u
  ObeliskV6.Bridges.Information.OneBit.Law.support : ∀ (u : Rat), ¬u ∈ self.atoms → self.w u = 0
  ObeliskV6.Bridges.Information.OneBit.Law.nonzero : ∀ (u : Rat), u ∈ self.atoms → u ≠ 0
  ObeliskV6.Bridges.Information.OneBit.Law.total : ObeliskV6.Bridges.Information.OneBit.lsum self.atoms self.w = 1
constructor:
  ObeliskV6.Bridges.Information.OneBit.Law.mk (atoms : List Rat) (w : Rat → Rat) (nodup : atoms.Nodup)
    (nonneg : ∀ (u : Rat), 0 ≤ w u) (support : ∀ (u : Rat), ¬u ∈ atoms → w u = 0)
    (nonzero : ∀ (u : Rat), u ∈ atoms → u ≠ 0) (total : ObeliskV6.Bridges.Information.OneBit.lsum atoms w = 1) :
    ObeliskV6.Bridges.Information.OneBit.Law
-/
#guard_msgs in
#print ObeliskV6.Bridges.Information.OneBit.Law

/--
info: def ObeliskV6.Bridges.Information.OneBit.Law.C : ObeliskV6.Bridges.Information.OneBit.Law → Rat :=
fun (μ : ObeliskV6.Bridges.Information.OneBit.Law) =>
  ObeliskV6.Bridges.Information.OneBit.lsum μ.atoms fun (u : Rat) => μ.w u * μ.w u
-/
#guard_msgs in
#print ObeliskV6.Bridges.Information.OneBit.Law.C

/--
info: def ObeliskV6.Bridges.Information.OneBit.Law.Symmetric : ObeliskV6.Bridges.Information.OneBit.Law → Prop :=
fun (μ : ObeliskV6.Bridges.Information.OneBit.Law) => ∀ (u : Rat), μ.w u = μ.w u⁻¹
-/
#guard_msgs in
#print ObeliskV6.Bridges.Information.OneBit.Law.Symmetric

/--
info: 'ObeliskV6.Bridges.Information.OneBit.sq_le_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.OneBit.sq_le_of_le

/--
info: ObeliskV6.Bridges.Information.OneBit.sq_le_of_le {x M : Rat} (h0 : 0 ≤ x) (h1 : x ≤ M) : x * x ≤ M * x
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.OneBit.sq_le_of_le

/--
info: 'ObeliskV6.Bridges.Information.OneBit.lsum_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.OneBit.lsum_sq_le

/--
info: ObeliskV6.Bridges.Information.OneBit.lsum_sq_le (l : List Rat) (f : Rat → Rat) (M : Rat)
  (h0 : ∀ (a : Rat), a ∈ l → 0 ≤ f a) (h1 : ∀ (a : Rat), a ∈ l → f a ≤ M) :
  (ObeliskV6.Bridges.Information.OneBit.lsum l fun (u : Rat) => f u * f u) ≤
    M * ObeliskV6.Bridges.Information.OneBit.lsum l f
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.OneBit.lsum_sq_le

/--
info: 'ObeliskV6.Bridges.Information.OneBit.collision_le_max' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.OneBit.collision_le_max

/--
info: ObeliskV6.Bridges.Information.OneBit.collision_le_max (μ : ObeliskV6.Bridges.Information.OneBit.Law) (M : Rat)
  (h : ∀ (u : Rat), μ.w u ≤ M) : μ.C ≤ M
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.OneBit.collision_le_max

/--
info: 'ObeliskV6.Bridges.Information.OneBit.exists_majority' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.OneBit.exists_majority

/--
info: ObeliskV6.Bridges.Information.OneBit.exists_majority (μ : ObeliskV6.Bridges.Information.OneBit.Law) (hC : 1 / 2 < μ.C) :
  ∃ (u : Rat), 1 / 2 < μ.w u
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.OneBit.exists_majority

/--
info: 'ObeliskV6.Bridges.Information.OneBit.lsum_erase' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.OneBit.lsum_erase

/--
info: ObeliskV6.Bridges.Information.OneBit.lsum_erase (l : List Rat) (f : Rat → Rat) {a : Rat} (ha : a ∈ l) :
  ObeliskV6.Bridges.Information.OneBit.lsum l f = f a + ObeliskV6.Bridges.Information.OneBit.lsum (l.erase a) f
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.OneBit.lsum_erase

/--
info: 'ObeliskV6.Bridges.Information.OneBit.le_lsum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.OneBit.le_lsum

/--
info: ObeliskV6.Bridges.Information.OneBit.le_lsum (l : List Rat) (f : Rat → Rat) (h0 : ∀ (a : Rat), 0 ≤ f a) {a : Rat}
  (ha : a ∈ l) : f a ≤ ObeliskV6.Bridges.Information.OneBit.lsum l f
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.OneBit.le_lsum

/--
info: 'ObeliskV6.Bridges.Information.OneBit.two_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.OneBit.two_le

/--
info: ObeliskV6.Bridges.Information.OneBit.two_le (l : List Rat) (f : Rat → Rat) (hl : l.Nodup) (h0 : ∀ (a : Rat), 0 ≤ f a)
  {a b : Rat} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) : f a + f b ≤ ObeliskV6.Bridges.Information.OneBit.lsum l f
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.OneBit.two_le

/--
info: 'ObeliskV6.Bridges.Information.OneBit.mem_of_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.OneBit.mem_of_pos

/--
info: ObeliskV6.Bridges.Information.OneBit.mem_of_pos (μ : ObeliskV6.Bridges.Information.OneBit.Law) {u : Rat}
  (h : 0 < μ.w u) : u ∈ μ.atoms
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.OneBit.mem_of_pos

/--
info: 'ObeliskV6.Bridges.Information.OneBit.majority_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.OneBit.majority_unique

/--
info: ObeliskV6.Bridges.Information.OneBit.majority_unique (μ : ObeliskV6.Bridges.Information.OneBit.Law) {a b : Rat}
  (ha : 1 / 2 < μ.w a) (hb : 1 / 2 < μ.w b) : a = b
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.OneBit.majority_unique

/--
info: 'ObeliskV6.Bridges.Information.OneBit.self_inverse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.OneBit.self_inverse

/--
info: ObeliskV6.Bridges.Information.OneBit.self_inverse {u : Rat} (h0 : u ≠ 0) (h : u = u⁻¹) : u = 1 ∨ u = -1
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.OneBit.self_inverse

/--
info: 'ObeliskV6.Bridges.Information.OneBit.one_bit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.OneBit.one_bit

/--
info: ObeliskV6.Bridges.Information.OneBit.one_bit (μ : ObeliskV6.Bridges.Information.OneBit.Law) (hsym : μ.Symmetric)
  (hC : 1 / 2 < μ.C) (hid : μ.w 1 ≤ 1 / 2) : 1 / 2 < μ.w (-1)
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.OneBit.one_bit

/--
info: def ObeliskV6.Bridges.Information.OneBit.sharpW : Rat → Rat :=
fun (u : Rat) => if u = 2 ∨ u = 1 / 2 then 1 / 2 else 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.Information.OneBit.sharpW

/--
info: def ObeliskV6.Bridges.Information.OneBit.sharp : ObeliskV6.Bridges.Information.OneBit.Law :=
{ atoms := [2, 1 / 2], w := ObeliskV6.Bridges.Information.OneBit.sharpW,
  nodup := ObeliskV6.Bridges.Information.OneBit.sharp._proof_1,
  nonneg := ObeliskV6.Bridges.Information.OneBit.sharp._proof_7,
  support := ObeliskV6.Bridges.Information.OneBit.sharp._proof_9,
  nonzero := ObeliskV6.Bridges.Information.OneBit.sharp._proof_6,
  total := ObeliskV6.Bridges.Information.OneBit.sharp._proof_10 }
-/
#guard_msgs in
#print ObeliskV6.Bridges.Information.OneBit.sharp

/--
info: 'ObeliskV6.Bridges.Information.OneBit.one_bit_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.OneBit.one_bit_sharp

/--
info: ObeliskV6.Bridges.Information.OneBit.one_bit_sharp :
  ObeliskV6.Bridges.Information.OneBit.sharp.Symmetric ∧
    ObeliskV6.Bridges.Information.OneBit.sharp.C = 1 / 2 ∧
      ObeliskV6.Bridges.Information.OneBit.sharp.w 1 = 0 ∧ ObeliskV6.Bridges.Information.OneBit.sharp.w (-1) = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.OneBit.one_bit_sharp

/--
info: 'ObeliskV6.Bridges.Information.OneBit.one_bit_not_necessary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.OneBit.one_bit_not_necessary

/--
info: ObeliskV6.Bridges.Information.OneBit.one_bit_not_necessary :
  have w := fun (u : Rat) => if u = -1 then 3 / 5 else if u = 2 ∨ u = 1 / 2 then 1 / 5 else 0;
  (ObeliskV6.Bridges.Information.OneBit.lsum [-1, 2, 1 / 2] fun (u : Rat) => w u * w u) = 11 / 25 ∧ 1 / 2 < w (-1)
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.OneBit.one_bit_not_necessary

/--
info: 'ObeliskV6.Bridges.Information.OneBit.lsum_sq_le_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.OneBit.lsum_sq_le_sq

/--
info: ObeliskV6.Bridges.Information.OneBit.lsum_sq_le_sq (l : List Rat) (f : Rat → Rat) (h0 : ∀ (a : Rat), a ∈ l → 0 ≤ f a) :
  (ObeliskV6.Bridges.Information.OneBit.lsum l fun (u : Rat) => f u * f u) ≤
    ObeliskV6.Bridges.Information.OneBit.lsum l f * ObeliskV6.Bridges.Information.OneBit.lsum l f
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.OneBit.lsum_sq_le_sq

/--
info: 'ObeliskV6.Bridges.Information.OneBit.collision_le_two_point' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.OneBit.collision_le_two_point

/--
info: ObeliskV6.Bridges.Information.OneBit.collision_le_two_point (μ : ObeliskV6.Bridges.Information.OneBit.Law) {a : Rat}
  (ha : a ∈ μ.atoms) : μ.C ≤ μ.w a * μ.w a + (1 - μ.w a) * (1 - μ.w a)
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.OneBit.collision_le_two_point

/--
info: 'ObeliskV6.Bridges.Information.OneBit.two_point_attains' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.OneBit.two_point_attains

/--
info: ObeliskV6.Bridges.Information.OneBit.two_point_attains (m : Rat) :
  (ObeliskV6.Bridges.Information.OneBit.lsum [-1, 1] fun (u : Rat) =>
      (if u = -1 then m else 1 - m) * if u = -1 then m else 1 - m) =
    m * m + (1 - m) * (1 - m)
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.OneBit.two_point_attains

/--
info: 'ObeliskV6.Bridges.Information.OneBit.contraction_stays' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.Information.OneBit.contraction_stays

/--
info: ObeliskV6.Bridges.Information.OneBit.contraction_stays (C m t : Rat) (hC : C ≤ m) (hm : m ≤ 1) (hC0 : 0 ≤ C)
  (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : C ≤ (1 - t) * (1 - t) * C + 2 * t * (1 - t) * m + t * t
-/
#guard_msgs in
#check ObeliskV6.Bridges.Information.OneBit.contraction_stays
