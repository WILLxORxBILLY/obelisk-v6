import Obelisk.Readings.Pairing.SingletBridge

/-! # Guard entries for `Obelisk.Readings.Pairing.SingletBridge`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## `Obelisk/Readings/Pairing/SingletBridge.lean` -/

/--
info: def ObeliskPairing.SingletBridge.Bridge.nbhd : {S : Type} → (S → S → Prop) → (S → Prop) → S → Prop :=
fun {S : Type} (adj : S → S → Prop) (X : S → Prop) (s : S) => X s ∨ ∃ (t : S), X t ∧ adj t s
-/
#guard_msgs in
#print ObeliskPairing.SingletBridge.Bridge.nbhd

/--
info: def ObeliskPairing.SingletBridge.Bridge.ball : {S : Type} → (S → S → Prop) → Nat → (S → Prop) → S → Prop :=
fun {S : Type} (adj : S → S → Prop) (x : Nat) (x_1 : S → Prop) =>
  Nat.brecOn (motive := fun (x : Nat) => (S → Prop) → S → Prop) x (ObeliskPairing.SingletBridge.Bridge.ball._f adj) x_1
-/
#guard_msgs in
#print ObeliskPairing.SingletBridge.Bridge.ball

/--
info: def ObeliskPairing.SingletBridge.Bridge.IsLocal : {S : Type} → (S → S → Prop) → (S → Prop) → Prop :=
fun {S : Type} (adj : S → S → Prop) (T : S → Prop) => ∀ (s t : S), T s → T t → s = t ∨ adj s t
-/
#guard_msgs in
#print ObeliskPairing.SingletBridge.Bridge.IsLocal

/--
info: def ObeliskPairing.SingletBridge.Bridge.ad : {S Op : Type} →
  ObeliskPairing.SingletBridge.Bridge.LocalAlgebra S Op → List (Op × (S → Prop)) → Op → Op :=
fun {S Op : Type} (A : ObeliskPairing.SingletBridge.Bridge.LocalAlgebra S Op) (H : List (Op × (S → Prop))) (a : Op) =>
  List.foldr (fun (t : Op × (S → Prop)) (acc : Op) => A.add (A.br t.fst a) acc) A.zero H
-/
#guard_msgs in
#print ObeliskPairing.SingletBridge.Bridge.ad

/--
info: def ObeliskPairing.SingletBridge.Bridge.adPow : {S Op : Type} →
  ObeliskPairing.SingletBridge.Bridge.LocalAlgebra S Op → List (Op × (S → Prop)) → Nat → Op → Op :=
fun {S Op : Type} (A : ObeliskPairing.SingletBridge.Bridge.LocalAlgebra S Op) (H : List (Op × (S → Prop))) (x : Nat)
    (x_1 : Op) =>
  Nat.brecOn (motive := fun (x : Nat) => Op → Op) x (ObeliskPairing.SingletBridge.Bridge.adPow._f A H) x_1
-/
#guard_msgs in
#print ObeliskPairing.SingletBridge.Bridge.adPow

/--
info: 'ObeliskPairing.SingletBridge.Bridge.ad_supp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.SingletBridge.Bridge.ad_supp

/--
info: ObeliskPairing.SingletBridge.Bridge.ad_supp {S Op : Type} (A : ObeliskPairing.SingletBridge.Bridge.LocalAlgebra S Op)
  (adj : S → S → Prop) (H : List (Op × (S → Prop)))
  (hH : ∀ (t : Op × (S → Prop)), t ∈ H → A.SuppIn t.fst t.snd ∧ ObeliskPairing.SingletBridge.Bridge.IsLocal adj t.snd)
  (a : Op) (X : S → Prop) (ha : A.SuppIn a X) :
  A.SuppIn (ObeliskPairing.SingletBridge.Bridge.ad A H a) (ObeliskPairing.SingletBridge.Bridge.nbhd adj X)
-/
#guard_msgs in
#check ObeliskPairing.SingletBridge.Bridge.ad_supp

/--
info: 'ObeliskPairing.SingletBridge.Bridge.adPow_supp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.SingletBridge.Bridge.adPow_supp

/--
info: ObeliskPairing.SingletBridge.Bridge.adPow_supp {S Op : Type} (A : ObeliskPairing.SingletBridge.Bridge.LocalAlgebra S Op)
  (adj : S → S → Prop) (H : List (Op × (S → Prop)))
  (hH : ∀ (t : Op × (S → Prop)), t ∈ H → A.SuppIn t.fst t.snd ∧ ObeliskPairing.SingletBridge.Bridge.IsLocal adj t.snd)
  (a : Op) (X : S → Prop) (ha : A.SuppIn a X) (k : Nat) :
  A.SuppIn (ObeliskPairing.SingletBridge.Bridge.adPow A H k a) (ObeliskPairing.SingletBridge.Bridge.ball adj k X)
-/
#guard_msgs in
#check ObeliskPairing.SingletBridge.Bridge.adPow_supp

/--
info: 'ObeliskPairing.SingletBridge.Bridge.outside_cone_commutes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.SingletBridge.Bridge.outside_cone_commutes

/--
info: ObeliskPairing.SingletBridge.Bridge.outside_cone_commutes {S Op : Type}
  (A : ObeliskPairing.SingletBridge.Bridge.LocalAlgebra S Op) (adj : S → S → Prop) (H : List (Op × (S → Prop)))
  (hH : ∀ (t : Op × (S → Prop)), t ∈ H → A.SuppIn t.fst t.snd ∧ ObeliskPairing.SingletBridge.Bridge.IsLocal adj t.snd)
  (a b : Op) (X Y : S → Prop) (ha : A.SuppIn a X) (hb : A.SuppIn b Y) (k : Nat)
  (hfar : ∀ (s : S), ¬(ObeliskPairing.SingletBridge.Bridge.ball adj k X s ∧ Y s)) :
  A.br (ObeliskPairing.SingletBridge.Bridge.adPow A H k a) b = A.zero
-/
#guard_msgs in
#check ObeliskPairing.SingletBridge.Bridge.outside_cone_commutes

/--
info: def ObeliskPairing.SingletBridge.Bridge.sumRange : Nat → (Nat → Int) → Int :=
fun (x : Nat) (x_1 : Nat → Int) =>
  Nat.brecOn (motive := fun (x : Nat) => (Nat → Int) → Int) x ObeliskPairing.SingletBridge.Bridge.sumRange._f x_1
-/
#guard_msgs in
#print ObeliskPairing.SingletBridge.Bridge.sumRange

/--
info: 'ObeliskPairing.SingletBridge.Bridge.sumRange_eq_zero' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.SingletBridge.Bridge.sumRange_eq_zero

/--
info: ObeliskPairing.SingletBridge.Bridge.sumRange_eq_zero {N : Nat} {F : Nat → Int} (h : ∀ (k : Nat), k < N → F k = 0) :
  ObeliskPairing.SingletBridge.Bridge.sumRange N F = 0
-/
#guard_msgs in
#check ObeliskPairing.SingletBridge.Bridge.sumRange_eq_zero

/--
info: 'ObeliskPairing.SingletBridge.Bridge.exists_ne_zero_of_sumRange' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.SingletBridge.Bridge.exists_ne_zero_of_sumRange

/--
info: ObeliskPairing.SingletBridge.Bridge.exists_ne_zero_of_sumRange {N : Nat} {F : Nat → Int}
  (h : ObeliskPairing.SingletBridge.Bridge.sumRange N F ≠ 0) : ∃ (k : Nat), k < N ∧ F k ≠ 0
-/
#guard_msgs in
#check ObeliskPairing.SingletBridge.Bridge.exists_ne_zero_of_sumRange

/--
info: 'ObeliskPairing.SingletBridge.Bridge.sumRange_single' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.SingletBridge.Bridge.sumRange_single

/--
info: ObeliskPairing.SingletBridge.Bridge.sumRange_single {N : Nat} (k0 : Nat) {F : Nat → Int}
  (h : ∀ (k : Nat), k ≠ k0 → F k = 0) : ObeliskPairing.SingletBridge.Bridge.sumRange N F = if k0 < N then F k0 else 0
-/
#guard_msgs in
#check ObeliskPairing.SingletBridge.Bridge.sumRange_single

/--
info: def ObeliskPairing.SingletBridge.Bridge.boxSum : Nat → (Nat → Nat → Int) → Int :=
fun (n : Nat) (F : Nat → Nat → Int) =>
  ObeliskPairing.SingletBridge.Bridge.sumRange (2 ^ n) fun (x : Nat) =>
    ObeliskPairing.SingletBridge.Bridge.sumRange (2 ^ n) fun (z : Nat) => F x z
-/
#guard_msgs in
#print ObeliskPairing.SingletBridge.Bridge.boxSum

/--
info: 'ObeliskPairing.SingletBridge.Bridge.boxSum_eq_zero' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.SingletBridge.Bridge.boxSum_eq_zero

/--
info: ObeliskPairing.SingletBridge.Bridge.boxSum_eq_zero {n : Nat} {F : Nat → Nat → Int}
  (h : ∀ (x z : Nat), x < 2 ^ n → z < 2 ^ n → F x z = 0) : ObeliskPairing.SingletBridge.Bridge.boxSum n F = 0
-/
#guard_msgs in
#check ObeliskPairing.SingletBridge.Bridge.boxSum_eq_zero

/--
info: 'ObeliskPairing.SingletBridge.Bridge.exists_ne_zero_of_boxSum' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.SingletBridge.Bridge.exists_ne_zero_of_boxSum

/--
info: ObeliskPairing.SingletBridge.Bridge.exists_ne_zero_of_boxSum {n : Nat} {F : Nat → Nat → Int}
  (h : ObeliskPairing.SingletBridge.Bridge.boxSum n F ≠ 0) : ∃ (x : Nat), ∃ (z : Nat), x < 2 ^ n ∧ z < 2 ^ n ∧ F x z ≠ 0
-/
#guard_msgs in
#check ObeliskPairing.SingletBridge.Bridge.exists_ne_zero_of_boxSum

/--
info: 'ObeliskPairing.SingletBridge.Bridge.boxSum_single' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.SingletBridge.Bridge.boxSum_single

/--
info: ObeliskPairing.SingletBridge.Bridge.boxSum_single {n : Nat} (x0 z0 : Nat) {F : Nat → Nat → Int}
  (h : ∀ (x z : Nat), ¬(x = x0 ∧ z = z0) → F x z = 0) :
  ObeliskPairing.SingletBridge.Bridge.boxSum n F = if x0 < 2 ^ n ∧ z0 < 2 ^ n then F x0 z0 else 0
-/
#guard_msgs in
#check ObeliskPairing.SingletBridge.Bridge.boxSum_single

/--
info: 'ObeliskPairing.SingletBridge.Bridge.ne_zero_of_mul3' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.SingletBridge.Bridge.ne_zero_of_mul3

/--
info: ObeliskPairing.SingletBridge.Bridge.ne_zero_of_mul3 {a b c : Int} (h : a * b * c ≠ 0) : a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0
-/
#guard_msgs in
#check ObeliskPairing.SingletBridge.Bridge.ne_zero_of_mul3

/--
info: def ObeliskPairing.SingletBridge.Bridge.dot : Nat → Nat → Nat → Bool :=
fun (n a b : Nat) => List.foldl (fun (acc : Bool) (i : Nat) => acc ^^ a.testBit i && b.testBit i) false (List.range n)
-/
#guard_msgs in
#print ObeliskPairing.SingletBridge.Bridge.dot

/--
info: 'ObeliskPairing.SingletBridge.Bridge.foldl_xor_const' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.SingletBridge.Bridge.foldl_xor_const

/--
info: ObeliskPairing.SingletBridge.Bridge.foldl_xor_const (a b : Nat) (h : ∀ (i : Nat), (a.testBit i && b.testBit i) = false)
  (l : List Nat) (acc : Bool) : List.foldl (fun (acc : Bool) (i : Nat) => acc ^^ a.testBit i && b.testBit i) acc l = acc
-/
#guard_msgs in
#check ObeliskPairing.SingletBridge.Bridge.foldl_xor_const

/--
info: 'ObeliskPairing.SingletBridge.Bridge.dot_eq_false' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.SingletBridge.Bridge.dot_eq_false

/--
info: ObeliskPairing.SingletBridge.Bridge.dot_eq_false {n a b : Nat} (h : ∀ (i : Nat), (a.testBit i && b.testBit i) = false) :
  ObeliskPairing.SingletBridge.Bridge.dot n a b = false
-/
#guard_msgs in
#check ObeliskPairing.SingletBridge.Bridge.dot_eq_false

/--
info: def ObeliskPairing.SingletBridge.Bridge.sgn : Bool → Int :=
fun (b : Bool) => if b = true then -1 else 1
-/
#guard_msgs in
#print ObeliskPairing.SingletBridge.Bridge.sgn

/--
info: def ObeliskPairing.SingletBridge.Bridge.kap : Nat → Nat → Nat → Nat → Nat → Int :=
fun (n x z x' z' : Nat) =>
  ObeliskPairing.SingletBridge.Bridge.sgn (ObeliskPairing.SingletBridge.Bridge.dot n z x') -
    ObeliskPairing.SingletBridge.Bridge.sgn (ObeliskPairing.SingletBridge.Bridge.dot n z' x)
-/
#guard_msgs in
#print ObeliskPairing.SingletBridge.Bridge.kap

/--
info: 'ObeliskPairing.SingletBridge.Bridge.Op.ext'' depends on axioms: [Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.SingletBridge.Bridge.Op.ext'

/--
info: ObeliskPairing.SingletBridge.Bridge.Op.ext' {n : Nat} {f g : ObeliskPairing.SingletBridge.Bridge.Op n}
  (h : ∀ (x z : Nat), f.coeff x z = g.coeff x z) : f = g
-/
#guard_msgs in
#check ObeliskPairing.SingletBridge.Bridge.Op.ext'

/--
info: 'ObeliskPairing.SingletBridge.Bridge.xor_xor_cancel' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.SingletBridge.Bridge.xor_xor_cancel

/--
info: ObeliskPairing.SingletBridge.Bridge.xor_xor_cancel (a b : Nat) : a ^^^ (a ^^^ b) = b
-/
#guard_msgs in
#check ObeliskPairing.SingletBridge.Bridge.xor_xor_cancel

/--
info: def ObeliskPairing.SingletBridge.Bridge.opZero : (n : Nat) → ObeliskPairing.SingletBridge.Bridge.Op n :=
fun (n : Nat) => { coeff := fun (x x_1 : Nat) => 0, inBox := ⋯ }
-/
#guard_msgs in
#print ObeliskPairing.SingletBridge.Bridge.opZero

/--
info: def ObeliskPairing.SingletBridge.Bridge.opAdd : {n : Nat} →
  ObeliskPairing.SingletBridge.Bridge.Op n →
    ObeliskPairing.SingletBridge.Bridge.Op n → ObeliskPairing.SingletBridge.Bridge.Op n :=
fun {n : Nat} (f g : ObeliskPairing.SingletBridge.Bridge.Op n) =>
  { coeff := fun (x z : Nat) => f.coeff x z + g.coeff x z, inBox := ⋯ }
-/
#guard_msgs in
#print ObeliskPairing.SingletBridge.Bridge.opAdd

/--
info: def ObeliskPairing.SingletBridge.Bridge.brTerm : (n : Nat) →
  ObeliskPairing.SingletBridge.Bridge.Op n → ObeliskPairing.SingletBridge.Bridge.Op n → Nat → Nat → Nat → Nat → Int :=
fun (n : Nat) (f g : ObeliskPairing.SingletBridge.Bridge.Op n) (x z x1 z1 : Nat) =>
  f.coeff x1 z1 * g.coeff (x1 ^^^ x) (z1 ^^^ z) * ObeliskPairing.SingletBridge.Bridge.kap n x1 z1 (x1 ^^^ x) (z1 ^^^ z)
-/
#guard_msgs in
#print ObeliskPairing.SingletBridge.Bridge.brTerm

/--
info: def ObeliskPairing.SingletBridge.Bridge.opBr : {n : Nat} →
  ObeliskPairing.SingletBridge.Bridge.Op n →
    ObeliskPairing.SingletBridge.Bridge.Op n → ObeliskPairing.SingletBridge.Bridge.Op n :=
fun {n : Nat} (f g : ObeliskPairing.SingletBridge.Bridge.Op n) =>
  {
    coeff := fun (x z : Nat) =>
      ObeliskPairing.SingletBridge.Bridge.boxSum n (ObeliskPairing.SingletBridge.Bridge.brTerm n f g x z),
    inBox := ⋯ }
-/
#guard_msgs in
#print ObeliskPairing.SingletBridge.Bridge.opBr

/--
info: def ObeliskPairing.SingletBridge.Bridge.Acts : Nat → Nat → Nat → Prop :=
fun (x z i : Nat) => x.testBit i = true ∨ z.testBit i = true
-/
#guard_msgs in
#print ObeliskPairing.SingletBridge.Bridge.Acts

/--
info: def ObeliskPairing.SingletBridge.Bridge.OpSupp : {n : Nat} →
  ObeliskPairing.SingletBridge.Bridge.Op n → (Nat → Prop) → Prop :=
fun {n : Nat} (f : ObeliskPairing.SingletBridge.Bridge.Op n) (X : Nat → Prop) =>
  ∀ (x z : Nat), f.coeff x z ≠ 0 → ∀ (i : Nat), ObeliskPairing.SingletBridge.Bridge.Acts x z i → X i
-/
#guard_msgs in
#print ObeliskPairing.SingletBridge.Bridge.OpSupp

/--
info: 'ObeliskPairing.SingletBridge.Bridge.acts_split' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.SingletBridge.Bridge.acts_split

/--
info: ObeliskPairing.SingletBridge.Bridge.acts_split (x z x1 z1 i : Nat)
  (h : ObeliskPairing.SingletBridge.Bridge.Acts x z i) :
  ObeliskPairing.SingletBridge.Bridge.Acts x1 z1 i ∨ ObeliskPairing.SingletBridge.Bridge.Acts (x1 ^^^ x) (z1 ^^^ z) i
-/
#guard_msgs in
#check ObeliskPairing.SingletBridge.Bridge.acts_split

/--
info: 'ObeliskPairing.SingletBridge.Bridge.and_false_of_disjoint' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.SingletBridge.Bridge.and_false_of_disjoint

/--
info: ObeliskPairing.SingletBridge.Bridge.and_false_of_disjoint {a b : Nat} {X Y : Nat → Prop}
  (ha : ∀ (i : Nat), a.testBit i = true → X i) (hb : ∀ (i : Nat), b.testBit i = true → Y i)
  (hXY : ∀ (s : Nat), ¬(X s ∧ Y s)) (i : Nat) : (a.testBit i && b.testBit i) = false
-/
#guard_msgs in
#check ObeliskPairing.SingletBridge.Bridge.and_false_of_disjoint

/--
info: 'ObeliskPairing.SingletBridge.Bridge.opAdd_supp' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.SingletBridge.Bridge.opAdd_supp

/--
info: ObeliskPairing.SingletBridge.Bridge.opAdd_supp {n : Nat} {f g : ObeliskPairing.SingletBridge.Bridge.Op n}
  {X : Nat → Prop} (hf : ObeliskPairing.SingletBridge.Bridge.OpSupp f X)
  (hg : ObeliskPairing.SingletBridge.Bridge.OpSupp g X) :
  ObeliskPairing.SingletBridge.Bridge.OpSupp (ObeliskPairing.SingletBridge.Bridge.opAdd f g) X
-/
#guard_msgs in
#check ObeliskPairing.SingletBridge.Bridge.opAdd_supp

/--
info: 'ObeliskPairing.SingletBridge.Bridge.opBr_supp' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.SingletBridge.Bridge.opBr_supp

/--
info: ObeliskPairing.SingletBridge.Bridge.opBr_supp {n : Nat} {f g : ObeliskPairing.SingletBridge.Bridge.Op n}
  {X Y : Nat → Prop} (hf : ObeliskPairing.SingletBridge.Bridge.OpSupp f X)
  (hg : ObeliskPairing.SingletBridge.Bridge.OpSupp g Y) :
  ObeliskPairing.SingletBridge.Bridge.OpSupp (ObeliskPairing.SingletBridge.Bridge.opBr f g) fun (s : Nat) => X s ∨ Y s
-/
#guard_msgs in
#check ObeliskPairing.SingletBridge.Bridge.opBr_supp

/--
info: 'ObeliskPairing.SingletBridge.Bridge.opBr_disjoint' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.SingletBridge.Bridge.opBr_disjoint

/--
info: ObeliskPairing.SingletBridge.Bridge.opBr_disjoint {n : Nat} {f g : ObeliskPairing.SingletBridge.Bridge.Op n}
  {X Y : Nat → Prop} (hf : ObeliskPairing.SingletBridge.Bridge.OpSupp f X)
  (hg : ObeliskPairing.SingletBridge.Bridge.OpSupp g Y) (hXY : ∀ (s : Nat), ¬(X s ∧ Y s)) :
  ObeliskPairing.SingletBridge.Bridge.opBr f g = ObeliskPairing.SingletBridge.Bridge.opZero n
-/
#guard_msgs in
#check ObeliskPairing.SingletBridge.Bridge.opBr_disjoint

/--
info: def ObeliskPairing.SingletBridge.Bridge.pauli : (n : Nat) →
  ObeliskPairing.SingletBridge.Bridge.LocalAlgebra Nat (ObeliskPairing.SingletBridge.Bridge.Op n) :=
fun (n : Nat) =>
  { zero := ObeliskPairing.SingletBridge.Bridge.opZero n, add := ObeliskPairing.SingletBridge.Bridge.opAdd,
    br := ObeliskPairing.SingletBridge.Bridge.opBr, SuppIn := ObeliskPairing.SingletBridge.Bridge.OpSupp, mono := ⋯,
    zero_supp := ⋯, add_supp := ⋯, br_supp := ⋯, br_disjoint := ⋯ }
-/
#guard_msgs in
#print ObeliskPairing.SingletBridge.Bridge.pauli

/--
info: def ObeliskPairing.SingletBridge.Bridge.single : (n : Nat) →
  Int → Nat → Nat → ObeliskPairing.SingletBridge.Bridge.Op n :=
fun (n : Nat) (c : Int) (x0 z0 : Nat) =>
  { coeff := fun (x z : Nat) => if x = x0 ∧ z = z0 ∧ x0 < 2 ^ n ∧ z0 < 2 ^ n then c else 0, inBox := ⋯ }
-/
#guard_msgs in
#print ObeliskPairing.SingletBridge.Bridge.single

/--
info: 'ObeliskPairing.SingletBridge.Bridge.single_supp' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.SingletBridge.Bridge.single_supp

/--
info: ObeliskPairing.SingletBridge.Bridge.single_supp {n : Nat} (c : Int) (x0 z0 : Nat) :
  ObeliskPairing.SingletBridge.Bridge.OpSupp (ObeliskPairing.SingletBridge.Bridge.single n c x0 z0)
    (ObeliskPairing.SingletBridge.Bridge.Acts x0 z0)
-/
#guard_msgs in
#check ObeliskPairing.SingletBridge.Bridge.single_supp

/--
info: 'ObeliskPairing.SingletBridge.Bridge.opBr_single_coeff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.SingletBridge.Bridge.opBr_single_coeff

/--
info: ObeliskPairing.SingletBridge.Bridge.opBr_single_coeff {n : Nat} (c : Int) (x0 z0 : Nat)
  (g : ObeliskPairing.SingletBridge.Bridge.Op n) (x z : Nat) :
  (ObeliskPairing.SingletBridge.Bridge.opBr (ObeliskPairing.SingletBridge.Bridge.single n c x0 z0) g).coeff x z =
    if x0 < 2 ^ n ∧ z0 < 2 ^ n then
      c * g.coeff (x0 ^^^ x) (z0 ^^^ z) * ObeliskPairing.SingletBridge.Bridge.kap n x0 z0 (x0 ^^^ x) (z0 ^^^ z)
    else 0
-/
#guard_msgs in
#check ObeliskPairing.SingletBridge.Bridge.opBr_single_coeff

/--
info: 'ObeliskPairing.SingletBridge.Bridge.br_not_trivial' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.SingletBridge.Bridge.br_not_trivial

/--
info: ObeliskPairing.SingletBridge.Bridge.br_not_trivial :
  (ObeliskPairing.SingletBridge.Bridge.pauli 1).br (ObeliskPairing.SingletBridge.Bridge.single 1 1 1 0)
      (ObeliskPairing.SingletBridge.Bridge.single 1 1 0 1) ≠
    (ObeliskPairing.SingletBridge.Bridge.pauli 1).zero
-/
#guard_msgs in
#check ObeliskPairing.SingletBridge.Bridge.br_not_trivial

/--
info: def ObeliskPairing.SingletBridge.Bridge.comap : {S T O : Type} →
  ObeliskPairing.SingletBridge.Bridge.LocalAlgebra S O →
    (S → T) → ObeliskPairing.SingletBridge.Bridge.LocalAlgebra T O :=
fun {S T O : Type} (A : ObeliskPairing.SingletBridge.Bridge.LocalAlgebra S O) (f : S → T) =>
  { zero := A.zero, add := A.add, br := A.br, SuppIn := fun (a : O) (X : T → Prop) => A.SuppIn a fun (s : S) => X (f s),
    mono := ⋯, zero_supp := ⋯, add_supp := ⋯, br_supp := ⋯, br_disjoint := ⋯ }
-/
#guard_msgs in
#print ObeliskPairing.SingletBridge.Bridge.comap

/--
info: def ObeliskPairing.SingletBridge.Bridge.Bounded : ObeliskPairing.SingletBridge.Bridge.Ratio →
  ObeliskPairing.SingletBridge.Bridge.Cell → Prop :=
fun (r : ObeliskPairing.SingletBridge.Bridge.Ratio) (c : ObeliskPairing.SingletBridge.Bridge.Cell) =>
  c.x ≤ c.y ∧ r.q * c.y ≤ r.p * c.x
-/
#guard_msgs in
#print ObeliskPairing.SingletBridge.Bridge.Bounded

/--
info: def ObeliskPairing.SingletBridge.Bridge.touches : ObeliskPairing.SingletBridge.Bridge.Ratio → Nat → Nat → Prop :=
fun (r : ObeliskPairing.SingletBridge.Bridge.Ratio) (x u : Nat) => r.q * x ≤ r.p * u ∧ r.q * u ≤ r.p * x
-/
#guard_msgs in
#print ObeliskPairing.SingletBridge.Bridge.touches

/--
info: 'ObeliskPairing.SingletBridge.Bridge.touches_symm' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskPairing.SingletBridge.Bridge.touches_symm

/--
info: ObeliskPairing.SingletBridge.Bridge.touches_symm (r : ObeliskPairing.SingletBridge.Bridge.Ratio) {x u : Nat}
  (h : ObeliskPairing.SingletBridge.Bridge.touches r x u) : ObeliskPairing.SingletBridge.Bridge.touches r u x
-/
#guard_msgs in
#check ObeliskPairing.SingletBridge.Bridge.touches_symm

/--
info: 'ObeliskPairing.SingletBridge.Bridge.swap_touches' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskPairing.SingletBridge.Bridge.swap_touches

/--
info: ObeliskPairing.SingletBridge.Bridge.swap_touches (r : ObeliskPairing.SingletBridge.Bridge.Ratio)
  (c d : ObeliskPairing.SingletBridge.Bridge.Cell) (hc : c.x ≤ c.y) (hd : d.x ≤ d.y)
  (h1 : ObeliskPairing.SingletBridge.Bridge.Bounded r { x := c.x, y := d.y })
  (h2 : ObeliskPairing.SingletBridge.Bridge.Bounded r { x := d.x, y := c.y }) :
  ObeliskPairing.SingletBridge.Bridge.touches r c.x d.x
-/
#guard_msgs in
#check ObeliskPairing.SingletBridge.Bridge.swap_touches

/--
info: 'ObeliskPairing.SingletBridge.Bridge.swap_term_local' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskPairing.SingletBridge.Bridge.swap_term_local

/--
info: ObeliskPairing.SingletBridge.Bridge.swap_term_local (r : ObeliskPairing.SingletBridge.Bridge.Ratio) (x u : Nat)
  (h : ObeliskPairing.SingletBridge.Bridge.touches r x u) :
  ObeliskPairing.SingletBridge.Bridge.IsLocal (ObeliskPairing.SingletBridge.Bridge.touches r) fun (s : Nat) =>
    s = x ∨ s = u
-/
#guard_msgs in
#check ObeliskPairing.SingletBridge.Bridge.swap_term_local

/--
info: def ObeliskPairing.SingletBridge.Bridge.Cone : ObeliskPairing.SingletBridge.Bridge.Ratio → Nat → Nat → Nat → Prop :=
fun (r : ObeliskPairing.SingletBridge.Bridge.Ratio) (k x0 u : Nat) =>
  r.q ^ k * x0 ≤ r.p ^ k * u ∧ r.q ^ k * u ≤ r.p ^ k * x0
-/
#guard_msgs in
#print ObeliskPairing.SingletBridge.Bridge.Cone

/--
info: 'ObeliskPairing.SingletBridge.Bridge.grow1' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.SingletBridge.Bridge.grow1

/--
info: ObeliskPairing.SingletBridge.Bridge.grow1 {p q k a b c : Nat} (h1 : q ^ k * a ≤ p ^ k * b) (h2 : q * b ≤ p * c) :
  q ^ (k + 1) * a ≤ p ^ (k + 1) * c
-/
#guard_msgs in
#check ObeliskPairing.SingletBridge.Bridge.grow1

/--
info: 'ObeliskPairing.SingletBridge.Bridge.grow2' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.SingletBridge.Bridge.grow2

/--
info: ObeliskPairing.SingletBridge.Bridge.grow2 {p q k a b c : Nat} (h1 : q * a ≤ p * b) (h2 : q ^ k * b ≤ p ^ k * c) :
  q ^ (k + 1) * a ≤ p ^ (k + 1) * c
-/
#guard_msgs in
#check ObeliskPairing.SingletBridge.Bridge.grow2

/--
info: 'ObeliskPairing.SingletBridge.Bridge.ball_in_cone' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.SingletBridge.Bridge.ball_in_cone

/--
info: ObeliskPairing.SingletBridge.Bridge.ball_in_cone (r : ObeliskPairing.SingletBridge.Bridge.Ratio) (x0 k u : Nat) :
  ObeliskPairing.SingletBridge.Bridge.ball (ObeliskPairing.SingletBridge.Bridge.touches r) k (fun (s : Nat) => s = x0)
      u →
    ObeliskPairing.SingletBridge.Bridge.Cone r k x0 u
-/
#guard_msgs in
#check ObeliskPairing.SingletBridge.Bridge.ball_in_cone

/--
info: 'ObeliskPairing.SingletBridge.Bridge.cell_cone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.SingletBridge.Bridge.cell_cone

/--
info: ObeliskPairing.SingletBridge.Bridge.cell_cone {Op : Type} (r : ObeliskPairing.SingletBridge.Bridge.Ratio)
  (A : ObeliskPairing.SingletBridge.Bridge.LocalAlgebra Nat Op) (H : List (Op × (Nat → Prop)))
  (hH :
    ∀ (t : Op × (Nat → Prop)),
      t ∈ H →
        A.SuppIn t.fst t.snd ∧
          ObeliskPairing.SingletBridge.Bridge.IsLocal (ObeliskPairing.SingletBridge.Bridge.touches r) t.snd)
  (a : Op) (x0 : Nat) (ha : A.SuppIn a fun (s : Nat) => s = x0) (k : Nat) :
  A.SuppIn (ObeliskPairing.SingletBridge.Bridge.adPow A H k a) (ObeliskPairing.SingletBridge.Bridge.Cone r k x0)
-/
#guard_msgs in
#check ObeliskPairing.SingletBridge.Bridge.cell_cone

/--
info: def ObeliskPairing.SingletBridge.Bridge.rho2 : ObeliskPairing.SingletBridge.Bridge.Ratio :=
{ p := 2, q := 1, q_pos := ObeliskPairing.SingletBridge.Bridge.rho2._proof_1,
  q_le_p := ObeliskPairing.SingletBridge.Bridge.rho2._proof_2 }
-/
#guard_msgs in
#print ObeliskPairing.SingletBridge.Bridge.rho2

/--
info: def ObeliskPairing.SingletBridge.Bridge.sg : Bool → Bool → Int :=
fun (a b : Bool) => if a = b then 0 else if b = true then 1 else -1
-/
#guard_msgs in
#print ObeliskPairing.SingletBridge.Bridge.sg

/--
info: def ObeliskPairing.SingletBridge.Bridge.prodL : List Int → Int :=
fun (x : List Int) => List.brecOn x ObeliskPairing.SingletBridge.Bridge.prodL._f
-/
#guard_msgs in
#print ObeliskPairing.SingletBridge.Bridge.prodL

/--
info: 'ObeliskPairing.SingletBridge.Bridge.perm_prodL' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.SingletBridge.Bridge.perm_prodL

/--
info: ObeliskPairing.SingletBridge.Bridge.perm_prodL {l1 l2 : List Int} (h : l1.Perm l2) :
  ObeliskPairing.SingletBridge.Bridge.prodL l1 = ObeliskPairing.SingletBridge.Bridge.prodL l2
-/
#guard_msgs in
#check ObeliskPairing.SingletBridge.Bridge.perm_prodL

/--
info: def ObeliskPairing.SingletBridge.Bridge.tswap : {n : Nat} → Fin n → Fin n → Fin n → Fin n :=
fun {n : Nat} (i j k : Fin n) => if k = i then j else if k = j then i else k
-/
#guard_msgs in
#print ObeliskPairing.SingletBridge.Bridge.tswap

/--
info: 'ObeliskPairing.SingletBridge.Bridge.tswap_invol' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.SingletBridge.Bridge.tswap_invol

/--
info: ObeliskPairing.SingletBridge.Bridge.tswap_invol {n : Nat} (i j k : Fin n) :
  ObeliskPairing.SingletBridge.Bridge.tswap i j (ObeliskPairing.SingletBridge.Bridge.tswap i j k) = k
-/
#guard_msgs in
#check ObeliskPairing.SingletBridge.Bridge.tswap_invol

/--
info: 'ObeliskPairing.SingletBridge.Bridge.finRange_tswap_perm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.SingletBridge.Bridge.finRange_tswap_perm

/--
info: ObeliskPairing.SingletBridge.Bridge.finRange_tswap_perm {n : Nat} (i j : Fin n) :
  (List.map (ObeliskPairing.SingletBridge.Bridge.tswap i j) (List.finRange n)).Perm (List.finRange n)
-/
#guard_msgs in
#check ObeliskPairing.SingletBridge.Bridge.finRange_tswap_perm

/--
info: 'ObeliskPairing.SingletBridge.Bridge.prod_reindex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.SingletBridge.Bridge.prod_reindex

/--
info: ObeliskPairing.SingletBridge.Bridge.prod_reindex {n : Nat} (i j : Fin n) (g : Fin n → Int) :
  ObeliskPairing.SingletBridge.Bridge.prodL (List.map g (List.finRange n)) =
    ObeliskPairing.SingletBridge.Bridge.prodL
      (List.map (fun (k : Fin n) => g (ObeliskPairing.SingletBridge.Bridge.tswap i j k)) (List.finRange n))
-/
#guard_msgs in
#check ObeliskPairing.SingletBridge.Bridge.prod_reindex

/--
info: def ObeliskPairing.SingletBridge.Bridge.Psi : (n : Nat) → (Fin n → Fin n) → (Fin n → Bool) → (Fin n → Bool) → Int :=
fun (n : Nat) (π : Fin n → Fin n) (lo up : Fin n → Bool) =>
  ObeliskPairing.SingletBridge.Bridge.prodL
    (List.map (fun (k : Fin n) => ObeliskPairing.SingletBridge.Bridge.sg (lo k) (up (π k))) (List.finRange n))
-/
#guard_msgs in
#print ObeliskPairing.SingletBridge.Bridge.Psi

/--
info: 'ObeliskPairing.SingletBridge.Bridge.bridge_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.SingletBridge.Bridge.bridge_lower

/--
info: ObeliskPairing.SingletBridge.Bridge.bridge_lower {n : Nat} (π : Fin n → Fin n) (i j : Fin n) (lo up : Fin n → Bool) :
  ObeliskPairing.SingletBridge.Bridge.Psi n π (fun (k : Fin n) => lo (ObeliskPairing.SingletBridge.Bridge.tswap i j k))
      up =
    ObeliskPairing.SingletBridge.Bridge.Psi n (fun (k : Fin n) => π (ObeliskPairing.SingletBridge.Bridge.tswap i j k))
      lo up
-/
#guard_msgs in
#check ObeliskPairing.SingletBridge.Bridge.bridge_lower

/--
info: 'ObeliskPairing.SingletBridge.Bridge.bridge_upper' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskPairing.SingletBridge.Bridge.bridge_upper

/--
info: ObeliskPairing.SingletBridge.Bridge.bridge_upper {n : Nat} (π σ : Fin n → Fin n) (lo up : Fin n → Bool) :
  (ObeliskPairing.SingletBridge.Bridge.Psi n π lo fun (p : Fin n) => up (σ p)) =
    ObeliskPairing.SingletBridge.Bridge.Psi n (fun (k : Fin n) => σ (π k)) lo up
-/
#guard_msgs in
#check ObeliskPairing.SingletBridge.Bridge.bridge_upper

/--
info: 'ObeliskPairing.SingletBridge.Bridge.cell_swap_is_upper_swap' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.SingletBridge.Bridge.cell_swap_is_upper_swap

/--
info: ObeliskPairing.SingletBridge.Bridge.cell_swap_is_upper_swap {n : Nat} (π : Fin n → Fin n)
  (hinj : ∀ (a b : Fin n), π a = π b → a = b) (i j : Fin n) :
  (fun (k : Fin n) => π (ObeliskPairing.SingletBridge.Bridge.tswap i j k)) = fun (k : Fin n) =>
    ObeliskPairing.SingletBridge.Bridge.tswap (π i) (π j) (π k)
-/
#guard_msgs in
#check ObeliskPairing.SingletBridge.Bridge.cell_swap_is_upper_swap

/--
info: def ObeliskPairing.SingletBridge.Bridge.Adm : ObeliskPairing.SingletBridge.Bridge.Ratio →
  {n : Nat} → (Fin n → Nat) → (Fin n → Nat) → (Fin n → Fin n) → Prop :=
fun (r : ObeliskPairing.SingletBridge.Bridge.Ratio) {n : Nat} (d u : Fin n → Nat) (π : Fin n → Fin n) =>
  ∀ (k : Fin n), ObeliskPairing.SingletBridge.Bridge.Bounded r { x := d k, y := u (π k) }
-/
#guard_msgs in
#print ObeliskPairing.SingletBridge.Bridge.Adm

/--
info: def ObeliskPairing.SingletBridge.Bridge.Legal : ObeliskPairing.SingletBridge.Bridge.Ratio →
  {n : Nat} → (Fin n → Nat) → (Fin n → Nat) → (Fin n → Fin n) → Fin n → Fin n → Prop :=
fun (r : ObeliskPairing.SingletBridge.Bridge.Ratio) {n : Nat} (d u : Fin n → Nat) (π : Fin n → Fin n) (i j : Fin n) =>
  ObeliskPairing.SingletBridge.Bridge.Bounded r { x := d i, y := u (π j) } ∧
    ObeliskPairing.SingletBridge.Bridge.Bounded r { x := d j, y := u (π i) }
-/
#guard_msgs in
#print ObeliskPairing.SingletBridge.Bridge.Legal

/--
info: 'ObeliskPairing.SingletBridge.Bridge.legal_touches' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskPairing.SingletBridge.Bridge.legal_touches

/--
info: ObeliskPairing.SingletBridge.Bridge.legal_touches (r : ObeliskPairing.SingletBridge.Bridge.Ratio) {n : Nat}
  (d u : Fin n → Nat) (π : Fin n → Fin n) (i j : Fin n) (hadm : ObeliskPairing.SingletBridge.Bridge.Adm r d u π)
  (h : ObeliskPairing.SingletBridge.Bridge.Legal r d u π i j) :
  ObeliskPairing.SingletBridge.Bridge.touches r (d i) (d j)
-/
#guard_msgs in
#check ObeliskPairing.SingletBridge.Bridge.legal_touches

/--
info: 'ObeliskPairing.SingletBridge.Bridge.legal_swap_adm' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.SingletBridge.Bridge.legal_swap_adm

/--
info: ObeliskPairing.SingletBridge.Bridge.legal_swap_adm (r : ObeliskPairing.SingletBridge.Bridge.Ratio) {n : Nat}
  (d u : Fin n → Nat) (π : Fin n → Fin n) (i j : Fin n) (hadm : ObeliskPairing.SingletBridge.Bridge.Adm r d u π)
  (h : ObeliskPairing.SingletBridge.Bridge.Legal r d u π i j) :
  ObeliskPairing.SingletBridge.Bridge.Adm r d u fun (k : Fin n) => π (ObeliskPairing.SingletBridge.Bridge.tswap i j k)
-/
#guard_msgs in
#check ObeliskPairing.SingletBridge.Bridge.legal_swap_adm

/--
info: 'ObeliskPairing.SingletBridge.Bridge.bridge_legal_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.SingletBridge.Bridge.bridge_legal_swap

/--
info: ObeliskPairing.SingletBridge.Bridge.bridge_legal_swap (r : ObeliskPairing.SingletBridge.Bridge.Ratio) {n : Nat}
  (d u : Fin n → Nat) (π : Fin n → Fin n) (i j : Fin n) (hadm : ObeliskPairing.SingletBridge.Bridge.Adm r d u π)
  (h : ObeliskPairing.SingletBridge.Bridge.Legal r d u π i j) (lo up : Fin n → Bool) :
  (ObeliskPairing.SingletBridge.Bridge.Adm r d u fun (k : Fin n) =>
      π (ObeliskPairing.SingletBridge.Bridge.tswap i j k)) ∧
    ObeliskPairing.SingletBridge.Bridge.Psi n (fun (k : Fin n) => π (ObeliskPairing.SingletBridge.Bridge.tswap i j k))
        lo up =
      ObeliskPairing.SingletBridge.Bridge.Psi n π
        (fun (k : Fin n) => lo (ObeliskPairing.SingletBridge.Bridge.tswap i j k)) up
-/
#guard_msgs in
#check ObeliskPairing.SingletBridge.Bridge.bridge_legal_swap

/--
info: def ObeliskPairing.SingletBridge.Bridge.amp : {n : Nat} →
  List (Int × (Fin n → Fin n)) → (Fin n → Bool) → (Fin n → Bool) → Int :=
fun {n : Nat} (w : List (Int × (Fin n → Fin n))) (lo up : Fin n → Bool) =>
  (List.map (fun (t : Int × (Fin n → Fin n)) => t.fst * ObeliskPairing.SingletBridge.Bridge.Psi n t.snd lo up) w).sum
-/
#guard_msgs in
#print ObeliskPairing.SingletBridge.Bridge.amp

/--
info: def ObeliskPairing.SingletBridge.Bridge.swapAll : {n : Nat} →
  Fin n → Fin n → List (Int × (Fin n → Fin n)) → List (Int × (Fin n → Fin n)) :=
fun {n : Nat} (i j : Fin n) (w : List (Int × (Fin n → Fin n))) =>
  List.map
    (fun (t : Int × (Fin n → Fin n)) =>
      (t.fst, fun (k : Fin n) => t.snd (ObeliskPairing.SingletBridge.Bridge.tswap i j k)))
    w
-/
#guard_msgs in
#print ObeliskPairing.SingletBridge.Bridge.swapAll

/--
info: 'ObeliskPairing.SingletBridge.Bridge.bridge_linear' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.SingletBridge.Bridge.bridge_linear

/--
info: ObeliskPairing.SingletBridge.Bridge.bridge_linear {n : Nat} (i j : Fin n) (w : List (Int × (Fin n → Fin n)))
  (lo up : Fin n → Bool) :
  ObeliskPairing.SingletBridge.Bridge.amp (ObeliskPairing.SingletBridge.Bridge.swapAll i j w) lo up =
    ObeliskPairing.SingletBridge.Bridge.amp w (fun (k : Fin n) => lo (ObeliskPairing.SingletBridge.Bridge.tswap i j k))
      up
-/
#guard_msgs in
#check ObeliskPairing.SingletBridge.Bridge.bridge_linear

/--
info: def ObeliskPairing.SingletBridge.Bridge.swap2 : (N : Nat) → Nat → Nat → ObeliskPairing.SingletBridge.Bridge.Op N :=
fun (N i j : Nat) =>
  ObeliskPairing.SingletBridge.Bridge.opAdd (ObeliskPairing.SingletBridge.Bridge.single N 1 0 0)
    (ObeliskPairing.SingletBridge.Bridge.opAdd (ObeliskPairing.SingletBridge.Bridge.single N 1 (2 ^ i ||| 2 ^ j) 0)
      (ObeliskPairing.SingletBridge.Bridge.opAdd
        (ObeliskPairing.SingletBridge.Bridge.single N (-1) (2 ^ i ||| 2 ^ j) (2 ^ i ||| 2 ^ j))
        (ObeliskPairing.SingletBridge.Bridge.single N 1 0 (2 ^ i ||| 2 ^ j))))
-/
#guard_msgs in
#print ObeliskPairing.SingletBridge.Bridge.swap2

/--
info: 'ObeliskPairing.SingletBridge.Bridge.testBit_pair' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.SingletBridge.Bridge.testBit_pair

/--
info: ObeliskPairing.SingletBridge.Bridge.testBit_pair (i j s : Nat) (h : (2 ^ i ||| 2 ^ j).testBit s = true) : s = i ∨ s = j
-/
#guard_msgs in
#check ObeliskPairing.SingletBridge.Bridge.testBit_pair

/--
info: 'ObeliskPairing.SingletBridge.Bridge.swap2_supp' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.SingletBridge.Bridge.swap2_supp

/--
info: ObeliskPairing.SingletBridge.Bridge.swap2_supp (N i j : Nat) :
  ObeliskPairing.SingletBridge.Bridge.OpSupp (ObeliskPairing.SingletBridge.Bridge.swap2 N i j) fun (q : Nat) =>
    q = i ∨ q = j
-/
#guard_msgs in
#check ObeliskPairing.SingletBridge.Bridge.swap2_supp

/--
info: def ObeliskPairing.SingletBridge.Bridge.ent : Nat → Nat → Nat → Nat → Nat → Int :=
fun (n x z r c : Nat) =>
  if r = c ^^^ x then ObeliskPairing.SingletBridge.Bridge.sgn (ObeliskPairing.SingletBridge.Bridge.dot n z c) else 0
-/
#guard_msgs in
#print ObeliskPairing.SingletBridge.Bridge.ent

/--
info: def ObeliskPairing.SingletBridge.Bridge.swapBits : Nat → Nat :=
fun (c : Nat) => c / 2 % 2 + 2 * (c % 2)
-/
#guard_msgs in
#print ObeliskPairing.SingletBridge.Bridge.swapBits

/--
info: 'ObeliskPairing.SingletBridge.Bridge.swap2_matrix_2q' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.SingletBridge.Bridge.swap2_matrix_2q

/--
info: ObeliskPairing.SingletBridge.Bridge.swap2_matrix_2q (r c : Fin 4) :
  ObeliskPairing.SingletBridge.Bridge.ent 2 0 0 (↑r : Nat) (↑c : Nat) +
          ObeliskPairing.SingletBridge.Bridge.ent 2 3 0 (↑r : Nat) (↑c : Nat) -
        ObeliskPairing.SingletBridge.Bridge.ent 2 3 3 (↑r : Nat) (↑c : Nat) +
      ObeliskPairing.SingletBridge.Bridge.ent 2 0 3 (↑r : Nat) (↑c : Nat) =
    if (↑r : Nat) = ObeliskPairing.SingletBridge.Bridge.swapBits (↑c : Nat) then 2 else 0
-/
#guard_msgs in
#check ObeliskPairing.SingletBridge.Bridge.swap2_matrix_2q

/--
info: def ObeliskPairing.SingletBridge.Bridge.Hend : (N : Nat) →
  (Nat → Nat) → List (Nat × Nat) → List (ObeliskPairing.SingletBridge.Bridge.Op N × (Nat → Prop)) :=
fun (N : Nat) (f : Nat → Nat) (pairs : List (Nat × Nat)) =>
  List.map
    (fun (p : Nat × Nat) =>
      (ObeliskPairing.SingletBridge.Bridge.swap2 N p.fst p.snd, fun (s : Nat) => s = f p.fst ∨ s = f p.snd))
    pairs
-/
#guard_msgs in
#print ObeliskPairing.SingletBridge.Bridge.Hend

/--
info: 'ObeliskPairing.SingletBridge.Bridge.Hend_local' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.SingletBridge.Bridge.Hend_local

/--
info: ObeliskPairing.SingletBridge.Bridge.Hend_local (r : ObeliskPairing.SingletBridge.Bridge.Ratio) (N : Nat) (f : Nat → Nat)
  (pairs : List (Nat × Nat))
  (h : ∀ (p : Nat × Nat), p ∈ pairs → ObeliskPairing.SingletBridge.Bridge.touches r (f p.fst) (f p.snd))
  (t : ObeliskPairing.SingletBridge.Bridge.Op N × (Nat → Prop)) :
  t ∈ ObeliskPairing.SingletBridge.Bridge.Hend N f pairs →
    (ObeliskPairing.SingletBridge.Bridge.comap (ObeliskPairing.SingletBridge.Bridge.pauli N) f).SuppIn t.fst t.snd ∧
      ObeliskPairing.SingletBridge.Bridge.IsLocal (ObeliskPairing.SingletBridge.Bridge.touches r) t.snd
-/
#guard_msgs in
#check ObeliskPairing.SingletBridge.Bridge.Hend_local

/--
info: 'ObeliskPairing.SingletBridge.Bridge.touches_of_window' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskPairing.SingletBridge.Bridge.touches_of_window

/--
info: ObeliskPairing.SingletBridge.Bridge.touches_of_window (r : ObeliskPairing.SingletBridge.Bridge.Ratio) (x e ya yb : Nat)
  (h1 : x ≤ ya) (h2 : e ≤ yb) (h3 : ObeliskPairing.SingletBridge.Bridge.Bounded r { x := x, y := yb })
  (h4 : ObeliskPairing.SingletBridge.Bridge.Bounded r { x := e, y := ya }) :
  ObeliskPairing.SingletBridge.Bridge.touches r x e
-/
#guard_msgs in
#check ObeliskPairing.SingletBridge.Bridge.touches_of_window

/--
info: 'ObeliskPairing.SingletBridge.Bridge.endpoint_cone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.SingletBridge.Bridge.endpoint_cone

/--
info: ObeliskPairing.SingletBridge.Bridge.endpoint_cone (r : ObeliskPairing.SingletBridge.Bridge.Ratio) (N : Nat)
  (f : Nat → Nat) (pairs : List (Nat × Nat))
  (h : ∀ (p : Nat × Nat), p ∈ pairs → ObeliskPairing.SingletBridge.Bridge.touches r (f p.fst) (f p.snd))
  (a : ObeliskPairing.SingletBridge.Bridge.Op N) (x0 : Nat)
  (ha : ObeliskPairing.SingletBridge.Bridge.OpSupp a fun (q : Nat) => f q = x0) (k : Nat) :
  (ObeliskPairing.SingletBridge.Bridge.comap (ObeliskPairing.SingletBridge.Bridge.pauli N) f).SuppIn
    (ObeliskPairing.SingletBridge.Bridge.adPow
      (ObeliskPairing.SingletBridge.Bridge.comap (ObeliskPairing.SingletBridge.Bridge.pauli N) f)
      (ObeliskPairing.SingletBridge.Bridge.Hend N f pairs) k a)
    (ObeliskPairing.SingletBridge.Bridge.Cone r k x0)
-/
#guard_msgs in
#check ObeliskPairing.SingletBridge.Bridge.endpoint_cone

/--
info: def ObeliskPairing.SingletBridge.Bridge.fI : Nat → Nat :=
fun (q : Nat) => [2, 3, 5, 3, 4, 6].getD q 0
-/
#guard_msgs in
#print ObeliskPairing.SingletBridge.Bridge.fI

/--
info: def ObeliskPairing.SingletBridge.Bridge.pairsI : List (Nat × Nat) :=
[(0, 1), (1, 2)]
-/
#guard_msgs in
#print ObeliskPairing.SingletBridge.Bridge.pairsI

/--
info: 'ObeliskPairing.SingletBridge.Bridge.pairsI_touch' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.SingletBridge.Bridge.pairsI_touch

/--
info: ObeliskPairing.SingletBridge.Bridge.pairsI_touch (p : Nat × Nat) :
  p ∈ ObeliskPairing.SingletBridge.Bridge.pairsI →
    ObeliskPairing.SingletBridge.Bridge.touches ObeliskPairing.SingletBridge.Bridge.rho2
      (ObeliskPairing.SingletBridge.Bridge.fI p.fst) (ObeliskPairing.SingletBridge.Bridge.fI p.snd)
-/
#guard_msgs in
#check ObeliskPairing.SingletBridge.Bridge.pairsI_touch

/--
info: def ObeliskPairing.SingletBridge.Bridge.ZL0 : ObeliskPairing.SingletBridge.Bridge.Op 6 :=
ObeliskPairing.SingletBridge.Bridge.single 6 1 0 (2 ^ 0)
-/
#guard_msgs in
#print ObeliskPairing.SingletBridge.Bridge.ZL0

/--
info: 'ObeliskPairing.SingletBridge.Bridge.ZL0_supp' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.SingletBridge.Bridge.ZL0_supp

/--
info: ObeliskPairing.SingletBridge.Bridge.ZL0_supp :
  ObeliskPairing.SingletBridge.Bridge.OpSupp ObeliskPairing.SingletBridge.Bridge.ZL0 fun (q : Nat) =>
    ObeliskPairing.SingletBridge.Bridge.fI q = 2
-/
#guard_msgs in
#check ObeliskPairing.SingletBridge.Bridge.ZL0_supp

/--
info: 'ObeliskPairing.SingletBridge.Bridge.endpoint_cone_I' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.SingletBridge.Bridge.endpoint_cone_I

/--
info: ObeliskPairing.SingletBridge.Bridge.endpoint_cone_I (k : Nat) :
  (ObeliskPairing.SingletBridge.Bridge.comap (ObeliskPairing.SingletBridge.Bridge.pauli 6)
        ObeliskPairing.SingletBridge.Bridge.fI).SuppIn
    (ObeliskPairing.SingletBridge.Bridge.adPow
      (ObeliskPairing.SingletBridge.Bridge.comap (ObeliskPairing.SingletBridge.Bridge.pauli 6)
        ObeliskPairing.SingletBridge.Bridge.fI)
      (ObeliskPairing.SingletBridge.Bridge.Hend 6 ObeliskPairing.SingletBridge.Bridge.fI
        ObeliskPairing.SingletBridge.Bridge.pairsI)
      k ObeliskPairing.SingletBridge.Bridge.ZL0)
    (ObeliskPairing.SingletBridge.Bridge.Cone ObeliskPairing.SingletBridge.Bridge.rho2 k 2)
-/
#guard_msgs in
#check ObeliskPairing.SingletBridge.Bridge.endpoint_cone_I

/--
info: 'ObeliskPairing.SingletBridge.Bridge.swap2_exact_I' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.SingletBridge.Bridge.swap2_exact_I

/--
info: ObeliskPairing.SingletBridge.Bridge.swap2_exact_I :
  (ObeliskPairing.SingletBridge.Bridge.swap2 6 0 1).coeff 3 0 = 1 ∧
    ObeliskPairing.SingletBridge.Bridge.Acts 3 0 0 ∧ ObeliskPairing.SingletBridge.Bridge.Acts 3 0 1
-/
#guard_msgs in
#check ObeliskPairing.SingletBridge.Bridge.swap2_exact_I

/--
info: 'ObeliskPairing.SingletBridge.Bridge.br_ZL0_swap_I' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.SingletBridge.Bridge.br_ZL0_swap_I

/--
info: ObeliskPairing.SingletBridge.Bridge.br_ZL0_swap_I :
  (ObeliskPairing.SingletBridge.Bridge.opBr ObeliskPairing.SingletBridge.Bridge.ZL0
          (ObeliskPairing.SingletBridge.Bridge.swap2 6 0 1)).coeff
      3 1 =
    -2
-/
#guard_msgs in
#check ObeliskPairing.SingletBridge.Bridge.br_ZL0_swap_I

/--
info: def ObeliskPairing.SingletBridge.Bridge.dI : Fin 3 → Nat :=
fun (k : Fin 3) => [2, 3, 5].getD (↑k : Nat) 0
-/
#guard_msgs in
#print ObeliskPairing.SingletBridge.Bridge.dI

/--
info: def ObeliskPairing.SingletBridge.Bridge.uI : Fin 3 → Nat :=
fun (k : Fin 3) => [3, 4, 6].getD (↑k : Nat) 0
-/
#guard_msgs in
#print ObeliskPairing.SingletBridge.Bridge.uI

/--
info: 'ObeliskPairing.SingletBridge.Bridge.adm_I' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.SingletBridge.Bridge.adm_I

/--
info: ObeliskPairing.SingletBridge.Bridge.adm_I :
  ObeliskPairing.SingletBridge.Bridge.Adm ObeliskPairing.SingletBridge.Bridge.rho2
    ObeliskPairing.SingletBridge.Bridge.dI ObeliskPairing.SingletBridge.Bridge.uI id
-/
#guard_msgs in
#check ObeliskPairing.SingletBridge.Bridge.adm_I

/--
info: 'ObeliskPairing.SingletBridge.Bridge.legal_01_I' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.SingletBridge.Bridge.legal_01_I

/--
info: ObeliskPairing.SingletBridge.Bridge.legal_01_I :
  ObeliskPairing.SingletBridge.Bridge.Legal ObeliskPairing.SingletBridge.Bridge.rho2
    ObeliskPairing.SingletBridge.Bridge.dI ObeliskPairing.SingletBridge.Bridge.uI id 0 1
-/
#guard_msgs in
#check ObeliskPairing.SingletBridge.Bridge.legal_01_I

/--
info: 'ObeliskPairing.SingletBridge.Bridge.illegal_02_I' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.SingletBridge.Bridge.illegal_02_I

/--
info: ObeliskPairing.SingletBridge.Bridge.illegal_02_I :
  ¬ObeliskPairing.SingletBridge.Bridge.Legal ObeliskPairing.SingletBridge.Bridge.rho2
      ObeliskPairing.SingletBridge.Bridge.dI ObeliskPairing.SingletBridge.Bridge.uI id 0 2
-/
#guard_msgs in
#check ObeliskPairing.SingletBridge.Bridge.illegal_02_I

/--
info: def ObeliskPairing.SingletBridge.Bridge.d4 : Fin 4 → Nat :=
fun (k : Fin 4) => [3, 4, 5, 6].getD (↑k : Nat) 0
-/
#guard_msgs in
#print ObeliskPairing.SingletBridge.Bridge.d4

/--
info: def ObeliskPairing.SingletBridge.Bridge.u4 : Fin 4 → Nat :=
fun (k : Fin 4) => [5, 6, 7, 8].getD (↑k : Nat) 0
-/
#guard_msgs in
#print ObeliskPairing.SingletBridge.Bridge.u4

/--
info: def ObeliskPairing.SingletBridge.Bridge.ofL : List (Fin 4) → Fin 4 → Fin 4 :=
fun (l : List (Fin 4)) (k : Fin 4) => l.getD (↑k : Nat) 0
-/
#guard_msgs in
#print ObeliskPairing.SingletBridge.Bridge.ofL

/--
info: def ObeliskPairing.SingletBridge.Bridge.KV : List (Int × (Fin 4 → Fin 4)) :=
[(-1, ObeliskPairing.SingletBridge.Bridge.ofL [0, 1, 2, 3]), (1, ObeliskPairing.SingletBridge.Bridge.ofL [0, 1, 3, 2]),
  (1, ObeliskPairing.SingletBridge.Bridge.ofL [0, 2, 1, 3]), (-1, ObeliskPairing.SingletBridge.Bridge.ofL [0, 2, 3, 1]),
  (-1, ObeliskPairing.SingletBridge.Bridge.ofL [0, 3, 1, 2]), (1, ObeliskPairing.SingletBridge.Bridge.ofL [0, 3, 2, 1])]
-/
#guard_msgs in
#print ObeliskPairing.SingletBridge.Bridge.KV

/--
info: def ObeliskPairing.SingletBridge.Bridge.admB : (Fin 4 → Fin 4) → Bool :=
fun (π : Fin 4 → Fin 4) =>
  (List.finRange 4).all fun (k : Fin 4) =>
    decide
      (ObeliskPairing.SingletBridge.Bridge.Bounded ObeliskPairing.SingletBridge.Bridge.rho2
        { x := ObeliskPairing.SingletBridge.Bridge.d4 k, y := ObeliskPairing.SingletBridge.Bridge.u4 (π k) })
-/
#guard_msgs in
#print ObeliskPairing.SingletBridge.Bridge.admB

/--
info: def ObeliskPairing.SingletBridge.Bridge.bits : Fin 16 → Fin 4 → Bool :=
fun (b : Fin 16) (k : Fin 4) => (↑b : Nat).testBit (↑k : Nat)
-/
#guard_msgs in
#print ObeliskPairing.SingletBridge.Bridge.bits

/--
info: 'ObeliskPairing.SingletBridge.Bridge.KV_admissible' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.SingletBridge.Bridge.KV_admissible

/--
info: ObeliskPairing.SingletBridge.Bridge.KV_admissible :
  (ObeliskPairing.SingletBridge.Bridge.KV.all fun (t : Int × (Fin 4 → Fin 4)) =>
      ObeliskPairing.SingletBridge.Bridge.admB t.snd) =
    true
-/
#guard_msgs in
#check ObeliskPairing.SingletBridge.Bridge.KV_admissible

/--
info: 'ObeliskPairing.SingletBridge.Bridge.KV_endpoint_zero' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.SingletBridge.Bridge.KV_endpoint_zero

/--
info: ObeliskPairing.SingletBridge.Bridge.KV_endpoint_zero (lo up : Fin 16) :
  ObeliskPairing.SingletBridge.Bridge.amp ObeliskPairing.SingletBridge.Bridge.KV
      (ObeliskPairing.SingletBridge.Bridge.bits lo) (ObeliskPairing.SingletBridge.Bridge.bits up) =
    0
-/
#guard_msgs in
#check ObeliskPairing.SingletBridge.Bridge.KV_endpoint_zero

/--
info: def ObeliskPairing.SingletBridge.Bridge.legalSwap01 : List (Int × (Fin 4 → Fin 4)) → List (Int × (Fin 4 → Fin 4)) :=
fun (w : List (Int × (Fin 4 → Fin 4))) =>
  List.map
    (fun (t : Int × (Fin 4 → Fin 4)) =>
      (if
            (ObeliskPairing.SingletBridge.Bridge.admB fun (k : Fin 4) =>
                t.snd (ObeliskPairing.SingletBridge.Bridge.tswap 0 1 k)) =
              true then
          t.fst
        else 0,
        fun (k : Fin 4) => t.snd (ObeliskPairing.SingletBridge.Bridge.tswap 0 1 k)))
    w
-/
#guard_msgs in
#print ObeliskPairing.SingletBridge.Bridge.legalSwap01

/--
info: 'ObeliskPairing.SingletBridge.Bridge.legal_image_nonzero' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.SingletBridge.Bridge.legal_image_nonzero

/--
info: ObeliskPairing.SingletBridge.Bridge.legal_image_nonzero :
  ObeliskPairing.SingletBridge.Bridge.amp
      (ObeliskPairing.SingletBridge.Bridge.legalSwap01 ObeliskPairing.SingletBridge.Bridge.KV)
      (ObeliskPairing.SingletBridge.Bridge.bits 7) (ObeliskPairing.SingletBridge.Bridge.bits 4) =
    -1
-/
#guard_msgs in
#check ObeliskPairing.SingletBridge.Bridge.legal_image_nonzero

/--
info: 'ObeliskPairing.SingletBridge.Bridge.ungated_image_zero' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.SingletBridge.Bridge.ungated_image_zero

/--
info: ObeliskPairing.SingletBridge.Bridge.ungated_image_zero :
  ObeliskPairing.SingletBridge.Bridge.amp
      (ObeliskPairing.SingletBridge.Bridge.swapAll 0 1 ObeliskPairing.SingletBridge.Bridge.KV)
      (ObeliskPairing.SingletBridge.Bridge.bits 7) (ObeliskPairing.SingletBridge.Bridge.bits 4) =
    0
-/
#guard_msgs in
#check ObeliskPairing.SingletBridge.Bridge.ungated_image_zero

/-! ## Obelisk.Readings.Pairing.SingletBridge — `Obelisk/Readings/Pairing/SingletBridge.lean` -/

/--
info: structure ObeliskPairing.SingletBridge.Bridge.LocalAlgebra (S Op : Type) : Type
number of parameters: 2
fields:
  ObeliskPairing.SingletBridge.Bridge.LocalAlgebra.zero : Op
  ObeliskPairing.SingletBridge.Bridge.LocalAlgebra.add : Op → Op → Op
  ObeliskPairing.SingletBridge.Bridge.LocalAlgebra.br : Op → Op → Op
  ObeliskPairing.SingletBridge.Bridge.LocalAlgebra.SuppIn : Op → (S → Prop) → Prop
  ObeliskPairing.SingletBridge.Bridge.LocalAlgebra.mono : ∀ {a : Op} {X Y : S → Prop},
      self.SuppIn a X → (∀ (s : S), X s → Y s) → self.SuppIn a Y
  ObeliskPairing.SingletBridge.Bridge.LocalAlgebra.zero_supp : ∀ (X : S → Prop), self.SuppIn self.zero X
  ObeliskPairing.SingletBridge.Bridge.LocalAlgebra.add_supp : ∀ {a b : Op} {X : S → Prop},
      self.SuppIn a X → self.SuppIn b X → self.SuppIn (self.add a b) X
  ObeliskPairing.SingletBridge.Bridge.LocalAlgebra.br_supp : ∀ {a b : Op} {X Y : S → Prop},
      self.SuppIn a X → self.SuppIn b Y → self.SuppIn (self.br a b) fun (s : S) => X s ∨ Y s
  ObeliskPairing.SingletBridge.Bridge.LocalAlgebra.br_disjoint : ∀ {a b : Op} {X Y : S → Prop},
      self.SuppIn a X → self.SuppIn b Y → (∀ (s : S), ¬(X s ∧ Y s)) → self.br a b = self.zero
constructor:
  ObeliskPairing.SingletBridge.Bridge.LocalAlgebra.mk {S Op : Type} (zero : Op) (add br : Op → Op → Op)
    (SuppIn : Op → (S → Prop) → Prop)
    (mono : ∀ {a : Op} {X Y : S → Prop}, SuppIn a X → (∀ (s : S), X s → Y s) → SuppIn a Y)
    (zero_supp : ∀ (X : S → Prop), SuppIn zero X)
    (add_supp : ∀ {a b : Op} {X : S → Prop}, SuppIn a X → SuppIn b X → SuppIn (add a b) X)
    (br_supp : ∀ {a b : Op} {X Y : S → Prop}, SuppIn a X → SuppIn b Y → SuppIn (br a b) fun (s : S) => X s ∨ Y s)
    (br_disjoint : ∀ {a b : Op} {X Y : S → Prop}, SuppIn a X → SuppIn b Y → (∀ (s : S), ¬(X s ∧ Y s)) → br a b = zero) :
    ObeliskPairing.SingletBridge.Bridge.LocalAlgebra S Op
-/
#guard_msgs in
#print ObeliskPairing.SingletBridge.Bridge.LocalAlgebra

/--
info: structure ObeliskPairing.SingletBridge.Bridge.Op (n : Nat) : Type
number of parameters: 1
fields:
  ObeliskPairing.SingletBridge.Bridge.Op.coeff : Nat → Nat → Int
  ObeliskPairing.SingletBridge.Bridge.Op.inBox : ∀ (x z : Nat), self.coeff x z ≠ 0 → x < 2 ^ n ∧ z < 2 ^ n
constructor:
  ObeliskPairing.SingletBridge.Bridge.Op.mk {n : Nat} (coeff : Nat → Nat → Int)
    (inBox : ∀ (x z : Nat), coeff x z ≠ 0 → x < 2 ^ n ∧ z < 2 ^ n) : ObeliskPairing.SingletBridge.Bridge.Op n
-/
#guard_msgs in
#print ObeliskPairing.SingletBridge.Bridge.Op

/--
info: structure ObeliskPairing.SingletBridge.Bridge.Ratio : Type
number of parameters: 0
fields:
  ObeliskPairing.SingletBridge.Bridge.Ratio.p : Nat
  ObeliskPairing.SingletBridge.Bridge.Ratio.q : Nat
  ObeliskPairing.SingletBridge.Bridge.Ratio.q_pos : 0 < self.q
  ObeliskPairing.SingletBridge.Bridge.Ratio.q_le_p : self.q ≤ self.p
constructor:
  ObeliskPairing.SingletBridge.Bridge.Ratio.mk (p q : Nat) (q_pos : 0 < q) (q_le_p : q ≤ p) :
    ObeliskPairing.SingletBridge.Bridge.Ratio
-/
#guard_msgs in
#print ObeliskPairing.SingletBridge.Bridge.Ratio

/--
info: structure ObeliskPairing.SingletBridge.Bridge.Cell : Type
number of parameters: 0
fields:
  ObeliskPairing.SingletBridge.Bridge.Cell.x : Nat
  ObeliskPairing.SingletBridge.Bridge.Cell.y : Nat
constructor:
  ObeliskPairing.SingletBridge.Bridge.Cell.mk (x y : Nat) : ObeliskPairing.SingletBridge.Bridge.Cell
-/
#guard_msgs in
#print ObeliskPairing.SingletBridge.Bridge.Cell
