import Obelisk.Readings.Pairing.Pairings

/-! # Guard entries for `Obelisk.Readings.Pairing.Pairings`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## `Obelisk/Readings/Pairing/Pairings.lean` -/

/--
info: def ObeliskPairing.Pairings.Pairings.nbhd : {S : Type} → (S → S → Prop) → (S → Prop) → S → Prop :=
fun {S : Type} (adj : S → S → Prop) (X : S → Prop) (s : S) => X s ∨ ∃ (t : S), X t ∧ adj t s
-/
#guard_msgs in
#print ObeliskPairing.Pairings.Pairings.nbhd

/--
info: def ObeliskPairing.Pairings.Pairings.ball : {S : Type} → (S → S → Prop) → Nat → (S → Prop) → S → Prop :=
fun {S : Type} (adj : S → S → Prop) (x : Nat) (x_1 : S → Prop) =>
  Nat.brecOn (motive := fun (x : Nat) => (S → Prop) → S → Prop) x (ObeliskPairing.Pairings.Pairings.ball._f adj) x_1
-/
#guard_msgs in
#print ObeliskPairing.Pairings.Pairings.ball

/--
info: def ObeliskPairing.Pairings.Pairings.IsLocal : {S : Type} → (S → S → Prop) → (S → Prop) → Prop :=
fun {S : Type} (adj : S → S → Prop) (T : S → Prop) => ∀ (s t : S), T s → T t → s = t ∨ adj s t
-/
#guard_msgs in
#print ObeliskPairing.Pairings.Pairings.IsLocal

/--
info: def ObeliskPairing.Pairings.Pairings.ad : {S Op : Type} →
  ObeliskPairing.Pairings.Pairings.LocalAlgebra S Op → List (Op × (S → Prop)) → Op → Op :=
fun {S Op : Type} (A : ObeliskPairing.Pairings.Pairings.LocalAlgebra S Op) (H : List (Op × (S → Prop))) (a : Op) =>
  List.foldr (fun (t : Op × (S → Prop)) (acc : Op) => A.add (A.br t.fst a) acc) A.zero H
-/
#guard_msgs in
#print ObeliskPairing.Pairings.Pairings.ad

/--
info: def ObeliskPairing.Pairings.Pairings.adPow : {S Op : Type} →
  ObeliskPairing.Pairings.Pairings.LocalAlgebra S Op → List (Op × (S → Prop)) → Nat → Op → Op :=
fun {S Op : Type} (A : ObeliskPairing.Pairings.Pairings.LocalAlgebra S Op) (H : List (Op × (S → Prop))) (x : Nat)
    (x_1 : Op) =>
  Nat.brecOn (motive := fun (x : Nat) => Op → Op) x (ObeliskPairing.Pairings.Pairings.adPow._f A H) x_1
-/
#guard_msgs in
#print ObeliskPairing.Pairings.Pairings.adPow

/--
info: 'ObeliskPairing.Pairings.Pairings.ad_supp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Pairings.Pairings.ad_supp

/--
info: ObeliskPairing.Pairings.Pairings.ad_supp {S Op : Type} (A : ObeliskPairing.Pairings.Pairings.LocalAlgebra S Op)
  (adj : S → S → Prop) (H : List (Op × (S → Prop)))
  (hH : ∀ (t : Op × (S → Prop)), t ∈ H → A.SuppIn t.fst t.snd ∧ ObeliskPairing.Pairings.Pairings.IsLocal adj t.snd)
  (a : Op) (X : S → Prop) (ha : A.SuppIn a X) :
  A.SuppIn (ObeliskPairing.Pairings.Pairings.ad A H a) (ObeliskPairing.Pairings.Pairings.nbhd adj X)
-/
#guard_msgs in
#check ObeliskPairing.Pairings.Pairings.ad_supp

/--
info: 'ObeliskPairing.Pairings.Pairings.adPow_supp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Pairings.Pairings.adPow_supp

/--
info: ObeliskPairing.Pairings.Pairings.adPow_supp {S Op : Type} (A : ObeliskPairing.Pairings.Pairings.LocalAlgebra S Op)
  (adj : S → S → Prop) (H : List (Op × (S → Prop)))
  (hH : ∀ (t : Op × (S → Prop)), t ∈ H → A.SuppIn t.fst t.snd ∧ ObeliskPairing.Pairings.Pairings.IsLocal adj t.snd)
  (a : Op) (X : S → Prop) (ha : A.SuppIn a X) (k : Nat) :
  A.SuppIn (ObeliskPairing.Pairings.Pairings.adPow A H k a) (ObeliskPairing.Pairings.Pairings.ball adj k X)
-/
#guard_msgs in
#check ObeliskPairing.Pairings.Pairings.adPow_supp

/--
info: 'ObeliskPairing.Pairings.Pairings.outside_cone_commutes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Pairings.Pairings.outside_cone_commutes

/--
info: ObeliskPairing.Pairings.Pairings.outside_cone_commutes {S Op : Type}
  (A : ObeliskPairing.Pairings.Pairings.LocalAlgebra S Op) (adj : S → S → Prop) (H : List (Op × (S → Prop)))
  (hH : ∀ (t : Op × (S → Prop)), t ∈ H → A.SuppIn t.fst t.snd ∧ ObeliskPairing.Pairings.Pairings.IsLocal adj t.snd)
  (a b : Op) (X Y : S → Prop) (ha : A.SuppIn a X) (hb : A.SuppIn b Y) (k : Nat)
  (hfar : ∀ (s : S), ¬(ObeliskPairing.Pairings.Pairings.ball adj k X s ∧ Y s)) :
  A.br (ObeliskPairing.Pairings.Pairings.adPow A H k a) b = A.zero
-/
#guard_msgs in
#check ObeliskPairing.Pairings.Pairings.outside_cone_commutes

/--
info: def ObeliskPairing.Pairings.Pairings.sumRange : Nat → (Nat → Int) → Int :=
fun (x : Nat) (x_1 : Nat → Int) =>
  Nat.brecOn (motive := fun (x : Nat) => (Nat → Int) → Int) x ObeliskPairing.Pairings.Pairings.sumRange._f x_1
-/
#guard_msgs in
#print ObeliskPairing.Pairings.Pairings.sumRange

/--
info: 'ObeliskPairing.Pairings.Pairings.sumRange_eq_zero' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Pairings.Pairings.sumRange_eq_zero

/--
info: ObeliskPairing.Pairings.Pairings.sumRange_eq_zero {N : Nat} {F : Nat → Int} (h : ∀ (k : Nat), k < N → F k = 0) :
  ObeliskPairing.Pairings.Pairings.sumRange N F = 0
-/
#guard_msgs in
#check ObeliskPairing.Pairings.Pairings.sumRange_eq_zero

/--
info: 'ObeliskPairing.Pairings.Pairings.exists_ne_zero_of_sumRange' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Pairings.Pairings.exists_ne_zero_of_sumRange

/--
info: ObeliskPairing.Pairings.Pairings.exists_ne_zero_of_sumRange {N : Nat} {F : Nat → Int}
  (h : ObeliskPairing.Pairings.Pairings.sumRange N F ≠ 0) : ∃ (k : Nat), k < N ∧ F k ≠ 0
-/
#guard_msgs in
#check ObeliskPairing.Pairings.Pairings.exists_ne_zero_of_sumRange

/--
info: 'ObeliskPairing.Pairings.Pairings.sumRange_single' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Pairings.Pairings.sumRange_single

/--
info: ObeliskPairing.Pairings.Pairings.sumRange_single {N : Nat} (k0 : Nat) {F : Nat → Int}
  (h : ∀ (k : Nat), k ≠ k0 → F k = 0) : ObeliskPairing.Pairings.Pairings.sumRange N F = if k0 < N then F k0 else 0
-/
#guard_msgs in
#check ObeliskPairing.Pairings.Pairings.sumRange_single

/--
info: def ObeliskPairing.Pairings.Pairings.boxSum : Nat → (Nat → Nat → Int) → Int :=
fun (n : Nat) (F : Nat → Nat → Int) =>
  ObeliskPairing.Pairings.Pairings.sumRange (2 ^ n) fun (x : Nat) =>
    ObeliskPairing.Pairings.Pairings.sumRange (2 ^ n) fun (z : Nat) => F x z
-/
#guard_msgs in
#print ObeliskPairing.Pairings.Pairings.boxSum

/--
info: 'ObeliskPairing.Pairings.Pairings.boxSum_eq_zero' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Pairings.Pairings.boxSum_eq_zero

/--
info: ObeliskPairing.Pairings.Pairings.boxSum_eq_zero {n : Nat} {F : Nat → Nat → Int}
  (h : ∀ (x z : Nat), x < 2 ^ n → z < 2 ^ n → F x z = 0) : ObeliskPairing.Pairings.Pairings.boxSum n F = 0
-/
#guard_msgs in
#check ObeliskPairing.Pairings.Pairings.boxSum_eq_zero

/--
info: 'ObeliskPairing.Pairings.Pairings.exists_ne_zero_of_boxSum' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Pairings.Pairings.exists_ne_zero_of_boxSum

/--
info: ObeliskPairing.Pairings.Pairings.exists_ne_zero_of_boxSum {n : Nat} {F : Nat → Nat → Int}
  (h : ObeliskPairing.Pairings.Pairings.boxSum n F ≠ 0) : ∃ (x : Nat), ∃ (z : Nat), x < 2 ^ n ∧ z < 2 ^ n ∧ F x z ≠ 0
-/
#guard_msgs in
#check ObeliskPairing.Pairings.Pairings.exists_ne_zero_of_boxSum

/--
info: 'ObeliskPairing.Pairings.Pairings.boxSum_single' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Pairings.Pairings.boxSum_single

/--
info: ObeliskPairing.Pairings.Pairings.boxSum_single {n : Nat} (x0 z0 : Nat) {F : Nat → Nat → Int}
  (h : ∀ (x z : Nat), ¬(x = x0 ∧ z = z0) → F x z = 0) :
  ObeliskPairing.Pairings.Pairings.boxSum n F = if x0 < 2 ^ n ∧ z0 < 2 ^ n then F x0 z0 else 0
-/
#guard_msgs in
#check ObeliskPairing.Pairings.Pairings.boxSum_single

/--
info: 'ObeliskPairing.Pairings.Pairings.ne_zero_of_mul3' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Pairings.Pairings.ne_zero_of_mul3

/--
info: ObeliskPairing.Pairings.Pairings.ne_zero_of_mul3 {a b c : Int} (h : a * b * c ≠ 0) : a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0
-/
#guard_msgs in
#check ObeliskPairing.Pairings.Pairings.ne_zero_of_mul3

/--
info: def ObeliskPairing.Pairings.Pairings.dot : Nat → Nat → Nat → Bool :=
fun (n a b : Nat) => List.foldl (fun (acc : Bool) (i : Nat) => acc ^^ a.testBit i && b.testBit i) false (List.range n)
-/
#guard_msgs in
#print ObeliskPairing.Pairings.Pairings.dot

/--
info: 'ObeliskPairing.Pairings.Pairings.foldl_xor_const' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Pairings.Pairings.foldl_xor_const

/--
info: ObeliskPairing.Pairings.Pairings.foldl_xor_const (a b : Nat) (h : ∀ (i : Nat), (a.testBit i && b.testBit i) = false)
  (l : List Nat) (acc : Bool) : List.foldl (fun (acc : Bool) (i : Nat) => acc ^^ a.testBit i && b.testBit i) acc l = acc
-/
#guard_msgs in
#check ObeliskPairing.Pairings.Pairings.foldl_xor_const

/--
info: 'ObeliskPairing.Pairings.Pairings.dot_eq_false' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Pairings.Pairings.dot_eq_false

/--
info: ObeliskPairing.Pairings.Pairings.dot_eq_false {n a b : Nat} (h : ∀ (i : Nat), (a.testBit i && b.testBit i) = false) :
  ObeliskPairing.Pairings.Pairings.dot n a b = false
-/
#guard_msgs in
#check ObeliskPairing.Pairings.Pairings.dot_eq_false

/--
info: def ObeliskPairing.Pairings.Pairings.sgn : Bool → Int :=
fun (b : Bool) => if b = true then -1 else 1
-/
#guard_msgs in
#print ObeliskPairing.Pairings.Pairings.sgn

/--
info: def ObeliskPairing.Pairings.Pairings.kap : Nat → Nat → Nat → Nat → Nat → Int :=
fun (n x z x' z' : Nat) =>
  ObeliskPairing.Pairings.Pairings.sgn (ObeliskPairing.Pairings.Pairings.dot n z x') -
    ObeliskPairing.Pairings.Pairings.sgn (ObeliskPairing.Pairings.Pairings.dot n z' x)
-/
#guard_msgs in
#print ObeliskPairing.Pairings.Pairings.kap

/--
info: 'ObeliskPairing.Pairings.Pairings.Op.ext'' depends on axioms: [Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Pairings.Pairings.Op.ext'

/--
info: ObeliskPairing.Pairings.Pairings.Op.ext' {n : Nat} {f g : ObeliskPairing.Pairings.Pairings.Op n}
  (h : ∀ (x z : Nat), f.coeff x z = g.coeff x z) : f = g
-/
#guard_msgs in
#check ObeliskPairing.Pairings.Pairings.Op.ext'

/--
info: 'ObeliskPairing.Pairings.Pairings.xor_xor_cancel' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Pairings.Pairings.xor_xor_cancel

/--
info: ObeliskPairing.Pairings.Pairings.xor_xor_cancel (a b : Nat) : a ^^^ (a ^^^ b) = b
-/
#guard_msgs in
#check ObeliskPairing.Pairings.Pairings.xor_xor_cancel

/--
info: def ObeliskPairing.Pairings.Pairings.opZero : (n : Nat) → ObeliskPairing.Pairings.Pairings.Op n :=
fun (n : Nat) => { coeff := fun (x x_1 : Nat) => 0, inBox := ⋯ }
-/
#guard_msgs in
#print ObeliskPairing.Pairings.Pairings.opZero

/--
info: def ObeliskPairing.Pairings.Pairings.opAdd : {n : Nat} →
  ObeliskPairing.Pairings.Pairings.Op n →
    ObeliskPairing.Pairings.Pairings.Op n → ObeliskPairing.Pairings.Pairings.Op n :=
fun {n : Nat} (f g : ObeliskPairing.Pairings.Pairings.Op n) =>
  { coeff := fun (x z : Nat) => f.coeff x z + g.coeff x z, inBox := ⋯ }
-/
#guard_msgs in
#print ObeliskPairing.Pairings.Pairings.opAdd

/--
info: def ObeliskPairing.Pairings.Pairings.brTerm : (n : Nat) →
  ObeliskPairing.Pairings.Pairings.Op n → ObeliskPairing.Pairings.Pairings.Op n → Nat → Nat → Nat → Nat → Int :=
fun (n : Nat) (f g : ObeliskPairing.Pairings.Pairings.Op n) (x z x1 z1 : Nat) =>
  f.coeff x1 z1 * g.coeff (x1 ^^^ x) (z1 ^^^ z) * ObeliskPairing.Pairings.Pairings.kap n x1 z1 (x1 ^^^ x) (z1 ^^^ z)
-/
#guard_msgs in
#print ObeliskPairing.Pairings.Pairings.brTerm

/--
info: def ObeliskPairing.Pairings.Pairings.opBr : {n : Nat} →
  ObeliskPairing.Pairings.Pairings.Op n →
    ObeliskPairing.Pairings.Pairings.Op n → ObeliskPairing.Pairings.Pairings.Op n :=
fun {n : Nat} (f g : ObeliskPairing.Pairings.Pairings.Op n) =>
  {
    coeff := fun (x z : Nat) =>
      ObeliskPairing.Pairings.Pairings.boxSum n (ObeliskPairing.Pairings.Pairings.brTerm n f g x z),
    inBox := ⋯ }
-/
#guard_msgs in
#print ObeliskPairing.Pairings.Pairings.opBr

/--
info: def ObeliskPairing.Pairings.Pairings.Acts : Nat → Nat → Nat → Prop :=
fun (x z i : Nat) => x.testBit i = true ∨ z.testBit i = true
-/
#guard_msgs in
#print ObeliskPairing.Pairings.Pairings.Acts

/--
info: def ObeliskPairing.Pairings.Pairings.OpSupp : {n : Nat} → ObeliskPairing.Pairings.Pairings.Op n → (Nat → Prop) → Prop :=
fun {n : Nat} (f : ObeliskPairing.Pairings.Pairings.Op n) (X : Nat → Prop) =>
  ∀ (x z : Nat), f.coeff x z ≠ 0 → ∀ (i : Nat), ObeliskPairing.Pairings.Pairings.Acts x z i → X i
-/
#guard_msgs in
#print ObeliskPairing.Pairings.Pairings.OpSupp

/--
info: 'ObeliskPairing.Pairings.Pairings.acts_split' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Pairings.Pairings.acts_split

/--
info: ObeliskPairing.Pairings.Pairings.acts_split (x z x1 z1 i : Nat) (h : ObeliskPairing.Pairings.Pairings.Acts x z i) :
  ObeliskPairing.Pairings.Pairings.Acts x1 z1 i ∨ ObeliskPairing.Pairings.Pairings.Acts (x1 ^^^ x) (z1 ^^^ z) i
-/
#guard_msgs in
#check ObeliskPairing.Pairings.Pairings.acts_split

/--
info: 'ObeliskPairing.Pairings.Pairings.and_false_of_disjoint' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Pairings.Pairings.and_false_of_disjoint

/--
info: ObeliskPairing.Pairings.Pairings.and_false_of_disjoint {a b : Nat} {X Y : Nat → Prop}
  (ha : ∀ (i : Nat), a.testBit i = true → X i) (hb : ∀ (i : Nat), b.testBit i = true → Y i)
  (hXY : ∀ (s : Nat), ¬(X s ∧ Y s)) (i : Nat) : (a.testBit i && b.testBit i) = false
-/
#guard_msgs in
#check ObeliskPairing.Pairings.Pairings.and_false_of_disjoint

/--
info: 'ObeliskPairing.Pairings.Pairings.opAdd_supp' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Pairings.Pairings.opAdd_supp

/--
info: ObeliskPairing.Pairings.Pairings.opAdd_supp {n : Nat} {f g : ObeliskPairing.Pairings.Pairings.Op n} {X : Nat → Prop}
  (hf : ObeliskPairing.Pairings.Pairings.OpSupp f X) (hg : ObeliskPairing.Pairings.Pairings.OpSupp g X) :
  ObeliskPairing.Pairings.Pairings.OpSupp (ObeliskPairing.Pairings.Pairings.opAdd f g) X
-/
#guard_msgs in
#check ObeliskPairing.Pairings.Pairings.opAdd_supp

/--
info: 'ObeliskPairing.Pairings.Pairings.opBr_supp' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Pairings.Pairings.opBr_supp

/--
info: ObeliskPairing.Pairings.Pairings.opBr_supp {n : Nat} {f g : ObeliskPairing.Pairings.Pairings.Op n} {X Y : Nat → Prop}
  (hf : ObeliskPairing.Pairings.Pairings.OpSupp f X) (hg : ObeliskPairing.Pairings.Pairings.OpSupp g Y) :
  ObeliskPairing.Pairings.Pairings.OpSupp (ObeliskPairing.Pairings.Pairings.opBr f g) fun (s : Nat) => X s ∨ Y s
-/
#guard_msgs in
#check ObeliskPairing.Pairings.Pairings.opBr_supp

/--
info: 'ObeliskPairing.Pairings.Pairings.opBr_disjoint' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Pairings.Pairings.opBr_disjoint

/--
info: ObeliskPairing.Pairings.Pairings.opBr_disjoint {n : Nat} {f g : ObeliskPairing.Pairings.Pairings.Op n}
  {X Y : Nat → Prop} (hf : ObeliskPairing.Pairings.Pairings.OpSupp f X)
  (hg : ObeliskPairing.Pairings.Pairings.OpSupp g Y) (hXY : ∀ (s : Nat), ¬(X s ∧ Y s)) :
  ObeliskPairing.Pairings.Pairings.opBr f g = ObeliskPairing.Pairings.Pairings.opZero n
-/
#guard_msgs in
#check ObeliskPairing.Pairings.Pairings.opBr_disjoint

/--
info: def ObeliskPairing.Pairings.Pairings.pauli : (n : Nat) →
  ObeliskPairing.Pairings.Pairings.LocalAlgebra Nat (ObeliskPairing.Pairings.Pairings.Op n) :=
fun (n : Nat) =>
  { zero := ObeliskPairing.Pairings.Pairings.opZero n, add := ObeliskPairing.Pairings.Pairings.opAdd,
    br := ObeliskPairing.Pairings.Pairings.opBr, SuppIn := ObeliskPairing.Pairings.Pairings.OpSupp, mono := ⋯,
    zero_supp := ⋯, add_supp := ⋯, br_supp := ⋯, br_disjoint := ⋯ }
-/
#guard_msgs in
#print ObeliskPairing.Pairings.Pairings.pauli

/--
info: def ObeliskPairing.Pairings.Pairings.single : (n : Nat) → Int → Nat → Nat → ObeliskPairing.Pairings.Pairings.Op n :=
fun (n : Nat) (c : Int) (x0 z0 : Nat) =>
  { coeff := fun (x z : Nat) => if x = x0 ∧ z = z0 ∧ x0 < 2 ^ n ∧ z0 < 2 ^ n then c else 0, inBox := ⋯ }
-/
#guard_msgs in
#print ObeliskPairing.Pairings.Pairings.single

/--
info: 'ObeliskPairing.Pairings.Pairings.single_supp' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Pairings.Pairings.single_supp

/--
info: ObeliskPairing.Pairings.Pairings.single_supp {n : Nat} (c : Int) (x0 z0 : Nat) :
  ObeliskPairing.Pairings.Pairings.OpSupp (ObeliskPairing.Pairings.Pairings.single n c x0 z0)
    (ObeliskPairing.Pairings.Pairings.Acts x0 z0)
-/
#guard_msgs in
#check ObeliskPairing.Pairings.Pairings.single_supp

/--
info: 'ObeliskPairing.Pairings.Pairings.opBr_single_coeff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Pairings.Pairings.opBr_single_coeff

/--
info: ObeliskPairing.Pairings.Pairings.opBr_single_coeff {n : Nat} (c : Int) (x0 z0 : Nat)
  (g : ObeliskPairing.Pairings.Pairings.Op n) (x z : Nat) :
  (ObeliskPairing.Pairings.Pairings.opBr (ObeliskPairing.Pairings.Pairings.single n c x0 z0) g).coeff x z =
    if x0 < 2 ^ n ∧ z0 < 2 ^ n then
      c * g.coeff (x0 ^^^ x) (z0 ^^^ z) * ObeliskPairing.Pairings.Pairings.kap n x0 z0 (x0 ^^^ x) (z0 ^^^ z)
    else 0
-/
#guard_msgs in
#check ObeliskPairing.Pairings.Pairings.opBr_single_coeff

/--
info: 'ObeliskPairing.Pairings.Pairings.br_not_trivial' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Pairings.Pairings.br_not_trivial

/--
info: ObeliskPairing.Pairings.Pairings.br_not_trivial :
  (ObeliskPairing.Pairings.Pairings.pauli 1).br (ObeliskPairing.Pairings.Pairings.single 1 1 1 0)
      (ObeliskPairing.Pairings.Pairings.single 1 1 0 1) ≠
    (ObeliskPairing.Pairings.Pairings.pauli 1).zero
-/
#guard_msgs in
#check ObeliskPairing.Pairings.Pairings.br_not_trivial

/--
info: def ObeliskPairing.Pairings.Pairings.comap : {S T O : Type} →
  ObeliskPairing.Pairings.Pairings.LocalAlgebra S O → (S → T) → ObeliskPairing.Pairings.Pairings.LocalAlgebra T O :=
fun {S T O : Type} (A : ObeliskPairing.Pairings.Pairings.LocalAlgebra S O) (f : S → T) =>
  { zero := A.zero, add := A.add, br := A.br, SuppIn := fun (a : O) (X : T → Prop) => A.SuppIn a fun (s : S) => X (f s),
    mono := ⋯, zero_supp := ⋯, add_supp := ⋯, br_supp := ⋯, br_disjoint := ⋯ }
-/
#guard_msgs in
#print ObeliskPairing.Pairings.Pairings.comap

/--
info: def ObeliskPairing.Pairings.Pairings.Bounded : ObeliskPairing.Pairings.Pairings.Ratio →
  ObeliskPairing.Pairings.Pairings.Cell → Prop :=
fun (r : ObeliskPairing.Pairings.Pairings.Ratio) (c : ObeliskPairing.Pairings.Pairings.Cell) =>
  c.x ≤ c.y ∧ r.q * c.y ≤ r.p * c.x
-/
#guard_msgs in
#print ObeliskPairing.Pairings.Pairings.Bounded

/--
info: def ObeliskPairing.Pairings.Pairings.touches : ObeliskPairing.Pairings.Pairings.Ratio → Nat → Nat → Prop :=
fun (r : ObeliskPairing.Pairings.Pairings.Ratio) (x u : Nat) => r.q * x ≤ r.p * u ∧ r.q * u ≤ r.p * x
-/
#guard_msgs in
#print ObeliskPairing.Pairings.Pairings.touches

/--
info: 'ObeliskPairing.Pairings.Pairings.touches_symm' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskPairing.Pairings.Pairings.touches_symm

/--
info: ObeliskPairing.Pairings.Pairings.touches_symm (r : ObeliskPairing.Pairings.Pairings.Ratio) {x u : Nat}
  (h : ObeliskPairing.Pairings.Pairings.touches r x u) : ObeliskPairing.Pairings.Pairings.touches r u x
-/
#guard_msgs in
#check ObeliskPairing.Pairings.Pairings.touches_symm

/--
info: 'ObeliskPairing.Pairings.Pairings.swap_term_local' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskPairing.Pairings.Pairings.swap_term_local

/--
info: ObeliskPairing.Pairings.Pairings.swap_term_local (r : ObeliskPairing.Pairings.Pairings.Ratio) (x u : Nat)
  (h : ObeliskPairing.Pairings.Pairings.touches r x u) :
  ObeliskPairing.Pairings.Pairings.IsLocal (ObeliskPairing.Pairings.Pairings.touches r) fun (s : Nat) => s = x ∨ s = u
-/
#guard_msgs in
#check ObeliskPairing.Pairings.Pairings.swap_term_local

/--
info: def ObeliskPairing.Pairings.Pairings.Cone : ObeliskPairing.Pairings.Pairings.Ratio → Nat → Nat → Nat → Prop :=
fun (r : ObeliskPairing.Pairings.Pairings.Ratio) (k x0 u : Nat) =>
  r.q ^ k * x0 ≤ r.p ^ k * u ∧ r.q ^ k * u ≤ r.p ^ k * x0
-/
#guard_msgs in
#print ObeliskPairing.Pairings.Pairings.Cone

/--
info: 'ObeliskPairing.Pairings.Pairings.grow1' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Pairings.Pairings.grow1

/--
info: ObeliskPairing.Pairings.Pairings.grow1 {p q k a b c : Nat} (h1 : q ^ k * a ≤ p ^ k * b) (h2 : q * b ≤ p * c) :
  q ^ (k + 1) * a ≤ p ^ (k + 1) * c
-/
#guard_msgs in
#check ObeliskPairing.Pairings.Pairings.grow1

/--
info: 'ObeliskPairing.Pairings.Pairings.grow2' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Pairings.Pairings.grow2

/--
info: ObeliskPairing.Pairings.Pairings.grow2 {p q k a b c : Nat} (h1 : q * a ≤ p * b) (h2 : q ^ k * b ≤ p ^ k * c) :
  q ^ (k + 1) * a ≤ p ^ (k + 1) * c
-/
#guard_msgs in
#check ObeliskPairing.Pairings.Pairings.grow2

/--
info: 'ObeliskPairing.Pairings.Pairings.ball_in_cone' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Pairings.Pairings.ball_in_cone

/--
info: ObeliskPairing.Pairings.Pairings.ball_in_cone (r : ObeliskPairing.Pairings.Pairings.Ratio) (x0 k u : Nat) :
  ObeliskPairing.Pairings.Pairings.ball (ObeliskPairing.Pairings.Pairings.touches r) k (fun (s : Nat) => s = x0) u →
    ObeliskPairing.Pairings.Pairings.Cone r k x0 u
-/
#guard_msgs in
#check ObeliskPairing.Pairings.Pairings.ball_in_cone

/--
info: 'ObeliskPairing.Pairings.Pairings.cell_cone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Pairings.Pairings.cell_cone

/--
info: ObeliskPairing.Pairings.Pairings.cell_cone {Op : Type} (r : ObeliskPairing.Pairings.Pairings.Ratio)
  (A : ObeliskPairing.Pairings.Pairings.LocalAlgebra Nat Op) (H : List (Op × (Nat → Prop)))
  (hH :
    ∀ (t : Op × (Nat → Prop)),
      t ∈ H →
        A.SuppIn t.fst t.snd ∧
          ObeliskPairing.Pairings.Pairings.IsLocal (ObeliskPairing.Pairings.Pairings.touches r) t.snd)
  (a : Op) (x0 : Nat) (ha : A.SuppIn a fun (s : Nat) => s = x0) (k : Nat) :
  A.SuppIn (ObeliskPairing.Pairings.Pairings.adPow A H k a) (ObeliskPairing.Pairings.Pairings.Cone r k x0)
-/
#guard_msgs in
#check ObeliskPairing.Pairings.Pairings.cell_cone

/--
info: def ObeliskPairing.Pairings.Pairings.rho2 : ObeliskPairing.Pairings.Pairings.Ratio :=
{ p := 2, q := 1, q_pos := ObeliskPairing.Pairings.Pairings.rho2._proof_1,
  q_le_p := ObeliskPairing.Pairings.Pairings.rho2._proof_2 }
-/
#guard_msgs in
#print ObeliskPairing.Pairings.Pairings.rho2

/--
info: def ObeliskPairing.Pairings.Pairings.depthOf : Nat → Nat :=
fun (x : Nat) =>
  match x with
  | 0 => 2
  | 1 => 3
  | x => 5
-/
#guard_msgs in
#print ObeliskPairing.Pairings.Pairings.depthOf

/--
info: def ObeliskPairing.Pairings.Pairings.cellOf : Nat → Nat :=
fun (q : Nat) => ObeliskPairing.Pairings.Pairings.depthOf (q / 3)
-/
#guard_msgs in
#print ObeliskPairing.Pairings.Pairings.cellOf

/--
info: def ObeliskPairing.Pairings.Pairings.cellAlg : ObeliskPairing.Pairings.Pairings.LocalAlgebra Nat
  (ObeliskPairing.Pairings.Pairings.Op 9) :=
ObeliskPairing.Pairings.Pairings.comap (ObeliskPairing.Pairings.Pairings.pauli 9)
  ObeliskPairing.Pairings.Pairings.cellOf
-/
#guard_msgs in
#print ObeliskPairing.Pairings.Pairings.cellAlg

/--
info: def ObeliskPairing.Pairings.Pairings.shared : ObeliskPairing.Pairings.Pairings.Ratio → Nat → Nat → List Nat :=
fun (r : ObeliskPairing.Pairings.Pairings.Ratio) (d e : Nat) =>
  List.filter
    (fun (y : Nat) =>
      decide (ObeliskPairing.Pairings.Pairings.Bounded r { x := d, y := y }) &&
        decide (ObeliskPairing.Pairings.Pairings.Bounded r { x := e, y := y }))
    (List.map (fun (x : Nat) => x + 2) (List.range 8))
-/
#guard_msgs in
#print ObeliskPairing.Pairings.Pairings.shared

/--
info: 'ObeliskPairing.Pairings.Pairings.shared_01' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskPairing.Pairings.Pairings.shared_01

/--
info: ObeliskPairing.Pairings.Pairings.shared_01 :
  ObeliskPairing.Pairings.Pairings.shared ObeliskPairing.Pairings.Pairings.rho2 2 3 = [3, 4]
-/
#guard_msgs in
#check ObeliskPairing.Pairings.Pairings.shared_01

/--
info: 'ObeliskPairing.Pairings.Pairings.shared_12' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskPairing.Pairings.Pairings.shared_12

/--
info: ObeliskPairing.Pairings.Pairings.shared_12 :
  ObeliskPairing.Pairings.Pairings.shared ObeliskPairing.Pairings.Pairings.rho2 3 5 = [5, 6]
-/
#guard_msgs in
#check ObeliskPairing.Pairings.Pairings.shared_12

/--
info: 'ObeliskPairing.Pairings.Pairings.shared_02' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskPairing.Pairings.Pairings.shared_02

/--
info: ObeliskPairing.Pairings.Pairings.shared_02 :
  ObeliskPairing.Pairings.Pairings.shared ObeliskPairing.Pairings.Pairings.rho2 2 5 = []
-/
#guard_msgs in
#check ObeliskPairing.Pairings.Pairings.shared_02

/--
info: def ObeliskPairing.Pairings.Pairings.eb : Bool → Bool → Bool → Bool → Int :=
fun (ub vb xb zb : Bool) => if xb = (ub ^^ vb) then if zb = true then if vb = true then -1 else 1 else 1 else 0
-/
#guard_msgs in
#print ObeliskPairing.Pairings.Pairings.eb

/--
info: def ObeliskPairing.Pairings.Pairings.siteFac : Nat → Nat → Nat → Nat → Nat → Int :=
fun (c u v x z : Nat) =>
  ObeliskPairing.Pairings.Pairings.eb ((u - 2).testBit 0) ((v - 2).testBit 0) (x.testBit (3 * c)) (z.testBit (3 * c)) *
      ObeliskPairing.Pairings.Pairings.eb ((u - 2).testBit 1) ((v - 2).testBit 1) (x.testBit (3 * c + 1))
        (z.testBit (3 * c + 1)) *
    ObeliskPairing.Pairings.Pairings.eb ((u - 2).testBit 2) ((v - 2).testBit 2) (x.testBit (3 * c + 2))
      (z.testBit (3 * c + 2))
-/
#guard_msgs in
#print ObeliskPairing.Pairings.Pairings.siteFac

/--
info: def ObeliskPairing.Pairings.Pairings.unitsCoeff : Nat → Nat → List Nat → Nat → Nat → Int :=
fun (i j : Nat) (W : List Nat) (x z : Nat) =>
  List.foldr
    (fun (a : Nat) (acc : Int) =>
      List.foldr
        (fun (b : Nat) (acc' : Int) =>
          ObeliskPairing.Pairings.Pairings.siteFac i b a x z * ObeliskPairing.Pairings.Pairings.siteFac j a b x z +
            acc')
        acc W)
    0 W
-/
#guard_msgs in
#print ObeliskPairing.Pairings.Pairings.unitsCoeff

/--
info: def ObeliskPairing.Pairings.Pairings.swapOp : Nat → Nat → List Nat → Nat → ObeliskPairing.Pairings.Pairings.Op 9 :=
fun (i j : Nat) (W : List Nat) (M : Nat) =>
  {
    coeff := fun (x z : Nat) =>
      if x < 2 ^ 9 ∧ z < 2 ^ 9 ∧ x &&& M = 0 ∧ z &&& M = 0 then ObeliskPairing.Pairings.Pairings.unitsCoeff i j W x z
      else 0,
    inBox := ⋯ }
-/
#guard_msgs in
#print ObeliskPairing.Pairings.Pairings.swapOp

/--
info: def ObeliskPairing.Pairings.Pairings.T01 : ObeliskPairing.Pairings.Pairings.Op 9 :=
ObeliskPairing.Pairings.Pairings.swapOp 0 1
  (ObeliskPairing.Pairings.Pairings.shared ObeliskPairing.Pairings.Pairings.rho2 2 3) 448
-/
#guard_msgs in
#print ObeliskPairing.Pairings.Pairings.T01

/--
info: def ObeliskPairing.Pairings.Pairings.T12 : ObeliskPairing.Pairings.Pairings.Op 9 :=
ObeliskPairing.Pairings.Pairings.swapOp 1 2
  (ObeliskPairing.Pairings.Pairings.shared ObeliskPairing.Pairings.Pairings.rho2 3 5) 7
-/
#guard_msgs in
#print ObeliskPairing.Pairings.Pairings.T12

/--
info: 'ObeliskPairing.Pairings.Pairings.swapOp_supp' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Pairings.Pairings.swapOp_supp

/--
info: ObeliskPairing.Pairings.Pairings.swapOp_supp (i j : Nat) (W : List Nat) (M : Nat) :
  ObeliskPairing.Pairings.Pairings.OpSupp (ObeliskPairing.Pairings.Pairings.swapOp i j W M) fun (q : Nat) =>
    q < 9 ∧ M.testBit q = false
-/
#guard_msgs in
#check ObeliskPairing.Pairings.Pairings.swapOp_supp

/--
info: 'ObeliskPairing.Pairings.Pairings.cells_448' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Pairings.Pairings.cells_448

/--
info: ObeliskPairing.Pairings.Pairings.cells_448 (q : Fin 9) :
  Nat.testBit 448 (↑q : Nat) = false →
    ObeliskPairing.Pairings.Pairings.cellOf (↑q : Nat) = 2 ∨ ObeliskPairing.Pairings.Pairings.cellOf (↑q : Nat) = 3
-/
#guard_msgs in
#check ObeliskPairing.Pairings.Pairings.cells_448

/--
info: 'ObeliskPairing.Pairings.Pairings.cells_7' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Pairings.Pairings.cells_7

/--
info: ObeliskPairing.Pairings.Pairings.cells_7 (q : Fin 9) :
  Nat.testBit 7 (↑q : Nat) = false →
    ObeliskPairing.Pairings.Pairings.cellOf (↑q : Nat) = 3 ∨ ObeliskPairing.Pairings.Pairings.cellOf (↑q : Nat) = 5
-/
#guard_msgs in
#check ObeliskPairing.Pairings.Pairings.cells_7

/--
info: 'ObeliskPairing.Pairings.Pairings.T01_supp' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Pairings.Pairings.T01_supp

/--
info: ObeliskPairing.Pairings.Pairings.T01_supp :
  ObeliskPairing.Pairings.Pairings.cellAlg.SuppIn ObeliskPairing.Pairings.Pairings.T01 fun (s : Nat) => s = 2 ∨ s = 3
-/
#guard_msgs in
#check ObeliskPairing.Pairings.Pairings.T01_supp

/--
info: 'ObeliskPairing.Pairings.Pairings.T12_supp' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Pairings.Pairings.T12_supp

/--
info: ObeliskPairing.Pairings.Pairings.T12_supp :
  ObeliskPairing.Pairings.Pairings.cellAlg.SuppIn ObeliskPairing.Pairings.Pairings.T12 fun (s : Nat) => s = 3 ∨ s = 5
-/
#guard_msgs in
#check ObeliskPairing.Pairings.Pairings.T12_supp

/--
info: def ObeliskPairing.Pairings.Pairings.Hswap : List (ObeliskPairing.Pairings.Pairings.Op 9 × (Nat → Prop)) :=
[(ObeliskPairing.Pairings.Pairings.T01, fun (s : Nat) => s = 2 ∨ s = 3),
  (ObeliskPairing.Pairings.Pairings.T12, fun (s : Nat) => s = 3 ∨ s = 5)]
-/
#guard_msgs in
#print ObeliskPairing.Pairings.Pairings.Hswap

/--
info: 'ObeliskPairing.Pairings.Pairings.Hswap_local' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Pairings.Pairings.Hswap_local

/--
info: ObeliskPairing.Pairings.Pairings.Hswap_local (t : ObeliskPairing.Pairings.Pairings.Op 9 × (Nat → Prop)) :
  t ∈ ObeliskPairing.Pairings.Pairings.Hswap →
    ObeliskPairing.Pairings.Pairings.cellAlg.SuppIn t.fst t.snd ∧
      ObeliskPairing.Pairings.Pairings.IsLocal
        (ObeliskPairing.Pairings.Pairings.touches ObeliskPairing.Pairings.Pairings.rho2) t.snd
-/
#guard_msgs in
#check ObeliskPairing.Pairings.Pairings.Hswap_local

/--
info: def ObeliskPairing.Pairings.Pairings.Z0 : ObeliskPairing.Pairings.Pairings.Op 9 :=
ObeliskPairing.Pairings.Pairings.single 9 1 0 (2 ^ 0)
-/
#guard_msgs in
#print ObeliskPairing.Pairings.Pairings.Z0

/--
info: 'ObeliskPairing.Pairings.Pairings.Z0_supp' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Pairings.Pairings.Z0_supp

/--
info: ObeliskPairing.Pairings.Pairings.Z0_supp :
  ObeliskPairing.Pairings.Pairings.cellAlg.SuppIn ObeliskPairing.Pairings.Pairings.Z0 fun (s : Nat) => s = 2
-/
#guard_msgs in
#check ObeliskPairing.Pairings.Pairings.Z0_supp

/--
info: 'ObeliskPairing.Pairings.Pairings.pairing_cone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Pairings.Pairings.pairing_cone

/--
info: ObeliskPairing.Pairings.Pairings.pairing_cone (k : Nat) :
  ObeliskPairing.Pairings.Pairings.cellAlg.SuppIn
    (ObeliskPairing.Pairings.Pairings.adPow ObeliskPairing.Pairings.Pairings.cellAlg
      ObeliskPairing.Pairings.Pairings.Hswap k ObeliskPairing.Pairings.Pairings.Z0)
    (ObeliskPairing.Pairings.Pairings.Cone ObeliskPairing.Pairings.Pairings.rho2 k 2)
-/
#guard_msgs in
#check ObeliskPairing.Pairings.Pairings.pairing_cone

/--
info: 'ObeliskPairing.Pairings.Pairings.one_step_misses_depth5' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Pairings.Pairings.one_step_misses_depth5

/--
info: ObeliskPairing.Pairings.Pairings.one_step_misses_depth5 :
  ObeliskPairing.Pairings.Pairings.cellAlg.SuppIn
    (ObeliskPairing.Pairings.Pairings.adPow ObeliskPairing.Pairings.Pairings.cellAlg
      ObeliskPairing.Pairings.Pairings.Hswap 1 ObeliskPairing.Pairings.Pairings.Z0)
    fun (s : Nat) => s ≠ 5
-/
#guard_msgs in
#check ObeliskPairing.Pairings.Pairings.one_step_misses_depth5

/--
info: 'ObeliskPairing.Pairings.Pairings.swap_Z0_coeff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Pairings.Pairings.swap_Z0_coeff

/--
info: ObeliskPairing.Pairings.Pairings.swap_Z0_coeff :
  (ObeliskPairing.Pairings.Pairings.cellAlg.br ObeliskPairing.Pairings.Pairings.Z0
          ObeliskPairing.Pairings.Pairings.T01).coeff
      27 1 =
    -4
-/
#guard_msgs in
#check ObeliskPairing.Pairings.Pairings.swap_Z0_coeff

/--
info: 'ObeliskPairing.Pairings.Pairings.swap_Z0_nonzero' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Pairings.Pairings.swap_Z0_nonzero

/--
info: ObeliskPairing.Pairings.Pairings.swap_Z0_nonzero :
  ObeliskPairing.Pairings.Pairings.cellAlg.br ObeliskPairing.Pairings.Pairings.Z0 ObeliskPairing.Pairings.Pairings.T01 ≠
    ObeliskPairing.Pairings.Pairings.cellAlg.zero
-/
#guard_msgs in
#check ObeliskPairing.Pairings.Pairings.swap_Z0_nonzero

/--
info: 'ObeliskPairing.Pairings.Pairings.swap_Z0_reaches_partner' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Pairings.Pairings.swap_Z0_reaches_partner

/--
info: ObeliskPairing.Pairings.Pairings.swap_Z0_reaches_partner :
  ObeliskPairing.Pairings.Pairings.Acts 27 1 3 ∧ ObeliskPairing.Pairings.Pairings.cellOf 3 = 3
-/
#guard_msgs in
#check ObeliskPairing.Pairings.Pairings.swap_Z0_reaches_partner

/-! ## Obelisk.Readings.Pairing.Pairings — `Obelisk/Readings/Pairing/Pairings.lean` -/

/--
info: structure ObeliskPairing.Pairings.Pairings.LocalAlgebra (S Op : Type) : Type
number of parameters: 2
fields:
  ObeliskPairing.Pairings.Pairings.LocalAlgebra.zero : Op
  ObeliskPairing.Pairings.Pairings.LocalAlgebra.add : Op → Op → Op
  ObeliskPairing.Pairings.Pairings.LocalAlgebra.br : Op → Op → Op
  ObeliskPairing.Pairings.Pairings.LocalAlgebra.SuppIn : Op → (S → Prop) → Prop
  ObeliskPairing.Pairings.Pairings.LocalAlgebra.mono : ∀ {a : Op} {X Y : S → Prop},
      self.SuppIn a X → (∀ (s : S), X s → Y s) → self.SuppIn a Y
  ObeliskPairing.Pairings.Pairings.LocalAlgebra.zero_supp : ∀ (X : S → Prop), self.SuppIn self.zero X
  ObeliskPairing.Pairings.Pairings.LocalAlgebra.add_supp : ∀ {a b : Op} {X : S → Prop},
      self.SuppIn a X → self.SuppIn b X → self.SuppIn (self.add a b) X
  ObeliskPairing.Pairings.Pairings.LocalAlgebra.br_supp : ∀ {a b : Op} {X Y : S → Prop},
      self.SuppIn a X → self.SuppIn b Y → self.SuppIn (self.br a b) fun (s : S) => X s ∨ Y s
  ObeliskPairing.Pairings.Pairings.LocalAlgebra.br_disjoint : ∀ {a b : Op} {X Y : S → Prop},
      self.SuppIn a X → self.SuppIn b Y → (∀ (s : S), ¬(X s ∧ Y s)) → self.br a b = self.zero
constructor:
  ObeliskPairing.Pairings.Pairings.LocalAlgebra.mk {S Op : Type} (zero : Op) (add br : Op → Op → Op)
    (SuppIn : Op → (S → Prop) → Prop)
    (mono : ∀ {a : Op} {X Y : S → Prop}, SuppIn a X → (∀ (s : S), X s → Y s) → SuppIn a Y)
    (zero_supp : ∀ (X : S → Prop), SuppIn zero X)
    (add_supp : ∀ {a b : Op} {X : S → Prop}, SuppIn a X → SuppIn b X → SuppIn (add a b) X)
    (br_supp : ∀ {a b : Op} {X Y : S → Prop}, SuppIn a X → SuppIn b Y → SuppIn (br a b) fun (s : S) => X s ∨ Y s)
    (br_disjoint : ∀ {a b : Op} {X Y : S → Prop}, SuppIn a X → SuppIn b Y → (∀ (s : S), ¬(X s ∧ Y s)) → br a b = zero) :
    ObeliskPairing.Pairings.Pairings.LocalAlgebra S Op
-/
#guard_msgs in
#print ObeliskPairing.Pairings.Pairings.LocalAlgebra

/--
info: structure ObeliskPairing.Pairings.Pairings.Op (n : Nat) : Type
number of parameters: 1
fields:
  ObeliskPairing.Pairings.Pairings.Op.coeff : Nat → Nat → Int
  ObeliskPairing.Pairings.Pairings.Op.inBox : ∀ (x z : Nat), self.coeff x z ≠ 0 → x < 2 ^ n ∧ z < 2 ^ n
constructor:
  ObeliskPairing.Pairings.Pairings.Op.mk {n : Nat} (coeff : Nat → Nat → Int)
    (inBox : ∀ (x z : Nat), coeff x z ≠ 0 → x < 2 ^ n ∧ z < 2 ^ n) : ObeliskPairing.Pairings.Pairings.Op n
-/
#guard_msgs in
#print ObeliskPairing.Pairings.Pairings.Op

/--
info: structure ObeliskPairing.Pairings.Pairings.Ratio : Type
number of parameters: 0
fields:
  ObeliskPairing.Pairings.Pairings.Ratio.p : Nat
  ObeliskPairing.Pairings.Pairings.Ratio.q : Nat
  ObeliskPairing.Pairings.Pairings.Ratio.q_pos : 0 < self.q
  ObeliskPairing.Pairings.Pairings.Ratio.q_le_p : self.q ≤ self.p
constructor:
  ObeliskPairing.Pairings.Pairings.Ratio.mk (p q : Nat) (q_pos : 0 < q) (q_le_p : q ≤ p) :
    ObeliskPairing.Pairings.Pairings.Ratio
-/
#guard_msgs in
#print ObeliskPairing.Pairings.Pairings.Ratio

/--
info: structure ObeliskPairing.Pairings.Pairings.Cell : Type
number of parameters: 0
fields:
  ObeliskPairing.Pairings.Pairings.Cell.x : Nat
  ObeliskPairing.Pairings.Pairings.Cell.y : Nat
constructor:
  ObeliskPairing.Pairings.Pairings.Cell.mk (x y : Nat) : ObeliskPairing.Pairings.Pairings.Cell
-/
#guard_msgs in
#print ObeliskPairing.Pairings.Pairings.Cell
