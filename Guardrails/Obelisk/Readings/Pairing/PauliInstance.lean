import Obelisk.Readings.Pairing.PauliInstance

/-! # Guard entries for `Obelisk.Readings.Pairing.PauliInstance`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## `Obelisk/Readings/Pairing/PauliInstance.lean` -/

/--
info: def ObeliskPairing.PauliInstance.LocalityInstance.nbhd : {S : Type} → (S → S → Prop) → (S → Prop) → S → Prop :=
fun {S : Type} (adj : S → S → Prop) (X : S → Prop) (s : S) => X s ∨ ∃ (t : S), X t ∧ adj t s
-/
#guard_msgs in
#print ObeliskPairing.PauliInstance.LocalityInstance.nbhd

/--
info: def ObeliskPairing.PauliInstance.LocalityInstance.ball : {S : Type} → (S → S → Prop) → Nat → (S → Prop) → S → Prop :=
fun {S : Type} (adj : S → S → Prop) (x : Nat) (x_1 : S → Prop) =>
  Nat.brecOn (motive := fun (x : Nat) => (S → Prop) → S → Prop) x
    (ObeliskPairing.PauliInstance.LocalityInstance.ball._f adj) x_1
-/
#guard_msgs in
#print ObeliskPairing.PauliInstance.LocalityInstance.ball

/--
info: def ObeliskPairing.PauliInstance.LocalityInstance.IsLocal : {S : Type} → (S → S → Prop) → (S → Prop) → Prop :=
fun {S : Type} (adj : S → S → Prop) (T : S → Prop) => ∀ (s t : S), T s → T t → s = t ∨ adj s t
-/
#guard_msgs in
#print ObeliskPairing.PauliInstance.LocalityInstance.IsLocal

/--
info: def ObeliskPairing.PauliInstance.LocalityInstance.ad : {S Op : Type} →
  ObeliskPairing.PauliInstance.LocalityInstance.LocalAlgebra S Op → List (Op × (S → Prop)) → Op → Op :=
fun {S Op : Type} (A : ObeliskPairing.PauliInstance.LocalityInstance.LocalAlgebra S Op) (H : List (Op × (S → Prop)))
    (a : Op) =>
  List.foldr (fun (t : Op × (S → Prop)) (acc : Op) => A.add (A.br t.fst a) acc) A.zero H
-/
#guard_msgs in
#print ObeliskPairing.PauliInstance.LocalityInstance.ad

/--
info: def ObeliskPairing.PauliInstance.LocalityInstance.adPow : {S Op : Type} →
  ObeliskPairing.PauliInstance.LocalityInstance.LocalAlgebra S Op → List (Op × (S → Prop)) → Nat → Op → Op :=
fun {S Op : Type} (A : ObeliskPairing.PauliInstance.LocalityInstance.LocalAlgebra S Op) (H : List (Op × (S → Prop)))
    (x : Nat) (x_1 : Op) =>
  Nat.brecOn (motive := fun (x : Nat) => Op → Op) x (ObeliskPairing.PauliInstance.LocalityInstance.adPow._f A H) x_1
-/
#guard_msgs in
#print ObeliskPairing.PauliInstance.LocalityInstance.adPow

/--
info: 'ObeliskPairing.PauliInstance.LocalityInstance.ad_supp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.PauliInstance.LocalityInstance.ad_supp

/--
info: ObeliskPairing.PauliInstance.LocalityInstance.ad_supp {S Op : Type}
  (A : ObeliskPairing.PauliInstance.LocalityInstance.LocalAlgebra S Op) (adj : S → S → Prop)
  (H : List (Op × (S → Prop)))
  (hH :
    ∀ (t : Op × (S → Prop)),
      t ∈ H → A.SuppIn t.fst t.snd ∧ ObeliskPairing.PauliInstance.LocalityInstance.IsLocal adj t.snd)
  (a : Op) (X : S → Prop) (ha : A.SuppIn a X) :
  A.SuppIn (ObeliskPairing.PauliInstance.LocalityInstance.ad A H a)
    (ObeliskPairing.PauliInstance.LocalityInstance.nbhd adj X)
-/
#guard_msgs in
#check ObeliskPairing.PauliInstance.LocalityInstance.ad_supp

/--
info: 'ObeliskPairing.PauliInstance.LocalityInstance.adPow_supp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.PauliInstance.LocalityInstance.adPow_supp

/--
info: ObeliskPairing.PauliInstance.LocalityInstance.adPow_supp {S Op : Type}
  (A : ObeliskPairing.PauliInstance.LocalityInstance.LocalAlgebra S Op) (adj : S → S → Prop)
  (H : List (Op × (S → Prop)))
  (hH :
    ∀ (t : Op × (S → Prop)),
      t ∈ H → A.SuppIn t.fst t.snd ∧ ObeliskPairing.PauliInstance.LocalityInstance.IsLocal adj t.snd)
  (a : Op) (X : S → Prop) (ha : A.SuppIn a X) (k : Nat) :
  A.SuppIn (ObeliskPairing.PauliInstance.LocalityInstance.adPow A H k a)
    (ObeliskPairing.PauliInstance.LocalityInstance.ball adj k X)
-/
#guard_msgs in
#check ObeliskPairing.PauliInstance.LocalityInstance.adPow_supp

/--
info: 'ObeliskPairing.PauliInstance.LocalityInstance.outside_cone_commutes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.PauliInstance.LocalityInstance.outside_cone_commutes

/--
info: ObeliskPairing.PauliInstance.LocalityInstance.outside_cone_commutes {S Op : Type}
  (A : ObeliskPairing.PauliInstance.LocalityInstance.LocalAlgebra S Op) (adj : S → S → Prop)
  (H : List (Op × (S → Prop)))
  (hH :
    ∀ (t : Op × (S → Prop)),
      t ∈ H → A.SuppIn t.fst t.snd ∧ ObeliskPairing.PauliInstance.LocalityInstance.IsLocal adj t.snd)
  (a b : Op) (X Y : S → Prop) (ha : A.SuppIn a X) (hb : A.SuppIn b Y) (k : Nat)
  (hfar : ∀ (s : S), ¬(ObeliskPairing.PauliInstance.LocalityInstance.ball adj k X s ∧ Y s)) :
  A.br (ObeliskPairing.PauliInstance.LocalityInstance.adPow A H k a) b = A.zero
-/
#guard_msgs in
#check ObeliskPairing.PauliInstance.LocalityInstance.outside_cone_commutes

/--
info: def ObeliskPairing.PauliInstance.LocalityInstance.sumRange : Nat → (Nat → Int) → Int :=
fun (x : Nat) (x_1 : Nat → Int) =>
  Nat.brecOn (motive := fun (x : Nat) => (Nat → Int) → Int) x ObeliskPairing.PauliInstance.LocalityInstance.sumRange._f
    x_1
-/
#guard_msgs in
#print ObeliskPairing.PauliInstance.LocalityInstance.sumRange

/--
info: 'ObeliskPairing.PauliInstance.LocalityInstance.sumRange_eq_zero' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.PauliInstance.LocalityInstance.sumRange_eq_zero

/--
info: ObeliskPairing.PauliInstance.LocalityInstance.sumRange_eq_zero {N : Nat} {F : Nat → Int}
  (h : ∀ (k : Nat), k < N → F k = 0) : ObeliskPairing.PauliInstance.LocalityInstance.sumRange N F = 0
-/
#guard_msgs in
#check ObeliskPairing.PauliInstance.LocalityInstance.sumRange_eq_zero

/--
info: 'ObeliskPairing.PauliInstance.LocalityInstance.exists_ne_zero_of_sumRange' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.PauliInstance.LocalityInstance.exists_ne_zero_of_sumRange

/--
info: ObeliskPairing.PauliInstance.LocalityInstance.exists_ne_zero_of_sumRange {N : Nat} {F : Nat → Int}
  (h : ObeliskPairing.PauliInstance.LocalityInstance.sumRange N F ≠ 0) : ∃ (k : Nat), k < N ∧ F k ≠ 0
-/
#guard_msgs in
#check ObeliskPairing.PauliInstance.LocalityInstance.exists_ne_zero_of_sumRange

/--
info: 'ObeliskPairing.PauliInstance.LocalityInstance.sumRange_single' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.PauliInstance.LocalityInstance.sumRange_single

/--
info: ObeliskPairing.PauliInstance.LocalityInstance.sumRange_single {N : Nat} (k0 : Nat) {F : Nat → Int}
  (h : ∀ (k : Nat), k ≠ k0 → F k = 0) :
  ObeliskPairing.PauliInstance.LocalityInstance.sumRange N F = if k0 < N then F k0 else 0
-/
#guard_msgs in
#check ObeliskPairing.PauliInstance.LocalityInstance.sumRange_single

/--
info: def ObeliskPairing.PauliInstance.LocalityInstance.boxSum : Nat → (Nat → Nat → Int) → Int :=
fun (n : Nat) (F : Nat → Nat → Int) =>
  ObeliskPairing.PauliInstance.LocalityInstance.sumRange (2 ^ n) fun (x : Nat) =>
    ObeliskPairing.PauliInstance.LocalityInstance.sumRange (2 ^ n) fun (z : Nat) => F x z
-/
#guard_msgs in
#print ObeliskPairing.PauliInstance.LocalityInstance.boxSum

/--
info: 'ObeliskPairing.PauliInstance.LocalityInstance.boxSum_eq_zero' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.PauliInstance.LocalityInstance.boxSum_eq_zero

/--
info: ObeliskPairing.PauliInstance.LocalityInstance.boxSum_eq_zero {n : Nat} {F : Nat → Nat → Int}
  (h : ∀ (x z : Nat), x < 2 ^ n → z < 2 ^ n → F x z = 0) : ObeliskPairing.PauliInstance.LocalityInstance.boxSum n F = 0
-/
#guard_msgs in
#check ObeliskPairing.PauliInstance.LocalityInstance.boxSum_eq_zero

/--
info: 'ObeliskPairing.PauliInstance.LocalityInstance.exists_ne_zero_of_boxSum' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.PauliInstance.LocalityInstance.exists_ne_zero_of_boxSum

/--
info: ObeliskPairing.PauliInstance.LocalityInstance.exists_ne_zero_of_boxSum {n : Nat} {F : Nat → Nat → Int}
  (h : ObeliskPairing.PauliInstance.LocalityInstance.boxSum n F ≠ 0) :
  ∃ (x : Nat), ∃ (z : Nat), x < 2 ^ n ∧ z < 2 ^ n ∧ F x z ≠ 0
-/
#guard_msgs in
#check ObeliskPairing.PauliInstance.LocalityInstance.exists_ne_zero_of_boxSum

/--
info: 'ObeliskPairing.PauliInstance.LocalityInstance.boxSum_single' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.PauliInstance.LocalityInstance.boxSum_single

/--
info: ObeliskPairing.PauliInstance.LocalityInstance.boxSum_single {n : Nat} (x0 z0 : Nat) {F : Nat → Nat → Int}
  (h : ∀ (x z : Nat), ¬(x = x0 ∧ z = z0) → F x z = 0) :
  ObeliskPairing.PauliInstance.LocalityInstance.boxSum n F = if x0 < 2 ^ n ∧ z0 < 2 ^ n then F x0 z0 else 0
-/
#guard_msgs in
#check ObeliskPairing.PauliInstance.LocalityInstance.boxSum_single

/--
info: 'ObeliskPairing.PauliInstance.LocalityInstance.ne_zero_of_mul3' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.PauliInstance.LocalityInstance.ne_zero_of_mul3

/--
info: ObeliskPairing.PauliInstance.LocalityInstance.ne_zero_of_mul3 {a b c : Int} (h : a * b * c ≠ 0) : a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0
-/
#guard_msgs in
#check ObeliskPairing.PauliInstance.LocalityInstance.ne_zero_of_mul3

/--
info: def ObeliskPairing.PauliInstance.LocalityInstance.dot : Nat → Nat → Nat → Bool :=
fun (n a b : Nat) => List.foldl (fun (acc : Bool) (i : Nat) => acc ^^ a.testBit i && b.testBit i) false (List.range n)
-/
#guard_msgs in
#print ObeliskPairing.PauliInstance.LocalityInstance.dot

/--
info: 'ObeliskPairing.PauliInstance.LocalityInstance.foldl_xor_const' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.PauliInstance.LocalityInstance.foldl_xor_const

/--
info: ObeliskPairing.PauliInstance.LocalityInstance.foldl_xor_const (a b : Nat)
  (h : ∀ (i : Nat), (a.testBit i && b.testBit i) = false) (l : List Nat) (acc : Bool) :
  List.foldl (fun (acc : Bool) (i : Nat) => acc ^^ a.testBit i && b.testBit i) acc l = acc
-/
#guard_msgs in
#check ObeliskPairing.PauliInstance.LocalityInstance.foldl_xor_const

/--
info: 'ObeliskPairing.PauliInstance.LocalityInstance.dot_eq_false' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.PauliInstance.LocalityInstance.dot_eq_false

/--
info: ObeliskPairing.PauliInstance.LocalityInstance.dot_eq_false {n a b : Nat}
  (h : ∀ (i : Nat), (a.testBit i && b.testBit i) = false) :
  ObeliskPairing.PauliInstance.LocalityInstance.dot n a b = false
-/
#guard_msgs in
#check ObeliskPairing.PauliInstance.LocalityInstance.dot_eq_false

/--
info: def ObeliskPairing.PauliInstance.LocalityInstance.sgn : Bool → Int :=
fun (b : Bool) => if b = true then -1 else 1
-/
#guard_msgs in
#print ObeliskPairing.PauliInstance.LocalityInstance.sgn

/--
info: def ObeliskPairing.PauliInstance.LocalityInstance.kap : Nat → Nat → Nat → Nat → Nat → Int :=
fun (n x z x' z' : Nat) =>
  ObeliskPairing.PauliInstance.LocalityInstance.sgn (ObeliskPairing.PauliInstance.LocalityInstance.dot n z x') -
    ObeliskPairing.PauliInstance.LocalityInstance.sgn (ObeliskPairing.PauliInstance.LocalityInstance.dot n z' x)
-/
#guard_msgs in
#print ObeliskPairing.PauliInstance.LocalityInstance.kap

/--
info: 'ObeliskPairing.PauliInstance.LocalityInstance.Op.ext'' depends on axioms: [Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.PauliInstance.LocalityInstance.Op.ext'

/--
info: ObeliskPairing.PauliInstance.LocalityInstance.Op.ext' {n : Nat}
  {f g : ObeliskPairing.PauliInstance.LocalityInstance.Op n} (h : ∀ (x z : Nat), f.coeff x z = g.coeff x z) : f = g
-/
#guard_msgs in
#check ObeliskPairing.PauliInstance.LocalityInstance.Op.ext'

/--
info: 'ObeliskPairing.PauliInstance.LocalityInstance.xor_xor_cancel' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.PauliInstance.LocalityInstance.xor_xor_cancel

/--
info: ObeliskPairing.PauliInstance.LocalityInstance.xor_xor_cancel (a b : Nat) : a ^^^ (a ^^^ b) = b
-/
#guard_msgs in
#check ObeliskPairing.PauliInstance.LocalityInstance.xor_xor_cancel

/--
info: def ObeliskPairing.PauliInstance.LocalityInstance.opZero : (n : Nat) →
  ObeliskPairing.PauliInstance.LocalityInstance.Op n :=
fun (n : Nat) => { coeff := fun (x x_1 : Nat) => 0, inBox := ⋯ }
-/
#guard_msgs in
#print ObeliskPairing.PauliInstance.LocalityInstance.opZero

/--
info: def ObeliskPairing.PauliInstance.LocalityInstance.opAdd : {n : Nat} →
  ObeliskPairing.PauliInstance.LocalityInstance.Op n →
    ObeliskPairing.PauliInstance.LocalityInstance.Op n → ObeliskPairing.PauliInstance.LocalityInstance.Op n :=
fun {n : Nat} (f g : ObeliskPairing.PauliInstance.LocalityInstance.Op n) =>
  { coeff := fun (x z : Nat) => f.coeff x z + g.coeff x z, inBox := ⋯ }
-/
#guard_msgs in
#print ObeliskPairing.PauliInstance.LocalityInstance.opAdd

/--
info: def ObeliskPairing.PauliInstance.LocalityInstance.brTerm : (n : Nat) →
  ObeliskPairing.PauliInstance.LocalityInstance.Op n →
    ObeliskPairing.PauliInstance.LocalityInstance.Op n → Nat → Nat → Nat → Nat → Int :=
fun (n : Nat) (f g : ObeliskPairing.PauliInstance.LocalityInstance.Op n) (x z x1 z1 : Nat) =>
  f.coeff x1 z1 * g.coeff (x1 ^^^ x) (z1 ^^^ z) *
    ObeliskPairing.PauliInstance.LocalityInstance.kap n x1 z1 (x1 ^^^ x) (z1 ^^^ z)
-/
#guard_msgs in
#print ObeliskPairing.PauliInstance.LocalityInstance.brTerm

/--
info: def ObeliskPairing.PauliInstance.LocalityInstance.opBr : {n : Nat} →
  ObeliskPairing.PauliInstance.LocalityInstance.Op n →
    ObeliskPairing.PauliInstance.LocalityInstance.Op n → ObeliskPairing.PauliInstance.LocalityInstance.Op n :=
fun {n : Nat} (f g : ObeliskPairing.PauliInstance.LocalityInstance.Op n) =>
  {
    coeff := fun (x z : Nat) =>
      ObeliskPairing.PauliInstance.LocalityInstance.boxSum n
        (ObeliskPairing.PauliInstance.LocalityInstance.brTerm n f g x z),
    inBox := ⋯ }
-/
#guard_msgs in
#print ObeliskPairing.PauliInstance.LocalityInstance.opBr

/--
info: def ObeliskPairing.PauliInstance.LocalityInstance.Acts : Nat → Nat → Nat → Prop :=
fun (x z i : Nat) => x.testBit i = true ∨ z.testBit i = true
-/
#guard_msgs in
#print ObeliskPairing.PauliInstance.LocalityInstance.Acts

/--
info: def ObeliskPairing.PauliInstance.LocalityInstance.OpSupp : {n : Nat} →
  ObeliskPairing.PauliInstance.LocalityInstance.Op n → (Nat → Prop) → Prop :=
fun {n : Nat} (f : ObeliskPairing.PauliInstance.LocalityInstance.Op n) (X : Nat → Prop) =>
  ∀ (x z : Nat), f.coeff x z ≠ 0 → ∀ (i : Nat), ObeliskPairing.PauliInstance.LocalityInstance.Acts x z i → X i
-/
#guard_msgs in
#print ObeliskPairing.PauliInstance.LocalityInstance.OpSupp

/--
info: 'ObeliskPairing.PauliInstance.LocalityInstance.acts_split' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.PauliInstance.LocalityInstance.acts_split

/--
info: ObeliskPairing.PauliInstance.LocalityInstance.acts_split (x z x1 z1 i : Nat)
  (h : ObeliskPairing.PauliInstance.LocalityInstance.Acts x z i) :
  ObeliskPairing.PauliInstance.LocalityInstance.Acts x1 z1 i ∨
    ObeliskPairing.PauliInstance.LocalityInstance.Acts (x1 ^^^ x) (z1 ^^^ z) i
-/
#guard_msgs in
#check ObeliskPairing.PauliInstance.LocalityInstance.acts_split

/--
info: 'ObeliskPairing.PauliInstance.LocalityInstance.and_false_of_disjoint' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.PauliInstance.LocalityInstance.and_false_of_disjoint

/--
info: ObeliskPairing.PauliInstance.LocalityInstance.and_false_of_disjoint {a b : Nat} {X Y : Nat → Prop}
  (ha : ∀ (i : Nat), a.testBit i = true → X i) (hb : ∀ (i : Nat), b.testBit i = true → Y i)
  (hXY : ∀ (s : Nat), ¬(X s ∧ Y s)) (i : Nat) : (a.testBit i && b.testBit i) = false
-/
#guard_msgs in
#check ObeliskPairing.PauliInstance.LocalityInstance.and_false_of_disjoint

/--
info: 'ObeliskPairing.PauliInstance.LocalityInstance.opAdd_supp' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.PauliInstance.LocalityInstance.opAdd_supp

/--
info: ObeliskPairing.PauliInstance.LocalityInstance.opAdd_supp {n : Nat}
  {f g : ObeliskPairing.PauliInstance.LocalityInstance.Op n} {X : Nat → Prop}
  (hf : ObeliskPairing.PauliInstance.LocalityInstance.OpSupp f X)
  (hg : ObeliskPairing.PauliInstance.LocalityInstance.OpSupp g X) :
  ObeliskPairing.PauliInstance.LocalityInstance.OpSupp (ObeliskPairing.PauliInstance.LocalityInstance.opAdd f g) X
-/
#guard_msgs in
#check ObeliskPairing.PauliInstance.LocalityInstance.opAdd_supp

/--
info: 'ObeliskPairing.PauliInstance.LocalityInstance.opBr_supp' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.PauliInstance.LocalityInstance.opBr_supp

/--
info: ObeliskPairing.PauliInstance.LocalityInstance.opBr_supp {n : Nat}
  {f g : ObeliskPairing.PauliInstance.LocalityInstance.Op n} {X Y : Nat → Prop}
  (hf : ObeliskPairing.PauliInstance.LocalityInstance.OpSupp f X)
  (hg : ObeliskPairing.PauliInstance.LocalityInstance.OpSupp g Y) :
  ObeliskPairing.PauliInstance.LocalityInstance.OpSupp (ObeliskPairing.PauliInstance.LocalityInstance.opBr f g)
    fun (s : Nat) => X s ∨ Y s
-/
#guard_msgs in
#check ObeliskPairing.PauliInstance.LocalityInstance.opBr_supp

/--
info: 'ObeliskPairing.PauliInstance.LocalityInstance.opBr_disjoint' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.PauliInstance.LocalityInstance.opBr_disjoint

/--
info: ObeliskPairing.PauliInstance.LocalityInstance.opBr_disjoint {n : Nat}
  {f g : ObeliskPairing.PauliInstance.LocalityInstance.Op n} {X Y : Nat → Prop}
  (hf : ObeliskPairing.PauliInstance.LocalityInstance.OpSupp f X)
  (hg : ObeliskPairing.PauliInstance.LocalityInstance.OpSupp g Y) (hXY : ∀ (s : Nat), ¬(X s ∧ Y s)) :
  ObeliskPairing.PauliInstance.LocalityInstance.opBr f g = ObeliskPairing.PauliInstance.LocalityInstance.opZero n
-/
#guard_msgs in
#check ObeliskPairing.PauliInstance.LocalityInstance.opBr_disjoint

/--
info: def ObeliskPairing.PauliInstance.LocalityInstance.pauli : (n : Nat) →
  ObeliskPairing.PauliInstance.LocalityInstance.LocalAlgebra Nat (ObeliskPairing.PauliInstance.LocalityInstance.Op n) :=
fun (n : Nat) =>
  { zero := ObeliskPairing.PauliInstance.LocalityInstance.opZero n,
    add := ObeliskPairing.PauliInstance.LocalityInstance.opAdd,
    br := ObeliskPairing.PauliInstance.LocalityInstance.opBr,
    SuppIn := ObeliskPairing.PauliInstance.LocalityInstance.OpSupp, mono := ⋯, zero_supp := ⋯, add_supp := ⋯,
    br_supp := ⋯, br_disjoint := ⋯ }
-/
#guard_msgs in
#print ObeliskPairing.PauliInstance.LocalityInstance.pauli

/--
info: def ObeliskPairing.PauliInstance.LocalityInstance.single : (n : Nat) →
  Int → Nat → Nat → ObeliskPairing.PauliInstance.LocalityInstance.Op n :=
fun (n : Nat) (c : Int) (x0 z0 : Nat) =>
  { coeff := fun (x z : Nat) => if x = x0 ∧ z = z0 ∧ x0 < 2 ^ n ∧ z0 < 2 ^ n then c else 0, inBox := ⋯ }
-/
#guard_msgs in
#print ObeliskPairing.PauliInstance.LocalityInstance.single

/--
info: 'ObeliskPairing.PauliInstance.LocalityInstance.single_supp' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.PauliInstance.LocalityInstance.single_supp

/--
info: ObeliskPairing.PauliInstance.LocalityInstance.single_supp {n : Nat} (c : Int) (x0 z0 : Nat) :
  ObeliskPairing.PauliInstance.LocalityInstance.OpSupp (ObeliskPairing.PauliInstance.LocalityInstance.single n c x0 z0)
    (ObeliskPairing.PauliInstance.LocalityInstance.Acts x0 z0)
-/
#guard_msgs in
#check ObeliskPairing.PauliInstance.LocalityInstance.single_supp

/--
info: 'ObeliskPairing.PauliInstance.LocalityInstance.opBr_single_coeff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.PauliInstance.LocalityInstance.opBr_single_coeff

/--
info: ObeliskPairing.PauliInstance.LocalityInstance.opBr_single_coeff {n : Nat} (c : Int) (x0 z0 : Nat)
  (g : ObeliskPairing.PauliInstance.LocalityInstance.Op n) (x z : Nat) :
  (ObeliskPairing.PauliInstance.LocalityInstance.opBr (ObeliskPairing.PauliInstance.LocalityInstance.single n c x0 z0)
          g).coeff
      x z =
    if x0 < 2 ^ n ∧ z0 < 2 ^ n then
      c * g.coeff (x0 ^^^ x) (z0 ^^^ z) *
        ObeliskPairing.PauliInstance.LocalityInstance.kap n x0 z0 (x0 ^^^ x) (z0 ^^^ z)
    else 0
-/
#guard_msgs in
#check ObeliskPairing.PauliInstance.LocalityInstance.opBr_single_coeff

/--
info: 'ObeliskPairing.PauliInstance.LocalityInstance.br_not_trivial' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.PauliInstance.LocalityInstance.br_not_trivial

/--
info: ObeliskPairing.PauliInstance.LocalityInstance.br_not_trivial :
  (ObeliskPairing.PauliInstance.LocalityInstance.pauli 1).br
      (ObeliskPairing.PauliInstance.LocalityInstance.single 1 1 1 0)
      (ObeliskPairing.PauliInstance.LocalityInstance.single 1 1 0 1) ≠
    (ObeliskPairing.PauliInstance.LocalityInstance.pauli 1).zero
-/
#guard_msgs in
#check ObeliskPairing.PauliInstance.LocalityInstance.br_not_trivial

/--
info: def ObeliskPairing.PauliInstance.LocalityInstance.adj : Nat → Nat → Prop :=
fun (s t : Nat) => t = s + 1 ∨ s = t + 1
-/
#guard_msgs in
#print ObeliskPairing.PauliInstance.LocalityInstance.adj

/--
info: def ObeliskPairing.PauliInstance.LocalityInstance.edgeMask : Nat → Nat :=
fun (i : Nat) => 2 ^ i ||| 2 ^ (i + 1)
-/
#guard_msgs in
#print ObeliskPairing.PauliInstance.LocalityInstance.edgeMask

/--
info: 'ObeliskPairing.PauliInstance.LocalityInstance.testBit_edgeMask' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.PauliInstance.LocalityInstance.testBit_edgeMask

/--
info: ObeliskPairing.PauliInstance.LocalityInstance.testBit_edgeMask (i s : Nat) :
  (ObeliskPairing.PauliInstance.LocalityInstance.edgeMask i).testBit s = true → s = i ∨ s = i + 1
-/
#guard_msgs in
#check ObeliskPairing.PauliInstance.LocalityInstance.testBit_edgeMask

/--
info: def ObeliskPairing.PauliInstance.LocalityInstance.chainLabels : Nat → List (Nat × Nat) :=
fun (n : Nat) =>
  List.flatMap
    (fun (i : Nat) =>
      [(ObeliskPairing.PauliInstance.LocalityInstance.edgeMask i, 0),
        (0, ObeliskPairing.PauliInstance.LocalityInstance.edgeMask i)])
    (List.range (n - 1))
-/
#guard_msgs in
#print ObeliskPairing.PauliInstance.LocalityInstance.chainLabels

/--
info: def ObeliskPairing.PauliInstance.LocalityInstance.term : (n : Nat) →
  Nat × Nat → ObeliskPairing.PauliInstance.LocalityInstance.Op n × (Nat → Prop) :=
fun (n : Nat) (p : Nat × Nat) =>
  (ObeliskPairing.PauliInstance.LocalityInstance.single n 1 p.fst p.snd,
    ObeliskPairing.PauliInstance.LocalityInstance.Acts p.fst p.snd)
-/
#guard_msgs in
#print ObeliskPairing.PauliInstance.LocalityInstance.term

/--
info: def ObeliskPairing.PauliInstance.LocalityInstance.chainH : (n : Nat) →
  List (ObeliskPairing.PauliInstance.LocalityInstance.Op n × (Nat → Prop)) :=
fun (n : Nat) =>
  List.map (ObeliskPairing.PauliInstance.LocalityInstance.term n)
    (ObeliskPairing.PauliInstance.LocalityInstance.chainLabels n)
-/
#guard_msgs in
#print ObeliskPairing.PauliInstance.LocalityInstance.chainH

/--
info: 'ObeliskPairing.PauliInstance.LocalityInstance.chainH_local' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.PauliInstance.LocalityInstance.chainH_local

/--
info: ObeliskPairing.PauliInstance.LocalityInstance.chainH_local (n : Nat)
  (t : ObeliskPairing.PauliInstance.LocalityInstance.Op n × (Nat → Prop)) :
  t ∈ ObeliskPairing.PauliInstance.LocalityInstance.chainH n →
    (ObeliskPairing.PauliInstance.LocalityInstance.pauli n).SuppIn t.fst t.snd ∧
      ObeliskPairing.PauliInstance.LocalityInstance.IsLocal ObeliskPairing.PauliInstance.LocalityInstance.adj t.snd
-/
#guard_msgs in
#check ObeliskPairing.PauliInstance.LocalityInstance.chainH_local

/--
info: 'ObeliskPairing.PauliInstance.LocalityInstance.chain_terms_noncommuting' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.PauliInstance.LocalityInstance.chain_terms_noncommuting

/--
info: ObeliskPairing.PauliInstance.LocalityInstance.chain_terms_noncommuting :
  (ObeliskPairing.PauliInstance.LocalityInstance.pauli 3).br
      (ObeliskPairing.PauliInstance.LocalityInstance.single 3 1
        (ObeliskPairing.PauliInstance.LocalityInstance.edgeMask 0) 0)
      (ObeliskPairing.PauliInstance.LocalityInstance.single 3 1 0
        (ObeliskPairing.PauliInstance.LocalityInstance.edgeMask 1)) ≠
    (ObeliskPairing.PauliInstance.LocalityInstance.pauli 3).zero
-/
#guard_msgs in
#check ObeliskPairing.PauliInstance.LocalityInstance.chain_terms_noncommuting

/--
info: def ObeliskPairing.PauliInstance.LocalityInstance.zOp : (n : Nat) →
  ObeliskPairing.PauliInstance.LocalityInstance.Op n :=
fun (n : Nat) => ObeliskPairing.PauliInstance.LocalityInstance.single n 1 0 (2 ^ 0)
-/
#guard_msgs in
#print ObeliskPairing.PauliInstance.LocalityInstance.zOp

/--
info: 'ObeliskPairing.PauliInstance.LocalityInstance.zOp_supp' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.PauliInstance.LocalityInstance.zOp_supp

/--
info: ObeliskPairing.PauliInstance.LocalityInstance.zOp_supp (n : Nat) :
  ObeliskPairing.PauliInstance.LocalityInstance.OpSupp (ObeliskPairing.PauliInstance.LocalityInstance.zOp n)
    fun (s : Nat) => s = 0
-/
#guard_msgs in
#check ObeliskPairing.PauliInstance.LocalityInstance.zOp_supp

/--
info: 'ObeliskPairing.PauliInstance.LocalityInstance.ball_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.PauliInstance.LocalityInstance.ball_zero_iff

/--
info: ObeliskPairing.PauliInstance.LocalityInstance.ball_zero_iff (k s : Nat) :
  ObeliskPairing.PauliInstance.LocalityInstance.ball ObeliskPairing.PauliInstance.LocalityInstance.adj k
      (fun (s : Nat) => s = 0) s ↔
    s ≤ k
-/
#guard_msgs in
#check ObeliskPairing.PauliInstance.LocalityInstance.ball_zero_iff

/--
info: 'ObeliskPairing.PauliInstance.LocalityInstance.chain_cone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.PauliInstance.LocalityInstance.chain_cone

/--
info: ObeliskPairing.PauliInstance.LocalityInstance.chain_cone (n k : Nat) :
  ObeliskPairing.PauliInstance.LocalityInstance.OpSupp
    (ObeliskPairing.PauliInstance.LocalityInstance.adPow (ObeliskPairing.PauliInstance.LocalityInstance.pauli n)
      (ObeliskPairing.PauliInstance.LocalityInstance.chainH n) k (ObeliskPairing.PauliInstance.LocalityInstance.zOp n))
    fun (s : Nat) => s ≤ k
-/
#guard_msgs in
#check ObeliskPairing.PauliInstance.LocalityInstance.chain_cone

/--
info: 'ObeliskPairing.PauliInstance.LocalityInstance.chain_outside_commutes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.PauliInstance.LocalityInstance.chain_outside_commutes

/--
info: ObeliskPairing.PauliInstance.LocalityInstance.chain_outside_commutes (n k : Nat)
  (b : ObeliskPairing.PauliInstance.LocalityInstance.Op n)
  (hb : ObeliskPairing.PauliInstance.LocalityInstance.OpSupp b fun (s : Nat) => k < s) :
  ObeliskPairing.PauliInstance.LocalityInstance.opBr
      (ObeliskPairing.PauliInstance.LocalityInstance.adPow (ObeliskPairing.PauliInstance.LocalityInstance.pauli n)
        (ObeliskPairing.PauliInstance.LocalityInstance.chainH n) k
        (ObeliskPairing.PauliInstance.LocalityInstance.zOp n))
      b =
    ObeliskPairing.PauliInstance.LocalityInstance.opZero n
-/
#guard_msgs in
#check ObeliskPairing.PauliInstance.LocalityInstance.chain_outside_commutes

/--
info: def ObeliskPairing.PauliInstance.LocalityInstance.adF : Nat → List (Nat × Nat) → (Nat → Nat → Int) → Nat → Nat → Int :=
fun (n : Nat) (L : List (Nat × Nat)) (a : Nat → Nat → Int) (x z : Nat) =>
  List.foldr
    (fun (p : Nat × Nat) (acc : Int) =>
      (if p.fst < 2 ^ n ∧ p.snd < 2 ^ n then
          if ObeliskPairing.PauliInstance.LocalityInstance.kap n p.fst p.snd (p.fst ^^^ x) (p.snd ^^^ z) = 0 then 0
          else
            ObeliskPairing.PauliInstance.LocalityInstance.kap n p.fst p.snd (p.fst ^^^ x) (p.snd ^^^ z) *
              a (p.fst ^^^ x) (p.snd ^^^ z)
        else 0) +
        acc)
    0 L
-/
#guard_msgs in
#print ObeliskPairing.PauliInstance.LocalityInstance.adF

/--
info: 'ObeliskPairing.PauliInstance.LocalityInstance.one_mul_kap' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.PauliInstance.LocalityInstance.one_mul_kap

/--
info: ObeliskPairing.PauliInstance.LocalityInstance.one_mul_kap (v k : Int) : 1 * v * k = if k = 0 then 0 else k * v
-/
#guard_msgs in
#check ObeliskPairing.PauliInstance.LocalityInstance.one_mul_kap

/--
info: def ObeliskPairing.PauliInstance.LocalityInstance.adPowF : Nat →
  List (Nat × Nat) → Nat → (Nat → Nat → Int) → Nat → Nat → Int :=
fun (n : Nat) (L : List (Nat × Nat)) (x : Nat) (x_1 : Nat → Nat → Int) =>
  Nat.brecOn (motive := fun (x : Nat) => (Nat → Nat → Int) → Nat → Nat → Int) x
    (ObeliskPairing.PauliInstance.LocalityInstance.adPowF._f n L) x_1
-/
#guard_msgs in
#print ObeliskPairing.PauliInstance.LocalityInstance.adPowF

/--
info: 'ObeliskPairing.PauliInstance.LocalityInstance.ad_coeff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.PauliInstance.LocalityInstance.ad_coeff

/--
info: ObeliskPairing.PauliInstance.LocalityInstance.ad_coeff {n : Nat} (L : List (Nat × Nat))
  (a : ObeliskPairing.PauliInstance.LocalityInstance.Op n) (x z : Nat) :
  (ObeliskPairing.PauliInstance.LocalityInstance.ad (ObeliskPairing.PauliInstance.LocalityInstance.pauli n)
          (List.map (ObeliskPairing.PauliInstance.LocalityInstance.term n) L) a).coeff
      x z =
    ObeliskPairing.PauliInstance.LocalityInstance.adF n L a.coeff x z
-/
#guard_msgs in
#check ObeliskPairing.PauliInstance.LocalityInstance.ad_coeff

/--
info: 'ObeliskPairing.PauliInstance.LocalityInstance.adPow_coeff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.PauliInstance.LocalityInstance.adPow_coeff

/--
info: ObeliskPairing.PauliInstance.LocalityInstance.adPow_coeff {n : Nat} (L : List (Nat × Nat)) (k : Nat)
  (a : ObeliskPairing.PauliInstance.LocalityInstance.Op n) (x z : Nat) :
  (ObeliskPairing.PauliInstance.LocalityInstance.adPow (ObeliskPairing.PauliInstance.LocalityInstance.pauli n)
          (List.map (ObeliskPairing.PauliInstance.LocalityInstance.term n) L) k a).coeff
      x z =
    ObeliskPairing.PauliInstance.LocalityInstance.adPowF n L k a.coeff x z
-/
#guard_msgs in
#check ObeliskPairing.PauliInstance.LocalityInstance.adPow_coeff

/--
info: def ObeliskPairing.PauliInstance.LocalityInstance.front : Nat → Nat × Nat :=
fun (k : Nat) => if k % 2 = 1 then (2 ^ (k + 1) - 1, 2 ^ k - 1) else (2 ^ k - 1, 2 ^ (k + 1) - 1)
-/
#guard_msgs in
#print ObeliskPairing.PauliInstance.LocalityInstance.front

/--
info: 'ObeliskPairing.PauliInstance.LocalityInstance.front_acts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.PauliInstance.LocalityInstance.front_acts

/--
info: ObeliskPairing.PauliInstance.LocalityInstance.front_acts (k : Nat) :
  ObeliskPairing.PauliInstance.LocalityInstance.Acts (ObeliskPairing.PauliInstance.LocalityInstance.front k).fst
    (ObeliskPairing.PauliInstance.LocalityInstance.front k).snd k
-/
#guard_msgs in
#check ObeliskPairing.PauliInstance.LocalityInstance.front_acts

/--
info: 'ObeliskPairing.PauliInstance.LocalityInstance.front_coeff_1' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.PauliInstance.LocalityInstance.front_coeff_1

/--
info: ObeliskPairing.PauliInstance.LocalityInstance.front_coeff_1 :
  ObeliskPairing.PauliInstance.LocalityInstance.adPowF 6 (ObeliskPairing.PauliInstance.LocalityInstance.chainLabels 6) 1
      (ObeliskPairing.PauliInstance.LocalityInstance.zOp 6).coeff
      (ObeliskPairing.PauliInstance.LocalityInstance.front 1).fst
      (ObeliskPairing.PauliInstance.LocalityInstance.front 1).snd =
    2
-/
#guard_msgs in
#check ObeliskPairing.PauliInstance.LocalityInstance.front_coeff_1

/--
info: 'ObeliskPairing.PauliInstance.LocalityInstance.front_coeff_2' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.PauliInstance.LocalityInstance.front_coeff_2

/--
info: ObeliskPairing.PauliInstance.LocalityInstance.front_coeff_2 :
  ObeliskPairing.PauliInstance.LocalityInstance.adPowF 6 (ObeliskPairing.PauliInstance.LocalityInstance.chainLabels 6) 2
      (ObeliskPairing.PauliInstance.LocalityInstance.zOp 6).coeff
      (ObeliskPairing.PauliInstance.LocalityInstance.front 2).fst
      (ObeliskPairing.PauliInstance.LocalityInstance.front 2).snd =
    -4
-/
#guard_msgs in
#check ObeliskPairing.PauliInstance.LocalityInstance.front_coeff_2

/--
info: 'ObeliskPairing.PauliInstance.LocalityInstance.front_coeff_3' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.PauliInstance.LocalityInstance.front_coeff_3

/--
info: ObeliskPairing.PauliInstance.LocalityInstance.front_coeff_3 :
  ObeliskPairing.PauliInstance.LocalityInstance.adPowF 6 (ObeliskPairing.PauliInstance.LocalityInstance.chainLabels 6) 3
      (ObeliskPairing.PauliInstance.LocalityInstance.zOp 6).coeff
      (ObeliskPairing.PauliInstance.LocalityInstance.front 3).fst
      (ObeliskPairing.PauliInstance.LocalityInstance.front 3).snd =
    -8
-/
#guard_msgs in
#check ObeliskPairing.PauliInstance.LocalityInstance.front_coeff_3

/--
info: 'ObeliskPairing.PauliInstance.LocalityInstance.front_coeff_4' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.PauliInstance.LocalityInstance.front_coeff_4

/--
info: ObeliskPairing.PauliInstance.LocalityInstance.front_coeff_4 :
  ObeliskPairing.PauliInstance.LocalityInstance.adPowF 6 (ObeliskPairing.PauliInstance.LocalityInstance.chainLabels 6) 4
      (ObeliskPairing.PauliInstance.LocalityInstance.zOp 6).coeff
      (ObeliskPairing.PauliInstance.LocalityInstance.front 4).fst
      (ObeliskPairing.PauliInstance.LocalityInstance.front 4).snd =
    16
-/
#guard_msgs in
#check ObeliskPairing.PauliInstance.LocalityInstance.front_coeff_4

/--
info: 'ObeliskPairing.PauliInstance.LocalityInstance.front_coeff_5' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.PauliInstance.LocalityInstance.front_coeff_5

/--
info: ObeliskPairing.PauliInstance.LocalityInstance.front_coeff_5 :
  ObeliskPairing.PauliInstance.LocalityInstance.adPowF 6 (ObeliskPairing.PauliInstance.LocalityInstance.chainLabels 6) 5
      (ObeliskPairing.PauliInstance.LocalityInstance.zOp 6).coeff
      (ObeliskPairing.PauliInstance.LocalityInstance.front 5).fst
      (ObeliskPairing.PauliInstance.LocalityInstance.front 5).snd =
    32
-/
#guard_msgs in
#check ObeliskPairing.PauliInstance.LocalityInstance.front_coeff_5

/--
info: 'ObeliskPairing.PauliInstance.LocalityInstance.front_ne_zero' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.PauliInstance.LocalityInstance.front_ne_zero

/--
info: ObeliskPairing.PauliInstance.LocalityInstance.front_ne_zero (k : Nat) (hk1 : 1 ≤ k) (hk6 : k < 6) :
  (ObeliskPairing.PauliInstance.LocalityInstance.adPow (ObeliskPairing.PauliInstance.LocalityInstance.pauli 6)
          (ObeliskPairing.PauliInstance.LocalityInstance.chainH 6) k
          (ObeliskPairing.PauliInstance.LocalityInstance.zOp 6)).coeff
      (ObeliskPairing.PauliInstance.LocalityInstance.front k).fst
      (ObeliskPairing.PauliInstance.LocalityInstance.front k).snd ≠
    0
-/
#guard_msgs in
#check ObeliskPairing.PauliInstance.LocalityInstance.front_ne_zero

/--
info: 'ObeliskPairing.PauliInstance.LocalityInstance.chain_cone_sharp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.PauliInstance.LocalityInstance.chain_cone_sharp

/--
info: ObeliskPairing.PauliInstance.LocalityInstance.chain_cone_sharp (k : Nat) :
  1 ≤ k →
    k < 6 →
      ¬ObeliskPairing.PauliInstance.LocalityInstance.OpSupp
          (ObeliskPairing.PauliInstance.LocalityInstance.adPow (ObeliskPairing.PauliInstance.LocalityInstance.pauli 6)
            (ObeliskPairing.PauliInstance.LocalityInstance.chainH 6) k
            (ObeliskPairing.PauliInstance.LocalityInstance.zOp 6))
          (ObeliskPairing.PauliInstance.LocalityInstance.ball ObeliskPairing.PauliInstance.LocalityInstance.adj (k - 1)
            fun (s : Nat) => s = 0)
-/
#guard_msgs in
#check ObeliskPairing.PauliInstance.LocalityInstance.chain_cone_sharp

/--
info: 'ObeliskPairing.PauliInstance.LocalityInstance.crossing_only_through_boundary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.PauliInstance.LocalityInstance.crossing_only_through_boundary

/--
info: ObeliskPairing.PauliInstance.LocalityInstance.crossing_only_through_boundary {S O : Type}
  (A : ObeliskPairing.PauliInstance.LocalityInstance.LocalAlgebra S O) (adj : S → S → Prop) (H : List (O × (S → Prop)))
  (hH :
    ∀ (t : O × (S → Prop)),
      t ∈ H → A.SuppIn t.fst t.snd ∧ ObeliskPairing.PauliInstance.LocalityInstance.IsLocal adj t.snd)
  (L B : S → Prop) (hsep : ∀ (s t : S), L s → adj s t → L t ∨ B s) (a : O) (X : S → Prop) (ha : A.SuppIn a X)
  (hXL : ∀ (s : S), X s → L s) (k : Nat)
  (hclear : ∀ (j : Nat), j < k → ∀ (s : S), ObeliskPairing.PauliInstance.LocalityInstance.ball adj j X s → ¬B s) :
  A.SuppIn (ObeliskPairing.PauliInstance.LocalityInstance.adPow A H k a) L
-/
#guard_msgs in
#check ObeliskPairing.PauliInstance.LocalityInstance.crossing_only_through_boundary

/--
info: 'ObeliskPairing.PauliInstance.LocalityInstance.felt_across_needs_boundary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.PauliInstance.LocalityInstance.felt_across_needs_boundary

/--
info: ObeliskPairing.PauliInstance.LocalityInstance.felt_across_needs_boundary {S O : Type}
  (A : ObeliskPairing.PauliInstance.LocalityInstance.LocalAlgebra S O) (adj : S → S → Prop) (H : List (O × (S → Prop)))
  (hH :
    ∀ (t : O × (S → Prop)),
      t ∈ H → A.SuppIn t.fst t.snd ∧ ObeliskPairing.PauliInstance.LocalityInstance.IsLocal adj t.snd)
  (L B R : S → Prop) (hsep : ∀ (s t : S), L s → adj s t → L t ∨ B s) (hLR : ∀ (s : S), ¬(L s ∧ R s)) (a b : O)
  (X : S → Prop) (ha : A.SuppIn a X) (hXL : ∀ (s : S), X s → L s) (hb : A.SuppIn b R) (k : Nat)
  (hfelt : A.br (ObeliskPairing.PauliInstance.LocalityInstance.adPow A H k a) b ≠ A.zero) :
  ¬∀ (j : Nat), j < k → ∀ (s : S), ObeliskPairing.PauliInstance.LocalityInstance.ball adj j X s → ¬B s
-/
#guard_msgs in
#check ObeliskPairing.PauliInstance.LocalityInstance.felt_across_needs_boundary

/--
info: 'ObeliskPairing.PauliInstance.LocalityInstance.chain_stays_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.PauliInstance.LocalityInstance.chain_stays_left

/--
info: ObeliskPairing.PauliInstance.LocalityInstance.chain_stays_left (n m k : Nat) (hk : k ≤ m) :
  ObeliskPairing.PauliInstance.LocalityInstance.OpSupp
    (ObeliskPairing.PauliInstance.LocalityInstance.adPow (ObeliskPairing.PauliInstance.LocalityInstance.pauli n)
      (ObeliskPairing.PauliInstance.LocalityInstance.chainH n) k (ObeliskPairing.PauliInstance.LocalityInstance.zOp n))
    fun (s : Nat) => s ≤ m
-/
#guard_msgs in
#check ObeliskPairing.PauliInstance.LocalityInstance.chain_stays_left

/--
info: 'ObeliskPairing.PauliInstance.LocalityInstance.chain_crosses_at_m_plus_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.PauliInstance.LocalityInstance.chain_crosses_at_m_plus_one

/--
info: ObeliskPairing.PauliInstance.LocalityInstance.chain_crosses_at_m_plus_one :
  ¬ObeliskPairing.PauliInstance.LocalityInstance.OpSupp
      (ObeliskPairing.PauliInstance.LocalityInstance.adPow (ObeliskPairing.PauliInstance.LocalityInstance.pauli 6)
        (ObeliskPairing.PauliInstance.LocalityInstance.chainH 6) 3
        (ObeliskPairing.PauliInstance.LocalityInstance.zOp 6))
      fun (s : Nat) => s ≤ 2
-/
#guard_msgs in
#check ObeliskPairing.PauliInstance.LocalityInstance.chain_crosses_at_m_plus_one

/-! ## Obelisk.Readings.Pairing.PauliInstance — `Obelisk/Readings/Pairing/PauliInstance.lean` -/

/--
info: structure ObeliskPairing.PauliInstance.LocalityInstance.LocalAlgebra (S Op : Type) : Type
number of parameters: 2
fields:
  ObeliskPairing.PauliInstance.LocalityInstance.LocalAlgebra.zero : Op
  ObeliskPairing.PauliInstance.LocalityInstance.LocalAlgebra.add : Op → Op → Op
  ObeliskPairing.PauliInstance.LocalityInstance.LocalAlgebra.br : Op → Op → Op
  ObeliskPairing.PauliInstance.LocalityInstance.LocalAlgebra.SuppIn : Op → (S → Prop) → Prop
  ObeliskPairing.PauliInstance.LocalityInstance.LocalAlgebra.mono : ∀ {a : Op} {X Y : S → Prop},
      self.SuppIn a X → (∀ (s : S), X s → Y s) → self.SuppIn a Y
  ObeliskPairing.PauliInstance.LocalityInstance.LocalAlgebra.zero_supp : ∀ (X : S → Prop), self.SuppIn self.zero X
  ObeliskPairing.PauliInstance.LocalityInstance.LocalAlgebra.add_supp : ∀ {a b : Op} {X : S → Prop},
      self.SuppIn a X → self.SuppIn b X → self.SuppIn (self.add a b) X
  ObeliskPairing.PauliInstance.LocalityInstance.LocalAlgebra.br_supp : ∀ {a b : Op} {X Y : S → Prop},
      self.SuppIn a X → self.SuppIn b Y → self.SuppIn (self.br a b) fun (s : S) => X s ∨ Y s
  ObeliskPairing.PauliInstance.LocalityInstance.LocalAlgebra.br_disjoint : ∀ {a b : Op} {X Y : S → Prop},
      self.SuppIn a X → self.SuppIn b Y → (∀ (s : S), ¬(X s ∧ Y s)) → self.br a b = self.zero
constructor:
  ObeliskPairing.PauliInstance.LocalityInstance.LocalAlgebra.mk {S Op : Type} (zero : Op) (add br : Op → Op → Op)
    (SuppIn : Op → (S → Prop) → Prop)
    (mono : ∀ {a : Op} {X Y : S → Prop}, SuppIn a X → (∀ (s : S), X s → Y s) → SuppIn a Y)
    (zero_supp : ∀ (X : S → Prop), SuppIn zero X)
    (add_supp : ∀ {a b : Op} {X : S → Prop}, SuppIn a X → SuppIn b X → SuppIn (add a b) X)
    (br_supp : ∀ {a b : Op} {X Y : S → Prop}, SuppIn a X → SuppIn b Y → SuppIn (br a b) fun (s : S) => X s ∨ Y s)
    (br_disjoint : ∀ {a b : Op} {X Y : S → Prop}, SuppIn a X → SuppIn b Y → (∀ (s : S), ¬(X s ∧ Y s)) → br a b = zero) :
    ObeliskPairing.PauliInstance.LocalityInstance.LocalAlgebra S Op
-/
#guard_msgs in
#print ObeliskPairing.PauliInstance.LocalityInstance.LocalAlgebra

/--
info: structure ObeliskPairing.PauliInstance.LocalityInstance.Op (n : Nat) : Type
number of parameters: 1
fields:
  ObeliskPairing.PauliInstance.LocalityInstance.Op.coeff : Nat → Nat → Int
  ObeliskPairing.PauliInstance.LocalityInstance.Op.inBox : ∀ (x z : Nat), self.coeff x z ≠ 0 → x < 2 ^ n ∧ z < 2 ^ n
constructor:
  ObeliskPairing.PauliInstance.LocalityInstance.Op.mk {n : Nat} (coeff : Nat → Nat → Int)
    (inBox : ∀ (x z : Nat), coeff x z ≠ 0 → x < 2 ^ n ∧ z < 2 ^ n) : ObeliskPairing.PauliInstance.LocalityInstance.Op n
-/
#guard_msgs in
#print ObeliskPairing.PauliInstance.LocalityInstance.Op
