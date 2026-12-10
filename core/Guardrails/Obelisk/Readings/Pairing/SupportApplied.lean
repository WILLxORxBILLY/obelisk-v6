import Obelisk.Readings.Pairing.SupportApplied

/-! # Guard entries for `Obelisk.Readings.Pairing.SupportApplied`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## `Obelisk/Readings/Pairing/SupportApplied.lean` -/

/--
info: def ObeliskPairing.SupportApplied.SupportApplied.nbhd : {S : Type} → (S → S → Prop) → (S → Prop) → S → Prop :=
fun {S : Type} (adj : S → S → Prop) (X : S → Prop) (s : S) => X s ∨ ∃ (t : S), X t ∧ adj t s
-/
#guard_msgs in
#print ObeliskPairing.SupportApplied.SupportApplied.nbhd

/--
info: def ObeliskPairing.SupportApplied.SupportApplied.ball : {S : Type} → (S → S → Prop) → Nat → (S → Prop) → S → Prop :=
fun {S : Type} (adj : S → S → Prop) (x : Nat) (x_1 : S → Prop) =>
  Nat.brecOn (motive := fun (x : Nat) => (S → Prop) → S → Prop) x
    (ObeliskPairing.SupportApplied.SupportApplied.ball._f adj) x_1
-/
#guard_msgs in
#print ObeliskPairing.SupportApplied.SupportApplied.ball

/--
info: def ObeliskPairing.SupportApplied.SupportApplied.IsLocal : {S : Type} → (S → S → Prop) → (S → Prop) → Prop :=
fun {S : Type} (adj : S → S → Prop) (T : S → Prop) => ∀ (s t : S), T s → T t → s = t ∨ adj s t
-/
#guard_msgs in
#print ObeliskPairing.SupportApplied.SupportApplied.IsLocal

/--
info: def ObeliskPairing.SupportApplied.SupportApplied.ad : {S Op : Type} →
  ObeliskPairing.SupportApplied.SupportApplied.LocalAlgebra S Op → List (Op × (S → Prop)) → Op → Op :=
fun {S Op : Type} (A : ObeliskPairing.SupportApplied.SupportApplied.LocalAlgebra S Op) (H : List (Op × (S → Prop)))
    (a : Op) =>
  List.foldr (fun (t : Op × (S → Prop)) (acc : Op) => A.add (A.br t.fst a) acc) A.zero H
-/
#guard_msgs in
#print ObeliskPairing.SupportApplied.SupportApplied.ad

/--
info: def ObeliskPairing.SupportApplied.SupportApplied.adPow : {S Op : Type} →
  ObeliskPairing.SupportApplied.SupportApplied.LocalAlgebra S Op → List (Op × (S → Prop)) → Nat → Op → Op :=
fun {S Op : Type} (A : ObeliskPairing.SupportApplied.SupportApplied.LocalAlgebra S Op) (H : List (Op × (S → Prop)))
    (x : Nat) (x_1 : Op) =>
  Nat.brecOn (motive := fun (x : Nat) => Op → Op) x (ObeliskPairing.SupportApplied.SupportApplied.adPow._f A H) x_1
-/
#guard_msgs in
#print ObeliskPairing.SupportApplied.SupportApplied.adPow

/--
info: 'ObeliskPairing.SupportApplied.SupportApplied.ad_supp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.SupportApplied.SupportApplied.ad_supp

/--
info: ObeliskPairing.SupportApplied.SupportApplied.ad_supp {S Op : Type}
  (A : ObeliskPairing.SupportApplied.SupportApplied.LocalAlgebra S Op) (adj : S → S → Prop) (H : List (Op × (S → Prop)))
  (hH :
    ∀ (t : Op × (S → Prop)),
      t ∈ H → A.SuppIn t.fst t.snd ∧ ObeliskPairing.SupportApplied.SupportApplied.IsLocal adj t.snd)
  (a : Op) (X : S → Prop) (ha : A.SuppIn a X) :
  A.SuppIn (ObeliskPairing.SupportApplied.SupportApplied.ad A H a)
    (ObeliskPairing.SupportApplied.SupportApplied.nbhd adj X)
-/
#guard_msgs in
#check ObeliskPairing.SupportApplied.SupportApplied.ad_supp

/--
info: 'ObeliskPairing.SupportApplied.SupportApplied.adPow_supp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.SupportApplied.SupportApplied.adPow_supp

/--
info: ObeliskPairing.SupportApplied.SupportApplied.adPow_supp {S Op : Type}
  (A : ObeliskPairing.SupportApplied.SupportApplied.LocalAlgebra S Op) (adj : S → S → Prop) (H : List (Op × (S → Prop)))
  (hH :
    ∀ (t : Op × (S → Prop)),
      t ∈ H → A.SuppIn t.fst t.snd ∧ ObeliskPairing.SupportApplied.SupportApplied.IsLocal adj t.snd)
  (a : Op) (X : S → Prop) (ha : A.SuppIn a X) (k : Nat) :
  A.SuppIn (ObeliskPairing.SupportApplied.SupportApplied.adPow A H k a)
    (ObeliskPairing.SupportApplied.SupportApplied.ball adj k X)
-/
#guard_msgs in
#check ObeliskPairing.SupportApplied.SupportApplied.adPow_supp

/--
info: 'ObeliskPairing.SupportApplied.SupportApplied.outside_cone_commutes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.SupportApplied.SupportApplied.outside_cone_commutes

/--
info: ObeliskPairing.SupportApplied.SupportApplied.outside_cone_commutes {S Op : Type}
  (A : ObeliskPairing.SupportApplied.SupportApplied.LocalAlgebra S Op) (adj : S → S → Prop) (H : List (Op × (S → Prop)))
  (hH :
    ∀ (t : Op × (S → Prop)),
      t ∈ H → A.SuppIn t.fst t.snd ∧ ObeliskPairing.SupportApplied.SupportApplied.IsLocal adj t.snd)
  (a b : Op) (X Y : S → Prop) (ha : A.SuppIn a X) (hb : A.SuppIn b Y) (k : Nat)
  (hfar : ∀ (s : S), ¬(ObeliskPairing.SupportApplied.SupportApplied.ball adj k X s ∧ Y s)) :
  A.br (ObeliskPairing.SupportApplied.SupportApplied.adPow A H k a) b = A.zero
-/
#guard_msgs in
#check ObeliskPairing.SupportApplied.SupportApplied.outside_cone_commutes

/--
info: def ObeliskPairing.SupportApplied.SupportApplied.sumRange : Nat → (Nat → Int) → Int :=
fun (x : Nat) (x_1 : Nat → Int) =>
  Nat.brecOn (motive := fun (x : Nat) => (Nat → Int) → Int) x ObeliskPairing.SupportApplied.SupportApplied.sumRange._f
    x_1
-/
#guard_msgs in
#print ObeliskPairing.SupportApplied.SupportApplied.sumRange

/--
info: 'ObeliskPairing.SupportApplied.SupportApplied.sumRange_eq_zero' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.SupportApplied.SupportApplied.sumRange_eq_zero

/--
info: ObeliskPairing.SupportApplied.SupportApplied.sumRange_eq_zero {N : Nat} {F : Nat → Int}
  (h : ∀ (k : Nat), k < N → F k = 0) : ObeliskPairing.SupportApplied.SupportApplied.sumRange N F = 0
-/
#guard_msgs in
#check ObeliskPairing.SupportApplied.SupportApplied.sumRange_eq_zero

/--
info: 'ObeliskPairing.SupportApplied.SupportApplied.exists_ne_zero_of_sumRange' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.SupportApplied.SupportApplied.exists_ne_zero_of_sumRange

/--
info: ObeliskPairing.SupportApplied.SupportApplied.exists_ne_zero_of_sumRange {N : Nat} {F : Nat → Int}
  (h : ObeliskPairing.SupportApplied.SupportApplied.sumRange N F ≠ 0) : ∃ (k : Nat), k < N ∧ F k ≠ 0
-/
#guard_msgs in
#check ObeliskPairing.SupportApplied.SupportApplied.exists_ne_zero_of_sumRange

/--
info: 'ObeliskPairing.SupportApplied.SupportApplied.sumRange_single' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.SupportApplied.SupportApplied.sumRange_single

/--
info: ObeliskPairing.SupportApplied.SupportApplied.sumRange_single {N : Nat} (k0 : Nat) {F : Nat → Int}
  (h : ∀ (k : Nat), k ≠ k0 → F k = 0) :
  ObeliskPairing.SupportApplied.SupportApplied.sumRange N F = if k0 < N then F k0 else 0
-/
#guard_msgs in
#check ObeliskPairing.SupportApplied.SupportApplied.sumRange_single

/--
info: def ObeliskPairing.SupportApplied.SupportApplied.boxSum : Nat → (Nat → Nat → Int) → Int :=
fun (n : Nat) (F : Nat → Nat → Int) =>
  ObeliskPairing.SupportApplied.SupportApplied.sumRange (2 ^ n) fun (x : Nat) =>
    ObeliskPairing.SupportApplied.SupportApplied.sumRange (2 ^ n) fun (z : Nat) => F x z
-/
#guard_msgs in
#print ObeliskPairing.SupportApplied.SupportApplied.boxSum

/--
info: 'ObeliskPairing.SupportApplied.SupportApplied.boxSum_eq_zero' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.SupportApplied.SupportApplied.boxSum_eq_zero

/--
info: ObeliskPairing.SupportApplied.SupportApplied.boxSum_eq_zero {n : Nat} {F : Nat → Nat → Int}
  (h : ∀ (x z : Nat), x < 2 ^ n → z < 2 ^ n → F x z = 0) : ObeliskPairing.SupportApplied.SupportApplied.boxSum n F = 0
-/
#guard_msgs in
#check ObeliskPairing.SupportApplied.SupportApplied.boxSum_eq_zero

/--
info: 'ObeliskPairing.SupportApplied.SupportApplied.exists_ne_zero_of_boxSum' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.SupportApplied.SupportApplied.exists_ne_zero_of_boxSum

/--
info: ObeliskPairing.SupportApplied.SupportApplied.exists_ne_zero_of_boxSum {n : Nat} {F : Nat → Nat → Int}
  (h : ObeliskPairing.SupportApplied.SupportApplied.boxSum n F ≠ 0) :
  ∃ (x : Nat), ∃ (z : Nat), x < 2 ^ n ∧ z < 2 ^ n ∧ F x z ≠ 0
-/
#guard_msgs in
#check ObeliskPairing.SupportApplied.SupportApplied.exists_ne_zero_of_boxSum

/--
info: 'ObeliskPairing.SupportApplied.SupportApplied.boxSum_single' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.SupportApplied.SupportApplied.boxSum_single

/--
info: ObeliskPairing.SupportApplied.SupportApplied.boxSum_single {n : Nat} (x0 z0 : Nat) {F : Nat → Nat → Int}
  (h : ∀ (x z : Nat), ¬(x = x0 ∧ z = z0) → F x z = 0) :
  ObeliskPairing.SupportApplied.SupportApplied.boxSum n F = if x0 < 2 ^ n ∧ z0 < 2 ^ n then F x0 z0 else 0
-/
#guard_msgs in
#check ObeliskPairing.SupportApplied.SupportApplied.boxSum_single

/--
info: 'ObeliskPairing.SupportApplied.SupportApplied.ne_zero_of_mul3' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.SupportApplied.SupportApplied.ne_zero_of_mul3

/--
info: ObeliskPairing.SupportApplied.SupportApplied.ne_zero_of_mul3 {a b c : Int} (h : a * b * c ≠ 0) : a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0
-/
#guard_msgs in
#check ObeliskPairing.SupportApplied.SupportApplied.ne_zero_of_mul3

/--
info: def ObeliskPairing.SupportApplied.SupportApplied.dot : Nat → Nat → Nat → Bool :=
fun (n a b : Nat) => List.foldl (fun (acc : Bool) (i : Nat) => acc ^^ a.testBit i && b.testBit i) false (List.range n)
-/
#guard_msgs in
#print ObeliskPairing.SupportApplied.SupportApplied.dot

/--
info: 'ObeliskPairing.SupportApplied.SupportApplied.foldl_xor_const' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.SupportApplied.SupportApplied.foldl_xor_const

/--
info: ObeliskPairing.SupportApplied.SupportApplied.foldl_xor_const (a b : Nat)
  (h : ∀ (i : Nat), (a.testBit i && b.testBit i) = false) (l : List Nat) (acc : Bool) :
  List.foldl (fun (acc : Bool) (i : Nat) => acc ^^ a.testBit i && b.testBit i) acc l = acc
-/
#guard_msgs in
#check ObeliskPairing.SupportApplied.SupportApplied.foldl_xor_const

/--
info: 'ObeliskPairing.SupportApplied.SupportApplied.dot_eq_false' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.SupportApplied.SupportApplied.dot_eq_false

/--
info: ObeliskPairing.SupportApplied.SupportApplied.dot_eq_false {n a b : Nat}
  (h : ∀ (i : Nat), (a.testBit i && b.testBit i) = false) :
  ObeliskPairing.SupportApplied.SupportApplied.dot n a b = false
-/
#guard_msgs in
#check ObeliskPairing.SupportApplied.SupportApplied.dot_eq_false

/--
info: def ObeliskPairing.SupportApplied.SupportApplied.sgn : Bool → Int :=
fun (b : Bool) => if b = true then -1 else 1
-/
#guard_msgs in
#print ObeliskPairing.SupportApplied.SupportApplied.sgn

/--
info: def ObeliskPairing.SupportApplied.SupportApplied.kap : Nat → Nat → Nat → Nat → Nat → Int :=
fun (n x z x' z' : Nat) =>
  ObeliskPairing.SupportApplied.SupportApplied.sgn (ObeliskPairing.SupportApplied.SupportApplied.dot n z x') -
    ObeliskPairing.SupportApplied.SupportApplied.sgn (ObeliskPairing.SupportApplied.SupportApplied.dot n z' x)
-/
#guard_msgs in
#print ObeliskPairing.SupportApplied.SupportApplied.kap

/--
info: 'ObeliskPairing.SupportApplied.SupportApplied.Op.ext'' depends on axioms: [Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.SupportApplied.SupportApplied.Op.ext'

/--
info: ObeliskPairing.SupportApplied.SupportApplied.Op.ext' {n : Nat} {f g : ObeliskPairing.SupportApplied.SupportApplied.Op n}
  (h : ∀ (x z : Nat), f.coeff x z = g.coeff x z) : f = g
-/
#guard_msgs in
#check ObeliskPairing.SupportApplied.SupportApplied.Op.ext'

/--
info: 'ObeliskPairing.SupportApplied.SupportApplied.xor_xor_cancel' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.SupportApplied.SupportApplied.xor_xor_cancel

/--
info: ObeliskPairing.SupportApplied.SupportApplied.xor_xor_cancel (a b : Nat) : a ^^^ (a ^^^ b) = b
-/
#guard_msgs in
#check ObeliskPairing.SupportApplied.SupportApplied.xor_xor_cancel

/--
info: def ObeliskPairing.SupportApplied.SupportApplied.opZero : (n : Nat) →
  ObeliskPairing.SupportApplied.SupportApplied.Op n :=
fun (n : Nat) => { coeff := fun (x x_1 : Nat) => 0, inBox := ⋯ }
-/
#guard_msgs in
#print ObeliskPairing.SupportApplied.SupportApplied.opZero

/--
info: def ObeliskPairing.SupportApplied.SupportApplied.opAdd : {n : Nat} →
  ObeliskPairing.SupportApplied.SupportApplied.Op n →
    ObeliskPairing.SupportApplied.SupportApplied.Op n → ObeliskPairing.SupportApplied.SupportApplied.Op n :=
fun {n : Nat} (f g : ObeliskPairing.SupportApplied.SupportApplied.Op n) =>
  { coeff := fun (x z : Nat) => f.coeff x z + g.coeff x z, inBox := ⋯ }
-/
#guard_msgs in
#print ObeliskPairing.SupportApplied.SupportApplied.opAdd

/--
info: def ObeliskPairing.SupportApplied.SupportApplied.brTerm : (n : Nat) →
  ObeliskPairing.SupportApplied.SupportApplied.Op n →
    ObeliskPairing.SupportApplied.SupportApplied.Op n → Nat → Nat → Nat → Nat → Int :=
fun (n : Nat) (f g : ObeliskPairing.SupportApplied.SupportApplied.Op n) (x z x1 z1 : Nat) =>
  f.coeff x1 z1 * g.coeff (x1 ^^^ x) (z1 ^^^ z) *
    ObeliskPairing.SupportApplied.SupportApplied.kap n x1 z1 (x1 ^^^ x) (z1 ^^^ z)
-/
#guard_msgs in
#print ObeliskPairing.SupportApplied.SupportApplied.brTerm

/--
info: def ObeliskPairing.SupportApplied.SupportApplied.opBr : {n : Nat} →
  ObeliskPairing.SupportApplied.SupportApplied.Op n →
    ObeliskPairing.SupportApplied.SupportApplied.Op n → ObeliskPairing.SupportApplied.SupportApplied.Op n :=
fun {n : Nat} (f g : ObeliskPairing.SupportApplied.SupportApplied.Op n) =>
  {
    coeff := fun (x z : Nat) =>
      ObeliskPairing.SupportApplied.SupportApplied.boxSum n
        (ObeliskPairing.SupportApplied.SupportApplied.brTerm n f g x z),
    inBox := ⋯ }
-/
#guard_msgs in
#print ObeliskPairing.SupportApplied.SupportApplied.opBr

/--
info: def ObeliskPairing.SupportApplied.SupportApplied.Acts : Nat → Nat → Nat → Prop :=
fun (x z i : Nat) => x.testBit i = true ∨ z.testBit i = true
-/
#guard_msgs in
#print ObeliskPairing.SupportApplied.SupportApplied.Acts

/--
info: def ObeliskPairing.SupportApplied.SupportApplied.OpSupp : {n : Nat} →
  ObeliskPairing.SupportApplied.SupportApplied.Op n → (Nat → Prop) → Prop :=
fun {n : Nat} (f : ObeliskPairing.SupportApplied.SupportApplied.Op n) (X : Nat → Prop) =>
  ∀ (x z : Nat), f.coeff x z ≠ 0 → ∀ (i : Nat), ObeliskPairing.SupportApplied.SupportApplied.Acts x z i → X i
-/
#guard_msgs in
#print ObeliskPairing.SupportApplied.SupportApplied.OpSupp

/--
info: 'ObeliskPairing.SupportApplied.SupportApplied.acts_split' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.SupportApplied.SupportApplied.acts_split

/--
info: ObeliskPairing.SupportApplied.SupportApplied.acts_split (x z x1 z1 i : Nat)
  (h : ObeliskPairing.SupportApplied.SupportApplied.Acts x z i) :
  ObeliskPairing.SupportApplied.SupportApplied.Acts x1 z1 i ∨
    ObeliskPairing.SupportApplied.SupportApplied.Acts (x1 ^^^ x) (z1 ^^^ z) i
-/
#guard_msgs in
#check ObeliskPairing.SupportApplied.SupportApplied.acts_split

/--
info: 'ObeliskPairing.SupportApplied.SupportApplied.and_false_of_disjoint' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.SupportApplied.SupportApplied.and_false_of_disjoint

/--
info: ObeliskPairing.SupportApplied.SupportApplied.and_false_of_disjoint {a b : Nat} {X Y : Nat → Prop}
  (ha : ∀ (i : Nat), a.testBit i = true → X i) (hb : ∀ (i : Nat), b.testBit i = true → Y i)
  (hXY : ∀ (s : Nat), ¬(X s ∧ Y s)) (i : Nat) : (a.testBit i && b.testBit i) = false
-/
#guard_msgs in
#check ObeliskPairing.SupportApplied.SupportApplied.and_false_of_disjoint

/--
info: 'ObeliskPairing.SupportApplied.SupportApplied.opAdd_supp' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.SupportApplied.SupportApplied.opAdd_supp

/--
info: ObeliskPairing.SupportApplied.SupportApplied.opAdd_supp {n : Nat}
  {f g : ObeliskPairing.SupportApplied.SupportApplied.Op n} {X : Nat → Prop}
  (hf : ObeliskPairing.SupportApplied.SupportApplied.OpSupp f X)
  (hg : ObeliskPairing.SupportApplied.SupportApplied.OpSupp g X) :
  ObeliskPairing.SupportApplied.SupportApplied.OpSupp (ObeliskPairing.SupportApplied.SupportApplied.opAdd f g) X
-/
#guard_msgs in
#check ObeliskPairing.SupportApplied.SupportApplied.opAdd_supp

/--
info: 'ObeliskPairing.SupportApplied.SupportApplied.opBr_supp' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.SupportApplied.SupportApplied.opBr_supp

/--
info: ObeliskPairing.SupportApplied.SupportApplied.opBr_supp {n : Nat}
  {f g : ObeliskPairing.SupportApplied.SupportApplied.Op n} {X Y : Nat → Prop}
  (hf : ObeliskPairing.SupportApplied.SupportApplied.OpSupp f X)
  (hg : ObeliskPairing.SupportApplied.SupportApplied.OpSupp g Y) :
  ObeliskPairing.SupportApplied.SupportApplied.OpSupp (ObeliskPairing.SupportApplied.SupportApplied.opBr f g)
    fun (s : Nat) => X s ∨ Y s
-/
#guard_msgs in
#check ObeliskPairing.SupportApplied.SupportApplied.opBr_supp

/--
info: 'ObeliskPairing.SupportApplied.SupportApplied.opBr_disjoint' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.SupportApplied.SupportApplied.opBr_disjoint

/--
info: ObeliskPairing.SupportApplied.SupportApplied.opBr_disjoint {n : Nat}
  {f g : ObeliskPairing.SupportApplied.SupportApplied.Op n} {X Y : Nat → Prop}
  (hf : ObeliskPairing.SupportApplied.SupportApplied.OpSupp f X)
  (hg : ObeliskPairing.SupportApplied.SupportApplied.OpSupp g Y) (hXY : ∀ (s : Nat), ¬(X s ∧ Y s)) :
  ObeliskPairing.SupportApplied.SupportApplied.opBr f g = ObeliskPairing.SupportApplied.SupportApplied.opZero n
-/
#guard_msgs in
#check ObeliskPairing.SupportApplied.SupportApplied.opBr_disjoint

/--
info: def ObeliskPairing.SupportApplied.SupportApplied.pauli : (n : Nat) →
  ObeliskPairing.SupportApplied.SupportApplied.LocalAlgebra Nat (ObeliskPairing.SupportApplied.SupportApplied.Op n) :=
fun (n : Nat) =>
  { zero := ObeliskPairing.SupportApplied.SupportApplied.opZero n,
    add := ObeliskPairing.SupportApplied.SupportApplied.opAdd, br := ObeliskPairing.SupportApplied.SupportApplied.opBr,
    SuppIn := ObeliskPairing.SupportApplied.SupportApplied.OpSupp, mono := ⋯, zero_supp := ⋯, add_supp := ⋯,
    br_supp := ⋯, br_disjoint := ⋯ }
-/
#guard_msgs in
#print ObeliskPairing.SupportApplied.SupportApplied.pauli

/--
info: def ObeliskPairing.SupportApplied.SupportApplied.single : (n : Nat) →
  Int → Nat → Nat → ObeliskPairing.SupportApplied.SupportApplied.Op n :=
fun (n : Nat) (c : Int) (x0 z0 : Nat) =>
  { coeff := fun (x z : Nat) => if x = x0 ∧ z = z0 ∧ x0 < 2 ^ n ∧ z0 < 2 ^ n then c else 0, inBox := ⋯ }
-/
#guard_msgs in
#print ObeliskPairing.SupportApplied.SupportApplied.single

/--
info: 'ObeliskPairing.SupportApplied.SupportApplied.single_supp' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.SupportApplied.SupportApplied.single_supp

/--
info: ObeliskPairing.SupportApplied.SupportApplied.single_supp {n : Nat} (c : Int) (x0 z0 : Nat) :
  ObeliskPairing.SupportApplied.SupportApplied.OpSupp (ObeliskPairing.SupportApplied.SupportApplied.single n c x0 z0)
    (ObeliskPairing.SupportApplied.SupportApplied.Acts x0 z0)
-/
#guard_msgs in
#check ObeliskPairing.SupportApplied.SupportApplied.single_supp

/--
info: 'ObeliskPairing.SupportApplied.SupportApplied.opBr_single_coeff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.SupportApplied.SupportApplied.opBr_single_coeff

/--
info: ObeliskPairing.SupportApplied.SupportApplied.opBr_single_coeff {n : Nat} (c : Int) (x0 z0 : Nat)
  (g : ObeliskPairing.SupportApplied.SupportApplied.Op n) (x z : Nat) :
  (ObeliskPairing.SupportApplied.SupportApplied.opBr (ObeliskPairing.SupportApplied.SupportApplied.single n c x0 z0)
          g).coeff
      x z =
    if x0 < 2 ^ n ∧ z0 < 2 ^ n then
      c * g.coeff (x0 ^^^ x) (z0 ^^^ z) * ObeliskPairing.SupportApplied.SupportApplied.kap n x0 z0 (x0 ^^^ x) (z0 ^^^ z)
    else 0
-/
#guard_msgs in
#check ObeliskPairing.SupportApplied.SupportApplied.opBr_single_coeff

/--
info: 'ObeliskPairing.SupportApplied.SupportApplied.br_not_trivial' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.SupportApplied.SupportApplied.br_not_trivial

/--
info: ObeliskPairing.SupportApplied.SupportApplied.br_not_trivial :
  (ObeliskPairing.SupportApplied.SupportApplied.pauli 1).br
      (ObeliskPairing.SupportApplied.SupportApplied.single 1 1 1 0)
      (ObeliskPairing.SupportApplied.SupportApplied.single 1 1 0 1) ≠
    (ObeliskPairing.SupportApplied.SupportApplied.pauli 1).zero
-/
#guard_msgs in
#check ObeliskPairing.SupportApplied.SupportApplied.br_not_trivial

/--
info: 'ObeliskPairing.SupportApplied.SupportApplied.ball_mono' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskPairing.SupportApplied.SupportApplied.ball_mono

/--
info: ObeliskPairing.SupportApplied.SupportApplied.ball_mono {S : Type} (adj : S → S → Prop) (X : S → Prop) {k K : Nat} :
  k ≤ K →
    ∀ (s : S),
      ObeliskPairing.SupportApplied.SupportApplied.ball adj k X s →
        ObeliskPairing.SupportApplied.SupportApplied.ball adj K X s
-/
#guard_msgs in
#check ObeliskPairing.SupportApplied.SupportApplied.ball_mono

/--
info: 'ObeliskPairing.SupportApplied.SupportApplied.cone_spectator' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.SupportApplied.SupportApplied.cone_spectator

/--
info: ObeliskPairing.SupportApplied.SupportApplied.cone_spectator {S O St : Type}
  (A : ObeliskPairing.SupportApplied.SupportApplied.LocalAlgebra S O) (adj : S → S → Prop) (H : List (O × (S → Prop)))
  (hH :
    ∀ (t : O × (S → Prop)),
      t ∈ H → A.SuppIn t.fst t.snd ∧ ObeliskPairing.SupportApplied.SupportApplied.IsLocal adj t.snd)
  (read : St → O → Int) (ψ φ : St) (a : O) (X : S → Prop) (ha : A.SuppIn a X) (K : Nat)
  (hagree : ∀ (b : O), A.SuppIn b (ObeliskPairing.SupportApplied.SupportApplied.ball adj K X) → read ψ b = read φ b)
  (k : Nat) :
  k ≤ K →
    read ψ (ObeliskPairing.SupportApplied.SupportApplied.adPow A H k a) =
      read φ (ObeliskPairing.SupportApplied.SupportApplied.adPow A H k a)
-/
#guard_msgs in
#check ObeliskPairing.SupportApplied.SupportApplied.cone_spectator

/--
info: def ObeliskPairing.SupportApplied.SupportApplied.transcript : {S O St : Type} →
  ObeliskPairing.SupportApplied.SupportApplied.LocalAlgebra S O →
    List (O × (S → Prop)) → (St → O → Int) → St → O → Nat → List Int :=
fun {S O St : Type} (A : ObeliskPairing.SupportApplied.SupportApplied.LocalAlgebra S O) (H : List (O × (S → Prop)))
    (read : St → O → Int) (ψ : St) (a : O) (x : Nat) =>
  Nat.brecOn x (ObeliskPairing.SupportApplied.SupportApplied.transcript._f A H read ψ a)
-/
#guard_msgs in
#print ObeliskPairing.SupportApplied.SupportApplied.transcript

/--
info: 'ObeliskPairing.SupportApplied.SupportApplied.transcript_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.SupportApplied.SupportApplied.transcript_eq

/--
info: ObeliskPairing.SupportApplied.SupportApplied.transcript_eq {S O St : Type}
  (A : ObeliskPairing.SupportApplied.SupportApplied.LocalAlgebra S O) (adj : S → S → Prop) (H : List (O × (S → Prop)))
  (hH :
    ∀ (t : O × (S → Prop)),
      t ∈ H → A.SuppIn t.fst t.snd ∧ ObeliskPairing.SupportApplied.SupportApplied.IsLocal adj t.snd)
  (read : St → O → Int) (ψ φ : St) (a : O) (X : S → Prop) (ha : A.SuppIn a X) (K : Nat)
  (hagree : ∀ (b : O), A.SuppIn b (ObeliskPairing.SupportApplied.SupportApplied.ball adj K X) → read ψ b = read φ b)
  (k : Nat) :
  k ≤ K →
    ObeliskPairing.SupportApplied.SupportApplied.transcript A H read ψ a k =
      ObeliskPairing.SupportApplied.SupportApplied.transcript A H read φ a k
-/
#guard_msgs in
#check ObeliskPairing.SupportApplied.SupportApplied.transcript_eq

/--
info: def ObeliskPairing.SupportApplied.SupportApplied.adj : Nat → Nat → Prop :=
fun (s t : Nat) => s = 0 ∧ t = 3 ∨ s = 3 ∧ t = 0 ∨ s = 1 ∧ t = 2 ∨ s = 2 ∧ t = 1
-/
#guard_msgs in
#print ObeliskPairing.SupportApplied.SupportApplied.adj

/--
info: def ObeliskPairing.SupportApplied.SupportApplied.Lsep : List (Int × Nat × Nat) :=
[(1, 9, 0), (1, 0, 8), (1, 0, 0), (1, 6, 0), (-1, 6, 6), (1, 0, 6), (1, 0, 2)]
-/
#guard_msgs in
#print ObeliskPairing.SupportApplied.SupportApplied.Lsep

/--
info: def ObeliskPairing.SupportApplied.SupportApplied.tm : Int × Nat × Nat →
  ObeliskPairing.SupportApplied.SupportApplied.Op 4 × (Nat → Prop) :=
fun (p : Int × Nat × Nat) =>
  (ObeliskPairing.SupportApplied.SupportApplied.single 4 p.fst p.snd.fst p.snd.snd,
    ObeliskPairing.SupportApplied.SupportApplied.Acts p.snd.fst p.snd.snd)
-/
#guard_msgs in
#print ObeliskPairing.SupportApplied.SupportApplied.tm

/--
info: def ObeliskPairing.SupportApplied.SupportApplied.Hsep : List
  (ObeliskPairing.SupportApplied.SupportApplied.Op 4 × (Nat → Prop)) :=
List.map ObeliskPairing.SupportApplied.SupportApplied.tm ObeliskPairing.SupportApplied.SupportApplied.Lsep
-/
#guard_msgs in
#print ObeliskPairing.SupportApplied.SupportApplied.Hsep

/--
info: 'ObeliskPairing.SupportApplied.SupportApplied.acts_lt' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.SupportApplied.SupportApplied.acts_lt

/--
info: ObeliskPairing.SupportApplied.SupportApplied.acts_lt {x z i : Nat} (hx : x < 16) (hz : z < 16)
  (h : ObeliskPairing.SupportApplied.SupportApplied.Acts x z i) : i < 4
-/
#guard_msgs in
#check ObeliskPairing.SupportApplied.SupportApplied.acts_lt

/--
info: 'ObeliskPairing.SupportApplied.SupportApplied.Lsep_local' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.SupportApplied.SupportApplied.Lsep_local

/--
info: ObeliskPairing.SupportApplied.SupportApplied.Lsep_local (p : Int × Nat × Nat) :
  p ∈ ObeliskPairing.SupportApplied.SupportApplied.Lsep →
    p.snd.fst < 16 ∧
      p.snd.snd < 16 ∧
        ∀ (s t : Fin 4),
          ObeliskPairing.SupportApplied.SupportApplied.Acts p.snd.fst p.snd.snd (↑s : Nat) →
            ObeliskPairing.SupportApplied.SupportApplied.Acts p.snd.fst p.snd.snd (↑t : Nat) →
              (↑s : Nat) = (↑t : Nat) ∨ ObeliskPairing.SupportApplied.SupportApplied.adj (↑s : Nat) (↑t : Nat)
-/
#guard_msgs in
#check ObeliskPairing.SupportApplied.SupportApplied.Lsep_local

/--
info: 'ObeliskPairing.SupportApplied.SupportApplied.Hsep_local' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.SupportApplied.SupportApplied.Hsep_local

/--
info: ObeliskPairing.SupportApplied.SupportApplied.Hsep_local
  (t : ObeliskPairing.SupportApplied.SupportApplied.Op 4 × (Nat → Prop)) :
  t ∈ ObeliskPairing.SupportApplied.SupportApplied.Hsep →
    (ObeliskPairing.SupportApplied.SupportApplied.pauli 4).SuppIn t.fst t.snd ∧
      ObeliskPairing.SupportApplied.SupportApplied.IsLocal ObeliskPairing.SupportApplied.SupportApplied.adj t.snd
-/
#guard_msgs in
#check ObeliskPairing.SupportApplied.SupportApplied.Hsep_local

/--
info: def ObeliskPairing.SupportApplied.SupportApplied.Z0 : ObeliskPairing.SupportApplied.SupportApplied.Op 4 :=
ObeliskPairing.SupportApplied.SupportApplied.single 4 1 0 (2 ^ 0)
-/
#guard_msgs in
#print ObeliskPairing.SupportApplied.SupportApplied.Z0

/--
info: 'ObeliskPairing.SupportApplied.SupportApplied.Z0_supp' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.SupportApplied.SupportApplied.Z0_supp

/--
info: ObeliskPairing.SupportApplied.SupportApplied.Z0_supp :
  ObeliskPairing.SupportApplied.SupportApplied.OpSupp ObeliskPairing.SupportApplied.SupportApplied.Z0 fun (s : Nat) =>
    s = 0
-/
#guard_msgs in
#check ObeliskPairing.SupportApplied.SupportApplied.Z0_supp

/--
info: 'ObeliskPairing.SupportApplied.SupportApplied.ball_03' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.SupportApplied.SupportApplied.ball_03

/--
info: ObeliskPairing.SupportApplied.SupportApplied.ball_03 (k s : Nat) :
  ObeliskPairing.SupportApplied.SupportApplied.ball ObeliskPairing.SupportApplied.SupportApplied.adj k
      (fun (s : Nat) => s = 0) s →
    s = 0 ∨ s = 3
-/
#guard_msgs in
#check ObeliskPairing.SupportApplied.SupportApplied.ball_03

/--
info: 'ObeliskPairing.SupportApplied.SupportApplied.ball_reaches_3' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskPairing.SupportApplied.SupportApplied.ball_reaches_3

/--
info: ObeliskPairing.SupportApplied.SupportApplied.ball_reaches_3 :
  ObeliskPairing.SupportApplied.SupportApplied.ball ObeliskPairing.SupportApplied.SupportApplied.adj 1
    (fun (s : Nat) => s = 0) 3
-/
#guard_msgs in
#check ObeliskPairing.SupportApplied.SupportApplied.ball_reaches_3

/--
info: @[reducible] def ObeliskPairing.SupportApplied.SupportApplied.St : Type :=
List (Int × Nat × Nat)
-/
#guard_msgs in
#print ObeliskPairing.SupportApplied.SupportApplied.St

/--
info: def ObeliskPairing.SupportApplied.SupportApplied.LA : ObeliskPairing.SupportApplied.SupportApplied.St :=
[(1, 0, 0), (-1, 0, 3), (-1, 0, 12), (1, 0, 15), (-1, 3, 0), (1, 3, 3), (1, 3, 12), (-1, 3, 15), (-1, 12, 0),
  (1, 12, 3), (1, 12, 12), (-1, 12, 15), (1, 15, 0), (-1, 15, 3), (-1, 15, 12), (1, 15, 15)]
-/
#guard_msgs in
#print ObeliskPairing.SupportApplied.SupportApplied.LA

/--
info: def ObeliskPairing.SupportApplied.SupportApplied.LB : ObeliskPairing.SupportApplied.SupportApplied.St :=
[(1, 0, 0), (-1, 0, 5), (-1, 0, 10), (1, 0, 15), (-1, 5, 0), (1, 5, 5), (1, 5, 10), (-1, 5, 15), (-1, 10, 0),
  (1, 10, 5), (1, 10, 10), (-1, 10, 15), (1, 15, 0), (-1, 15, 5), (-1, 15, 10), (1, 15, 15)]
-/
#guard_msgs in
#print ObeliskPairing.SupportApplied.SupportApplied.LB

/--
info: def ObeliskPairing.SupportApplied.SupportApplied.LC : ObeliskPairing.SupportApplied.SupportApplied.St :=
[(1, 0, 0), (-1, 0, 6), (-1, 0, 9), (1, 0, 15), (-1, 6, 0), (1, 6, 6), (1, 6, 9), (-1, 6, 15), (-1, 9, 0), (1, 9, 6),
  (1, 9, 9), (-1, 9, 15), (1, 15, 0), (-1, 15, 6), (-1, 15, 9), (1, 15, 15)]
-/
#guard_msgs in
#print ObeliskPairing.SupportApplied.SupportApplied.LC

/--
info: def ObeliskPairing.SupportApplied.SupportApplied.readF : ObeliskPairing.SupportApplied.SupportApplied.St →
  (Nat → Nat → Int) → Int :=
fun (ψ : ObeliskPairing.SupportApplied.SupportApplied.St) (f : Nat → Nat → Int) =>
  4 *
    (List.map
        (fun (t : Int × Nat × Nat) =>
          t.fst *
              ObeliskPairing.SupportApplied.SupportApplied.sgn
                (ObeliskPairing.SupportApplied.SupportApplied.dot 4 t.snd.snd t.snd.fst) *
            f t.snd.fst t.snd.snd)
        ψ).sum
-/
#guard_msgs in
#print ObeliskPairing.SupportApplied.SupportApplied.readF

/--
info: def ObeliskPairing.SupportApplied.SupportApplied.read : ObeliskPairing.SupportApplied.SupportApplied.St →
  ObeliskPairing.SupportApplied.SupportApplied.Op 4 → Int :=
fun (ψ : ObeliskPairing.SupportApplied.SupportApplied.St) (b : ObeliskPairing.SupportApplied.SupportApplied.Op 4) =>
  ObeliskPairing.SupportApplied.SupportApplied.readF ψ b.coeff
-/
#guard_msgs in
#print ObeliskPairing.SupportApplied.SupportApplied.read

/--
info: def ObeliskPairing.SupportApplied.SupportApplied.on03 : Nat → Nat → Bool :=
fun (x z : Nat) => !x.testBit 1 && !x.testBit 2 && !z.testBit 1 && !z.testBit 2
-/
#guard_msgs in
#print ObeliskPairing.SupportApplied.SupportApplied.on03

/--
info: 'ObeliskPairing.SupportApplied.SupportApplied.coeff_zero_off03' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.SupportApplied.SupportApplied.coeff_zero_off03

/--
info: ObeliskPairing.SupportApplied.SupportApplied.coeff_zero_off03 {b : ObeliskPairing.SupportApplied.SupportApplied.Op 4}
  (hb : ObeliskPairing.SupportApplied.SupportApplied.OpSupp b fun (s : Nat) => s = 0 ∨ s = 3) {x z : Nat}
  (hoff : ObeliskPairing.SupportApplied.SupportApplied.on03 x z = false) : b.coeff x z = 0
-/
#guard_msgs in
#check ObeliskPairing.SupportApplied.SupportApplied.coeff_zero_off03

/--
info: 'ObeliskPairing.SupportApplied.SupportApplied.sum_filter' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.SupportApplied.SupportApplied.sum_filter

/--
info: ObeliskPairing.SupportApplied.SupportApplied.sum_filter {α : Type} (l : List α) (p : α → Bool) (f : α → Int)
  (h : ∀ (t : α), t ∈ l → p t = false → f t = 0) : (List.map f l).sum = (List.map f (List.filter p l)).sum
-/
#guard_msgs in
#check ObeliskPairing.SupportApplied.SupportApplied.sum_filter

/--
info: 'ObeliskPairing.SupportApplied.SupportApplied.read_filter' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.SupportApplied.SupportApplied.read_filter

/--
info: ObeliskPairing.SupportApplied.SupportApplied.read_filter {b : ObeliskPairing.SupportApplied.SupportApplied.Op 4}
  (hb : ObeliskPairing.SupportApplied.SupportApplied.OpSupp b fun (s : Nat) => s = 0 ∨ s = 3)
  (ψ : ObeliskPairing.SupportApplied.SupportApplied.St) :
  ObeliskPairing.SupportApplied.SupportApplied.read ψ b =
    ObeliskPairing.SupportApplied.SupportApplied.read
      (List.filter (fun (t : Int × Nat × Nat) => ObeliskPairing.SupportApplied.SupportApplied.on03 t.snd.fst t.snd.snd)
        ψ)
      b
-/
#guard_msgs in
#check ObeliskPairing.SupportApplied.SupportApplied.read_filter

/--
info: 'ObeliskPairing.SupportApplied.SupportApplied.filter_A' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.SupportApplied.SupportApplied.filter_A

/--
info: ObeliskPairing.SupportApplied.SupportApplied.filter_A :
  List.filter (fun (t : Int × Nat × Nat) => ObeliskPairing.SupportApplied.SupportApplied.on03 t.snd.fst t.snd.snd)
      ObeliskPairing.SupportApplied.SupportApplied.LA =
    [(1, 0, 0)]
-/
#guard_msgs in
#check ObeliskPairing.SupportApplied.SupportApplied.filter_A

/--
info: 'ObeliskPairing.SupportApplied.SupportApplied.filter_B' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.SupportApplied.SupportApplied.filter_B

/--
info: ObeliskPairing.SupportApplied.SupportApplied.filter_B :
  List.filter (fun (t : Int × Nat × Nat) => ObeliskPairing.SupportApplied.SupportApplied.on03 t.snd.fst t.snd.snd)
      ObeliskPairing.SupportApplied.SupportApplied.LB =
    [(1, 0, 0)]
-/
#guard_msgs in
#check ObeliskPairing.SupportApplied.SupportApplied.filter_B

/--
info: 'ObeliskPairing.SupportApplied.SupportApplied.filter_C' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.SupportApplied.SupportApplied.filter_C

/--
info: ObeliskPairing.SupportApplied.SupportApplied.filter_C :
  List.filter (fun (t : Int × Nat × Nat) => ObeliskPairing.SupportApplied.SupportApplied.on03 t.snd.fst t.snd.snd)
      ObeliskPairing.SupportApplied.SupportApplied.LC =
    [(1, 0, 0), (-1, 0, 9), (-1, 9, 0), (1, 9, 9)]
-/
#guard_msgs in
#check ObeliskPairing.SupportApplied.SupportApplied.filter_C

/--
info: 'ObeliskPairing.SupportApplied.SupportApplied.agree_AB' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.SupportApplied.SupportApplied.agree_AB

/--
info: ObeliskPairing.SupportApplied.SupportApplied.agree_AB (K : Nat)
  (b : ObeliskPairing.SupportApplied.SupportApplied.Op 4) :
  (ObeliskPairing.SupportApplied.SupportApplied.pauli 4).SuppIn b
      (ObeliskPairing.SupportApplied.SupportApplied.ball ObeliskPairing.SupportApplied.SupportApplied.adj K
        fun (s : Nat) => s = 0) →
    ObeliskPairing.SupportApplied.SupportApplied.read ObeliskPairing.SupportApplied.SupportApplied.LA b =
      ObeliskPairing.SupportApplied.SupportApplied.read ObeliskPairing.SupportApplied.SupportApplied.LB b
-/
#guard_msgs in
#check ObeliskPairing.SupportApplied.SupportApplied.agree_AB

/--
info: 'ObeliskPairing.SupportApplied.SupportApplied.states_differ_off03' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.SupportApplied.SupportApplied.states_differ_off03

/--
info: ObeliskPairing.SupportApplied.SupportApplied.states_differ_off03 :
  ObeliskPairing.SupportApplied.SupportApplied.read ObeliskPairing.SupportApplied.SupportApplied.LA
        (ObeliskPairing.SupportApplied.SupportApplied.single 4 1 0 3) =
      -4 ∧
    ObeliskPairing.SupportApplied.SupportApplied.read ObeliskPairing.SupportApplied.SupportApplied.LB
        (ObeliskPairing.SupportApplied.SupportApplied.single 4 1 0 3) =
      0
-/
#guard_msgs in
#check ObeliskPairing.SupportApplied.SupportApplied.states_differ_off03

/--
info: 'ObeliskPairing.SupportApplied.SupportApplied.Hsep_blind_AB' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.SupportApplied.SupportApplied.Hsep_blind_AB

/--
info: ObeliskPairing.SupportApplied.SupportApplied.Hsep_blind_AB (k : Nat) :
  ObeliskPairing.SupportApplied.SupportApplied.read ObeliskPairing.SupportApplied.SupportApplied.LA
      (ObeliskPairing.SupportApplied.SupportApplied.adPow (ObeliskPairing.SupportApplied.SupportApplied.pauli 4)
        ObeliskPairing.SupportApplied.SupportApplied.Hsep k ObeliskPairing.SupportApplied.SupportApplied.Z0) =
    ObeliskPairing.SupportApplied.SupportApplied.read ObeliskPairing.SupportApplied.SupportApplied.LB
      (ObeliskPairing.SupportApplied.SupportApplied.adPow (ObeliskPairing.SupportApplied.SupportApplied.pauli 4)
        ObeliskPairing.SupportApplied.SupportApplied.Hsep k ObeliskPairing.SupportApplied.SupportApplied.Z0)
-/
#guard_msgs in
#check ObeliskPairing.SupportApplied.SupportApplied.Hsep_blind_AB

/--
info: 'ObeliskPairing.SupportApplied.SupportApplied.Hsep_transcripts_AB' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.SupportApplied.SupportApplied.Hsep_transcripts_AB

/--
info: ObeliskPairing.SupportApplied.SupportApplied.Hsep_transcripts_AB (K : Nat) :
  ObeliskPairing.SupportApplied.SupportApplied.transcript (ObeliskPairing.SupportApplied.SupportApplied.pauli 4)
      ObeliskPairing.SupportApplied.SupportApplied.Hsep ObeliskPairing.SupportApplied.SupportApplied.read
      ObeliskPairing.SupportApplied.SupportApplied.LA ObeliskPairing.SupportApplied.SupportApplied.Z0 K =
    ObeliskPairing.SupportApplied.SupportApplied.transcript (ObeliskPairing.SupportApplied.SupportApplied.pauli 4)
      ObeliskPairing.SupportApplied.SupportApplied.Hsep ObeliskPairing.SupportApplied.SupportApplied.read
      ObeliskPairing.SupportApplied.SupportApplied.LB ObeliskPairing.SupportApplied.SupportApplied.Z0 K
-/
#guard_msgs in
#check ObeliskPairing.SupportApplied.SupportApplied.Hsep_transcripts_AB

/--
info: def ObeliskPairing.SupportApplied.SupportApplied.adF : Nat →
  List (Int × Nat × Nat) → (Nat → Nat → Int) → Nat → Nat → Int :=
fun (n : Nat) (L : List (Int × Nat × Nat)) (a : Nat → Nat → Int) (x z : Nat) =>
  List.foldr
    (fun (p : Int × Nat × Nat) (acc : Int) =>
      (if p.snd.fst < 2 ^ n ∧ p.snd.snd < 2 ^ n then
          p.fst * a (p.snd.fst ^^^ x) (p.snd.snd ^^^ z) *
            ObeliskPairing.SupportApplied.SupportApplied.kap n p.snd.fst p.snd.snd (p.snd.fst ^^^ x) (p.snd.snd ^^^ z)
        else 0) +
        acc)
    0 L
-/
#guard_msgs in
#print ObeliskPairing.SupportApplied.SupportApplied.adF

/--
info: def ObeliskPairing.SupportApplied.SupportApplied.adPowF : Nat →
  List (Int × Nat × Nat) → Nat → (Nat → Nat → Int) → Nat → Nat → Int :=
fun (n : Nat) (L : List (Int × Nat × Nat)) (x : Nat) (x_1 : Nat → Nat → Int) =>
  Nat.brecOn (motive := fun (x : Nat) => (Nat → Nat → Int) → Nat → Nat → Int) x
    (ObeliskPairing.SupportApplied.SupportApplied.adPowF._f n L) x_1
-/
#guard_msgs in
#print ObeliskPairing.SupportApplied.SupportApplied.adPowF

/--
info: 'ObeliskPairing.SupportApplied.SupportApplied.ad_coeff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.SupportApplied.SupportApplied.ad_coeff

/--
info: ObeliskPairing.SupportApplied.SupportApplied.ad_coeff (L : List (Int × Nat × Nat))
  (a : ObeliskPairing.SupportApplied.SupportApplied.Op 4) (x z : Nat) :
  (ObeliskPairing.SupportApplied.SupportApplied.ad (ObeliskPairing.SupportApplied.SupportApplied.pauli 4)
          (List.map ObeliskPairing.SupportApplied.SupportApplied.tm L) a).coeff
      x z =
    ObeliskPairing.SupportApplied.SupportApplied.adF 4 L a.coeff x z
-/
#guard_msgs in
#check ObeliskPairing.SupportApplied.SupportApplied.ad_coeff

/--
info: 'ObeliskPairing.SupportApplied.SupportApplied.adPow_coeff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.SupportApplied.SupportApplied.adPow_coeff

/--
info: ObeliskPairing.SupportApplied.SupportApplied.adPow_coeff (L : List (Int × Nat × Nat)) (k : Nat)
  (a : ObeliskPairing.SupportApplied.SupportApplied.Op 4) :
  (ObeliskPairing.SupportApplied.SupportApplied.adPow (ObeliskPairing.SupportApplied.SupportApplied.pauli 4)
        (List.map ObeliskPairing.SupportApplied.SupportApplied.tm L) k a).coeff =
    ObeliskPairing.SupportApplied.SupportApplied.adPowF 4 L k a.coeff
-/
#guard_msgs in
#check ObeliskPairing.SupportApplied.SupportApplied.adPow_coeff

/--
info: 'ObeliskPairing.SupportApplied.SupportApplied.Hsep_sees_C' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.SupportApplied.SupportApplied.Hsep_sees_C

/--
info: ObeliskPairing.SupportApplied.SupportApplied.Hsep_sees_C :
  ObeliskPairing.SupportApplied.SupportApplied.read ObeliskPairing.SupportApplied.SupportApplied.LA
        (ObeliskPairing.SupportApplied.SupportApplied.adPow (ObeliskPairing.SupportApplied.SupportApplied.pauli 4)
          ObeliskPairing.SupportApplied.SupportApplied.Hsep 2 ObeliskPairing.SupportApplied.SupportApplied.Z0) =
      0 ∧
    ObeliskPairing.SupportApplied.SupportApplied.read ObeliskPairing.SupportApplied.SupportApplied.LC
        (ObeliskPairing.SupportApplied.SupportApplied.adPow (ObeliskPairing.SupportApplied.SupportApplied.pauli 4)
          ObeliskPairing.SupportApplied.SupportApplied.Hsep 2 ObeliskPairing.SupportApplied.SupportApplied.Z0) =
      -16
-/
#guard_msgs in
#check ObeliskPairing.SupportApplied.SupportApplied.Hsep_sees_C

/-! ## Obelisk.Readings.Pairing.SupportApplied — `Obelisk/Readings/Pairing/SupportApplied.lean` -/

/--
info: structure ObeliskPairing.SupportApplied.SupportApplied.LocalAlgebra (S Op : Type) : Type
number of parameters: 2
fields:
  ObeliskPairing.SupportApplied.SupportApplied.LocalAlgebra.zero : Op
  ObeliskPairing.SupportApplied.SupportApplied.LocalAlgebra.add : Op → Op → Op
  ObeliskPairing.SupportApplied.SupportApplied.LocalAlgebra.br : Op → Op → Op
  ObeliskPairing.SupportApplied.SupportApplied.LocalAlgebra.SuppIn : Op → (S → Prop) → Prop
  ObeliskPairing.SupportApplied.SupportApplied.LocalAlgebra.mono : ∀ {a : Op} {X Y : S → Prop},
      self.SuppIn a X → (∀ (s : S), X s → Y s) → self.SuppIn a Y
  ObeliskPairing.SupportApplied.SupportApplied.LocalAlgebra.zero_supp : ∀ (X : S → Prop), self.SuppIn self.zero X
  ObeliskPairing.SupportApplied.SupportApplied.LocalAlgebra.add_supp : ∀ {a b : Op} {X : S → Prop},
      self.SuppIn a X → self.SuppIn b X → self.SuppIn (self.add a b) X
  ObeliskPairing.SupportApplied.SupportApplied.LocalAlgebra.br_supp : ∀ {a b : Op} {X Y : S → Prop},
      self.SuppIn a X → self.SuppIn b Y → self.SuppIn (self.br a b) fun (s : S) => X s ∨ Y s
  ObeliskPairing.SupportApplied.SupportApplied.LocalAlgebra.br_disjoint : ∀ {a b : Op} {X Y : S → Prop},
      self.SuppIn a X → self.SuppIn b Y → (∀ (s : S), ¬(X s ∧ Y s)) → self.br a b = self.zero
constructor:
  ObeliskPairing.SupportApplied.SupportApplied.LocalAlgebra.mk {S Op : Type} (zero : Op) (add br : Op → Op → Op)
    (SuppIn : Op → (S → Prop) → Prop)
    (mono : ∀ {a : Op} {X Y : S → Prop}, SuppIn a X → (∀ (s : S), X s → Y s) → SuppIn a Y)
    (zero_supp : ∀ (X : S → Prop), SuppIn zero X)
    (add_supp : ∀ {a b : Op} {X : S → Prop}, SuppIn a X → SuppIn b X → SuppIn (add a b) X)
    (br_supp : ∀ {a b : Op} {X Y : S → Prop}, SuppIn a X → SuppIn b Y → SuppIn (br a b) fun (s : S) => X s ∨ Y s)
    (br_disjoint : ∀ {a b : Op} {X Y : S → Prop}, SuppIn a X → SuppIn b Y → (∀ (s : S), ¬(X s ∧ Y s)) → br a b = zero) :
    ObeliskPairing.SupportApplied.SupportApplied.LocalAlgebra S Op
-/
#guard_msgs in
#print ObeliskPairing.SupportApplied.SupportApplied.LocalAlgebra

/--
info: structure ObeliskPairing.SupportApplied.SupportApplied.Op (n : Nat) : Type
number of parameters: 1
fields:
  ObeliskPairing.SupportApplied.SupportApplied.Op.coeff : Nat → Nat → Int
  ObeliskPairing.SupportApplied.SupportApplied.Op.inBox : ∀ (x z : Nat), self.coeff x z ≠ 0 → x < 2 ^ n ∧ z < 2 ^ n
constructor:
  ObeliskPairing.SupportApplied.SupportApplied.Op.mk {n : Nat} (coeff : Nat → Nat → Int)
    (inBox : ∀ (x z : Nat), coeff x z ≠ 0 → x < 2 ^ n ∧ z < 2 ^ n) : ObeliskPairing.SupportApplied.SupportApplied.Op n
-/
#guard_msgs in
#print ObeliskPairing.SupportApplied.SupportApplied.Op
