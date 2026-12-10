import Obelisk.Readings.Pairing.Majorana

/-! # Guard entries for `Obelisk.Readings.Pairing.Majorana`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## `Obelisk/Readings/Pairing/Majorana.lean` -/

/--
info: def ObeliskPairing.Majorana.Majorana.nbhd : {S : Type} → (S → S → Prop) → (S → Prop) → S → Prop :=
fun {S : Type} (adj : S → S → Prop) (X : S → Prop) (s : S) => X s ∨ ∃ (t : S), X t ∧ adj t s
-/
#guard_msgs in
#print ObeliskPairing.Majorana.Majorana.nbhd

/--
info: def ObeliskPairing.Majorana.Majorana.ball : {S : Type} → (S → S → Prop) → Nat → (S → Prop) → S → Prop :=
fun {S : Type} (adj : S → S → Prop) (x : Nat) (x_1 : S → Prop) =>
  Nat.brecOn (motive := fun (x : Nat) => (S → Prop) → S → Prop) x (ObeliskPairing.Majorana.Majorana.ball._f adj) x_1
-/
#guard_msgs in
#print ObeliskPairing.Majorana.Majorana.ball

/--
info: def ObeliskPairing.Majorana.Majorana.IsLocal : {S : Type} → (S → S → Prop) → (S → Prop) → Prop :=
fun {S : Type} (adj : S → S → Prop) (T : S → Prop) => ∀ (s t : S), T s → T t → s = t ∨ adj s t
-/
#guard_msgs in
#print ObeliskPairing.Majorana.Majorana.IsLocal

/--
info: def ObeliskPairing.Majorana.Majorana.ad : {S Op : Type} →
  ObeliskPairing.Majorana.Majorana.LocalAlgebra S Op → List (Op × (S → Prop)) → Op → Op :=
fun {S Op : Type} (A : ObeliskPairing.Majorana.Majorana.LocalAlgebra S Op) (H : List (Op × (S → Prop))) (a : Op) =>
  List.foldr (fun (t : Op × (S → Prop)) (acc : Op) => A.add (A.br t.fst a) acc) A.zero H
-/
#guard_msgs in
#print ObeliskPairing.Majorana.Majorana.ad

/--
info: def ObeliskPairing.Majorana.Majorana.adPow : {S Op : Type} →
  ObeliskPairing.Majorana.Majorana.LocalAlgebra S Op → List (Op × (S → Prop)) → Nat → Op → Op :=
fun {S Op : Type} (A : ObeliskPairing.Majorana.Majorana.LocalAlgebra S Op) (H : List (Op × (S → Prop))) (x : Nat)
    (x_1 : Op) =>
  Nat.brecOn (motive := fun (x : Nat) => Op → Op) x (ObeliskPairing.Majorana.Majorana.adPow._f A H) x_1
-/
#guard_msgs in
#print ObeliskPairing.Majorana.Majorana.adPow

/--
info: 'ObeliskPairing.Majorana.Majorana.ad_supp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Majorana.Majorana.ad_supp

/--
info: ObeliskPairing.Majorana.Majorana.ad_supp {S Op : Type} (A : ObeliskPairing.Majorana.Majorana.LocalAlgebra S Op)
  (adj : S → S → Prop) (H : List (Op × (S → Prop)))
  (hH : ∀ (t : Op × (S → Prop)), t ∈ H → A.SuppIn t.fst t.snd ∧ ObeliskPairing.Majorana.Majorana.IsLocal adj t.snd)
  (a : Op) (X : S → Prop) (ha : A.SuppIn a X) :
  A.SuppIn (ObeliskPairing.Majorana.Majorana.ad A H a) (ObeliskPairing.Majorana.Majorana.nbhd adj X)
-/
#guard_msgs in
#check ObeliskPairing.Majorana.Majorana.ad_supp

/--
info: 'ObeliskPairing.Majorana.Majorana.adPow_supp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Majorana.Majorana.adPow_supp

/--
info: ObeliskPairing.Majorana.Majorana.adPow_supp {S Op : Type} (A : ObeliskPairing.Majorana.Majorana.LocalAlgebra S Op)
  (adj : S → S → Prop) (H : List (Op × (S → Prop)))
  (hH : ∀ (t : Op × (S → Prop)), t ∈ H → A.SuppIn t.fst t.snd ∧ ObeliskPairing.Majorana.Majorana.IsLocal adj t.snd)
  (a : Op) (X : S → Prop) (ha : A.SuppIn a X) (k : Nat) :
  A.SuppIn (ObeliskPairing.Majorana.Majorana.adPow A H k a) (ObeliskPairing.Majorana.Majorana.ball adj k X)
-/
#guard_msgs in
#check ObeliskPairing.Majorana.Majorana.adPow_supp

/--
info: 'ObeliskPairing.Majorana.Majorana.outside_cone_commutes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Majorana.Majorana.outside_cone_commutes

/--
info: ObeliskPairing.Majorana.Majorana.outside_cone_commutes {S Op : Type}
  (A : ObeliskPairing.Majorana.Majorana.LocalAlgebra S Op) (adj : S → S → Prop) (H : List (Op × (S → Prop)))
  (hH : ∀ (t : Op × (S → Prop)), t ∈ H → A.SuppIn t.fst t.snd ∧ ObeliskPairing.Majorana.Majorana.IsLocal adj t.snd)
  (a b : Op) (X Y : S → Prop) (ha : A.SuppIn a X) (hb : A.SuppIn b Y) (k : Nat)
  (hfar : ∀ (s : S), ¬(ObeliskPairing.Majorana.Majorana.ball adj k X s ∧ Y s)) :
  A.br (ObeliskPairing.Majorana.Majorana.adPow A H k a) b = A.zero
-/
#guard_msgs in
#check ObeliskPairing.Majorana.Majorana.outside_cone_commutes

/--
info: 'ObeliskPairing.Majorana.Majorana.ball_mono' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskPairing.Majorana.Majorana.ball_mono

/--
info: ObeliskPairing.Majorana.Majorana.ball_mono {S : Type} (adj : S → S → Prop) (X : S → Prop) {k K : Nat} :
  k ≤ K → ∀ (s : S), ObeliskPairing.Majorana.Majorana.ball adj k X s → ObeliskPairing.Majorana.Majorana.ball adj K X s
-/
#guard_msgs in
#check ObeliskPairing.Majorana.Majorana.ball_mono

/--
info: 'ObeliskPairing.Majorana.Majorana.cone_spectator' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Majorana.Majorana.cone_spectator

/--
info: ObeliskPairing.Majorana.Majorana.cone_spectator {S Op St : Type}
  (A : ObeliskPairing.Majorana.Majorana.LocalAlgebra S Op) (adj : S → S → Prop) (H : List (Op × (S → Prop)))
  (hH : ∀ (t : Op × (S → Prop)), t ∈ H → A.SuppIn t.fst t.snd ∧ ObeliskPairing.Majorana.Majorana.IsLocal adj t.snd)
  (read : St → Op → Int) (ψ φ : St) (a : Op) (X : S → Prop) (ha : A.SuppIn a X) (K : Nat)
  (hagree : ∀ (b : Op), A.SuppIn b (ObeliskPairing.Majorana.Majorana.ball adj K X) → read ψ b = read φ b) (k : Nat) :
  k ≤ K →
    read ψ (ObeliskPairing.Majorana.Majorana.adPow A H k a) = read φ (ObeliskPairing.Majorana.Majorana.adPow A H k a)
-/
#guard_msgs in
#check ObeliskPairing.Majorana.Majorana.cone_spectator

/--
info: def ObeliskPairing.Majorana.Majorana.transcript : {S Op St : Type} →
  ObeliskPairing.Majorana.Majorana.LocalAlgebra S Op →
    List (Op × (S → Prop)) → (St → Op → Int) → St → Op → Nat → List Int :=
fun {S Op St : Type} (A : ObeliskPairing.Majorana.Majorana.LocalAlgebra S Op) (H : List (Op × (S → Prop)))
    (read : St → Op → Int) (ψ : St) (a : Op) (x : Nat) =>
  Nat.brecOn x (ObeliskPairing.Majorana.Majorana.transcript._f A H read ψ a)
-/
#guard_msgs in
#print ObeliskPairing.Majorana.Majorana.transcript

/--
info: 'ObeliskPairing.Majorana.Majorana.transcript_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Majorana.Majorana.transcript_eq

/--
info: ObeliskPairing.Majorana.Majorana.transcript_eq {S Op St : Type} (A : ObeliskPairing.Majorana.Majorana.LocalAlgebra S Op)
  (adj : S → S → Prop) (H : List (Op × (S → Prop)))
  (hH : ∀ (t : Op × (S → Prop)), t ∈ H → A.SuppIn t.fst t.snd ∧ ObeliskPairing.Majorana.Majorana.IsLocal adj t.snd)
  (read : St → Op → Int) (ψ φ : St) (a : Op) (X : S → Prop) (ha : A.SuppIn a X) (K : Nat)
  (hagree : ∀ (b : Op), A.SuppIn b (ObeliskPairing.Majorana.Majorana.ball adj K X) → read ψ b = read φ b) (k : Nat) :
  k ≤ K →
    ObeliskPairing.Majorana.Majorana.transcript A H read ψ a k =
      ObeliskPairing.Majorana.Majorana.transcript A H read φ a k
-/
#guard_msgs in
#check ObeliskPairing.Majorana.Majorana.transcript_eq

/--
info: def ObeliskPairing.Majorana.Majorana.sumRange : Nat → (Nat → Int) → Int :=
fun (x : Nat) (x_1 : Nat → Int) =>
  Nat.brecOn (motive := fun (x : Nat) => (Nat → Int) → Int) x ObeliskPairing.Majorana.Majorana.sumRange._f x_1
-/
#guard_msgs in
#print ObeliskPairing.Majorana.Majorana.sumRange

/--
info: 'ObeliskPairing.Majorana.Majorana.sumRange_eq_zero' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Majorana.Majorana.sumRange_eq_zero

/--
info: ObeliskPairing.Majorana.Majorana.sumRange_eq_zero {N : Nat} {F : Nat → Int} (h : ∀ (k : Nat), k < N → F k = 0) :
  ObeliskPairing.Majorana.Majorana.sumRange N F = 0
-/
#guard_msgs in
#check ObeliskPairing.Majorana.Majorana.sumRange_eq_zero

/--
info: 'ObeliskPairing.Majorana.Majorana.exists_ne_zero_of_sumRange' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Majorana.Majorana.exists_ne_zero_of_sumRange

/--
info: ObeliskPairing.Majorana.Majorana.exists_ne_zero_of_sumRange {N : Nat} {F : Nat → Int}
  (h : ObeliskPairing.Majorana.Majorana.sumRange N F ≠ 0) : ∃ (k : Nat), k < N ∧ F k ≠ 0
-/
#guard_msgs in
#check ObeliskPairing.Majorana.Majorana.exists_ne_zero_of_sumRange

/--
info: 'ObeliskPairing.Majorana.Majorana.sumRange_single' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Majorana.Majorana.sumRange_single

/--
info: ObeliskPairing.Majorana.Majorana.sumRange_single {N : Nat} (k0 : Nat) {F : Nat → Int}
  (h : ∀ (k : Nat), k ≠ k0 → F k = 0) : ObeliskPairing.Majorana.Majorana.sumRange N F = if k0 < N then F k0 else 0
-/
#guard_msgs in
#check ObeliskPairing.Majorana.Majorana.sumRange_single

/--
info: 'ObeliskPairing.Majorana.Majorana.ne_zero_of_mul3' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Majorana.Majorana.ne_zero_of_mul3

/--
info: ObeliskPairing.Majorana.Majorana.ne_zero_of_mul3 {a b c : Int} (h : a * b * c ≠ 0) : a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0
-/
#guard_msgs in
#check ObeliskPairing.Majorana.Majorana.ne_zero_of_mul3

/--
info: 'ObeliskPairing.Majorana.Majorana.xor_xor_cancel' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Majorana.Majorana.xor_xor_cancel

/--
info: ObeliskPairing.Majorana.Majorana.xor_xor_cancel (a b : Nat) : a ^^^ (a ^^^ b) = b
-/
#guard_msgs in
#check ObeliskPairing.Majorana.Majorana.xor_xor_cancel

/--
info: def ObeliskPairing.Majorana.Majorana.par : Nat → Nat → Bool :=
fun (x x_1 : Nat) => Nat.brecOn (motive := fun (x : Nat) => Nat → Bool) x ObeliskPairing.Majorana.Majorana.par._f x_1
-/
#guard_msgs in
#print ObeliskPairing.Majorana.Majorana.par

/--
info: def ObeliskPairing.Majorana.Majorana.cross : Nat → Nat → Nat → Bool :=
fun (x x_1 x_2 : Nat) =>
  Nat.brecOn (motive := fun (x : Nat) => Nat → Nat → Bool) x ObeliskPairing.Majorana.Majorana.cross._f x_1 x_2
-/
#guard_msgs in
#print ObeliskPairing.Majorana.Majorana.cross

/--
info: def ObeliskPairing.Majorana.Majorana.dot : Nat → Nat → Nat → Bool :=
fun (x x_1 x_2 : Nat) =>
  Nat.brecOn (motive := fun (x : Nat) => Nat → Nat → Bool) x ObeliskPairing.Majorana.Majorana.dot._f x_1 x_2
-/
#guard_msgs in
#print ObeliskPairing.Majorana.Majorana.dot

/--
info: def ObeliskPairing.Majorana.Majorana.sgn : Bool → Int :=
fun (b : Bool) => if b = true then -1 else 1
-/
#guard_msgs in
#print ObeliskPairing.Majorana.Majorana.sgn

/--
info: def ObeliskPairing.Majorana.Majorana.kap : Nat → Nat → Nat → Int :=
fun (n a b : Nat) =>
  ObeliskPairing.Majorana.Majorana.sgn (ObeliskPairing.Majorana.Majorana.cross n a b) -
    ObeliskPairing.Majorana.Majorana.sgn (ObeliskPairing.Majorana.Majorana.cross n b a)
-/
#guard_msgs in
#print ObeliskPairing.Majorana.Majorana.kap

/--
info: 'ObeliskPairing.Majorana.Majorana.par_xor' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Majorana.Majorana.par_xor

/--
info: ObeliskPairing.Majorana.Majorana.par_xor (a b n : Nat) :
  ObeliskPairing.Majorana.Majorana.par n (a ^^^ b) =
    (ObeliskPairing.Majorana.Majorana.par n a ^^ ObeliskPairing.Majorana.Majorana.par n b)
-/
#guard_msgs in
#check ObeliskPairing.Majorana.Majorana.par_xor

/--
info: 'ObeliskPairing.Majorana.Majorana.cross_xor_left' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Majorana.Majorana.cross_xor_left

/--
info: ObeliskPairing.Majorana.Majorana.cross_xor_left (a b c n : Nat) :
  ObeliskPairing.Majorana.Majorana.cross n (a ^^^ b) c =
    (ObeliskPairing.Majorana.Majorana.cross n a c ^^ ObeliskPairing.Majorana.Majorana.cross n b c)
-/
#guard_msgs in
#check ObeliskPairing.Majorana.Majorana.cross_xor_left

/--
info: 'ObeliskPairing.Majorana.Majorana.cross_xor_right' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Majorana.Majorana.cross_xor_right

/--
info: ObeliskPairing.Majorana.Majorana.cross_xor_right (a b c n : Nat) :
  ObeliskPairing.Majorana.Majorana.cross n a (b ^^^ c) =
    (ObeliskPairing.Majorana.Majorana.cross n a b ^^ ObeliskPairing.Majorana.Majorana.cross n a c)
-/
#guard_msgs in
#check ObeliskPairing.Majorana.Majorana.cross_xor_right

/--
info: 'ObeliskPairing.Majorana.Majorana.assoc_sign' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Majorana.Majorana.assoc_sign

/--
info: ObeliskPairing.Majorana.Majorana.assoc_sign (n a b c : Nat) :
  (ObeliskPairing.Majorana.Majorana.cross n a b ^^ ObeliskPairing.Majorana.Majorana.cross n (a ^^^ b) c) =
    (ObeliskPairing.Majorana.Majorana.cross n b c ^^ ObeliskPairing.Majorana.Majorana.cross n a (b ^^^ c))
-/
#guard_msgs in
#check ObeliskPairing.Majorana.Majorana.assoc_sign

/--
info: 'ObeliskPairing.Majorana.Majorana.cross_swap' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Majorana.Majorana.cross_swap

/--
info: ObeliskPairing.Majorana.Majorana.cross_swap (a b n : Nat) :
  (ObeliskPairing.Majorana.Majorana.cross n a b ^^ ObeliskPairing.Majorana.Majorana.cross n b a ^^
      ObeliskPairing.Majorana.Majorana.dot n a b) =
    (ObeliskPairing.Majorana.Majorana.par n a && ObeliskPairing.Majorana.Majorana.par n b)
-/
#guard_msgs in
#check ObeliskPairing.Majorana.Majorana.cross_swap

/--
info: 'ObeliskPairing.Majorana.Majorana.dot_eq_false' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Majorana.Majorana.dot_eq_false

/--
info: ObeliskPairing.Majorana.Majorana.dot_eq_false {a b : Nat} (h : ∀ (i : Nat), (a.testBit i && b.testBit i) = false)
  (n : Nat) : ObeliskPairing.Majorana.Majorana.dot n a b = false
-/
#guard_msgs in
#check ObeliskPairing.Majorana.Majorana.dot_eq_false

/--
info: 'ObeliskPairing.Majorana.Majorana.kap_eq_zero' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Majorana.Majorana.kap_eq_zero

/--
info: ObeliskPairing.Majorana.Majorana.kap_eq_zero {n a b : Nat} (hd : ObeliskPairing.Majorana.Majorana.dot n a b = false)
  (he : ObeliskPairing.Majorana.Majorana.par n a = false ∨ ObeliskPairing.Majorana.Majorana.par n b = false) :
  ObeliskPairing.Majorana.Majorana.kap n a b = 0
-/
#guard_msgs in
#check ObeliskPairing.Majorana.Majorana.kap_eq_zero

/--
info: 'ObeliskPairing.Majorana.Majorana.kap_ne_zero_of_odd' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Majorana.Majorana.kap_ne_zero_of_odd

/--
info: ObeliskPairing.Majorana.Majorana.kap_ne_zero_of_odd {n a b : Nat}
  (hd : ObeliskPairing.Majorana.Majorana.dot n a b = false) (ha : ObeliskPairing.Majorana.Majorana.par n a = true)
  (hb : ObeliskPairing.Majorana.Majorana.par n b = true) : ObeliskPairing.Majorana.Majorana.kap n a b ≠ 0
-/
#guard_msgs in
#check ObeliskPairing.Majorana.Majorana.kap_ne_zero_of_odd

/--
info: 'ObeliskPairing.Majorana.Majorana.generators_square' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Majorana.Majorana.generators_square

/--
info: ObeliskPairing.Majorana.Majorana.generators_square (i : Fin 6) :
  ObeliskPairing.Majorana.Majorana.cross 6 (2 ^ (↑i : Nat)) (2 ^ (↑i : Nat)) = false
-/
#guard_msgs in
#check ObeliskPairing.Majorana.Majorana.generators_square

/--
info: 'ObeliskPairing.Majorana.Majorana.generators_anticommute' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Majorana.Majorana.generators_anticommute

/--
info: ObeliskPairing.Majorana.Majorana.generators_anticommute (i j : Fin 6) :
  i ≠ j →
    (ObeliskPairing.Majorana.Majorana.cross 6 (2 ^ (↑i : Nat)) (2 ^ (↑j : Nat)) ^^
        ObeliskPairing.Majorana.Majorana.cross 6 (2 ^ (↑j : Nat)) (2 ^ (↑i : Nat))) =
      true
-/
#guard_msgs in
#check ObeliskPairing.Majorana.Majorana.generators_anticommute

/--
info: 'ObeliskPairing.Majorana.Majorana.Op.ext'' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Majorana.Majorana.Op.ext'

/--
info: ObeliskPairing.Majorana.Majorana.Op.ext' {n : Nat} {f g : ObeliskPairing.Majorana.Majorana.Op n}
  (h : ∀ (m : Nat), f.coeff m = g.coeff m) : f = g
-/
#guard_msgs in
#check ObeliskPairing.Majorana.Majorana.Op.ext'

/--
info: def ObeliskPairing.Majorana.Majorana.opZero : (n : Nat) → ObeliskPairing.Majorana.Majorana.Op n :=
fun (n : Nat) => { coeff := fun (x : Nat) => 0, inBox := ⋯, even := ⋯ }
-/
#guard_msgs in
#print ObeliskPairing.Majorana.Majorana.opZero

/--
info: def ObeliskPairing.Majorana.Majorana.opAdd : {n : Nat} →
  ObeliskPairing.Majorana.Majorana.Op n →
    ObeliskPairing.Majorana.Majorana.Op n → ObeliskPairing.Majorana.Majorana.Op n :=
fun {n : Nat} (f g : ObeliskPairing.Majorana.Majorana.Op n) =>
  { coeff := fun (m : Nat) => f.coeff m + g.coeff m, inBox := ⋯, even := ⋯ }
-/
#guard_msgs in
#print ObeliskPairing.Majorana.Majorana.opAdd

/--
info: def ObeliskPairing.Majorana.Majorana.brTerm : Nat → (Nat → Int) → (Nat → Int) → Nat → Nat → Int :=
fun (n : Nat) (f g : Nat → Int) (m m1 : Nat) =>
  f m1 * g (m1 ^^^ m) * ObeliskPairing.Majorana.Majorana.kap n m1 (m1 ^^^ m)
-/
#guard_msgs in
#print ObeliskPairing.Majorana.Majorana.brTerm

/--
info: def ObeliskPairing.Majorana.Majorana.opBr : {n : Nat} →
  ObeliskPairing.Majorana.Majorana.Op n →
    ObeliskPairing.Majorana.Majorana.Op n → ObeliskPairing.Majorana.Majorana.Op n :=
fun {n : Nat} (f g : ObeliskPairing.Majorana.Majorana.Op n) =>
  {
    coeff := fun (m : Nat) =>
      ObeliskPairing.Majorana.Majorana.sumRange (2 ^ n) (ObeliskPairing.Majorana.Majorana.brTerm n f.coeff g.coeff m),
    inBox := ⋯, even := ⋯ }
-/
#guard_msgs in
#print ObeliskPairing.Majorana.Majorana.opBr

/--
info: def ObeliskPairing.Majorana.Majorana.OpSupp : {n : Nat} → ObeliskPairing.Majorana.Majorana.Op n → (Nat → Prop) → Prop :=
fun {n : Nat} (f : ObeliskPairing.Majorana.Majorana.Op n) (X : Nat → Prop) =>
  ∀ (m : Nat), f.coeff m ≠ 0 → ∀ (i : Nat), m.testBit i = true → X i
-/
#guard_msgs in
#print ObeliskPairing.Majorana.Majorana.OpSupp

/--
info: 'ObeliskPairing.Majorana.Majorana.bit_split' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Majorana.Majorana.bit_split

/--
info: ObeliskPairing.Majorana.Majorana.bit_split (m m1 i : Nat) (hi : m.testBit i = true) :
  m1.testBit i = true ∨ (m1 ^^^ m).testBit i = true
-/
#guard_msgs in
#check ObeliskPairing.Majorana.Majorana.bit_split

/--
info: 'ObeliskPairing.Majorana.Majorana.opAdd_supp' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Majorana.Majorana.opAdd_supp

/--
info: ObeliskPairing.Majorana.Majorana.opAdd_supp {n : Nat} {f g : ObeliskPairing.Majorana.Majorana.Op n} {X : Nat → Prop}
  (hf : ObeliskPairing.Majorana.Majorana.OpSupp f X) (hg : ObeliskPairing.Majorana.Majorana.OpSupp g X) :
  ObeliskPairing.Majorana.Majorana.OpSupp (ObeliskPairing.Majorana.Majorana.opAdd f g) X
-/
#guard_msgs in
#check ObeliskPairing.Majorana.Majorana.opAdd_supp

/--
info: 'ObeliskPairing.Majorana.Majorana.opBr_supp' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Majorana.Majorana.opBr_supp

/--
info: ObeliskPairing.Majorana.Majorana.opBr_supp {n : Nat} {f g : ObeliskPairing.Majorana.Majorana.Op n} {X Y : Nat → Prop}
  (hf : ObeliskPairing.Majorana.Majorana.OpSupp f X) (hg : ObeliskPairing.Majorana.Majorana.OpSupp g Y) :
  ObeliskPairing.Majorana.Majorana.OpSupp (ObeliskPairing.Majorana.Majorana.opBr f g) fun (s : Nat) => X s ∨ Y s
-/
#guard_msgs in
#check ObeliskPairing.Majorana.Majorana.opBr_supp

/--
info: 'ObeliskPairing.Majorana.Majorana.dot_false_of_disjoint' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Majorana.Majorana.dot_false_of_disjoint

/--
info: ObeliskPairing.Majorana.Majorana.dot_false_of_disjoint {a b : Nat} {X Y : Nat → Prop}
  (ha : ∀ (i : Nat), a.testBit i = true → X i) (hb : ∀ (i : Nat), b.testBit i = true → Y i)
  (hXY : ∀ (s : Nat), ¬(X s ∧ Y s)) (n : Nat) : ObeliskPairing.Majorana.Majorana.dot n a b = false
-/
#guard_msgs in
#check ObeliskPairing.Majorana.Majorana.dot_false_of_disjoint

/--
info: 'ObeliskPairing.Majorana.Majorana.opBr_disjoint' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Majorana.Majorana.opBr_disjoint

/--
info: ObeliskPairing.Majorana.Majorana.opBr_disjoint {n : Nat} {f g : ObeliskPairing.Majorana.Majorana.Op n}
  {X Y : Nat → Prop} (hf : ObeliskPairing.Majorana.Majorana.OpSupp f X)
  (hg : ObeliskPairing.Majorana.Majorana.OpSupp g Y) (hXY : ∀ (s : Nat), ¬(X s ∧ Y s)) :
  ObeliskPairing.Majorana.Majorana.opBr f g = ObeliskPairing.Majorana.Majorana.opZero n
-/
#guard_msgs in
#check ObeliskPairing.Majorana.Majorana.opBr_disjoint

/--
info: def ObeliskPairing.Majorana.Majorana.maj : (n : Nat) →
  ObeliskPairing.Majorana.Majorana.LocalAlgebra Nat (ObeliskPairing.Majorana.Majorana.Op n) :=
fun (n : Nat) =>
  { zero := ObeliskPairing.Majorana.Majorana.opZero n, add := ObeliskPairing.Majorana.Majorana.opAdd,
    br := ObeliskPairing.Majorana.Majorana.opBr, SuppIn := ObeliskPairing.Majorana.Majorana.OpSupp, mono := ⋯,
    zero_supp := ⋯, add_supp := ⋯, br_supp := ⋯, br_disjoint := ⋯ }
-/
#guard_msgs in
#print ObeliskPairing.Majorana.Majorana.maj

/--
info: def ObeliskPairing.Majorana.Majorana.single : (n : Nat) → Int → Nat → ObeliskPairing.Majorana.Majorana.Op n :=
fun (n : Nat) (c : Int) (m0 : Nat) =>
  { coeff := fun (m : Nat) => if m = m0 ∧ m0 < 2 ^ n ∧ ObeliskPairing.Majorana.Majorana.par n m0 = false then c else 0,
    inBox := ⋯, even := ⋯ }
-/
#guard_msgs in
#print ObeliskPairing.Majorana.Majorana.single

/--
info: 'ObeliskPairing.Majorana.Majorana.single_supp' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Majorana.Majorana.single_supp

/--
info: ObeliskPairing.Majorana.Majorana.single_supp {n : Nat} (c : Int) (m0 : Nat) :
  ObeliskPairing.Majorana.Majorana.OpSupp (ObeliskPairing.Majorana.Majorana.single n c m0) fun (i : Nat) =>
    m0.testBit i = true
-/
#guard_msgs in
#check ObeliskPairing.Majorana.Majorana.single_supp

/--
info: 'ObeliskPairing.Majorana.Majorana.opBr_single_coeff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Majorana.Majorana.opBr_single_coeff

/--
info: ObeliskPairing.Majorana.Majorana.opBr_single_coeff {n : Nat} (c : Int) (m0 : Nat)
  (g : ObeliskPairing.Majorana.Majorana.Op n) (m : Nat) :
  (ObeliskPairing.Majorana.Majorana.opBr (ObeliskPairing.Majorana.Majorana.single n c m0) g).coeff m =
    if m0 < 2 ^ n ∧ ObeliskPairing.Majorana.Majorana.par n m0 = false then
      c * g.coeff (m0 ^^^ m) * ObeliskPairing.Majorana.Majorana.kap n m0 (m0 ^^^ m)
    else 0
-/
#guard_msgs in
#check ObeliskPairing.Majorana.Majorana.opBr_single_coeff

/--
info: 'ObeliskPairing.Majorana.Majorana.br_not_trivial' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Majorana.Majorana.br_not_trivial

/--
info: ObeliskPairing.Majorana.Majorana.br_not_trivial :
  (ObeliskPairing.Majorana.Majorana.opBr (ObeliskPairing.Majorana.Majorana.single 4 1 3)
          (ObeliskPairing.Majorana.Majorana.single 4 1 6)).coeff
      5 =
    2
-/
#guard_msgs in
#check ObeliskPairing.Majorana.Majorana.br_not_trivial

/--
info: def ObeliskPairing.Majorana.Majorana.fZero : (n : Nat) → ObeliskPairing.Majorana.Majorana.FOp n :=
fun (n : Nat) => { coeff := fun (x : Nat) => 0, inBox := ⋯ }
-/
#guard_msgs in
#print ObeliskPairing.Majorana.Majorana.fZero

/--
info: def ObeliskPairing.Majorana.Majorana.fBr : {n : Nat} →
  ObeliskPairing.Majorana.Majorana.FOp n →
    ObeliskPairing.Majorana.Majorana.FOp n → ObeliskPairing.Majorana.Majorana.FOp n :=
fun {n : Nat} (f g : ObeliskPairing.Majorana.Majorana.FOp n) =>
  {
    coeff := fun (m : Nat) =>
      ObeliskPairing.Majorana.Majorana.sumRange (2 ^ n) (ObeliskPairing.Majorana.Majorana.brTerm n f.coeff g.coeff m),
    inBox := ⋯ }
-/
#guard_msgs in
#print ObeliskPairing.Majorana.Majorana.fBr

/--
info: def ObeliskPairing.Majorana.Majorana.FSupp : {n : Nat} → ObeliskPairing.Majorana.Majorana.FOp n → (Nat → Prop) → Prop :=
fun {n : Nat} (f : ObeliskPairing.Majorana.Majorana.FOp n) (X : Nat → Prop) =>
  ∀ (m : Nat), f.coeff m ≠ 0 → ∀ (i : Nat), m.testBit i = true → X i
-/
#guard_msgs in
#print ObeliskPairing.Majorana.Majorana.FSupp

/--
info: def ObeliskPairing.Majorana.Majorana.fsingle : (n : Nat) → Nat → ObeliskPairing.Majorana.Majorana.FOp n :=
fun (n m0 : Nat) => { coeff := fun (m : Nat) => if m = m0 ∧ m0 < 2 ^ n then 1 else 0, inBox := ⋯ }
-/
#guard_msgs in
#print ObeliskPairing.Majorana.Majorana.fsingle

/--
info: 'ObeliskPairing.Majorana.Majorana.fsingle_supp' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Majorana.Majorana.fsingle_supp

/--
info: ObeliskPairing.Majorana.Majorana.fsingle_supp {n : Nat} (m0 : Nat) :
  ObeliskPairing.Majorana.Majorana.FSupp (ObeliskPairing.Majorana.Majorana.fsingle n m0) fun (i : Nat) =>
    m0.testBit i = true
-/
#guard_msgs in
#check ObeliskPairing.Majorana.Majorana.fsingle_supp

/--
info: 'ObeliskPairing.Majorana.Majorana.odd_pair_commutator' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Majorana.Majorana.odd_pair_commutator

/--
info: ObeliskPairing.Majorana.Majorana.odd_pair_commutator :
  (ObeliskPairing.Majorana.Majorana.fBr (ObeliskPairing.Majorana.Majorana.fsingle 4 1)
          (ObeliskPairing.Majorana.Majorana.fsingle 4 2)).coeff
      3 =
    2
-/
#guard_msgs in
#check ObeliskPairing.Majorana.Majorana.odd_pair_commutator

/--
info: 'ObeliskPairing.Majorana.Majorana.no_full_instance' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Majorana.Majorana.no_full_instance

/--
info: ObeliskPairing.Majorana.Majorana.no_full_instance :
  ¬∃ (A : ObeliskPairing.Majorana.Majorana.LocalAlgebra Nat (ObeliskPairing.Majorana.Majorana.FOp 4)),
      A.zero = ObeliskPairing.Majorana.Majorana.fZero 4 ∧
        A.br = ObeliskPairing.Majorana.Majorana.fBr ∧ A.SuppIn = ObeliskPairing.Majorana.Majorana.FSupp
-/
#guard_msgs in
#check ObeliskPairing.Majorana.Majorana.no_full_instance

/--
info: @[reducible] def ObeliskPairing.Majorana.Majorana.MSt : Type :=
List (Int × Int × Nat)
-/
#guard_msgs in
#print ObeliskPairing.Majorana.Majorana.MSt

/--
info: def ObeliskPairing.Majorana.Majorana.gsum : List (Int × Int) → Int × Int :=
fun (l : List (Int × Int)) => ((List.map Prod.fst l).sum, (List.map Prod.snd l).sum)
-/
#guard_msgs in
#print ObeliskPairing.Majorana.Majorana.gsum

/--
info: def ObeliskPairing.Majorana.Majorana.coefC : ObeliskPairing.Majorana.Majorana.MSt → Nat → Int × Int :=
fun (ψ : ObeliskPairing.Majorana.Majorana.MSt) (L : Nat) =>
  ObeliskPairing.Majorana.Majorana.gsum
    (List.map (fun (t : Int × Int × Nat) => (t.fst, t.snd.fst))
      (List.filter (fun (t : Int × Int × Nat) => t.snd.snd == L) ψ))
-/
#guard_msgs in
#print ObeliskPairing.Majorana.Majorana.coefC

/--
info: def ObeliskPairing.Majorana.Majorana.gprod : Nat →
  ObeliskPairing.Majorana.Majorana.MSt → ObeliskPairing.Majorana.Majorana.MSt → Nat → Int × Int :=
fun (n : Nat) (ψ φ : ObeliskPairing.Majorana.Majorana.MSt) (L : Nat) =>
  ObeliskPairing.Majorana.Majorana.gsum
    (List.flatMap
      (fun (x : Int × Int × Nat) =>
        List.filterMap
          (fun (y : Int × Int × Nat) =>
            if x.snd.snd ^^^ y.snd.snd = L then
              some
                (ObeliskPairing.Majorana.Majorana.sgn (ObeliskPairing.Majorana.Majorana.cross n x.snd.snd y.snd.snd) *
                    (x.fst * y.fst - x.snd.fst * y.snd.fst),
                  ObeliskPairing.Majorana.Majorana.sgn (ObeliskPairing.Majorana.Majorana.cross n x.snd.snd y.snd.snd) *
                    (x.fst * y.snd.fst + x.snd.fst * y.fst))
            else none)
          φ)
      ψ)
-/
#guard_msgs in
#print ObeliskPairing.Majorana.Majorana.gprod

/--
info: def ObeliskPairing.Majorana.Majorana.readC : Nat → ObeliskPairing.Majorana.Majorana.MSt → Nat → Int × Int :=
fun (n : Nat) (ψ : ObeliskPairing.Majorana.Majorana.MSt) (L : Nat) =>
  (ObeliskPairing.Majorana.Majorana.sgn (ObeliskPairing.Majorana.Majorana.cross n L L) *
      (ObeliskPairing.Majorana.Majorana.coefC ψ L).fst,
    ObeliskPairing.Majorana.Majorana.sgn (ObeliskPairing.Majorana.Majorana.cross n L L) *
      (ObeliskPairing.Majorana.Majorana.coefC ψ L).snd)
-/
#guard_msgs in
#print ObeliskPairing.Majorana.Majorana.readC

/--
info: def ObeliskPairing.Majorana.Majorana.pairVal : Nat → Int → ObeliskPairing.Majorana.Majorana.MSt → Nat → Int × Int :=
fun (n : Nat) (s : Int) (ψ : ObeliskPairing.Majorana.Majorana.MSt) (L : Nat) =>
  (-(s * (ObeliskPairing.Majorana.Majorana.readC n ψ L).snd), s * (ObeliskPairing.Majorana.Majorana.readC n ψ L).fst)
-/
#guard_msgs in
#print ObeliskPairing.Majorana.Majorana.pairVal

/--
info: def ObeliskPairing.Majorana.Majorana.ovl : Nat →
  ObeliskPairing.Majorana.Majorana.MSt → ObeliskPairing.Majorana.Majorana.MSt → Int × Int :=
fun (n : Nat) (ψ φ : ObeliskPairing.Majorana.Majorana.MSt) =>
  ObeliskPairing.Majorana.Majorana.gsum
    (List.map
      (fun (x : Int × Int × Nat) =>
        (ObeliskPairing.Majorana.Majorana.sgn (ObeliskPairing.Majorana.Majorana.cross n x.snd.snd x.snd.snd) *
            (x.fst * (ObeliskPairing.Majorana.Majorana.coefC φ x.snd.snd).fst -
              x.snd.fst * (ObeliskPairing.Majorana.Majorana.coefC φ x.snd.snd).snd),
          ObeliskPairing.Majorana.Majorana.sgn (ObeliskPairing.Majorana.Majorana.cross n x.snd.snd x.snd.snd) *
            (x.fst * (ObeliskPairing.Majorana.Majorana.coefC φ x.snd.snd).snd +
              x.snd.fst * (ObeliskPairing.Majorana.Majorana.coefC φ x.snd.snd).fst)))
      ψ)
-/
#guard_msgs in
#print ObeliskPairing.Majorana.Majorana.ovl

/--
info: def ObeliskPairing.Majorana.Majorana.herm : Nat → ObeliskPairing.Majorana.Majorana.MSt → Bool :=
fun (n : Nat) (ψ : ObeliskPairing.Majorana.Majorana.MSt) =>
  List.all ψ fun (t : Int × Int × Nat) =>
    if ObeliskPairing.Majorana.Majorana.cross n t.snd.snd t.snd.snd = true then t.fst == 0 else t.snd.fst == 0
-/
#guard_msgs in
#print ObeliskPairing.Majorana.Majorana.herm

/--
info: def ObeliskPairing.Majorana.Majorana.pairF : Nat → Nat → Int → ObeliskPairing.Majorana.Majorana.MSt :=
fun (a b : Nat) (s : Int) => [(1, 0, 0), (0, s, 2 ^ a + 2 ^ b)]
-/
#guard_msgs in
#print ObeliskPairing.Majorana.Majorana.pairF

/--
info: def ObeliskPairing.Majorana.Majorana.A4 : ObeliskPairing.Majorana.Majorana.MSt :=
[(1, 0, 0), (0, 1, 3), (0, 1, 12), (-1, 0, 15)]
-/
#guard_msgs in
#print ObeliskPairing.Majorana.Majorana.A4

/--
info: def ObeliskPairing.Majorana.Majorana.B4 : ObeliskPairing.Majorana.Majorana.MSt :=
[(1, 0, 0), (0, 1, 5), (0, -1, 10), (-1, 0, 15)]
-/
#guard_msgs in
#print ObeliskPairing.Majorana.Majorana.B4

/--
info: def ObeliskPairing.Majorana.Majorana.C4 : ObeliskPairing.Majorana.Majorana.MSt :=
[(1, 0, 0), (0, 1, 6), (0, 1, 9), (-1, 0, 15)]
-/
#guard_msgs in
#print ObeliskPairing.Majorana.Majorana.C4

/--
info: def ObeliskPairing.Majorana.Majorana.B4plus : ObeliskPairing.Majorana.Majorana.MSt :=
[(1, 0, 0), (0, 1, 5), (0, 1, 10), (1, 0, 15)]
-/
#guard_msgs in
#print ObeliskPairing.Majorana.Majorana.B4plus

/--
info: 'ObeliskPairing.Majorana.Majorana.states4_are_products' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Majorana.Majorana.states4_are_products

/--
info: ObeliskPairing.Majorana.Majorana.states4_are_products :
  (∀ (L : Fin 16),
      ObeliskPairing.Majorana.Majorana.gprod 4 (ObeliskPairing.Majorana.Majorana.pairF 0 1 1)
          (ObeliskPairing.Majorana.Majorana.pairF 2 3 1) (↑L : Nat) =
        ObeliskPairing.Majorana.Majorana.coefC ObeliskPairing.Majorana.Majorana.A4 (↑L : Nat)) ∧
    (∀ (L : Fin 16),
        ObeliskPairing.Majorana.Majorana.gprod 4 (ObeliskPairing.Majorana.Majorana.pairF 0 2 1)
            (ObeliskPairing.Majorana.Majorana.pairF 1 3 (-1)) (↑L : Nat) =
          ObeliskPairing.Majorana.Majorana.coefC ObeliskPairing.Majorana.Majorana.B4 (↑L : Nat)) ∧
      (∀ (L : Fin 16),
          ObeliskPairing.Majorana.Majorana.gprod 4 (ObeliskPairing.Majorana.Majorana.pairF 0 3 1)
              (ObeliskPairing.Majorana.Majorana.pairF 1 2 1) (↑L : Nat) =
            ObeliskPairing.Majorana.Majorana.coefC ObeliskPairing.Majorana.Majorana.C4 (↑L : Nat)) ∧
        ∀ (L : Fin 16),
          ObeliskPairing.Majorana.Majorana.gprod 4 (ObeliskPairing.Majorana.Majorana.pairF 0 2 1)
              (ObeliskPairing.Majorana.Majorana.pairF 1 3 1) (↑L : Nat) =
            ObeliskPairing.Majorana.Majorana.coefC ObeliskPairing.Majorana.Majorana.B4plus (↑L : Nat)
-/
#guard_msgs in
#check ObeliskPairing.Majorana.Majorana.states4_are_products

/--
info: 'ObeliskPairing.Majorana.Majorana.states4_pure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Majorana.Majorana.states4_pure

/--
info: ObeliskPairing.Majorana.Majorana.states4_pure :
  ObeliskPairing.Majorana.Majorana.herm 4 ObeliskPairing.Majorana.Majorana.A4 = true ∧
    ObeliskPairing.Majorana.Majorana.herm 4 ObeliskPairing.Majorana.Majorana.B4 = true ∧
      ObeliskPairing.Majorana.Majorana.herm 4 ObeliskPairing.Majorana.Majorana.C4 = true ∧
        ObeliskPairing.Majorana.Majorana.coefC ObeliskPairing.Majorana.Majorana.A4 0 = (1, 0) ∧
          ObeliskPairing.Majorana.Majorana.coefC ObeliskPairing.Majorana.Majorana.B4 0 = (1, 0) ∧
            ObeliskPairing.Majorana.Majorana.coefC ObeliskPairing.Majorana.Majorana.C4 0 = (1, 0) ∧
              (∀ (L : Fin 16),
                  ObeliskPairing.Majorana.Majorana.gprod 4 ObeliskPairing.Majorana.Majorana.A4
                      ObeliskPairing.Majorana.Majorana.A4 (↑L : Nat) =
                    (4 * (ObeliskPairing.Majorana.Majorana.coefC ObeliskPairing.Majorana.Majorana.A4 (↑L : Nat)).fst,
                      4 *
                        (ObeliskPairing.Majorana.Majorana.coefC ObeliskPairing.Majorana.Majorana.A4 (↑L : Nat)).snd)) ∧
                (∀ (L : Fin 16),
                    ObeliskPairing.Majorana.Majorana.gprod 4 ObeliskPairing.Majorana.Majorana.B4
                        ObeliskPairing.Majorana.Majorana.B4 (↑L : Nat) =
                      (4 * (ObeliskPairing.Majorana.Majorana.coefC ObeliskPairing.Majorana.Majorana.B4 (↑L : Nat)).fst,
                        4 *
                          (ObeliskPairing.Majorana.Majorana.coefC ObeliskPairing.Majorana.Majorana.B4
                              (↑L : Nat)).snd)) ∧
                  ∀ (L : Fin 16),
                    ObeliskPairing.Majorana.Majorana.gprod 4 ObeliskPairing.Majorana.Majorana.C4
                        ObeliskPairing.Majorana.Majorana.C4 (↑L : Nat) =
                      (4 * (ObeliskPairing.Majorana.Majorana.coefC ObeliskPairing.Majorana.Majorana.C4 (↑L : Nat)).fst,
                        4 * (ObeliskPairing.Majorana.Majorana.coefC ObeliskPairing.Majorana.Majorana.C4 (↑L : Nat)).snd)
-/
#guard_msgs in
#check ObeliskPairing.Majorana.Majorana.states4_pure

/--
info: 'ObeliskPairing.Majorana.Majorana.pairings_read_one' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Majorana.Majorana.pairings_read_one

/--
info: ObeliskPairing.Majorana.Majorana.pairings_read_one :
  ObeliskPairing.Majorana.Majorana.pairVal 4 1 ObeliskPairing.Majorana.Majorana.A4 3 = (1, 0) ∧
    ObeliskPairing.Majorana.Majorana.pairVal 4 1 ObeliskPairing.Majorana.Majorana.A4 12 = (1, 0) ∧
      ObeliskPairing.Majorana.Majorana.pairVal 4 1 ObeliskPairing.Majorana.Majorana.B4 5 = (1, 0) ∧
        ObeliskPairing.Majorana.Majorana.pairVal 4 (-1) ObeliskPairing.Majorana.Majorana.B4 10 = (1, 0) ∧
          ObeliskPairing.Majorana.Majorana.pairVal 4 1 ObeliskPairing.Majorana.Majorana.C4 9 = (1, 0) ∧
            ObeliskPairing.Majorana.Majorana.pairVal 4 1 ObeliskPairing.Majorana.Majorana.C4 6 = (1, 0)
-/
#guard_msgs in
#check ObeliskPairing.Majorana.Majorana.pairings_read_one

/--
info: 'ObeliskPairing.Majorana.Majorana.parity_sectors' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Majorana.Majorana.parity_sectors

/--
info: ObeliskPairing.Majorana.Majorana.parity_sectors :
  ObeliskPairing.Majorana.Majorana.readC 4 ObeliskPairing.Majorana.Majorana.A4 15 = (-1, 0) ∧
    ObeliskPairing.Majorana.Majorana.readC 4 ObeliskPairing.Majorana.Majorana.B4 15 = (-1, 0) ∧
      ObeliskPairing.Majorana.Majorana.readC 4 ObeliskPairing.Majorana.Majorana.C4 15 = (-1, 0) ∧
        ObeliskPairing.Majorana.Majorana.readC 4 ObeliskPairing.Majorana.Majorana.B4plus 15 = (1, 0)
-/
#guard_msgs in
#check ObeliskPairing.Majorana.Majorana.parity_sectors

/--
info: 'ObeliskPairing.Majorana.Majorana.one_majorana_zero' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Majorana.Majorana.one_majorana_zero

/--
info: ObeliskPairing.Majorana.Majorana.one_majorana_zero (i : Fin 4) :
  ObeliskPairing.Majorana.Majorana.readC 4 ObeliskPairing.Majorana.Majorana.A4 (2 ^ (↑i : Nat)) = (0, 0) ∧
    ObeliskPairing.Majorana.Majorana.readC 4 ObeliskPairing.Majorana.Majorana.B4 (2 ^ (↑i : Nat)) = (0, 0) ∧
      ObeliskPairing.Majorana.Majorana.readC 4 ObeliskPairing.Majorana.Majorana.C4 (2 ^ (↑i : Nat)) = (0, 0)
-/
#guard_msgs in
#check ObeliskPairing.Majorana.Majorana.one_majorana_zero

/--
info: 'ObeliskPairing.Majorana.Majorana.angles_45' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Majorana.Majorana.angles_45

/--
info: ObeliskPairing.Majorana.Majorana.angles_45 :
  ObeliskPairing.Majorana.Majorana.ovl 4 ObeliskPairing.Majorana.Majorana.A4 ObeliskPairing.Majorana.Majorana.B4 =
      (2, 0) ∧
    ObeliskPairing.Majorana.Majorana.ovl 4 ObeliskPairing.Majorana.Majorana.A4 ObeliskPairing.Majorana.Majorana.C4 =
        (2, 0) ∧
      ObeliskPairing.Majorana.Majorana.ovl 4 ObeliskPairing.Majorana.Majorana.B4 ObeliskPairing.Majorana.Majorana.C4 =
          (2, 0) ∧
        ObeliskPairing.Majorana.Majorana.ovl 4 ObeliskPairing.Majorana.Majorana.A4 ObeliskPairing.Majorana.Majorana.A4 =
            (4, 0) ∧
          ObeliskPairing.Majorana.Majorana.ovl 4 ObeliskPairing.Majorana.Majorana.B4
                ObeliskPairing.Majorana.Majorana.B4 =
              (4, 0) ∧
            ObeliskPairing.Majorana.Majorana.ovl 4 ObeliskPairing.Majorana.Majorana.C4
                ObeliskPairing.Majorana.Majorana.C4 =
              (4, 0)
-/
#guard_msgs in
#check ObeliskPairing.Majorana.Majorana.angles_45

/--
info: 'ObeliskPairing.Majorana.Majorana.allplus_90' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Majorana.Majorana.allplus_90

/--
info: ObeliskPairing.Majorana.Majorana.allplus_90 :
  ObeliskPairing.Majorana.Majorana.ovl 4 ObeliskPairing.Majorana.Majorana.A4 ObeliskPairing.Majorana.Majorana.B4plus =
      (0, 0) ∧
    ObeliskPairing.Majorana.Majorana.ovl 4 ObeliskPairing.Majorana.Majorana.C4 ObeliskPairing.Majorana.Majorana.B4plus =
      (0, 0)
-/
#guard_msgs in
#check ObeliskPairing.Majorana.Majorana.allplus_90

/--
info: def ObeliskPairing.Majorana.Majorana.G : Nat → Prop :=
fun (s : Nat) => s = 0 ∨ s = 3 ∨ s = 4 ∨ s = 5
-/
#guard_msgs in
#print ObeliskPairing.Majorana.Majorana.G

/--
info: def ObeliskPairing.Majorana.Majorana.R : Nat → Prop :=
fun (s : Nat) => s = 1 ∨ s = 2
-/
#guard_msgs in
#print ObeliskPairing.Majorana.Majorana.R

/--
info: def ObeliskPairing.Majorana.Majorana.adj : Nat → Nat → Prop :=
fun (s t : Nat) =>
  ObeliskPairing.Majorana.Majorana.G s ∧ ObeliskPairing.Majorana.Majorana.G t ∨
    ObeliskPairing.Majorana.Majorana.R s ∧ ObeliskPairing.Majorana.Majorana.R t
-/
#guard_msgs in
#print ObeliskPairing.Majorana.Majorana.adj

/--
info: def ObeliskPairing.Majorana.Majorana.tm : (n : Nat) →
  Int × Nat → ObeliskPairing.Majorana.Majorana.Op n × (Nat → Prop) :=
fun (n : Nat) (p : Int × Nat) =>
  (ObeliskPairing.Majorana.Majorana.single n p.fst p.snd, fun (i : Nat) => p.snd.testBit i = true)
-/
#guard_msgs in
#print ObeliskPairing.Majorana.Majorana.tm

/--
info: def ObeliskPairing.Majorana.Majorana.Lsep : List (Int × Nat) :=
[(1, 9), (1, 24), (1, 48), (1, 6)]
-/
#guard_msgs in
#print ObeliskPairing.Majorana.Majorana.Lsep

/--
info: def ObeliskPairing.Majorana.Majorana.Lint : List (Int × Nat) :=
ObeliskPairing.Majorana.Majorana.Lsep ++ [(1, 57)]
-/
#guard_msgs in
#print ObeliskPairing.Majorana.Majorana.Lint

/--
info: def ObeliskPairing.Majorana.Majorana.Lcpl : List (Int × Nat) :=
ObeliskPairing.Majorana.Majorana.Lsep ++ [(1, 10)]
-/
#guard_msgs in
#print ObeliskPairing.Majorana.Majorana.Lcpl

/--
info: def ObeliskPairing.Majorana.Majorana.Hsep : List (ObeliskPairing.Majorana.Majorana.Op 6 × (Nat → Prop)) :=
List.map (ObeliskPairing.Majorana.Majorana.tm 6) ObeliskPairing.Majorana.Majorana.Lsep
-/
#guard_msgs in
#print ObeliskPairing.Majorana.Majorana.Hsep

/--
info: def ObeliskPairing.Majorana.Majorana.Hint : List (ObeliskPairing.Majorana.Majorana.Op 6 × (Nat → Prop)) :=
List.map (ObeliskPairing.Majorana.Majorana.tm 6) ObeliskPairing.Majorana.Majorana.Lint
-/
#guard_msgs in
#print ObeliskPairing.Majorana.Majorana.Hint

/--
info: def ObeliskPairing.Majorana.Majorana.Hcpl : List (ObeliskPairing.Majorana.Majorana.Op 6 × (Nat → Prop)) :=
List.map (ObeliskPairing.Majorana.Majorana.tm 6) ObeliskPairing.Majorana.Majorana.Lcpl
-/
#guard_msgs in
#print ObeliskPairing.Majorana.Majorana.Hcpl

/--
info: 'ObeliskPairing.Majorana.Majorana.bit_lt' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Majorana.Majorana.bit_lt

/--
info: ObeliskPairing.Majorana.Majorana.bit_lt {m i : Nat} (hm : m < 64) (h : m.testBit i = true) : i < 6
-/
#guard_msgs in
#check ObeliskPairing.Majorana.Majorana.bit_lt

/--
info: 'ObeliskPairing.Majorana.Majorana.local_of_labels' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Majorana.Majorana.local_of_labels

/--
info: ObeliskPairing.Majorana.Majorana.local_of_labels (L : List (Int × Nat))
  (hL :
    ∀ (p : Int × Nat),
      p ∈ L →
        p.snd < 64 ∧
          ∀ (s t : Fin 6),
            p.snd.testBit (↑s : Nat) = true →
              p.snd.testBit (↑t : Nat) = true →
                (↑s : Nat) = (↑t : Nat) ∨ ObeliskPairing.Majorana.Majorana.adj (↑s : Nat) (↑t : Nat))
  (t : ObeliskPairing.Majorana.Majorana.Op 6 × (Nat → Prop)) :
  t ∈ List.map (ObeliskPairing.Majorana.Majorana.tm 6) L →
    (ObeliskPairing.Majorana.Majorana.maj 6).SuppIn t.fst t.snd ∧
      ObeliskPairing.Majorana.Majorana.IsLocal ObeliskPairing.Majorana.Majorana.adj t.snd
-/
#guard_msgs in
#check ObeliskPairing.Majorana.Majorana.local_of_labels

/--
info: 'ObeliskPairing.Majorana.Majorana.Lint_labels' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Majorana.Majorana.Lint_labels

/--
info: ObeliskPairing.Majorana.Majorana.Lint_labels (p : Int × Nat) :
  p ∈ ObeliskPairing.Majorana.Majorana.Lint →
    p.snd < 64 ∧
      ∀ (s t : Fin 6),
        p.snd.testBit (↑s : Nat) = true →
          p.snd.testBit (↑t : Nat) = true →
            (↑s : Nat) = (↑t : Nat) ∨ ObeliskPairing.Majorana.Majorana.adj (↑s : Nat) (↑t : Nat)
-/
#guard_msgs in
#check ObeliskPairing.Majorana.Majorana.Lint_labels

/--
info: 'ObeliskPairing.Majorana.Majorana.Hint_local' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Majorana.Majorana.Hint_local

/--
info: ObeliskPairing.Majorana.Majorana.Hint_local (t : ObeliskPairing.Majorana.Majorana.Op 6 × (Nat → Prop)) :
  t ∈ ObeliskPairing.Majorana.Majorana.Hint →
    (ObeliskPairing.Majorana.Majorana.maj 6).SuppIn t.fst t.snd ∧
      ObeliskPairing.Majorana.Majorana.IsLocal ObeliskPairing.Majorana.Majorana.adj t.snd
-/
#guard_msgs in
#check ObeliskPairing.Majorana.Majorana.Hint_local

/--
info: 'ObeliskPairing.Majorana.Majorana.Hsep_local' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Majorana.Majorana.Hsep_local

/--
info: ObeliskPairing.Majorana.Majorana.Hsep_local (t : ObeliskPairing.Majorana.Majorana.Op 6 × (Nat → Prop)) :
  t ∈ ObeliskPairing.Majorana.Majorana.Hsep →
    (ObeliskPairing.Majorana.Majorana.maj 6).SuppIn t.fst t.snd ∧
      ObeliskPairing.Majorana.Majorana.IsLocal ObeliskPairing.Majorana.Majorana.adj t.snd
-/
#guard_msgs in
#check ObeliskPairing.Majorana.Majorana.Hsep_local

/--
info: 'ObeliskPairing.Majorana.Majorana.Lint_even' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Majorana.Majorana.Lint_even

/--
info: ObeliskPairing.Majorana.Majorana.Lint_even (p : Int × Nat) :
  p ∈ ObeliskPairing.Majorana.Majorana.Lint → ObeliskPairing.Majorana.Majorana.par 6 p.snd = false
-/
#guard_msgs in
#check ObeliskPairing.Majorana.Majorana.Lint_even

/--
info: def ObeliskPairing.Majorana.Majorana.port : ObeliskPairing.Majorana.Majorana.Op 6 :=
ObeliskPairing.Majorana.Majorana.single 6 1 17
-/
#guard_msgs in
#print ObeliskPairing.Majorana.Majorana.port

/--
info: def ObeliskPairing.Majorana.Majorana.P04 : Nat → Prop :=
fun (s : Nat) => s = 0 ∨ s = 4
-/
#guard_msgs in
#print ObeliskPairing.Majorana.Majorana.P04

/--
info: 'ObeliskPairing.Majorana.Majorana.port_supp' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Majorana.Majorana.port_supp

/--
info: ObeliskPairing.Majorana.Majorana.port_supp :
  ObeliskPairing.Majorana.Majorana.OpSupp ObeliskPairing.Majorana.Majorana.port ObeliskPairing.Majorana.Majorana.P04
-/
#guard_msgs in
#check ObeliskPairing.Majorana.Majorana.port_supp

/--
info: 'ObeliskPairing.Majorana.Majorana.ball_G' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Majorana.Majorana.ball_G

/--
info: ObeliskPairing.Majorana.Majorana.ball_G (k s : Nat) :
  ObeliskPairing.Majorana.Majorana.ball ObeliskPairing.Majorana.Majorana.adj k ObeliskPairing.Majorana.Majorana.P04 s →
    ObeliskPairing.Majorana.Majorana.G s
-/
#guard_msgs in
#check ObeliskPairing.Majorana.Majorana.ball_G

/--
info: 'ObeliskPairing.Majorana.Majorana.Hint_cone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Majorana.Majorana.Hint_cone

/--
info: ObeliskPairing.Majorana.Majorana.Hint_cone (k : Nat) :
  ObeliskPairing.Majorana.Majorana.OpSupp
    (ObeliskPairing.Majorana.Majorana.adPow (ObeliskPairing.Majorana.Majorana.maj 6)
      ObeliskPairing.Majorana.Majorana.Hint k ObeliskPairing.Majorana.Majorana.port)
    (ObeliskPairing.Majorana.Majorana.ball ObeliskPairing.Majorana.Majorana.adj k ObeliskPairing.Majorana.Majorana.P04)
-/
#guard_msgs in
#check ObeliskPairing.Majorana.Majorana.Hint_cone

/--
info: 'ObeliskPairing.Majorana.Majorana.Hint_far' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Majorana.Majorana.Hint_far

/--
info: ObeliskPairing.Majorana.Majorana.Hint_far (k : Nat) :
  ObeliskPairing.Majorana.Majorana.opBr
      (ObeliskPairing.Majorana.Majorana.adPow (ObeliskPairing.Majorana.Majorana.maj 6)
        ObeliskPairing.Majorana.Majorana.Hint k ObeliskPairing.Majorana.Majorana.port)
      (ObeliskPairing.Majorana.Majorana.single 6 1 6) =
    ObeliskPairing.Majorana.Majorana.opZero 6
-/
#guard_msgs in
#check ObeliskPairing.Majorana.Majorana.Hint_far

/--
info: def ObeliskPairing.Majorana.Majorana.adF : Nat → List (Int × Nat) → (Nat → Int) → Nat → Int :=
fun (n : Nat) (L : List (Int × Nat)) (a : Nat → Int) (m : Nat) =>
  List.foldr
    (fun (p : Int × Nat) (acc : Int) =>
      (if p.snd < 2 ^ n ∧ ObeliskPairing.Majorana.Majorana.par n p.snd = false then
          p.fst * a (p.snd ^^^ m) * ObeliskPairing.Majorana.Majorana.kap n p.snd (p.snd ^^^ m)
        else 0) +
        acc)
    0 L
-/
#guard_msgs in
#print ObeliskPairing.Majorana.Majorana.adF

/--
info: def ObeliskPairing.Majorana.Majorana.adPowF : Nat → List (Int × Nat) → Nat → (Nat → Int) → Nat → Int :=
fun (n : Nat) (L : List (Int × Nat)) (x : Nat) (x_1 : Nat → Int) =>
  Nat.brecOn (motive := fun (x : Nat) => (Nat → Int) → Nat → Int) x (ObeliskPairing.Majorana.Majorana.adPowF._f n L) x_1
-/
#guard_msgs in
#print ObeliskPairing.Majorana.Majorana.adPowF

/--
info: 'ObeliskPairing.Majorana.Majorana.ad_coeff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Majorana.Majorana.ad_coeff

/--
info: ObeliskPairing.Majorana.Majorana.ad_coeff (L : List (Int × Nat)) (a : ObeliskPairing.Majorana.Majorana.Op 6) (m : Nat) :
  (ObeliskPairing.Majorana.Majorana.ad (ObeliskPairing.Majorana.Majorana.maj 6)
          (List.map (ObeliskPairing.Majorana.Majorana.tm 6) L) a).coeff
      m =
    ObeliskPairing.Majorana.Majorana.adF 6 L a.coeff m
-/
#guard_msgs in
#check ObeliskPairing.Majorana.Majorana.ad_coeff

/--
info: 'ObeliskPairing.Majorana.Majorana.adPow_coeff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Majorana.Majorana.adPow_coeff

/--
info: ObeliskPairing.Majorana.Majorana.adPow_coeff (L : List (Int × Nat)) (k : Nat)
  (a : ObeliskPairing.Majorana.Majorana.Op 6) :
  (ObeliskPairing.Majorana.Majorana.adPow (ObeliskPairing.Majorana.Majorana.maj 6)
        (List.map (ObeliskPairing.Majorana.Majorana.tm 6) L) k a).coeff =
    ObeliskPairing.Majorana.Majorana.adPowF 6 L k a.coeff
-/
#guard_msgs in
#check ObeliskPairing.Majorana.Majorana.adPow_coeff

/--
info: 'ObeliskPairing.Majorana.Majorana.Hint_reaches' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Majorana.Majorana.Hint_reaches

/--
info: ObeliskPairing.Majorana.Majorana.Hint_reaches :
  (ObeliskPairing.Majorana.Majorana.adPow (ObeliskPairing.Majorana.Majorana.maj 6) ObeliskPairing.Majorana.Majorana.Hint
            1 ObeliskPairing.Majorana.Majorana.port).coeff
        24 ≠
      0 ∧
    (ObeliskPairing.Majorana.Majorana.adPow (ObeliskPairing.Majorana.Majorana.maj 6)
            ObeliskPairing.Majorana.Majorana.Hint 1 ObeliskPairing.Majorana.Majorana.port).coeff
        33 ≠
      0
-/
#guard_msgs in
#check ObeliskPairing.Majorana.Majorana.Hint_reaches

/--
info: def ObeliskPairing.Majorana.Majorana.A6 : ObeliskPairing.Majorana.Majorana.MSt :=
[(1, 0, 0), (0, 1, 3), (0, 1, 12), (-1, 0, 15), (0, 1, 48), (-1, 0, 51), (-1, 0, 60), (0, -1, 63)]
-/
#guard_msgs in
#print ObeliskPairing.Majorana.Majorana.A6

/--
info: def ObeliskPairing.Majorana.Majorana.B6 : ObeliskPairing.Majorana.Majorana.MSt :=
[(1, 0, 0), (0, 1, 5), (0, -1, 10), (-1, 0, 15), (0, 1, 48), (-1, 0, 53), (1, 0, 58), (0, -1, 63)]
-/
#guard_msgs in
#print ObeliskPairing.Majorana.Majorana.B6

/--
info: def ObeliskPairing.Majorana.Majorana.C6 : ObeliskPairing.Majorana.Majorana.MSt :=
[(1, 0, 0), (0, 1, 6), (0, 1, 9), (-1, 0, 15), (0, 1, 48), (-1, 0, 54), (-1, 0, 57), (0, -1, 63)]
-/
#guard_msgs in
#print ObeliskPairing.Majorana.Majorana.C6

/--
info: 'ObeliskPairing.Majorana.Majorana.states6_are_products' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Majorana.Majorana.states6_are_products

/--
info: ObeliskPairing.Majorana.Majorana.states6_are_products :
  (∀ (L : Fin 64),
      ObeliskPairing.Majorana.Majorana.gprod 6 ObeliskPairing.Majorana.Majorana.A4
          (ObeliskPairing.Majorana.Majorana.pairF 4 5 1) (↑L : Nat) =
        ObeliskPairing.Majorana.Majorana.coefC ObeliskPairing.Majorana.Majorana.A6 (↑L : Nat)) ∧
    (∀ (L : Fin 64),
        ObeliskPairing.Majorana.Majorana.gprod 6 ObeliskPairing.Majorana.Majorana.B4
            (ObeliskPairing.Majorana.Majorana.pairF 4 5 1) (↑L : Nat) =
          ObeliskPairing.Majorana.Majorana.coefC ObeliskPairing.Majorana.Majorana.B6 (↑L : Nat)) ∧
      ∀ (L : Fin 64),
        ObeliskPairing.Majorana.Majorana.gprod 6 ObeliskPairing.Majorana.Majorana.C4
            (ObeliskPairing.Majorana.Majorana.pairF 4 5 1) (↑L : Nat) =
          ObeliskPairing.Majorana.Majorana.coefC ObeliskPairing.Majorana.Majorana.C6 (↑L : Nat)
-/
#guard_msgs in
#check ObeliskPairing.Majorana.Majorana.states6_are_products

/--
info: 'ObeliskPairing.Majorana.Majorana.angles6_45' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Majorana.Majorana.angles6_45

/--
info: ObeliskPairing.Majorana.Majorana.angles6_45 :
  ObeliskPairing.Majorana.Majorana.ovl 6 ObeliskPairing.Majorana.Majorana.A6 ObeliskPairing.Majorana.Majorana.B6 =
      (4, 0) ∧
    ObeliskPairing.Majorana.Majorana.ovl 6 ObeliskPairing.Majorana.Majorana.A6 ObeliskPairing.Majorana.Majorana.C6 =
        (4, 0) ∧
      ObeliskPairing.Majorana.Majorana.ovl 6 ObeliskPairing.Majorana.Majorana.B6 ObeliskPairing.Majorana.Majorana.C6 =
          (4, 0) ∧
        ObeliskPairing.Majorana.Majorana.ovl 6 ObeliskPairing.Majorana.Majorana.A6 ObeliskPairing.Majorana.Majorana.A6 =
          (8, 0)
-/
#guard_msgs in
#check ObeliskPairing.Majorana.Majorana.angles6_45

/--
info: def ObeliskPairing.Majorana.Majorana.readW : (Int × Int × Nat → Int) →
  ObeliskPairing.Majorana.Majorana.MSt → ObeliskPairing.Majorana.Majorana.Op 6 → Int :=
fun (w : Int × Int × Nat → Int) (ψ : ObeliskPairing.Majorana.Majorana.MSt)
    (b : ObeliskPairing.Majorana.Majorana.Op 6) =>
  (List.map
      (fun (t : Int × Int × Nat) =>
        w t * ObeliskPairing.Majorana.Majorana.sgn (ObeliskPairing.Majorana.Majorana.cross 6 t.snd.snd t.snd.snd) *
          b.coeff t.snd.snd)
      ψ).sum
-/
#guard_msgs in
#print ObeliskPairing.Majorana.Majorana.readW

/--
info: def ObeliskPairing.Majorana.Majorana.wRe : Int × Int × Nat → Int :=
fun (t : Int × Int × Nat) => t.fst
-/
#guard_msgs in
#print ObeliskPairing.Majorana.Majorana.wRe

/--
info: def ObeliskPairing.Majorana.Majorana.wIm : Int × Int × Nat → Int :=
fun (t : Int × Int × Nat) => t.snd.fst
-/
#guard_msgs in
#print ObeliskPairing.Majorana.Majorana.wIm

/--
info: def ObeliskPairing.Majorana.Majorana.onG : Nat → Bool :=
fun (m : Nat) => !m.testBit 1 && !m.testBit 2
-/
#guard_msgs in
#print ObeliskPairing.Majorana.Majorana.onG

/--
info: 'ObeliskPairing.Majorana.Majorana.coeff_zero_offG' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Majorana.Majorana.coeff_zero_offG

/--
info: ObeliskPairing.Majorana.Majorana.coeff_zero_offG {b : ObeliskPairing.Majorana.Majorana.Op 6}
  (hb : ObeliskPairing.Majorana.Majorana.OpSupp b ObeliskPairing.Majorana.Majorana.G) {m : Nat}
  (hoff : ObeliskPairing.Majorana.Majorana.onG m = false) : b.coeff m = 0
-/
#guard_msgs in
#check ObeliskPairing.Majorana.Majorana.coeff_zero_offG

/--
info: 'ObeliskPairing.Majorana.Majorana.sum_filter' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Majorana.Majorana.sum_filter

/--
info: ObeliskPairing.Majorana.Majorana.sum_filter {α : Type} (l : List α) (p : α → Bool) (f : α → Int)
  (h : ∀ (t : α), t ∈ l → p t = false → f t = 0) : (List.map f l).sum = (List.map f (List.filter p l)).sum
-/
#guard_msgs in
#check ObeliskPairing.Majorana.Majorana.sum_filter

/--
info: 'ObeliskPairing.Majorana.Majorana.read_filter' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Majorana.Majorana.read_filter

/--
info: ObeliskPairing.Majorana.Majorana.read_filter (w : Int × Int × Nat → Int) {b : ObeliskPairing.Majorana.Majorana.Op 6}
  (hb : ObeliskPairing.Majorana.Majorana.OpSupp b ObeliskPairing.Majorana.Majorana.G)
  (ψ : ObeliskPairing.Majorana.Majorana.MSt) :
  ObeliskPairing.Majorana.Majorana.readW w ψ b =
    ObeliskPairing.Majorana.Majorana.readW w
      (List.filter (fun (t : Int × Int × Nat) => ObeliskPairing.Majorana.Majorana.onG t.snd.snd) ψ) b
-/
#guard_msgs in
#check ObeliskPairing.Majorana.Majorana.read_filter

/--
info: 'ObeliskPairing.Majorana.Majorana.filter_A' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Majorana.Majorana.filter_A

/--
info: ObeliskPairing.Majorana.Majorana.filter_A :
  List.filter (fun (t : Int × Int × Nat) => ObeliskPairing.Majorana.Majorana.onG t.snd.snd)
      ObeliskPairing.Majorana.Majorana.A6 =
    [(1, 0, 0), (0, 1, 48)]
-/
#guard_msgs in
#check ObeliskPairing.Majorana.Majorana.filter_A

/--
info: 'ObeliskPairing.Majorana.Majorana.filter_B' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Majorana.Majorana.filter_B

/--
info: ObeliskPairing.Majorana.Majorana.filter_B :
  List.filter (fun (t : Int × Int × Nat) => ObeliskPairing.Majorana.Majorana.onG t.snd.snd)
      ObeliskPairing.Majorana.Majorana.B6 =
    [(1, 0, 0), (0, 1, 48)]
-/
#guard_msgs in
#check ObeliskPairing.Majorana.Majorana.filter_B

/--
info: 'ObeliskPairing.Majorana.Majorana.filter_C' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Majorana.Majorana.filter_C

/--
info: ObeliskPairing.Majorana.Majorana.filter_C :
  List.filter (fun (t : Int × Int × Nat) => ObeliskPairing.Majorana.Majorana.onG t.snd.snd)
      ObeliskPairing.Majorana.Majorana.C6 =
    [(1, 0, 0), (0, 1, 9), (0, 1, 48), (-1, 0, 57)]
-/
#guard_msgs in
#check ObeliskPairing.Majorana.Majorana.filter_C

/--
info: 'ObeliskPairing.Majorana.Majorana.agree_AB' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Majorana.Majorana.agree_AB

/--
info: ObeliskPairing.Majorana.Majorana.agree_AB (w : Int × Int × Nat → Int) (K : Nat)
  (b : ObeliskPairing.Majorana.Majorana.Op 6) :
  (ObeliskPairing.Majorana.Majorana.maj 6).SuppIn b
      (ObeliskPairing.Majorana.Majorana.ball ObeliskPairing.Majorana.Majorana.adj K
        ObeliskPairing.Majorana.Majorana.P04) →
    ObeliskPairing.Majorana.Majorana.readW w ObeliskPairing.Majorana.Majorana.A6 b =
      ObeliskPairing.Majorana.Majorana.readW w ObeliskPairing.Majorana.Majorana.B6 b
-/
#guard_msgs in
#check ObeliskPairing.Majorana.Majorana.agree_AB

/--
info: 'ObeliskPairing.Majorana.Majorana.states_differ_offG' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Majorana.Majorana.states_differ_offG

/--
info: ObeliskPairing.Majorana.Majorana.states_differ_offG :
  ObeliskPairing.Majorana.Majorana.readW ObeliskPairing.Majorana.Majorana.wIm ObeliskPairing.Majorana.Majorana.A6
        (ObeliskPairing.Majorana.Majorana.single 6 1 3) =
      -1 ∧
    ObeliskPairing.Majorana.Majorana.readW ObeliskPairing.Majorana.Majorana.wIm ObeliskPairing.Majorana.Majorana.B6
        (ObeliskPairing.Majorana.Majorana.single 6 1 3) =
      0
-/
#guard_msgs in
#check ObeliskPairing.Majorana.Majorana.states_differ_offG

/--
info: 'ObeliskPairing.Majorana.Majorana.Hsep_blind_AB' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Majorana.Majorana.Hsep_blind_AB

/--
info: ObeliskPairing.Majorana.Majorana.Hsep_blind_AB (k : Nat) :
  ObeliskPairing.Majorana.Majorana.readW ObeliskPairing.Majorana.Majorana.wRe ObeliskPairing.Majorana.Majorana.A6
        (ObeliskPairing.Majorana.Majorana.adPow (ObeliskPairing.Majorana.Majorana.maj 6)
          ObeliskPairing.Majorana.Majorana.Hsep k ObeliskPairing.Majorana.Majorana.port) =
      ObeliskPairing.Majorana.Majorana.readW ObeliskPairing.Majorana.Majorana.wRe ObeliskPairing.Majorana.Majorana.B6
        (ObeliskPairing.Majorana.Majorana.adPow (ObeliskPairing.Majorana.Majorana.maj 6)
          ObeliskPairing.Majorana.Majorana.Hsep k ObeliskPairing.Majorana.Majorana.port) ∧
    ObeliskPairing.Majorana.Majorana.readW ObeliskPairing.Majorana.Majorana.wIm ObeliskPairing.Majorana.Majorana.A6
        (ObeliskPairing.Majorana.Majorana.adPow (ObeliskPairing.Majorana.Majorana.maj 6)
          ObeliskPairing.Majorana.Majorana.Hsep k ObeliskPairing.Majorana.Majorana.port) =
      ObeliskPairing.Majorana.Majorana.readW ObeliskPairing.Majorana.Majorana.wIm ObeliskPairing.Majorana.Majorana.B6
        (ObeliskPairing.Majorana.Majorana.adPow (ObeliskPairing.Majorana.Majorana.maj 6)
          ObeliskPairing.Majorana.Majorana.Hsep k ObeliskPairing.Majorana.Majorana.port)
-/
#guard_msgs in
#check ObeliskPairing.Majorana.Majorana.Hsep_blind_AB

/--
info: 'ObeliskPairing.Majorana.Majorana.Hsep_transcripts_AB' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Majorana.Majorana.Hsep_transcripts_AB

/--
info: ObeliskPairing.Majorana.Majorana.Hsep_transcripts_AB (K : Nat) :
  ObeliskPairing.Majorana.Majorana.transcript (ObeliskPairing.Majorana.Majorana.maj 6)
        ObeliskPairing.Majorana.Majorana.Hsep
        (ObeliskPairing.Majorana.Majorana.readW ObeliskPairing.Majorana.Majorana.wRe)
        ObeliskPairing.Majorana.Majorana.A6 ObeliskPairing.Majorana.Majorana.port K =
      ObeliskPairing.Majorana.Majorana.transcript (ObeliskPairing.Majorana.Majorana.maj 6)
        ObeliskPairing.Majorana.Majorana.Hsep
        (ObeliskPairing.Majorana.Majorana.readW ObeliskPairing.Majorana.Majorana.wRe)
        ObeliskPairing.Majorana.Majorana.B6 ObeliskPairing.Majorana.Majorana.port K ∧
    ObeliskPairing.Majorana.Majorana.transcript (ObeliskPairing.Majorana.Majorana.maj 6)
        ObeliskPairing.Majorana.Majorana.Hsep
        (ObeliskPairing.Majorana.Majorana.readW ObeliskPairing.Majorana.Majorana.wIm)
        ObeliskPairing.Majorana.Majorana.A6 ObeliskPairing.Majorana.Majorana.port K =
      ObeliskPairing.Majorana.Majorana.transcript (ObeliskPairing.Majorana.Majorana.maj 6)
        ObeliskPairing.Majorana.Majorana.Hsep
        (ObeliskPairing.Majorana.Majorana.readW ObeliskPairing.Majorana.Majorana.wIm)
        ObeliskPairing.Majorana.Majorana.B6 ObeliskPairing.Majorana.Majorana.port K
-/
#guard_msgs in
#check ObeliskPairing.Majorana.Majorana.Hsep_transcripts_AB

/--
info: 'ObeliskPairing.Majorana.Majorana.Hint_blind_AB' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Majorana.Majorana.Hint_blind_AB

/--
info: ObeliskPairing.Majorana.Majorana.Hint_blind_AB (k : Nat) :
  ObeliskPairing.Majorana.Majorana.readW ObeliskPairing.Majorana.Majorana.wRe ObeliskPairing.Majorana.Majorana.A6
        (ObeliskPairing.Majorana.Majorana.adPow (ObeliskPairing.Majorana.Majorana.maj 6)
          ObeliskPairing.Majorana.Majorana.Hint k ObeliskPairing.Majorana.Majorana.port) =
      ObeliskPairing.Majorana.Majorana.readW ObeliskPairing.Majorana.Majorana.wRe ObeliskPairing.Majorana.Majorana.B6
        (ObeliskPairing.Majorana.Majorana.adPow (ObeliskPairing.Majorana.Majorana.maj 6)
          ObeliskPairing.Majorana.Majorana.Hint k ObeliskPairing.Majorana.Majorana.port) ∧
    ObeliskPairing.Majorana.Majorana.readW ObeliskPairing.Majorana.Majorana.wIm ObeliskPairing.Majorana.Majorana.A6
        (ObeliskPairing.Majorana.Majorana.adPow (ObeliskPairing.Majorana.Majorana.maj 6)
          ObeliskPairing.Majorana.Majorana.Hint k ObeliskPairing.Majorana.Majorana.port) =
      ObeliskPairing.Majorana.Majorana.readW ObeliskPairing.Majorana.Majorana.wIm ObeliskPairing.Majorana.Majorana.B6
        (ObeliskPairing.Majorana.Majorana.adPow (ObeliskPairing.Majorana.Majorana.maj 6)
          ObeliskPairing.Majorana.Majorana.Hint k ObeliskPairing.Majorana.Majorana.port)
-/
#guard_msgs in
#check ObeliskPairing.Majorana.Majorana.Hint_blind_AB

/--
info: 'ObeliskPairing.Majorana.Majorana.Hsep_moves_port' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Majorana.Majorana.Hsep_moves_port

/--
info: ObeliskPairing.Majorana.Majorana.Hsep_moves_port :
  (ObeliskPairing.Majorana.Majorana.adPow (ObeliskPairing.Majorana.Majorana.maj 6) ObeliskPairing.Majorana.Majorana.Hsep
          1 ObeliskPairing.Majorana.Majorana.port).coeff
      24 ≠
    0
-/
#guard_msgs in
#check ObeliskPairing.Majorana.Majorana.Hsep_moves_port

/--
info: 'ObeliskPairing.Majorana.Majorana.Hsep_sees_C' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Majorana.Majorana.Hsep_sees_C

/--
info: ObeliskPairing.Majorana.Majorana.Hsep_sees_C :
  ObeliskPairing.Majorana.Majorana.readW ObeliskPairing.Majorana.Majorana.wIm ObeliskPairing.Majorana.Majorana.A6
        (ObeliskPairing.Majorana.Majorana.adPow (ObeliskPairing.Majorana.Majorana.maj 6)
          ObeliskPairing.Majorana.Majorana.Hsep 1 ObeliskPairing.Majorana.Majorana.port) =
      0 ∧
    ObeliskPairing.Majorana.Majorana.readW ObeliskPairing.Majorana.Majorana.wIm ObeliskPairing.Majorana.Majorana.C6
          (ObeliskPairing.Majorana.Majorana.adPow (ObeliskPairing.Majorana.Majorana.maj 6)
            ObeliskPairing.Majorana.Majorana.Hsep 1 ObeliskPairing.Majorana.Majorana.port) =
        -2 ∧
      ObeliskPairing.Majorana.Majorana.readW ObeliskPairing.Majorana.Majorana.wRe ObeliskPairing.Majorana.Majorana.C6
          (ObeliskPairing.Majorana.Majorana.adPow (ObeliskPairing.Majorana.Majorana.maj 6)
            ObeliskPairing.Majorana.Majorana.Hsep 1 ObeliskPairing.Majorana.Majorana.port) =
        0
-/
#guard_msgs in
#check ObeliskPairing.Majorana.Majorana.Hsep_sees_C

/--
info: 'ObeliskPairing.Majorana.Majorana.Hcpl_sees_AB' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Majorana.Majorana.Hcpl_sees_AB

/--
info: ObeliskPairing.Majorana.Majorana.Hcpl_sees_AB :
  ObeliskPairing.Majorana.Majorana.readW ObeliskPairing.Majorana.Majorana.wIm ObeliskPairing.Majorana.Majorana.A6
        (ObeliskPairing.Majorana.Majorana.adPow (ObeliskPairing.Majorana.Majorana.maj 6)
          ObeliskPairing.Majorana.Majorana.Hcpl 2 ObeliskPairing.Majorana.Majorana.port) =
      -4 ∧
    ObeliskPairing.Majorana.Majorana.readW ObeliskPairing.Majorana.Majorana.wIm ObeliskPairing.Majorana.Majorana.B6
          (ObeliskPairing.Majorana.Majorana.adPow (ObeliskPairing.Majorana.Majorana.maj 6)
            ObeliskPairing.Majorana.Majorana.Hcpl 2 ObeliskPairing.Majorana.Majorana.port) =
        0 ∧
      ObeliskPairing.Majorana.Majorana.readW ObeliskPairing.Majorana.Majorana.wRe ObeliskPairing.Majorana.Majorana.A6
            (ObeliskPairing.Majorana.Majorana.adPow (ObeliskPairing.Majorana.Majorana.maj 6)
              ObeliskPairing.Majorana.Majorana.Hcpl 2 ObeliskPairing.Majorana.Majorana.port) =
          0 ∧
        ObeliskPairing.Majorana.Majorana.readW ObeliskPairing.Majorana.Majorana.wRe ObeliskPairing.Majorana.Majorana.B6
            (ObeliskPairing.Majorana.Majorana.adPow (ObeliskPairing.Majorana.Majorana.maj 6)
              ObeliskPairing.Majorana.Majorana.Hcpl 2 ObeliskPairing.Majorana.Majorana.port) =
          0
-/
#guard_msgs in
#check ObeliskPairing.Majorana.Majorana.Hcpl_sees_AB

/-! ## Obelisk.Readings.Pairing.Majorana — `Obelisk/Readings/Pairing/Majorana.lean` -/

/--
info: structure ObeliskPairing.Majorana.Majorana.LocalAlgebra (S Op : Type) : Type
number of parameters: 2
fields:
  ObeliskPairing.Majorana.Majorana.LocalAlgebra.zero : Op
  ObeliskPairing.Majorana.Majorana.LocalAlgebra.add : Op → Op → Op
  ObeliskPairing.Majorana.Majorana.LocalAlgebra.br : Op → Op → Op
  ObeliskPairing.Majorana.Majorana.LocalAlgebra.SuppIn : Op → (S → Prop) → Prop
  ObeliskPairing.Majorana.Majorana.LocalAlgebra.mono : ∀ {a : Op} {X Y : S → Prop},
      self.SuppIn a X → (∀ (s : S), X s → Y s) → self.SuppIn a Y
  ObeliskPairing.Majorana.Majorana.LocalAlgebra.zero_supp : ∀ (X : S → Prop), self.SuppIn self.zero X
  ObeliskPairing.Majorana.Majorana.LocalAlgebra.add_supp : ∀ {a b : Op} {X : S → Prop},
      self.SuppIn a X → self.SuppIn b X → self.SuppIn (self.add a b) X
  ObeliskPairing.Majorana.Majorana.LocalAlgebra.br_supp : ∀ {a b : Op} {X Y : S → Prop},
      self.SuppIn a X → self.SuppIn b Y → self.SuppIn (self.br a b) fun (s : S) => X s ∨ Y s
  ObeliskPairing.Majorana.Majorana.LocalAlgebra.br_disjoint : ∀ {a b : Op} {X Y : S → Prop},
      self.SuppIn a X → self.SuppIn b Y → (∀ (s : S), ¬(X s ∧ Y s)) → self.br a b = self.zero
constructor:
  ObeliskPairing.Majorana.Majorana.LocalAlgebra.mk {S Op : Type} (zero : Op) (add br : Op → Op → Op)
    (SuppIn : Op → (S → Prop) → Prop)
    (mono : ∀ {a : Op} {X Y : S → Prop}, SuppIn a X → (∀ (s : S), X s → Y s) → SuppIn a Y)
    (zero_supp : ∀ (X : S → Prop), SuppIn zero X)
    (add_supp : ∀ {a b : Op} {X : S → Prop}, SuppIn a X → SuppIn b X → SuppIn (add a b) X)
    (br_supp : ∀ {a b : Op} {X Y : S → Prop}, SuppIn a X → SuppIn b Y → SuppIn (br a b) fun (s : S) => X s ∨ Y s)
    (br_disjoint : ∀ {a b : Op} {X Y : S → Prop}, SuppIn a X → SuppIn b Y → (∀ (s : S), ¬(X s ∧ Y s)) → br a b = zero) :
    ObeliskPairing.Majorana.Majorana.LocalAlgebra S Op
-/
#guard_msgs in
#print ObeliskPairing.Majorana.Majorana.LocalAlgebra

/--
info: structure ObeliskPairing.Majorana.Majorana.Op (n : Nat) : Type
number of parameters: 1
fields:
  ObeliskPairing.Majorana.Majorana.Op.coeff : Nat → Int
  ObeliskPairing.Majorana.Majorana.Op.inBox : ∀ (m : Nat), self.coeff m ≠ 0 → m < 2 ^ n
  ObeliskPairing.Majorana.Majorana.Op.even : ∀ (m : Nat),
      self.coeff m ≠ 0 → ObeliskPairing.Majorana.Majorana.par n m = false
constructor:
  ObeliskPairing.Majorana.Majorana.Op.mk {n : Nat} (coeff : Nat → Int) (inBox : ∀ (m : Nat), coeff m ≠ 0 → m < 2 ^ n)
    (even : ∀ (m : Nat), coeff m ≠ 0 → ObeliskPairing.Majorana.Majorana.par n m = false) :
    ObeliskPairing.Majorana.Majorana.Op n
-/
#guard_msgs in
#print ObeliskPairing.Majorana.Majorana.Op

/--
info: structure ObeliskPairing.Majorana.Majorana.FOp (n : Nat) : Type
number of parameters: 1
fields:
  ObeliskPairing.Majorana.Majorana.FOp.coeff : Nat → Int
  ObeliskPairing.Majorana.Majorana.FOp.inBox : ∀ (m : Nat), self.coeff m ≠ 0 → m < 2 ^ n
constructor:
  ObeliskPairing.Majorana.Majorana.FOp.mk {n : Nat} (coeff : Nat → Int) (inBox : ∀ (m : Nat), coeff m ≠ 0 → m < 2 ^ n) :
    ObeliskPairing.Majorana.Majorana.FOp n
-/
#guard_msgs in
#print ObeliskPairing.Majorana.Majorana.FOp
