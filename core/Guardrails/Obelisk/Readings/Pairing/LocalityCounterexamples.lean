import Obelisk.Readings.Pairing.LocalityCounterexamples

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## Obelisk.Readings.Pairing.LocalityCounterexamples — `core/Obelisk/Readings/Pairing/LocalityCounterexamples.lean` -/

/--
info: @[reducible] def ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.LocalAlgebra : Type → Type → Type :=
fun (S Op : Type) => Obelisk.Readings.Locality.LocalAlgebra S Op
-/
#guard_msgs in
#print ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.LocalAlgebra

/--
info: @[reducible] def ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.nbhd : {S : Type} →
  (S → S → Prop) → (S → Prop) → S → Prop :=
fun {S : Type} (adj : S → S → Prop) (X : S → Prop) => Obelisk.Readings.Locality.nbhd adj X
-/
#guard_msgs in
#print ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.nbhd

/--
info: @[reducible] def ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.ball : {S : Type} →
  (S → S → Prop) → Nat → (S → Prop) → S → Prop :=
fun {S : Type} (adj : S → S → Prop) => Obelisk.Readings.Locality.ball adj
-/
#guard_msgs in
#print ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.ball

/--
info: @[reducible] def ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.IsLocal : {S : Type} →
  (S → S → Prop) → (S → Prop) → Prop :=
fun {S : Type} (adj : S → S → Prop) (T : S → Prop) => Obelisk.Readings.Locality.IsLocal adj T
-/
#guard_msgs in
#print ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.IsLocal

/--
info: @[reducible] def ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.ad : {S Op : Type} →
  ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.LocalAlgebra S Op → List (Op × (S → Prop)) → Op → Op :=
fun {S Op : Type} (A : ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.LocalAlgebra S Op)
    (H : List (Op × (S → Prop))) (a : Op) =>
  Obelisk.Readings.Locality.ad A H a
-/
#guard_msgs in
#print ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.ad

/--
info: @[reducible] def ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.adPow : {S Op : Type} →
  ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.LocalAlgebra S Op →
    List (Op × (S → Prop)) → Nat → Op → Op :=
fun {S Op : Type} (A : ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.LocalAlgebra S Op)
    (H : List (Op × (S → Prop))) =>
  Obelisk.Readings.Locality.adPow A H
-/
#guard_msgs in
#print ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.adPow

/--
info: 'ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.ad_supp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.ad_supp

/--
info: ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.ad_supp {S Op : Type}
  (A : ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.LocalAlgebra S Op) (adj : S → S → Prop)
  (H : List (Op × (S → Prop)))
  (hH :
    ∀ (t : Op × (S → Prop)),
      t ∈ H → A.SuppIn t.fst t.snd ∧ ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.IsLocal adj t.snd)
  (a : Op) (X : S → Prop) (ha : A.SuppIn a X) :
  A.SuppIn (ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.ad A H a)
    (ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.nbhd adj X)
-/
#guard_msgs in
#check ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.ad_supp

/--
info: 'ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.adPow_supp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.adPow_supp

/--
info: ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.adPow_supp {S Op : Type}
  (A : ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.LocalAlgebra S Op) (adj : S → S → Prop)
  (H : List (Op × (S → Prop)))
  (hH :
    ∀ (t : Op × (S → Prop)),
      t ∈ H → A.SuppIn t.fst t.snd ∧ ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.IsLocal adj t.snd)
  (a : Op) (X : S → Prop) (ha : A.SuppIn a X) (k : Nat) :
  A.SuppIn (ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.adPow A H k a)
    (ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.ball adj k X)
-/
#guard_msgs in
#check ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.adPow_supp

/--
info: def ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.trivialAlg : (S Op : Type) →
  Op → (Op → Op → Op) → ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.LocalAlgebra S Op :=
fun (S Op : Type) (z : Op) (plus : Op → Op → Op) =>
  { zero := z, add := plus, br := fun (x x_1 : Op) => z, SuppIn := fun (x : Op) (x_1 : S → Prop) => True, mono := ⋯,
    zero_supp := ⋯, add_supp := ⋯, br_supp := ⋯, br_disjoint := ⋯ }
-/
#guard_msgs in
#print ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.trivialAlg

/--
info: 'ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.trivialAlg_cone_empty' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.trivialAlg_cone_empty

/--
info: ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.trivialAlg_cone_empty {S Op : Type} (z : Op)
  (plus : Op → Op → Op) (H : List (Op × (S → Prop))) (a : Op) (k : Nat) :
  (ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.trivialAlg S Op z plus).SuppIn
    (ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.adPow
      (ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.trivialAlg S Op z plus) H k a)
    fun (x : S) => False
-/
#guard_msgs in
#check ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.trivialAlg_cone_empty

/--
info: 'ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.allSupp_forces_abelian' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.allSupp_forces_abelian

/--
info: ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.allSupp_forces_abelian {S Op : Type}
  (A : ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.LocalAlgebra S Op)
  (h : ∀ (a : Op) (X : S → Prop), A.SuppIn a X) (a b : Op) : A.br a b = A.zero
-/
#guard_msgs in
#check ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.allSupp_forces_abelian

/--
info: def ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.onlyZeroAlg : (S : Type) →
  ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.LocalAlgebra S Int :=
fun (S : Type) =>
  { zero := 0, add := fun (x1 x2 : Int) => x1 + x2, br := fun (x1 x2 : Int) => x1 * x2,
    SuppIn := fun (a : Int) (x : S → Prop) => a = 0, mono := ⋯, zero_supp := ⋯, add_supp := ⋯, br_supp := ⋯,
    br_disjoint := ⋯ }
-/
#guard_msgs in
#print ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.onlyZeroAlg

/--
info: 'ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.onlyZeroAlg_br_nonzero' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.onlyZeroAlg_br_nonzero

/--
info: ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.onlyZeroAlg_br_nonzero :
  (ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.onlyZeroAlg Nat).br 2 3 ≠
    (ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.onlyZeroAlg Nat).zero
-/
#guard_msgs in
#check ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.onlyZeroAlg_br_nonzero

/--
info: def ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.listAlg : ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.LocalAlgebra
  Nat (List Nat) :=
{ zero := [], add := fun (x1 x2 : List Nat) => x1 ++ x2,
  br := fun (a b : List Nat) => if (a.any fun (s : Nat) => b.contains s) = true then a ++ b else [],
  SuppIn := fun (a : List Nat) (X : Nat → Prop) => ∀ (s : Nat), s ∈ a → X s,
  mono := @ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.listAlg._proof_1,
  zero_supp := ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.listAlg._proof_2,
  add_supp := @ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.listAlg._proof_3,
  br_supp := @ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.listAlg._proof_4,
  br_disjoint := @ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.listAlg._proof_5 }
-/
#guard_msgs in
#print ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.listAlg

/--
info: def ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.chainAdj : Nat → Nat → Prop :=
fun (t s : Nat) => s = t + 1 ∨ t = s + 1
-/
#guard_msgs in
#print ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.chainAdj

/--
info: def ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.chainH : Nat → List (List Nat × (Nat → Prop)) :=
fun (n : Nat) => List.map (fun (i : Nat) => ([i, i + 1], fun (s : Nat) => s = i ∨ s = i + 1)) (List.range n)
-/
#guard_msgs in
#print ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.chainH

/--
info: 'ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.chainH_ok' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.chainH_ok

/--
info: ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.chainH_ok (n : Nat) (t : List Nat × (Nat → Prop)) :
  t ∈ ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.chainH n →
    ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.listAlg.SuppIn t.fst t.snd ∧
      ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.IsLocal
        ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.chainAdj t.snd
-/
#guard_msgs in
#check ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.chainH_ok

/--
info: 'ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.chain_cone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.chain_cone

/--
info: ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.chain_cone (k : Nat) :
  ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.listAlg.SuppIn
    (ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.adPow
      ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.listAlg
      (ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.chainH 10) k [0])
    (ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.ball
      ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.chainAdj k fun (s : Nat) => s = 0)
-/
#guard_msgs in
#check ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.chain_cone

/--
info: 'ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.ball2_not3' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.ball2_not3

/--
info: ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.ball2_not3 :
  ¬ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.ball
      ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.chainAdj 2 (fun (s : Nat) => s = 0) 3
-/
#guard_msgs in
#check ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.ball2_not3

/--
info: 'ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.chain_cone_tight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.chain_cone_tight

/--
info: ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.chain_cone_tight :
  ¬ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.listAlg.SuppIn
      (ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.adPow
        ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.listAlg
        (ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.chainH 10) 3 [0])
      (ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.ball
        ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.chainAdj 2 fun (s : Nat) => s = 0)
-/
#guard_msgs in
#check ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.chain_cone_tight

/--
info: 'ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.complete_local' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.complete_local

/--
info: ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.complete_local {S : Type} (T : S → Prop) :
  ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.IsLocal (fun (x x_1 : S) => True) T
-/
#guard_msgs in
#check ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.complete_local

/--
info: 'ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.complete_ball_one' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.complete_ball_one

/--
info: ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.complete_ball_one {S : Type} (X : S → Prop) (x : S)
  (hx : X x) (s : S) :
  ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.ball (fun (x x_1 : S) => True) 1 X s
-/
#guard_msgs in
#check ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.complete_ball_one

/--
info: 'ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.paired_ball_one' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.paired_ball_one

/--
info: ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.paired_ball_one {S : Type} (adj : S → S → Prop)
  (σ : S → S) (x : S) :
  ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.ball (fun (t s : S) => adj t s ∨ s = σ t) 1
    (fun (s : S) => s = x) (σ x)
-/
#guard_msgs in
#check ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.paired_ball_one

/--
info: 'ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.triple_not_local' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.triple_not_local

/--
info: ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.triple_not_local :
  ¬ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.IsLocal
      ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.chainAdj fun (s : Nat) => s = 0 ∨ s = 1 ∨ s = 2
-/
#guard_msgs in
#check ObeliskPairing.LocalityCounterexamples.LocalityCounterexamples.triple_not_local
