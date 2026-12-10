import Obelisk.Readings.Pairing.Locked

/-! # Guard entries for `Obelisk.Readings.Pairing.Locked`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## `Obelisk/Readings/Pairing/Locked.lean` -/

/--
info: 'ObeliskPairing.Locked.Locked.sum_map_zero' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Locked.Locked.sum_map_zero

/--
info: ObeliskPairing.Locked.Locked.sum_map_zero {α : Type} (f : α → Int) (l : List α) :
  (∀ (t : α), t ∈ l → f t = 0) → (List.map f l).sum = 0
-/
#guard_msgs in
#check ObeliskPairing.Locked.Locked.sum_map_zero

/--
info: 'ObeliskPairing.Locked.Locked.sum_map_mul' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Locked.Locked.sum_map_mul

/--
info: ObeliskPairing.Locked.Locked.sum_map_mul {α : Type} (c : Int) (f : α → Int) (l : List α) :
  (List.map (fun (t : α) => c * f t) l).sum = c * (List.map f l).sum
-/
#guard_msgs in
#check ObeliskPairing.Locked.Locked.sum_map_mul

/--
info: 'ObeliskPairing.Locked.Locked.perm_sum' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Locked.Locked.perm_sum

/--
info: ObeliskPairing.Locked.Locked.perm_sum {l1 l2 : List Int} (h : l1.Perm l2) : l1.sum = l2.sum
-/
#guard_msgs in
#check ObeliskPairing.Locked.Locked.perm_sum

/--
info: def ObeliskPairing.Locked.Locked.ipS : {S : Type} → List S → (S → Int) → (S → Int) → Int :=
fun {S : Type} (ss : List S) (u v : S → Int) => (List.map (fun (s : S) => u s * v s) ss).sum
-/
#guard_msgs in
#print ObeliskPairing.Locked.Locked.ipS

/--
info: def ObeliskPairing.Locked.Locked.ip : {C S : Type} → List C → List S → (C → S → Int) → (C → S → Int) → Int :=
fun {C S : Type} (cs : List C) (ss : List S) (f g : C → S → Int) =>
  (List.map (fun (r : C) => ObeliskPairing.Locked.Locked.ipS ss (f r) (g r)) cs).sum
-/
#guard_msgs in
#print ObeliskPairing.Locked.Locked.ip

/--
info: def ObeliskPairing.Locked.Locked.lk : {C S : Type} → [DecidableEq C] → (C → S → Int) → C → C → S → Int :=
fun {C S : Type} [DecidableEq C] (ψ : C → S → Int) (σ r : C) (s : S) => if r = σ then ψ σ s else 0
-/
#guard_msgs in
#print ObeliskPairing.Locked.Locked.lk

/--
info: def ObeliskPairing.Locked.Locked.Comb : {C S : Type} → (C → S → Int) → (C → Int) → C → S → Int :=
fun {C S : Type} (ψ : C → S → Int) (α : C → Int) (r : C) (s : S) => α r * ψ r s
-/
#guard_msgs in
#print ObeliskPairing.Locked.Locked.Comb

/--
info: def ObeliskPairing.Locked.Locked.InSpan : {C S : Type} → (C → S → Int) → (C → S → Int) → Prop :=
fun {C S : Type} (ψ x : C → S → Int) => ∃ (α : C → Int), x = ObeliskPairing.Locked.Locked.Comb ψ α
-/
#guard_msgs in
#print ObeliskPairing.Locked.Locked.InSpan

/--
info: def ObeliskPairing.Locked.Locked.port : {C S : Type} → ((S → Int) → S → Int) → (C → S → Int) → C → S → Int :=
fun {C S : Type} (O : (S → Int) → S → Int) (x : C → S → Int) (r : C) => O (x r)
-/
#guard_msgs in
#print ObeliskPairing.Locked.Locked.port

/--
info: 'ObeliskPairing.Locked.Locked.ipS_smul_left' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Locked.Locked.ipS_smul_left

/--
info: ObeliskPairing.Locked.Locked.ipS_smul_left {S : Type} (ss : List S) (c : Int) (u v : S → Int) :
  ObeliskPairing.Locked.Locked.ipS ss (fun (s : S) => c * u s) v = c * ObeliskPairing.Locked.Locked.ipS ss u v
-/
#guard_msgs in
#check ObeliskPairing.Locked.Locked.ipS_smul_left

/--
info: 'ObeliskPairing.Locked.Locked.ipS_smul_right' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Locked.Locked.ipS_smul_right

/--
info: ObeliskPairing.Locked.Locked.ipS_smul_right {S : Type} (ss : List S) (c : Int) (u v : S → Int) :
  (ObeliskPairing.Locked.Locked.ipS ss u fun (s : S) => c * v s) = c * ObeliskPairing.Locked.Locked.ipS ss u v
-/
#guard_msgs in
#check ObeliskPairing.Locked.Locked.ipS_smul_right

/--
info: 'ObeliskPairing.Locked.Locked.ipS_comm' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Locked.Locked.ipS_comm

/--
info: ObeliskPairing.Locked.Locked.ipS_comm {S : Type} (ss : List S) (u v : S → Int) :
  ObeliskPairing.Locked.Locked.ipS ss u v = ObeliskPairing.Locked.Locked.ipS ss v u
-/
#guard_msgs in
#check ObeliskPairing.Locked.Locked.ipS_comm

/--
info: 'ObeliskPairing.Locked.Locked.ipS_zero_right' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Locked.Locked.ipS_zero_right

/--
info: ObeliskPairing.Locked.Locked.ipS_zero_right {S : Type} (ss : List S) (u : S → Int) :
  (ObeliskPairing.Locked.Locked.ipS ss u fun (x : S) => 0) = 0
-/
#guard_msgs in
#check ObeliskPairing.Locked.Locked.ipS_zero_right

/--
info: 'ObeliskPairing.Locked.Locked.lk_orth' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Locked.Locked.lk_orth

/--
info: ObeliskPairing.Locked.Locked.lk_orth {C S : Type} [DecidableEq C] (cs : List C) (ss : List S) (ψ : C → S → Int)
  {σ σ' : C} (hne : σ ≠ σ') :
  ObeliskPairing.Locked.Locked.ip cs ss (ObeliskPairing.Locked.Locked.lk ψ σ) (ObeliskPairing.Locked.Locked.lk ψ σ') = 0
-/
#guard_msgs in
#check ObeliskPairing.Locked.Locked.lk_orth

/--
info: def ObeliskPairing.Locked.Locked.coef : {C S : Type} → List S → (C → S → Int) → (C → S → Int) → C → Int :=
fun {C S : Type} (ss : List S) (ψ x : C → S → Int) (σ : C) => ObeliskPairing.Locked.Locked.ipS ss (ψ σ) (x σ)
-/
#guard_msgs in
#print ObeliskPairing.Locked.Locked.coef

/--
info: def ObeliskPairing.Locked.Locked.gated : {C S : Type} →
  List S → (C → S → Int) → (C → C) → (C → Bool) → (C → S → Int) → C → S → Int :=
fun {C S : Type} (ss : List S) (ψ : C → S → Int) (m : C → C) (g : C → Bool) (x : C → S → Int) (r : C) (s : S) =>
  (if g r = true then ObeliskPairing.Locked.Locked.coef ss ψ x (m r) else 0) * ψ r s
-/
#guard_msgs in
#print ObeliskPairing.Locked.Locked.gated

/--
info: 'ObeliskPairing.Locked.Locked.gated_inSpan' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskPairing.Locked.Locked.gated_inSpan

/--
info: ObeliskPairing.Locked.Locked.gated_inSpan {C S : Type} [DecidableEq C] (ss : List S) (ψ : C → S → Int) (m : C → C)
  (g : C → Bool) (x : C → S → Int) :
  ObeliskPairing.Locked.Locked.InSpan ψ (ObeliskPairing.Locked.Locked.gated ss ψ m g x)
-/
#guard_msgs in
#check ObeliskPairing.Locked.Locked.gated_inSpan

/--
info: 'ObeliskPairing.Locked.Locked.gated_symm' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Locked.Locked.gated_symm

/--
info: ObeliskPairing.Locked.Locked.gated_symm {C S : Type} [DecidableEq C] (cs : List C) (ss : List S) (ψ : C → S → Int)
  (m : C → C) (g : C → Bool) (hm : ∀ (r : C), m (m r) = r) (hg : ∀ (r : C), g (m r) = g r)
  (hperm : (List.map m cs).Perm cs) (x y : C → S → Int) :
  ObeliskPairing.Locked.Locked.ip cs ss (ObeliskPairing.Locked.Locked.gated ss ψ m g x) y =
    ObeliskPairing.Locked.Locked.ip cs ss x (ObeliskPairing.Locked.Locked.gated ss ψ m g y)
-/
#guard_msgs in
#check ObeliskPairing.Locked.Locked.gated_symm

/--
info: 'ObeliskPairing.Locked.Locked.coef_lk' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Locked.Locked.coef_lk

/--
info: ObeliskPairing.Locked.Locked.coef_lk {C S : Type} [DecidableEq C] (ss : List S) (ψ : C → S → Int) (m : C → C)
  (hm : ∀ (r : C), m (m r) = r) (σ r : C) :
  ObeliskPairing.Locked.Locked.coef ss ψ (ObeliskPairing.Locked.Locked.lk ψ σ) (m r) =
    if r = m σ then ObeliskPairing.Locked.Locked.ipS ss (ψ σ) (ψ σ) else 0
-/
#guard_msgs in
#check ObeliskPairing.Locked.Locked.coef_lk

/--
info: 'ObeliskPairing.Locked.Locked.gated_lk' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Locked.Locked.gated_lk

/--
info: ObeliskPairing.Locked.Locked.gated_lk {C S : Type} [DecidableEq C] (ss : List S) (ψ : C → S → Int) (m : C → C)
  (g : C → Bool) (hm : ∀ (r : C), m (m r) = r) (σ : C) :
  ObeliskPairing.Locked.Locked.gated ss ψ m g (ObeliskPairing.Locked.Locked.lk ψ σ) = fun (r : C) (s : S) =>
    (if g (m σ) = true then ObeliskPairing.Locked.Locked.ipS ss (ψ σ) (ψ σ) else 0) *
      ObeliskPairing.Locked.Locked.lk ψ (m σ) r s
-/
#guard_msgs in
#check ObeliskPairing.Locked.Locked.gated_lk

/--
info: def ObeliskPairing.Locked.Locked.Hpow : {X : Type} → (X → X) → Nat → X → X :=
fun {X : Type} (H : X → X) (x : Nat) (x_1 : X) =>
  Nat.brecOn (motive := fun (x : Nat) => X → X) x (ObeliskPairing.Locked.Locked.Hpow._f H) x_1
-/
#guard_msgs in
#print ObeliskPairing.Locked.Locked.Hpow

/--
info: 'ObeliskPairing.Locked.Locked.Hpow_succ'' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskPairing.Locked.Locked.Hpow_succ'

/--
info: ObeliskPairing.Locked.Locked.Hpow_succ' {X : Type} (H : X → X) (k : Nat) (x : X) :
  ObeliskPairing.Locked.Locked.Hpow H (k + 1) x = ObeliskPairing.Locked.Locked.Hpow H k (H x)
-/
#guard_msgs in
#check ObeliskPairing.Locked.Locked.Hpow_succ'

/--
info: 'ObeliskPairing.Locked.Locked.span_iter' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskPairing.Locked.Locked.span_iter

/--
info: ObeliskPairing.Locked.Locked.span_iter {C S : Type} [DecidableEq C] (ψ : C → S → Int) (H : (C → S → Int) → C → S → Int)
  (hspan : ∀ (x : C → S → Int), ObeliskPairing.Locked.Locked.InSpan ψ x → ObeliskPairing.Locked.Locked.InSpan ψ (H x))
  (k : Nat) (x : C → S → Int) :
  ObeliskPairing.Locked.Locked.InSpan ψ x →
    ObeliskPairing.Locked.Locked.InSpan ψ (ObeliskPairing.Locked.Locked.Hpow H k x)
-/
#guard_msgs in
#check ObeliskPairing.Locked.Locked.span_iter

/--
info: 'ObeliskPairing.Locked.Locked.diag_reading' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Locked.Locked.diag_reading

/--
info: ObeliskPairing.Locked.Locked.diag_reading {C S : Type} [DecidableEq C] (cs : List C) (ss : List S) (ψ : C → S → Int)
  (O : (S → Int) → S → Int) (hO : ∀ (c : Int) (u : S → Int), (O fun (s : S) => c * u s) = fun (s : S) => c * O u s)
  (α β : C → Int) :
  ObeliskPairing.Locked.Locked.ip cs ss (ObeliskPairing.Locked.Locked.Comb ψ α)
      (ObeliskPairing.Locked.Locked.port O (ObeliskPairing.Locked.Locked.Comb ψ β)) =
    (List.map (fun (r : C) => α r * β r * ObeliskPairing.Locked.Locked.ipS ss (ψ r) (O (ψ r))) cs).sum
-/
#guard_msgs in
#check ObeliskPairing.Locked.Locked.diag_reading

/--
info: 'ObeliskPairing.Locked.Locked.locked_reading' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Locked.Locked.locked_reading

/--
info: ObeliskPairing.Locked.Locked.locked_reading {C S : Type} [DecidableEq C] (cs : List C) (ss : List S) (ψ : C → S → Int)
  (O : (S → Int) → S → Int) (hO : ∀ (c : Int) (u : S → Int), (O fun (s : S) => c * u s) = fun (s : S) => c * O u s)
  (H : (C → S → Int) → C → S → Int)
  (hspan : ∀ (x : C → S → Int), ObeliskPairing.Locked.Locked.InSpan ψ x → ObeliskPairing.Locked.Locked.InSpan ψ (H x))
  (a b : C → S → Int) (ha : ObeliskPairing.Locked.Locked.InSpan ψ a) (hb : ObeliskPairing.Locked.Locked.InSpan ψ b)
  (k j : Nat) :
  ∃ (α : C → Int),
    ∃ (β : C → Int),
      ObeliskPairing.Locked.Locked.Hpow H j a = ObeliskPairing.Locked.Locked.Comb ψ α ∧
        ObeliskPairing.Locked.Locked.Hpow H (k - j) b = ObeliskPairing.Locked.Locked.Comb ψ β ∧
          ObeliskPairing.Locked.Locked.ip cs ss (ObeliskPairing.Locked.Locked.Hpow H j a)
              (ObeliskPairing.Locked.Locked.port O (ObeliskPairing.Locked.Locked.Hpow H (k - j) b)) =
            (List.map (fun (r : C) => α r * β r * ObeliskPairing.Locked.Locked.ipS ss (ψ r) (O (ψ r))) cs).sum
-/
#guard_msgs in
#check ObeliskPairing.Locked.Locked.locked_reading

/--
info: 'ObeliskPairing.Locked.Locked.herm_shift' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskPairing.Locked.Locked.herm_shift

/--
info: ObeliskPairing.Locked.Locked.herm_shift {C S : Type} [DecidableEq C] (cs : List C) (ss : List S)
  (H : (C → S → Int) → C → S → Int)
  (hH :
    ∀ (x y : C → S → Int),
      ObeliskPairing.Locked.Locked.ip cs ss (H x) y = ObeliskPairing.Locked.Locked.ip cs ss x (H y))
  (j : Nat) (x y : C → S → Int) :
  ObeliskPairing.Locked.Locked.ip cs ss (ObeliskPairing.Locked.Locked.Hpow H j x) y =
    ObeliskPairing.Locked.Locked.ip cs ss x (ObeliskPairing.Locked.Locked.Hpow H j y)
-/
#guard_msgs in
#check ObeliskPairing.Locked.Locked.herm_shift

/--
info: 'ObeliskPairing.Locked.Locked.locked_transcript' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Locked.Locked.locked_transcript

/--
info: ObeliskPairing.Locked.Locked.locked_transcript {C S : Type} [DecidableEq C] (cs : List C) (ss : List S)
  (ψ : C → S → Int) (O : (S → Int) → S → Int)
  (hO : ∀ (c : Int) (u : S → Int), (O fun (s : S) => c * u s) = fun (s : S) => c * O u s)
  (H : (C → S → Int) → C → S → Int)
  (hspan : ∀ (x : C → S → Int), ObeliskPairing.Locked.Locked.InSpan ψ x → ObeliskPairing.Locked.Locked.InSpan ψ (H x))
  (hH :
    ∀ (x y : C → S → Int),
      ObeliskPairing.Locked.Locked.ip cs ss (H x) y = ObeliskPairing.Locked.Locked.ip cs ss x (H y))
  (a b : C → S → Int) (ha : ObeliskPairing.Locked.Locked.InSpan ψ a) (hb : ObeliskPairing.Locked.Locked.InSpan ψ b)
  (k j : Nat) :
  ∃ (α : C → Int),
    ∃ (β : C → Int),
      ObeliskPairing.Locked.Locked.Hpow H j a = ObeliskPairing.Locked.Locked.Comb ψ α ∧
        ObeliskPairing.Locked.Locked.Hpow H (k - j) b = ObeliskPairing.Locked.Locked.Comb ψ β ∧
          ObeliskPairing.Locked.Locked.ip cs ss a
              (ObeliskPairing.Locked.Locked.Hpow H j
                (ObeliskPairing.Locked.Locked.port O (ObeliskPairing.Locked.Locked.Hpow H (k - j) b))) =
            (List.map (fun (r : C) => α r * β r * ObeliskPairing.Locked.Locked.ipS ss (ψ r) (O (ψ r))) cs).sum
-/
#guard_msgs in
#check ObeliskPairing.Locked.Locked.locked_transcript

/--
info: def ObeliskPairing.Locked.Locked.sg : Bool → Bool → Int :=
fun (a b : Bool) => if a = b then 0 else if b = true then 1 else -1
-/
#guard_msgs in
#print ObeliskPairing.Locked.Locked.sg

/--
info: def ObeliskPairing.Locked.Locked.bit : Fin 16 → Nat → Bool :=
fun (s : Fin 16) (q : Nat) => (↑s : Nat).testBit q
-/
#guard_msgs in
#print ObeliskPairing.Locked.Locked.bit

/--
info: def ObeliskPairing.Locked.Locked.psiA : Fin 16 → Int :=
fun (s : Fin 16) =>
  ObeliskPairing.Locked.Locked.sg (ObeliskPairing.Locked.Locked.bit s 0) (ObeliskPairing.Locked.Locked.bit s 1) *
    ObeliskPairing.Locked.Locked.sg (ObeliskPairing.Locked.Locked.bit s 2) (ObeliskPairing.Locked.Locked.bit s 3)
-/
#guard_msgs in
#print ObeliskPairing.Locked.Locked.psiA

/--
info: def ObeliskPairing.Locked.Locked.psiB : Fin 16 → Int :=
fun (s : Fin 16) =>
  ObeliskPairing.Locked.Locked.sg (ObeliskPairing.Locked.Locked.bit s 0) (ObeliskPairing.Locked.Locked.bit s 2) *
    ObeliskPairing.Locked.Locked.sg (ObeliskPairing.Locked.Locked.bit s 1) (ObeliskPairing.Locked.Locked.bit s 3)
-/
#guard_msgs in
#print ObeliskPairing.Locked.Locked.psiB

/--
info: def ObeliskPairing.Locked.Locked.psi : Fin 2 → Fin 16 → Int :=
fun (c : Fin 2) => if c = 0 then ObeliskPairing.Locked.Locked.psiA else ObeliskPairing.Locked.Locked.psiB
-/
#guard_msgs in
#print ObeliskPairing.Locked.Locked.psi

/--
info: def ObeliskPairing.Locked.Locked.cs2 : List (Fin 2) :=
List.finRange 2
-/
#guard_msgs in
#print ObeliskPairing.Locked.Locked.cs2

/--
info: def ObeliskPairing.Locked.Locked.ss16 : List (Fin 16) :=
List.finRange 16
-/
#guard_msgs in
#print ObeliskPairing.Locked.Locked.ss16

/--
info: 'ObeliskPairing.Locked.Locked.spin_overlap' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Locked.Locked.spin_overlap

/--
info: ObeliskPairing.Locked.Locked.spin_overlap :
  ObeliskPairing.Locked.Locked.ipS ObeliskPairing.Locked.Locked.ss16 ObeliskPairing.Locked.Locked.psiA
        ObeliskPairing.Locked.Locked.psiA =
      4 ∧
    ObeliskPairing.Locked.Locked.ipS ObeliskPairing.Locked.Locked.ss16 ObeliskPairing.Locked.Locked.psiB
          ObeliskPairing.Locked.Locked.psiB =
        4 ∧
      ObeliskPairing.Locked.Locked.ipS ObeliskPairing.Locked.Locked.ss16 ObeliskPairing.Locked.Locked.psiA
          ObeliskPairing.Locked.Locked.psiB =
        2
-/
#guard_msgs in
#check ObeliskPairing.Locked.Locked.spin_overlap

/--
info: def ObeliskPairing.Locked.Locked.zz : Fin 16 → Int :=
fun (s : Fin 16) => if ObeliskPairing.Locked.Locked.bit s 0 = ObeliskPairing.Locked.Locked.bit s 1 then 1 else -1
-/
#guard_msgs in
#print ObeliskPairing.Locked.Locked.zz

/--
info: def ObeliskPairing.Locked.Locked.Oz : (Fin 16 → Int) → Fin 16 → Int :=
fun (u : Fin 16 → Int) (s : Fin 16) => ObeliskPairing.Locked.Locked.zz s * u s
-/
#guard_msgs in
#print ObeliskPairing.Locked.Locked.Oz

/--
info: 'ObeliskPairing.Locked.Locked.Oz_hom' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Locked.Locked.Oz_hom

/--
info: ObeliskPairing.Locked.Locked.Oz_hom (c : Int) (u : Fin 16 → Int) :
  (ObeliskPairing.Locked.Locked.Oz fun (s : Fin 16) => c * u s) = fun (s : Fin 16) =>
    c * ObeliskPairing.Locked.Locked.Oz u s
-/
#guard_msgs in
#check ObeliskPairing.Locked.Locked.Oz_hom

/--
info: 'ObeliskPairing.Locked.Locked.spin_readings' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Locked.Locked.spin_readings

/--
info: ObeliskPairing.Locked.Locked.spin_readings :
  ObeliskPairing.Locked.Locked.ipS ObeliskPairing.Locked.Locked.ss16 ObeliskPairing.Locked.Locked.psiA
        (ObeliskPairing.Locked.Locked.Oz ObeliskPairing.Locked.Locked.psiA) =
      -4 ∧
    ObeliskPairing.Locked.Locked.ipS ObeliskPairing.Locked.Locked.ss16 ObeliskPairing.Locked.Locked.psiB
          (ObeliskPairing.Locked.Locked.Oz ObeliskPairing.Locked.Locked.psiB) =
        0 ∧
      ObeliskPairing.Locked.Locked.ipS ObeliskPairing.Locked.Locked.ss16 ObeliskPairing.Locked.Locked.psiA
          (ObeliskPairing.Locked.Locked.Oz ObeliskPairing.Locked.Locked.psiB) =
        -2
-/
#guard_msgs in
#check ObeliskPairing.Locked.Locked.spin_readings

/--
info: def ObeliskPairing.Locked.Locked.m2 : Fin 2 → Fin 2 :=
fun (c : Fin 2) => if c = 0 then 1 else 0
-/
#guard_msgs in
#print ObeliskPairing.Locked.Locked.m2

/--
info: def ObeliskPairing.Locked.Locked.g2 : Fin 2 → Bool :=
fun (x : Fin 2) => true
-/
#guard_msgs in
#print ObeliskPairing.Locked.Locked.g2

/--
info: 'ObeliskPairing.Locked.Locked.m2_inv' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Locked.Locked.m2_inv

/--
info: ObeliskPairing.Locked.Locked.m2_inv (r : Fin 2) :
  ObeliskPairing.Locked.Locked.m2 (ObeliskPairing.Locked.Locked.m2 r) = r
-/
#guard_msgs in
#check ObeliskPairing.Locked.Locked.m2_inv

/--
info: 'ObeliskPairing.Locked.Locked.m2_perm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Locked.Locked.m2_perm

/--
info: ObeliskPairing.Locked.Locked.m2_perm :
  (List.map ObeliskPairing.Locked.Locked.m2 ObeliskPairing.Locked.Locked.cs2).Perm ObeliskPairing.Locked.Locked.cs2
-/
#guard_msgs in
#check ObeliskPairing.Locked.Locked.m2_perm

/--
info: def ObeliskPairing.Locked.Locked.Hl : (Fin 2 → Fin 16 → Int) → Fin 2 → Fin 16 → Int :=
fun (x : Fin 2 → Fin 16 → Int) =>
  ObeliskPairing.Locked.Locked.gated ObeliskPairing.Locked.Locked.ss16 ObeliskPairing.Locked.Locked.psi
    ObeliskPairing.Locked.Locked.m2 ObeliskPairing.Locked.Locked.g2 x
-/
#guard_msgs in
#print ObeliskPairing.Locked.Locked.Hl

/--
info: 'ObeliskPairing.Locked.Locked.Hl_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Locked.Locked.Hl_symm

/--
info: ObeliskPairing.Locked.Locked.Hl_symm (x y : Fin 2 → Fin 16 → Int) :
  ObeliskPairing.Locked.Locked.ip ObeliskPairing.Locked.Locked.cs2 ObeliskPairing.Locked.Locked.ss16
      (ObeliskPairing.Locked.Locked.Hl x) y =
    ObeliskPairing.Locked.Locked.ip ObeliskPairing.Locked.Locked.cs2 ObeliskPairing.Locked.Locked.ss16 x
      (ObeliskPairing.Locked.Locked.Hl y)
-/
#guard_msgs in
#check ObeliskPairing.Locked.Locked.Hl_symm

/--
info: 'ObeliskPairing.Locked.Locked.locked_orth_inst' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Locked.Locked.locked_orth_inst

/--
info: ObeliskPairing.Locked.Locked.locked_orth_inst :
  ObeliskPairing.Locked.Locked.ip ObeliskPairing.Locked.Locked.cs2 ObeliskPairing.Locked.Locked.ss16
      (ObeliskPairing.Locked.Locked.lk ObeliskPairing.Locked.Locked.psi 0)
      (ObeliskPairing.Locked.Locked.lk ObeliskPairing.Locked.Locked.psi 1) =
    0
-/
#guard_msgs in
#check ObeliskPairing.Locked.Locked.locked_orth_inst

/--
info: 'ObeliskPairing.Locked.Locked.locked_mixture_inst' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Locked.Locked.locked_mixture_inst

/--
info: ObeliskPairing.Locked.Locked.locked_mixture_inst (a b : Fin 2 → Fin 16 → Int)
  (ha : ObeliskPairing.Locked.Locked.InSpan ObeliskPairing.Locked.Locked.psi a)
  (hb : ObeliskPairing.Locked.Locked.InSpan ObeliskPairing.Locked.Locked.psi b) (k j : Nat) :
  ∃ (α : Fin 2 → Int),
    ∃ (β : Fin 2 → Int),
      ObeliskPairing.Locked.Locked.Hpow ObeliskPairing.Locked.Locked.Hl j a =
          ObeliskPairing.Locked.Locked.Comb ObeliskPairing.Locked.Locked.psi α ∧
        ObeliskPairing.Locked.Locked.Hpow ObeliskPairing.Locked.Locked.Hl (k - j) b =
            ObeliskPairing.Locked.Locked.Comb ObeliskPairing.Locked.Locked.psi β ∧
          ObeliskPairing.Locked.Locked.ip ObeliskPairing.Locked.Locked.cs2 ObeliskPairing.Locked.Locked.ss16 a
              (ObeliskPairing.Locked.Locked.Hpow ObeliskPairing.Locked.Locked.Hl j
                (ObeliskPairing.Locked.Locked.port ObeliskPairing.Locked.Locked.Oz
                  (ObeliskPairing.Locked.Locked.Hpow ObeliskPairing.Locked.Locked.Hl (k - j) b))) =
            (List.map
                (fun (r : Fin 2) =>
                  α r * β r *
                    ObeliskPairing.Locked.Locked.ipS ObeliskPairing.Locked.Locked.ss16
                      (ObeliskPairing.Locked.Locked.psi r)
                      (ObeliskPairing.Locked.Locked.Oz (ObeliskPairing.Locked.Locked.psi r)))
                ObeliskPairing.Locked.Locked.cs2).sum
-/
#guard_msgs in
#check ObeliskPairing.Locked.Locked.locked_mixture_inst

/--
info: def ObeliskPairing.Locked.Locked.aAB : Fin 2 → Fin 16 → Int :=
ObeliskPairing.Locked.Locked.Comb ObeliskPairing.Locked.Locked.psi fun (x : Fin 2) => 1
-/
#guard_msgs in
#print ObeliskPairing.Locked.Locked.aAB

/--
info: 'ObeliskPairing.Locked.Locked.locked_value' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Locked.Locked.locked_value

/--
info: ObeliskPairing.Locked.Locked.locked_value :
  ObeliskPairing.Locked.Locked.ip ObeliskPairing.Locked.Locked.cs2 ObeliskPairing.Locked.Locked.ss16
      ObeliskPairing.Locked.Locked.aAB
      (ObeliskPairing.Locked.Locked.port ObeliskPairing.Locked.Locked.Oz
        (ObeliskPairing.Locked.Locked.Hl ObeliskPairing.Locked.Locked.aAB)) =
    -16
-/
#guard_msgs in
#check ObeliskPairing.Locked.Locked.locked_value

/--
info: def ObeliskPairing.Locked.Locked.sw12 : Fin 16 → Fin 16 :=
fun (s : Fin 16) => if ObeliskPairing.Locked.Locked.bit s 1 = ObeliskPairing.Locked.Locked.bit s 2 then s else s ^^^ 6
-/
#guard_msgs in
#print ObeliskPairing.Locked.Locked.sw12

/--
info: def ObeliskPairing.Locked.Locked.Hs : (Fin 2 → Fin 16 → Int) → Fin 2 → Fin 16 → Int :=
fun (x : Fin 2 → Fin 16 → Int) (r : Fin 2) (s : Fin 16) => x r (ObeliskPairing.Locked.Locked.sw12 s)
-/
#guard_msgs in
#print ObeliskPairing.Locked.Locked.Hs

/--
info: def ObeliskPairing.Locked.Locked.Ht : (Fin 2 → Fin 16 → Int) → Fin 2 → Fin 16 → Int :=
fun (x : Fin 2 → Fin 16 → Int) (r : Fin 2) (s : Fin 16) =>
  ObeliskPairing.Locked.Locked.Hl x r s + ObeliskPairing.Locked.Locked.Hs x r s
-/
#guard_msgs in
#print ObeliskPairing.Locked.Locked.Ht

/--
info: 'ObeliskPairing.Locked.Locked.slip_moves_spin' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.Locked.Locked.slip_moves_spin

/--
info: ObeliskPairing.Locked.Locked.slip_moves_spin :
  (fun (s : Fin 16) => ObeliskPairing.Locked.Locked.psiA (ObeliskPairing.Locked.Locked.sw12 s)) =
    ObeliskPairing.Locked.Locked.psiB
-/
#guard_msgs in
#check ObeliskPairing.Locked.Locked.slip_moves_spin

/--
info: 'ObeliskPairing.Locked.Locked.slip_leaves_span' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Locked.Locked.slip_leaves_span

/--
info: ObeliskPairing.Locked.Locked.slip_leaves_span :
  ¬ObeliskPairing.Locked.Locked.InSpan ObeliskPairing.Locked.Locked.psi
      (ObeliskPairing.Locked.Locked.Ht (ObeliskPairing.Locked.Locked.lk ObeliskPairing.Locked.Locked.psi 0))
-/
#guard_msgs in
#check ObeliskPairing.Locked.Locked.slip_leaves_span

/--
info: 'ObeliskPairing.Locked.Locked.slip_sees_overlap' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.Locked.Locked.slip_sees_overlap

/--
info: ObeliskPairing.Locked.Locked.slip_sees_overlap :
  ObeliskPairing.Locked.Locked.ip ObeliskPairing.Locked.Locked.cs2 ObeliskPairing.Locked.Locked.ss16
        (ObeliskPairing.Locked.Locked.lk ObeliskPairing.Locked.Locked.psi 0)
        (ObeliskPairing.Locked.Locked.Hl (ObeliskPairing.Locked.Locked.lk ObeliskPairing.Locked.Locked.psi 0)) =
      0 ∧
    ObeliskPairing.Locked.Locked.ip ObeliskPairing.Locked.Locked.cs2 ObeliskPairing.Locked.Locked.ss16
          (ObeliskPairing.Locked.Locked.lk ObeliskPairing.Locked.Locked.psi 0)
          (ObeliskPairing.Locked.Locked.Ht (ObeliskPairing.Locked.Locked.lk ObeliskPairing.Locked.Locked.psi 0)) =
        2 ∧
      ObeliskPairing.Locked.Locked.ip ObeliskPairing.Locked.Locked.cs2 ObeliskPairing.Locked.Locked.ss16
            (ObeliskPairing.Locked.Locked.lk ObeliskPairing.Locked.Locked.psi 0)
            (ObeliskPairing.Locked.Locked.port ObeliskPairing.Locked.Locked.Oz
              (ObeliskPairing.Locked.Locked.Ht (ObeliskPairing.Locked.Locked.lk ObeliskPairing.Locked.Locked.psi 0))) =
          -2 ∧
        ObeliskPairing.Locked.Locked.ip ObeliskPairing.Locked.Locked.cs2 ObeliskPairing.Locked.Locked.ss16
            ObeliskPairing.Locked.Locked.aAB
            (ObeliskPairing.Locked.Locked.port ObeliskPairing.Locked.Locked.Oz
              (ObeliskPairing.Locked.Locked.Ht ObeliskPairing.Locked.Locked.aAB)) =
          -20
-/
#guard_msgs in
#check ObeliskPairing.Locked.Locked.slip_sees_overlap
