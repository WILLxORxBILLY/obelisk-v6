import ObeliskV6.Bridges.PairingLoopSemantics

/-! # Guard entries for `ObeliskV6.Bridges.PairingLoopSemantics`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.PairingLoopSemantics — `core/ObeliskV6/Bridges/PairingLoopSemantics.lean` -/

/--
info: structure ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching (n : Nat) : Type
number of parameters: 1
fields:
  ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching.mate : Fin n → Fin n
  ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching.involutive : ∀ (i : Fin n), self.mate (self.mate i) = i
  ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching.noFixed : ∀ (i : Fin n), self.mate i ≠ i
constructor:
  ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching.mk {n : Nat} (mate : Fin n → Fin n)
    (involutive : ∀ (i : Fin n), mate (mate i) = i) (noFixed : ∀ (i : Fin n), mate i ≠ i) :
    ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching n
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching

/--
info: def ObeliskV6.Bridges.PairingLoopSemantics.encode : {n : Nat} →
  ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching n → ObeliskV6.Bridges.PairingGram.Pairing :=
fun {n : Nat} (P : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching n) =>
  List.ofFn fun (i : Fin n) => (↑(P.mate i) : Nat)
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingLoopSemantics.encode

/--
info: 'ObeliskV6.Bridges.PairingLoopSemantics.encode_length' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingLoopSemantics.encode_length

/--
info: ObeliskV6.Bridges.PairingLoopSemantics.encode_length {n : Nat}
  (P : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching n) :
  List.length (ObeliskV6.Bridges.PairingLoopSemantics.encode P) = n
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingLoopSemantics.encode_length

/--
info: 'ObeliskV6.Bridges.PairingLoopSemantics.partner_encode' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingLoopSemantics.partner_encode

/--
info: ObeliskV6.Bridges.PairingLoopSemantics.partner_encode {n : Nat}
  (P : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching n) (i : Fin n) :
  ObeliskV6.Bridges.PairingGram.partner (ObeliskV6.Bridges.PairingLoopSemantics.encode P) (↑i : Nat) =
    (↑(P.mate i) : Nat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingLoopSemantics.partner_encode

/--
info: 'ObeliskV6.Bridges.PairingLoopSemantics.partner_encode_total' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingLoopSemantics.partner_encode_total

/--
info: ObeliskV6.Bridges.PairingLoopSemantics.partner_encode_total {n : Nat}
  (P : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching n) (i : Nat) :
  ObeliskV6.Bridges.PairingGram.partner (ObeliskV6.Bridges.PairingLoopSemantics.encode P) i =
    if h : i < n then (↑(P.mate ⟨i, h⟩) : Nat) else i
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingLoopSemantics.partner_encode_total

/--
info: 'ObeliskV6.Bridges.PairingLoopSemantics.isPairing_true_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingLoopSemantics.isPairing_true_iff

/--
info: ObeliskV6.Bridges.PairingLoopSemantics.isPairing_true_iff (p : ObeliskV6.Bridges.PairingGram.Pairing) :
  ObeliskV6.Bridges.PairingGram.isPairing p = true ↔
    ∀ (i : Nat),
      i < List.length p →
        ObeliskV6.Bridges.PairingGram.partner p i < List.length p ∧
          ObeliskV6.Bridges.PairingGram.partner p i ≠ i ∧
            ObeliskV6.Bridges.PairingGram.partner p (ObeliskV6.Bridges.PairingGram.partner p i) = i
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingLoopSemantics.isPairing_true_iff

/--
info: 'ObeliskV6.Bridges.PairingLoopSemantics.isPairing_encode' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingLoopSemantics.isPairing_encode

/--
info: ObeliskV6.Bridges.PairingLoopSemantics.isPairing_encode {n : Nat}
  (P : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching n) :
  ObeliskV6.Bridges.PairingGram.isPairing (ObeliskV6.Bridges.PairingLoopSemantics.encode P) = true
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingLoopSemantics.isPairing_encode

/--
info: def ObeliskV6.Bridges.PairingLoopSemantics.ofValid : {n : Nat} →
  (p : ObeliskV6.Bridges.PairingGram.Pairing) →
    List.length p = n →
      ObeliskV6.Bridges.PairingGram.isPairing p = true → ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching n :=
fun {n : Nat} (p : ObeliskV6.Bridges.PairingGram.Pairing) (hlen : List.length p = n)
    (hp : ObeliskV6.Bridges.PairingGram.isPairing p = true) =>
  { mate := fun (i : Fin n) => ⟨ObeliskV6.Bridges.PairingGram.partner p (↑i : Nat), ⋯⟩, involutive := ⋯, noFixed := ⋯ }
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingLoopSemantics.ofValid

/--
info: 'ObeliskV6.Bridges.PairingLoopSemantics.encode_ofValid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingLoopSemantics.encode_ofValid

/--
info: ObeliskV6.Bridges.PairingLoopSemantics.encode_ofValid {n : Nat} (p : ObeliskV6.Bridges.PairingGram.Pairing)
  (hlen : List.length p = n) (hp : ObeliskV6.Bridges.PairingGram.isPairing p = true) :
  ObeliskV6.Bridges.PairingLoopSemantics.encode (ObeliskV6.Bridges.PairingLoopSemantics.ofValid p hlen hp) = p
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingLoopSemantics.encode_ofValid

/--
info: 'ObeliskV6.Bridges.PairingLoopSemantics.mate_injective' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingLoopSemantics.mate_injective

/--
info: ObeliskV6.Bridges.PairingLoopSemantics.mate_injective {n : Nat}
  (P : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching n) : Function.Injective P.mate
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingLoopSemantics.mate_injective

/--
info: def ObeliskV6.Bridges.PairingLoopSemantics.walk : {n : Nat} →
  ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching n →
    ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching n → Nat → Fin n → Fin n :=
fun {n : Nat} (P Q : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching n) (x : Nat) (x_1 : Fin n) =>
  Nat.brecOn (motive := fun (x : Nat) => Fin n → Fin n) x (ObeliskV6.Bridges.PairingLoopSemantics.walk._f P Q) x_1
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingLoopSemantics.walk

/--
info: 'ObeliskV6.Bridges.PairingLoopSemantics.walk_add' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingLoopSemantics.walk_add

/--
info: ObeliskV6.Bridges.PairingLoopSemantics.walk_add {n : Nat}
  (P Q : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching n) (a b : Nat) (i : Fin n) :
  ObeliskV6.Bridges.PairingLoopSemantics.walk P Q (a + b) i =
    ObeliskV6.Bridges.PairingLoopSemantics.walk P Q a (ObeliskV6.Bridges.PairingLoopSemantics.walk P Q b i)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingLoopSemantics.walk_add

/--
info: 'ObeliskV6.Bridges.PairingLoopSemantics.walk_injective' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingLoopSemantics.walk_injective

/--
info: ObeliskV6.Bridges.PairingLoopSemantics.walk_injective {n : Nat}
  (P Q : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching n) (k : Nat) :
  Function.Injective (ObeliskV6.Bridges.PairingLoopSemantics.walk P Q k)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingLoopSemantics.walk_injective

/--
info: 'ObeliskV6.Bridges.PairingLoopSemantics.step_encode' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingLoopSemantics.step_encode

/--
info: ObeliskV6.Bridges.PairingLoopSemantics.step_encode {n : Nat}
  (P Q : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching n) (i : Fin n) :
  ObeliskV6.Bridges.PairingGram.step (ObeliskV6.Bridges.PairingLoopSemantics.encode P)
      (ObeliskV6.Bridges.PairingLoopSemantics.encode Q) (↑i : Nat) =
    (↑(P.mate (Q.mate i)) : Nat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingLoopSemantics.step_encode

/--
info: 'ObeliskV6.Bridges.PairingLoopSemantics.stepIter_encode' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingLoopSemantics.stepIter_encode

/--
info: ObeliskV6.Bridges.PairingLoopSemantics.stepIter_encode {n : Nat}
  (P Q : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching n) (k : Nat) (i : Fin n) :
  ObeliskV6.Bridges.PairingGram.stepIter (ObeliskV6.Bridges.PairingLoopSemantics.encode P)
      (ObeliskV6.Bridges.PairingLoopSemantics.encode Q) k (↑i : Nat) =
    (↑(ObeliskV6.Bridges.PairingLoopSemantics.walk P Q k i) : Nat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingLoopSemantics.stepIter_encode

/--
info: 'ObeliskV6.Bridges.PairingLoopSemantics.exists_pos_period_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingLoopSemantics.exists_pos_period_le

/--
info: ObeliskV6.Bridges.PairingLoopSemantics.exists_pos_period_le {n : Nat}
  (P Q : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching n) (i : Fin n) :
  ∃ (d : Nat), 0 < d ∧ d ≤ n ∧ ObeliskV6.Bridges.PairingLoopSemantics.walk P Q d i = i
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingLoopSemantics.exists_pos_period_le

/--
info: inductive ObeliskV6.Bridges.PairingLoopSemantics.Connected : {n : Nat} →
  ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching n →
    ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching n → Fin n → Fin n → Prop
number of parameters: 4
constructors:
ObeliskV6.Bridges.PairingLoopSemantics.Connected.refl : ∀ {n : Nat}
  {P Q : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching n} {start : Fin n},
  ObeliskV6.Bridges.PairingLoopSemantics.Connected P Q start start
ObeliskV6.Bridges.PairingLoopSemantics.Connected.pStep : ∀ {n : Nat}
  {P Q : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching n} {start j : Fin n},
  ObeliskV6.Bridges.PairingLoopSemantics.Connected P Q start j →
    ObeliskV6.Bridges.PairingLoopSemantics.Connected P Q start (P.mate j)
ObeliskV6.Bridges.PairingLoopSemantics.Connected.qStep : ∀ {n : Nat}
  {P Q : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching n} {start j : Fin n},
  ObeliskV6.Bridges.PairingLoopSemantics.Connected P Q start j →
    ObeliskV6.Bridges.PairingLoopSemantics.Connected P Q start (Q.mate j)
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingLoopSemantics.Connected

/--
info: 'ObeliskV6.Bridges.PairingLoopSemantics.connected_trans' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingLoopSemantics.connected_trans

/--
info: ObeliskV6.Bridges.PairingLoopSemantics.connected_trans {n : Nat}
  (P Q : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching n) {i j k : Fin n}
  (hij : ObeliskV6.Bridges.PairingLoopSemantics.Connected P Q i j)
  (hjk : ObeliskV6.Bridges.PairingLoopSemantics.Connected P Q j k) :
  ObeliskV6.Bridges.PairingLoopSemantics.Connected P Q i k
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingLoopSemantics.connected_trans

/--
info: 'ObeliskV6.Bridges.PairingLoopSemantics.connected_symm' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingLoopSemantics.connected_symm

/--
info: ObeliskV6.Bridges.PairingLoopSemantics.connected_symm {n : Nat}
  (P Q : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching n) {i j : Fin n}
  (hij : ObeliskV6.Bridges.PairingLoopSemantics.Connected P Q i j) :
  ObeliskV6.Bridges.PairingLoopSemantics.Connected P Q j i
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingLoopSemantics.connected_symm

/--
info: 'ObeliskV6.Bridges.PairingLoopSemantics.connected_walk' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingLoopSemantics.connected_walk

/--
info: ObeliskV6.Bridges.PairingLoopSemantics.connected_walk {n : Nat}
  (P Q : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching n) (k : Nat) (i : Fin n) :
  ObeliskV6.Bridges.PairingLoopSemantics.Connected P Q i (ObeliskV6.Bridges.PairingLoopSemantics.walk P Q k i)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingLoopSemantics.connected_walk

/--
info: 'ObeliskV6.Bridges.PairingLoopSemantics.connected_iff_bounded_walk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingLoopSemantics.connected_iff_bounded_walk

/--
info: ObeliskV6.Bridges.PairingLoopSemantics.connected_iff_bounded_walk {n : Nat}
  (P Q : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching n) (i j : Fin n) :
  ObeliskV6.Bridges.PairingLoopSemantics.Connected P Q i j ↔
    ∃ (k : Nat),
      k < n ∧
        (j = ObeliskV6.Bridges.PairingLoopSemantics.walk P Q k i ∨
          j = Q.mate (ObeliskV6.Bridges.PairingLoopSemantics.walk P Q k i))
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingLoopSemantics.connected_iff_bounded_walk

/--
info: def ObeliskV6.Bridges.PairingLoopSemantics.IsMinimum : {n : Nat} →
  ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching n →
    ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching n → Fin n → Prop :=
fun {n : Nat} (P Q : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching n) (i : Fin n) =>
  ∀ (j : Fin n), ObeliskV6.Bridges.PairingLoopSemantics.Connected P Q i j → (↑i : Nat) ≤ (↑j : Nat)
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingLoopSemantics.IsMinimum

/--
info: 'ObeliskV6.Bridges.PairingLoopSemantics.loopMin_encode_iff_bounded' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingLoopSemantics.loopMin_encode_iff_bounded

/--
info: ObeliskV6.Bridges.PairingLoopSemantics.loopMin_encode_iff_bounded {n : Nat}
  (P Q : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching n) (i : Fin n) :
  ObeliskV6.Bridges.PairingGram.loopMin (ObeliskV6.Bridges.PairingLoopSemantics.encode P)
        (ObeliskV6.Bridges.PairingLoopSemantics.encode Q) (↑i : Nat) =
      true ↔
    ∀ (k : Nat),
      k < n →
        (↑i : Nat) ≤ (↑(ObeliskV6.Bridges.PairingLoopSemantics.walk P Q k i) : Nat) ∧
          (↑i : Nat) ≤ (↑(Q.mate (ObeliskV6.Bridges.PairingLoopSemantics.walk P Q k i)) : Nat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingLoopSemantics.loopMin_encode_iff_bounded

/--
info: 'ObeliskV6.Bridges.PairingLoopSemantics.loopMin_encode_iff_minimum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingLoopSemantics.loopMin_encode_iff_minimum

/--
info: ObeliskV6.Bridges.PairingLoopSemantics.loopMin_encode_iff_minimum {n : Nat}
  (P Q : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching n) (i : Fin n) :
  ObeliskV6.Bridges.PairingGram.loopMin (ObeliskV6.Bridges.PairingLoopSemantics.encode P)
        (ObeliskV6.Bridges.PairingLoopSemantics.encode Q) (↑i : Nat) =
      true ↔
    ObeliskV6.Bridges.PairingLoopSemantics.IsMinimum P Q i
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingLoopSemantics.loopMin_encode_iff_minimum

/--
info: 'ObeliskV6.Bridges.PairingLoopSemantics.loopMin_valid_iff_minimum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingLoopSemantics.loopMin_valid_iff_minimum

/--
info: ObeliskV6.Bridges.PairingLoopSemantics.loopMin_valid_iff_minimum (p q : ObeliskV6.Bridges.PairingGram.Pairing)
  (hp : ObeliskV6.Bridges.PairingGram.isPairing p = true) (hq : ObeliskV6.Bridges.PairingGram.isPairing q = true)
  (hlen : List.length q = List.length p) (i : Fin (List.length p)) :
  ObeliskV6.Bridges.PairingGram.loopMin p q (↑i : Nat) = true ↔
    ObeliskV6.Bridges.PairingLoopSemantics.IsMinimum (ObeliskV6.Bridges.PairingLoopSemantics.ofValid p ⋯ hp)
      (ObeliskV6.Bridges.PairingLoopSemantics.ofValid q hlen hq) i
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingLoopSemantics.loopMin_valid_iff_minimum

/--
info: def ObeliskV6.Bridges.PairingLoopSemantics.representatives : {n : Nat} →
  ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching n →
    ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching n → List (Fin n) :=
fun {n : Nat} (P Q : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching n) =>
  List.filter
    (fun (i : Fin n) =>
      ObeliskV6.Bridges.PairingGram.loopMin (ObeliskV6.Bridges.PairingLoopSemantics.encode P)
        (ObeliskV6.Bridges.PairingLoopSemantics.encode Q) (↑i : Nat))
    (List.finRange n)
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingLoopSemantics.representatives

/--
info: 'ObeliskV6.Bridges.PairingLoopSemantics.mem_representatives' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingLoopSemantics.mem_representatives

/--
info: ObeliskV6.Bridges.PairingLoopSemantics.mem_representatives {n : Nat}
  (P Q : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching n) (i : Fin n) :
  i ∈ ObeliskV6.Bridges.PairingLoopSemantics.representatives P Q ↔
    ObeliskV6.Bridges.PairingLoopSemantics.IsMinimum P Q i
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingLoopSemantics.mem_representatives

/--
info: 'ObeliskV6.Bridges.PairingLoopSemantics.representatives_nodup' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingLoopSemantics.representatives_nodup

/--
info: ObeliskV6.Bridges.PairingLoopSemantics.representatives_nodup {n : Nat}
  (P Q : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching n) :
  (ObeliskV6.Bridges.PairingLoopSemantics.representatives P Q).Nodup
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingLoopSemantics.representatives_nodup

/--
info: 'ObeliskV6.Bridges.PairingLoopSemantics.loops_encode_eq_length_representatives' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingLoopSemantics.loops_encode_eq_length_representatives

/--
info: ObeliskV6.Bridges.PairingLoopSemantics.loops_encode_eq_length_representatives {n : Nat}
  (P Q : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching n) :
  ObeliskV6.Bridges.PairingGram.loops (ObeliskV6.Bridges.PairingLoopSemantics.encode P)
      (ObeliskV6.Bridges.PairingLoopSemantics.encode Q) =
    (ObeliskV6.Bridges.PairingLoopSemantics.representatives P Q).length
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingLoopSemantics.loops_encode_eq_length_representatives

/--
info: 'ObeliskV6.Bridges.PairingLoopSemantics.exists_component_minimum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingLoopSemantics.exists_component_minimum

/--
info: ObeliskV6.Bridges.PairingLoopSemantics.exists_component_minimum {n : Nat}
  (P Q : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching n) (i : Fin n) :
  ∃ (j : Fin n),
    ObeliskV6.Bridges.PairingLoopSemantics.Connected P Q i j ∧ ObeliskV6.Bridges.PairingLoopSemantics.IsMinimum P Q j
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingLoopSemantics.exists_component_minimum

/--
info: 'ObeliskV6.Bridges.PairingLoopSemantics.minimum_unique' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingLoopSemantics.minimum_unique

/--
info: ObeliskV6.Bridges.PairingLoopSemantics.minimum_unique {n : Nat}
  (P Q : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching n) {i j : Fin n}
  (hij : ObeliskV6.Bridges.PairingLoopSemantics.Connected P Q i j)
  (hi : ObeliskV6.Bridges.PairingLoopSemantics.IsMinimum P Q i)
  (hj : ObeliskV6.Bridges.PairingLoopSemantics.IsMinimum P Q j) : i = j
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingLoopSemantics.minimum_unique

/--
info: 'ObeliskV6.Bridges.PairingLoopSemantics.exists_unique_representative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingLoopSemantics.exists_unique_representative

/--
info: ObeliskV6.Bridges.PairingLoopSemantics.exists_unique_representative {n : Nat}
  (P Q : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching n) (i : Fin n) :
  ∃ (j : Fin n),
    j ∈ ObeliskV6.Bridges.PairingLoopSemantics.representatives P Q ∧
      ObeliskV6.Bridges.PairingLoopSemantics.Connected P Q i j ∧
        ∀ (k : Fin n),
          k ∈ ObeliskV6.Bridges.PairingLoopSemantics.representatives P Q →
            ObeliskV6.Bridges.PairingLoopSemantics.Connected P Q i k → k = j
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingLoopSemantics.exists_unique_representative

/--
info: def ObeliskV6.Bridges.PairingLoopSemantics.componentSetoid : {n : Nat} →
  ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching n →
    ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching n → Setoid (Fin n) :=
fun {n : Nat} (P Q : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching n) =>
  { r := ObeliskV6.Bridges.PairingLoopSemantics.Connected P Q, iseqv := ⋯ }
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingLoopSemantics.componentSetoid

/--
info: def ObeliskV6.Bridges.PairingLoopSemantics.representativeAt : {n : Nat} →
  (P Q : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching n) →
    Fin
        (ObeliskV6.Bridges.PairingGram.loops (ObeliskV6.Bridges.PairingLoopSemantics.encode P)
          (ObeliskV6.Bridges.PairingLoopSemantics.encode Q)) →
      Fin n :=
fun {n : Nat} (P Q : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching n)
    (k :
      Fin
        (ObeliskV6.Bridges.PairingGram.loops (ObeliskV6.Bridges.PairingLoopSemantics.encode P)
          (ObeliskV6.Bridges.PairingLoopSemantics.encode Q))) =>
  (ObeliskV6.Bridges.PairingLoopSemantics.representatives P Q)[(↑k : Nat)]
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingLoopSemantics.representativeAt

/--
info: 'ObeliskV6.Bridges.PairingLoopSemantics.representativeAt_mem' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingLoopSemantics.representativeAt_mem

/--
info: ObeliskV6.Bridges.PairingLoopSemantics.representativeAt_mem {n : Nat}
  (P Q : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching n)
  (k :
    Fin
      (ObeliskV6.Bridges.PairingGram.loops (ObeliskV6.Bridges.PairingLoopSemantics.encode P)
        (ObeliskV6.Bridges.PairingLoopSemantics.encode Q))) :
  ObeliskV6.Bridges.PairingLoopSemantics.representativeAt P Q k ∈
    ObeliskV6.Bridges.PairingLoopSemantics.representatives P Q
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingLoopSemantics.representativeAt_mem

/--
info: def ObeliskV6.Bridges.PairingLoopSemantics.representativeClass : {n : Nat} →
  (P Q : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching n) →
    Fin
        (ObeliskV6.Bridges.PairingGram.loops (ObeliskV6.Bridges.PairingLoopSemantics.encode P)
          (ObeliskV6.Bridges.PairingLoopSemantics.encode Q)) →
      Quotient (ObeliskV6.Bridges.PairingLoopSemantics.componentSetoid P Q) :=
fun {n : Nat} (P Q : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching n)
    (k :
      Fin
        (ObeliskV6.Bridges.PairingGram.loops (ObeliskV6.Bridges.PairingLoopSemantics.encode P)
          (ObeliskV6.Bridges.PairingLoopSemantics.encode Q))) =>
  Quotient.mk (ObeliskV6.Bridges.PairingLoopSemantics.componentSetoid P Q)
    (ObeliskV6.Bridges.PairingLoopSemantics.representativeAt P Q k)
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingLoopSemantics.representativeClass

/--
info: 'ObeliskV6.Bridges.PairingLoopSemantics.representativeClass_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingLoopSemantics.representativeClass_injective

/--
info: ObeliskV6.Bridges.PairingLoopSemantics.representativeClass_injective {n : Nat}
  (P Q : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching n) :
  Function.Injective (ObeliskV6.Bridges.PairingLoopSemantics.representativeClass P Q)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingLoopSemantics.representativeClass_injective

/--
info: 'ObeliskV6.Bridges.PairingLoopSemantics.representativeClass_surjective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingLoopSemantics.representativeClass_surjective

/--
info: ObeliskV6.Bridges.PairingLoopSemantics.representativeClass_surjective {n : Nat}
  (P Q : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching n) :
  Function.Surjective (ObeliskV6.Bridges.PairingLoopSemantics.representativeClass P Q)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingLoopSemantics.representativeClass_surjective

/--
info: 'ObeliskV6.Bridges.PairingLoopSemantics.loops_counts_components' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingLoopSemantics.loops_counts_components

/--
info: ObeliskV6.Bridges.PairingLoopSemantics.loops_counts_components {n : Nat}
  (P Q : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching n) :
  ∃ (f :
    Fin
        (ObeliskV6.Bridges.PairingGram.loops (ObeliskV6.Bridges.PairingLoopSemantics.encode P)
          (ObeliskV6.Bridges.PairingLoopSemantics.encode Q)) →
      Quotient (ObeliskV6.Bridges.PairingLoopSemantics.componentSetoid P Q)),
    Function.Injective f ∧ Function.Surjective f
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingLoopSemantics.loops_counts_components

/--
info: 'ObeliskV6.Bridges.PairingLoopSemantics.loops_valid_counts_components' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingLoopSemantics.loops_valid_counts_components

/--
info: ObeliskV6.Bridges.PairingLoopSemantics.loops_valid_counts_components (p q : ObeliskV6.Bridges.PairingGram.Pairing)
  (hp : ObeliskV6.Bridges.PairingGram.isPairing p = true) (hq : ObeliskV6.Bridges.PairingGram.isPairing q = true)
  (hlen : List.length q = List.length p) :
  ∃ (f :
    Fin (ObeliskV6.Bridges.PairingGram.loops p q) →
      Quotient
        (ObeliskV6.Bridges.PairingLoopSemantics.componentSetoid (ObeliskV6.Bridges.PairingLoopSemantics.ofValid p ⋯ hp)
          (ObeliskV6.Bridges.PairingLoopSemantics.ofValid q hlen hq))),
    Function.Injective f ∧ Function.Surjective f
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingLoopSemantics.loops_valid_counts_components

/--
info: 'ObeliskV6.Bridges.PairingLoopSemantics.loops_zero' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingLoopSemantics.loops_zero

/--
info: ObeliskV6.Bridges.PairingLoopSemantics.loops_zero (P Q : ObeliskV6.Bridges.PairingLoopSemantics.PerfectMatching 0) :
  ObeliskV6.Bridges.PairingGram.loops (ObeliskV6.Bridges.PairingLoopSemantics.encode P)
      (ObeliskV6.Bridges.PairingLoopSemantics.encode Q) =
    0
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingLoopSemantics.loops_zero
