import Obelisk.Readings.Pairing.NoGate

/-! # Guard entries for `Obelisk.Readings.Pairing.NoGate`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## `Obelisk/Readings/Pairing/NoGate.lean` -/

/--
info: 'ObeliskPairing.NoGate.NoGate.no_hermitian_gate' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskPairing.NoGate.NoGate.no_hermitian_gate

/--
info: ObeliskPairing.NoGate.NoGate.no_hermitian_gate {V R : Type} (ip : V → V → R) (r0 : R) (z : V)
  (hz : ∀ (y : V), ip z y = r0) (T : V → V) (herm : ∀ (x y : V), ip (T x) y = ip x (T y)) (σ σ' τ : V)
  (hov : ip τ σ' ≠ r0) : ¬(T σ = σ' ∧ T τ = z)
-/
#guard_msgs in
#check ObeliskPairing.NoGate.NoGate.no_hermitian_gate

/--
info: def ObeliskPairing.NoGate.NoGate.Bounded : ObeliskPairing.NoGate.NoGate.Ratio →
  ObeliskPairing.NoGate.NoGate.Cell → Prop :=
fun (r : ObeliskPairing.NoGate.NoGate.Ratio) (c : ObeliskPairing.NoGate.NoGate.Cell) =>
  c.x ≤ c.y ∧ r.q * c.y ≤ r.p * c.x
-/
#guard_msgs in
#print ObeliskPairing.NoGate.NoGate.Bounded

/--
info: def ObeliskPairing.NoGate.NoGate.rho2 : ObeliskPairing.NoGate.NoGate.Ratio :=
{ p := 2, q := 1, q_pos := ObeliskPairing.NoGate.NoGate.rho2._proof_1,
  q_le_p := ObeliskPairing.NoGate.NoGate.rho2._proof_2 }
-/
#guard_msgs in
#print ObeliskPairing.NoGate.NoGate.rho2

/--
info: def ObeliskPairing.NoGate.NoGate.sg : Bool → Bool → Int :=
fun (a b : Bool) => if a = b then 0 else if b = true then 1 else -1
-/
#guard_msgs in
#print ObeliskPairing.NoGate.NoGate.sg

/--
info: def ObeliskPairing.NoGate.NoGate.prodL : List Int → Int :=
fun (x : List Int) => List.brecOn x ObeliskPairing.NoGate.NoGate.prodL._f
-/
#guard_msgs in
#print ObeliskPairing.NoGate.NoGate.prodL

/--
info: def ObeliskPairing.NoGate.NoGate.tswap : {n : Nat} → Fin n → Fin n → Fin n → Fin n :=
fun {n : Nat} (i j k : Fin n) => if k = i then j else if k = j then i else k
-/
#guard_msgs in
#print ObeliskPairing.NoGate.NoGate.tswap

/--
info: def ObeliskPairing.NoGate.NoGate.Psi : (n : Nat) → (Fin n → Fin n) → (Fin n → Bool) → (Fin n → Bool) → Int :=
fun (n : Nat) (π : Fin n → Fin n) (lo up : Fin n → Bool) =>
  ObeliskPairing.NoGate.NoGate.prodL
    (List.map (fun (k : Fin n) => ObeliskPairing.NoGate.NoGate.sg (lo k) (up (π k))) (List.finRange n))
-/
#guard_msgs in
#print ObeliskPairing.NoGate.NoGate.Psi

/--
info: def ObeliskPairing.NoGate.NoGate.d4 : Fin 4 → Nat :=
fun (k : Fin 4) => [3, 4, 5, 6].getD (↑k : Nat) 0
-/
#guard_msgs in
#print ObeliskPairing.NoGate.NoGate.d4

/--
info: def ObeliskPairing.NoGate.NoGate.u4 : Fin 4 → Nat :=
fun (k : Fin 4) => [5, 6, 7, 8].getD (↑k : Nat) 0
-/
#guard_msgs in
#print ObeliskPairing.NoGate.NoGate.u4

/--
info: def ObeliskPairing.NoGate.NoGate.ofL : List (Fin 4) → Fin 4 → Fin 4 :=
fun (l : List (Fin 4)) (k : Fin 4) => l.getD (↑k : Nat) 0
-/
#guard_msgs in
#print ObeliskPairing.NoGate.NoGate.ofL

/--
info: def ObeliskPairing.NoGate.NoGate.bits : Fin 16 → Fin 4 → Bool :=
fun (b : Fin 16) (k : Fin 4) => (↑b : Nat).testBit (↑k : Nat)
-/
#guard_msgs in
#print ObeliskPairing.NoGate.NoGate.bits

/--
info: @[reducible] def ObeliskPairing.NoGate.NoGate.Vec : Type :=
Fin 16 → Fin 16 → Int
-/
#guard_msgs in
#print ObeliskPairing.NoGate.NoGate.Vec

/--
info: def ObeliskPairing.NoGate.NoGate.sumF : (Fin 16 → Int) → Int :=
fun (f : Fin 16 → Int) => (List.map f (List.finRange 16)).sum
-/
#guard_msgs in
#print ObeliskPairing.NoGate.NoGate.sumF

/--
info: def ObeliskPairing.NoGate.NoGate.ipV : ObeliskPairing.NoGate.NoGate.Vec → ObeliskPairing.NoGate.NoGate.Vec → Int :=
fun (f g : ObeliskPairing.NoGate.NoGate.Vec) =>
  ObeliskPairing.NoGate.NoGate.sumF fun (lo : Fin 16) =>
    ObeliskPairing.NoGate.NoGate.sumF fun (up : Fin 16) => f lo up * g lo up
-/
#guard_msgs in
#print ObeliskPairing.NoGate.NoGate.ipV

/--
info: def ObeliskPairing.NoGate.NoGate.zeroV : ObeliskPairing.NoGate.NoGate.Vec :=
fun (x x_1 : Fin 16) => 0
-/
#guard_msgs in
#print ObeliskPairing.NoGate.NoGate.zeroV

/--
info: 'ObeliskPairing.NoGate.NoGate.sum_map_zero' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.NoGate.NoGate.sum_map_zero

/--
info: ObeliskPairing.NoGate.NoGate.sum_map_zero {α : Type} (f : α → Int) (l : List α) :
  (∀ (t : α), t ∈ l → f t = 0) → (List.map f l).sum = 0
-/
#guard_msgs in
#check ObeliskPairing.NoGate.NoGate.sum_map_zero

/--
info: 'ObeliskPairing.NoGate.NoGate.ipV_zero' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.NoGate.NoGate.ipV_zero

/--
info: ObeliskPairing.NoGate.NoGate.ipV_zero (y : ObeliskPairing.NoGate.NoGate.Vec) :
  ObeliskPairing.NoGate.NoGate.ipV ObeliskPairing.NoGate.NoGate.zeroV y = 0
-/
#guard_msgs in
#check ObeliskPairing.NoGate.NoGate.ipV_zero

/--
info: def ObeliskPairing.NoGate.NoGate.vec : List (Fin 4) → ObeliskPairing.NoGate.NoGate.Vec :=
fun (l : List (Fin 4)) (lo up : Fin 16) =>
  ObeliskPairing.NoGate.NoGate.Psi 4 (ObeliskPairing.NoGate.NoGate.ofL l) (ObeliskPairing.NoGate.NoGate.bits lo)
    (ObeliskPairing.NoGate.NoGate.bits up)
-/
#guard_msgs in
#print ObeliskPairing.NoGate.NoGate.vec

/--
info: def ObeliskPairing.NoGate.NoGate.admL : List (Fin 4) → Bool :=
fun (l : List (Fin 4)) =>
  (List.finRange 4).all fun (k : Fin 4) =>
    decide
      (ObeliskPairing.NoGate.NoGate.Bounded ObeliskPairing.NoGate.NoGate.rho2
        { x := ObeliskPairing.NoGate.NoGate.d4 k,
          y := ObeliskPairing.NoGate.NoGate.u4 (ObeliskPairing.NoGate.NoGate.ofL l k) })
-/
#guard_msgs in
#print ObeliskPairing.NoGate.NoGate.admL

/--
info: def ObeliskPairing.NoGate.NoGate.legalL : Fin 4 → Fin 4 → List (Fin 4) → Bool :=
fun (i j : Fin 4) (l : List (Fin 4)) =>
  decide
      (ObeliskPairing.NoGate.NoGate.Bounded ObeliskPairing.NoGate.NoGate.rho2
        { x := ObeliskPairing.NoGate.NoGate.d4 i,
          y := ObeliskPairing.NoGate.NoGate.u4 (ObeliskPairing.NoGate.NoGate.ofL l j) }) &&
    decide
      (ObeliskPairing.NoGate.NoGate.Bounded ObeliskPairing.NoGate.NoGate.rho2
        { x := ObeliskPairing.NoGate.NoGate.d4 j,
          y := ObeliskPairing.NoGate.NoGate.u4 (ObeliskPairing.NoGate.NoGate.ofL l i) })
-/
#guard_msgs in
#print ObeliskPairing.NoGate.NoGate.legalL

/--
info: def ObeliskPairing.NoGate.NoGate.swapL : Fin 4 → Fin 4 → List (Fin 4) → List (Fin 4) :=
fun (i j : Fin 4) (l : List (Fin 4)) =>
  List.map (fun (k : Fin 4) => ObeliskPairing.NoGate.NoGate.ofL l (ObeliskPairing.NoGate.NoGate.tswap i j k))
    (List.finRange 4)
-/
#guard_msgs in
#print ObeliskPairing.NoGate.NoGate.swapL

/--
info: def ObeliskPairing.NoGate.NoGate.P10 : List (List (Fin 4)) :=
[[0, 1, 2, 3], [0, 1, 3, 2], [0, 2, 1, 3], [0, 2, 3, 1], [0, 3, 1, 2], [0, 3, 2, 1], [1, 0, 2, 3], [1, 0, 3, 2],
  [1, 2, 0, 3], [1, 3, 0, 2]]
-/
#guard_msgs in
#print ObeliskPairing.NoGate.NoGate.P10

/--
info: 'ObeliskPairing.NoGate.NoGate.P10_adm' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.NoGate.NoGate.P10_adm

/--
info: ObeliskPairing.NoGate.NoGate.P10_adm : ObeliskPairing.NoGate.NoGate.P10.all ObeliskPairing.NoGate.NoGate.admL = true
-/
#guard_msgs in
#check ObeliskPairing.NoGate.NoGate.P10_adm

/--
info: 'ObeliskPairing.NoGate.NoGate.P10_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.NoGate.NoGate.P10_complete

/--
info: ObeliskPairing.NoGate.NoGate.P10_complete (a b c d : Fin 4) :
  [a, b, c, d].Nodup →
    ObeliskPairing.NoGate.NoGate.admL [a, b, c, d] = true → [a, b, c, d] ∈ ObeliskPairing.NoGate.NoGate.P10
-/
#guard_msgs in
#check ObeliskPairing.NoGate.NoGate.P10_complete

/--
info: 'ObeliskPairing.NoGate.NoGate.legal_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.NoGate.NoGate.legal_closed

/--
info: ObeliskPairing.NoGate.NoGate.legal_closed (i j : Fin 4) (l : List (Fin 4)) :
  l ∈ ObeliskPairing.NoGate.NoGate.P10 →
    ObeliskPairing.NoGate.NoGate.legalL i j l = true →
      ObeliskPairing.NoGate.NoGate.swapL i j l ∈ ObeliskPairing.NoGate.NoGate.P10
-/
#guard_msgs in
#check ObeliskPairing.NoGate.NoGate.legal_closed

/--
info: 'ObeliskPairing.NoGate.NoGate.overlaps_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.NoGate.NoGate.overlaps_nonzero

/--
info: ObeliskPairing.NoGate.NoGate.overlaps_nonzero :
  (ObeliskPairing.NoGate.NoGate.P10.all fun (a : List (Fin 4)) =>
      ObeliskPairing.NoGate.NoGate.P10.all fun (b : List (Fin 4)) =>
        ObeliskPairing.NoGate.NoGate.ipV (ObeliskPairing.NoGate.NoGate.vec a) (ObeliskPairing.NoGate.NoGate.vec b) !=
          0) =
    true
-/
#guard_msgs in
#check ObeliskPairing.NoGate.NoGate.overlaps_nonzero

/--
info: 'ObeliskPairing.NoGate.NoGate.witness_01' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.NoGate.NoGate.witness_01

/--
info: ObeliskPairing.NoGate.NoGate.witness_01 :
  ObeliskPairing.NoGate.NoGate.legalL 0 1 [0, 1, 2, 3] = true ∧
    ObeliskPairing.NoGate.NoGate.legalL 0 1 [0, 2, 1, 3] = false ∧
      ObeliskPairing.NoGate.NoGate.ipV (ObeliskPairing.NoGate.NoGate.vec [0, 2, 1, 3])
          (ObeliskPairing.NoGate.NoGate.vec (ObeliskPairing.NoGate.NoGate.swapL 0 1 [0, 1, 2, 3])) =
        4
-/
#guard_msgs in
#check ObeliskPairing.NoGate.NoGate.witness_01

/--
info: 'ObeliskPairing.NoGate.NoGate.witness_rest' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.NoGate.NoGate.witness_rest

/--
info: ObeliskPairing.NoGate.NoGate.witness_rest :
  ObeliskPairing.NoGate.NoGate.legalL 0 2 [0, 2, 1, 3] = true ∧
    ObeliskPairing.NoGate.NoGate.legalL 0 2 [0, 1, 2, 3] = false ∧
      ObeliskPairing.NoGate.NoGate.legalL 1 3 [0, 1, 2, 3] = true ∧
        ObeliskPairing.NoGate.NoGate.legalL 1 3 [1, 0, 2, 3] = false ∧
          ObeliskPairing.NoGate.NoGate.legalL 2 3 [0, 1, 2, 3] = true ∧
            ObeliskPairing.NoGate.NoGate.legalL 2 3 [1, 2, 0, 3] = false
-/
#guard_msgs in
#check ObeliskPairing.NoGate.NoGate.witness_rest

/--
info: def ObeliskPairing.NoGate.NoGate.Herm : (ObeliskPairing.NoGate.NoGate.Vec → ObeliskPairing.NoGate.NoGate.Vec) → Prop :=
fun (T : ObeliskPairing.NoGate.NoGate.Vec → ObeliskPairing.NoGate.NoGate.Vec) =>
  ∀ (x y : ObeliskPairing.NoGate.NoGate.Vec),
    ObeliskPairing.NoGate.NoGate.ipV (T x) y = ObeliskPairing.NoGate.NoGate.ipV x (T y)
-/
#guard_msgs in
#print ObeliskPairing.NoGate.NoGate.Herm

/--
info: 'ObeliskPairing.NoGate.NoGate.overlap_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.NoGate.NoGate.overlap_ne

/--
info: ObeliskPairing.NoGate.NoGate.overlap_ne (a b : List (Fin 4)) (ha : a ∈ ObeliskPairing.NoGate.NoGate.P10)
  (hb : b ∈ ObeliskPairing.NoGate.NoGate.P10) :
  ObeliskPairing.NoGate.NoGate.ipV (ObeliskPairing.NoGate.NoGate.vec a) (ObeliskPairing.NoGate.NoGate.vec b) ≠ 0
-/
#guard_msgs in
#check ObeliskPairing.NoGate.NoGate.overlap_ne

/--
info: 'ObeliskPairing.NoGate.NoGate.no_gate_instance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskPairing.NoGate.NoGate.no_gate_instance

/--
info: ObeliskPairing.NoGate.NoGate.no_gate_instance (i j : Fin 4) (σ τ : List (Fin 4))
  (hσ : σ ∈ ObeliskPairing.NoGate.NoGate.P10) (hτ : τ ∈ ObeliskPairing.NoGate.NoGate.P10)
  (hl : ObeliskPairing.NoGate.NoGate.legalL i j σ = true) (_hil : ObeliskPairing.NoGate.NoGate.legalL i j τ = false)
  (T : ObeliskPairing.NoGate.NoGate.Vec → ObeliskPairing.NoGate.NoGate.Vec) (hT : ObeliskPairing.NoGate.NoGate.Herm T) :
  ¬(T (ObeliskPairing.NoGate.NoGate.vec σ) =
        ObeliskPairing.NoGate.NoGate.vec (ObeliskPairing.NoGate.NoGate.swapL i j σ) ∧
      T (ObeliskPairing.NoGate.NoGate.vec τ) = ObeliskPairing.NoGate.NoGate.zeroV)
-/
#guard_msgs in
#check ObeliskPairing.NoGate.NoGate.no_gate_instance

/--
info: 'ObeliskPairing.NoGate.NoGate.no_gate_01' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskPairing.NoGate.NoGate.no_gate_01

/--
info: ObeliskPairing.NoGate.NoGate.no_gate_01 (T : ObeliskPairing.NoGate.NoGate.Vec → ObeliskPairing.NoGate.NoGate.Vec)
  (hT : ObeliskPairing.NoGate.NoGate.Herm T) :
  ¬(T (ObeliskPairing.NoGate.NoGate.vec [0, 1, 2, 3]) =
        ObeliskPairing.NoGate.NoGate.vec (ObeliskPairing.NoGate.NoGate.swapL 0 1 [0, 1, 2, 3]) ∧
      T (ObeliskPairing.NoGate.NoGate.vec [0, 2, 1, 3]) = ObeliskPairing.NoGate.NoGate.zeroV)
-/
#guard_msgs in
#check ObeliskPairing.NoGate.NoGate.no_gate_01

/-! ## Obelisk.Readings.Pairing.NoGate — `Obelisk/Readings/Pairing/NoGate.lean` -/

/--
info: structure ObeliskPairing.NoGate.NoGate.Ratio : Type
number of parameters: 0
fields:
  ObeliskPairing.NoGate.NoGate.Ratio.p : Nat
  ObeliskPairing.NoGate.NoGate.Ratio.q : Nat
  ObeliskPairing.NoGate.NoGate.Ratio.q_pos : 0 < self.q
  ObeliskPairing.NoGate.NoGate.Ratio.q_le_p : self.q ≤ self.p
constructor:
  ObeliskPairing.NoGate.NoGate.Ratio.mk (p q : Nat) (q_pos : 0 < q) (q_le_p : q ≤ p) :
    ObeliskPairing.NoGate.NoGate.Ratio
-/
#guard_msgs in
#print ObeliskPairing.NoGate.NoGate.Ratio

/--
info: structure ObeliskPairing.NoGate.NoGate.Cell : Type
number of parameters: 0
fields:
  ObeliskPairing.NoGate.NoGate.Cell.x : Nat
  ObeliskPairing.NoGate.NoGate.Cell.y : Nat
constructor:
  ObeliskPairing.NoGate.NoGate.Cell.mk (x y : Nat) : ObeliskPairing.NoGate.NoGate.Cell
-/
#guard_msgs in
#print ObeliskPairing.NoGate.NoGate.Cell
