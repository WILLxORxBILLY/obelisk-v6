import ObeliskV6.Bridges.PairingDiagramNormalForm

/-! # Guard entries for `ObeliskV6.Bridges.PairingDiagramNormalForm`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.PairingDiagramNormalForm — `core/ObeliskV6/Bridges/PairingDiagramNormalForm.lean` -/

/--
info: inductive ObeliskV6.Bridges.PairingDiagramNormalForm.CupWord : Nat → Type
number of parameters: 0
constructors:
ObeliskV6.Bridges.PairingDiagramNormalForm.CupWord.empty : ObeliskV6.Bridges.PairingDiagramNormalForm.CupWord 0
ObeliskV6.Bridges.PairingDiagramNormalForm.CupWord.insert : {m : Nat} →
  Fin (2 * m + 1) →
    ObeliskV6.Bridges.PairingDiagramNormalForm.CupWord m → ObeliskV6.Bridges.PairingDiagramNormalForm.CupWord (m + 1)
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingDiagramNormalForm.CupWord

/--
info: def ObeliskV6.Bridges.PairingDiagramNormalForm.decode : {m : Nat} →
  ObeliskV6.Bridges.PairingDiagramNormalForm.CupWord m → ObeliskV6.Bridges.PairingGram.Pairing :=
fun (x : Nat) (x_1 : ObeliskV6.Bridges.PairingDiagramNormalForm.CupWord x) =>
  ObeliskV6.Bridges.PairingDiagramNormalForm.CupWord.brecOn x_1 ObeliskV6.Bridges.PairingDiagramNormalForm.decode._f
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingDiagramNormalForm.decode

/--
info: def ObeliskV6.Bridges.PairingDiagramNormalForm.term : {m : Nat} →
  ObeliskV6.Bridges.PairingDiagramNormalForm.CupWord m →
    Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term 0 (2 * m) :=
fun (x : Nat) (x_1 : ObeliskV6.Bridges.PairingDiagramNormalForm.CupWord x) =>
  ObeliskV6.Bridges.PairingDiagramNormalForm.CupWord.brecOn x_1 ObeliskV6.Bridges.PairingDiagramNormalForm.term._f
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingDiagramNormalForm.term

/--
info: 'ObeliskV6.Bridges.PairingDiagramNormalForm.decode_empty' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingDiagramNormalForm.decode_empty

/--
info: ObeliskV6.Bridges.PairingDiagramNormalForm.decode_empty :
  ObeliskV6.Bridges.PairingDiagramNormalForm.decode ObeliskV6.Bridges.PairingDiagramNormalForm.CupWord.empty = []
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingDiagramNormalForm.decode_empty

/--
info: 'ObeliskV6.Bridges.PairingDiagramNormalForm.decode_insert' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingDiagramNormalForm.decode_insert

/--
info: ObeliskV6.Bridges.PairingDiagramNormalForm.decode_insert {m : Nat} (i : Fin (2 * m + 1))
  (w : ObeliskV6.Bridges.PairingDiagramNormalForm.CupWord m) :
  ObeliskV6.Bridges.PairingDiagramNormalForm.decode (ObeliskV6.Bridges.PairingDiagramNormalForm.CupWord.insert i w) =
    ObeliskV6.Bridges.PairingIntervalLists.insertCup (ObeliskV6.Bridges.PairingDiagramNormalForm.decode w) (↑i : Nat)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingDiagramNormalForm.decode_insert

/--
info: 'ObeliskV6.Bridges.PairingDiagramNormalForm.term_empty' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingDiagramNormalForm.term_empty

/--
info: ObeliskV6.Bridges.PairingDiagramNormalForm.term_empty :
  ObeliskV6.Bridges.PairingDiagramNormalForm.term ObeliskV6.Bridges.PairingDiagramNormalForm.CupWord.empty =
    Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.identity 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingDiagramNormalForm.term_empty

/--
info: 'ObeliskV6.Bridges.PairingDiagramNormalForm.term_insert' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingDiagramNormalForm.term_insert

/--
info: ObeliskV6.Bridges.PairingDiagramNormalForm.term_insert {m : Nat} (i : Fin (2 * m + 1))
  (w : ObeliskV6.Bridges.PairingDiagramNormalForm.CupWord m) :
  ObeliskV6.Bridges.PairingDiagramNormalForm.term (ObeliskV6.Bridges.PairingDiagramNormalForm.CupWord.insert i w) =
    (Obelisk.Readings.Pairing.PairingIsing.Diagrams.Term.cup (2 * m) i).comp
      (ObeliskV6.Bridges.PairingDiagramNormalForm.term w)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingDiagramNormalForm.term_insert

/--
info: 'ObeliskV6.Bridges.PairingDiagramNormalForm.decode_length' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingDiagramNormalForm.decode_length

/--
info: ObeliskV6.Bridges.PairingDiagramNormalForm.decode_length {m : Nat}
  (w : ObeliskV6.Bridges.PairingDiagramNormalForm.CupWord m) :
  List.length (ObeliskV6.Bridges.PairingDiagramNormalForm.decode w) = 2 * m
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingDiagramNormalForm.decode_length

/--
info: 'ObeliskV6.Bridges.PairingDiagramNormalForm.decode_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingDiagramNormalForm.decode_valid

/--
info: ObeliskV6.Bridges.PairingDiagramNormalForm.decode_valid {m : Nat}
  (w : ObeliskV6.Bridges.PairingDiagramNormalForm.CupWord m) :
  ObeliskV6.Bridges.PairingGram.isPairing (ObeliskV6.Bridges.PairingDiagramNormalForm.decode w) = true
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingDiagramNormalForm.decode_valid

/--
info: 'ObeliskV6.Bridges.PairingDiagramNormalForm.decode_nonCrossing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingDiagramNormalForm.decode_nonCrossing

/--
info: ObeliskV6.Bridges.PairingDiagramNormalForm.decode_nonCrossing {m : Nat}
  (w : ObeliskV6.Bridges.PairingDiagramNormalForm.CupWord m) :
  ObeliskV6.Bridges.PairingGram.nonCrossing (ObeliskV6.Bridges.PairingDiagramNormalForm.decode w) = true
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingDiagramNormalForm.decode_nonCrossing

/--
info: 'ObeliskV6.Bridges.PairingDiagramNormalForm.insert_related_comm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingDiagramNormalForm.insert_related_comm

/--
info: ObeliskV6.Bridges.PairingDiagramNormalForm.insert_related_comm {m : Nat} (i j : Fin (2 * m + 1))
  (hij : (↑i : Nat) ≤ (↑j : Nat)) (w : ObeliskV6.Bridges.PairingDiagramNormalForm.CupWord m) :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related
    (ObeliskV6.Bridges.PairingDiagramNormalForm.term
      (ObeliskV6.Bridges.PairingDiagramNormalForm.CupWord.insert
        (Obelisk.Readings.Pairing.PairingIsing.Diagrams.keepIndex i)
        (ObeliskV6.Bridges.PairingDiagramNormalForm.CupWord.insert j w)))
    (ObeliskV6.Bridges.PairingDiagramNormalForm.term
      (ObeliskV6.Bridges.PairingDiagramNormalForm.CupWord.insert
        (Obelisk.Readings.Pairing.PairingIsing.Diagrams.shiftIndex j)
        (ObeliskV6.Bridges.PairingDiagramNormalForm.CupWord.insert i w)))
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingDiagramNormalForm.insert_related_comm

/--
info: 'ObeliskV6.Bridges.PairingDiagramNormalForm.extract_cup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingDiagramNormalForm.extract_cup

/--
info: ObeliskV6.Bridges.PairingDiagramNormalForm.extract_cup (m : Nat)
  (w : ObeliskV6.Bridges.PairingDiagramNormalForm.CupWord (m + 1)) (r : Fin (2 * m + 1))
  (hcup :
    ObeliskV6.Bridges.PairingGram.partner (ObeliskV6.Bridges.PairingDiagramNormalForm.decode w) (↑r : Nat) =
      (↑r : Nat) + 1) :
  ∃ (v : ObeliskV6.Bridges.PairingDiagramNormalForm.CupWord m),
    ObeliskV6.Bridges.PairingDiagramNormalForm.decode w =
        ObeliskV6.Bridges.PairingIntervalLists.insertCup (ObeliskV6.Bridges.PairingDiagramNormalForm.decode v)
          (↑r : Nat) ∧
      Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related (ObeliskV6.Bridges.PairingDiagramNormalForm.term w)
        (ObeliskV6.Bridges.PairingDiagramNormalForm.term
          (ObeliskV6.Bridges.PairingDiagramNormalForm.CupWord.insert r v))
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingDiagramNormalForm.extract_cup

/--
info: 'ObeliskV6.Bridges.PairingDiagramNormalForm.same_decode_related' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingDiagramNormalForm.same_decode_related

/--
info: ObeliskV6.Bridges.PairingDiagramNormalForm.same_decode_related {m : Nat}
  (w v : ObeliskV6.Bridges.PairingDiagramNormalForm.CupWord m)
  (h : ObeliskV6.Bridges.PairingDiagramNormalForm.decode w = ObeliskV6.Bridges.PairingDiagramNormalForm.decode v) :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related (ObeliskV6.Bridges.PairingDiagramNormalForm.term w)
    (ObeliskV6.Bridges.PairingDiagramNormalForm.term v)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingDiagramNormalForm.same_decode_related

/--
info: def ObeliskV6.Bridges.PairingDiagramNormalForm.encodeData : (m : Nat) →
  (p : ObeliskV6.Bridges.PairingGram.Pairing) →
    ObeliskV6.Bridges.PairingGram.isPairing p = true →
      ObeliskV6.Bridges.PairingGram.nonCrossing p = true →
        List.length p = 2 * m →
          { w : ObeliskV6.Bridges.PairingDiagramNormalForm.CupWord m //
            ObeliskV6.Bridges.PairingDiagramNormalForm.decode w = p } :=
fun (m : Nat) (p : ObeliskV6.Bridges.PairingGram.Pairing) (hp : ObeliskV6.Bridges.PairingGram.isPairing p = true)
    (hnc : ObeliskV6.Bridges.PairingGram.nonCrossing p = true) (hlen : List.length p = 2 * m) =>
  Nat.recAux (motive := fun (m : Nat) =>
    (p : ObeliskV6.Bridges.PairingGram.Pairing) →
      ObeliskV6.Bridges.PairingGram.isPairing p = true →
        ObeliskV6.Bridges.PairingGram.nonCrossing p = true →
          List.length p = 2 * m →
            { w : ObeliskV6.Bridges.PairingDiagramNormalForm.CupWord m //
              ObeliskV6.Bridges.PairingDiagramNormalForm.decode w = p })
    (fun (p : ObeliskV6.Bridges.PairingGram.Pairing) (hp : ObeliskV6.Bridges.PairingGram.isPairing p = true)
        (hnc : ObeliskV6.Bridges.PairingGram.nonCrossing p = true) (hlen : List.length p = 2 * 0) =>
      have heq := ⋯;
      ⟨ObeliskV6.Bridges.PairingDiagramNormalForm.CupWord.empty, ⋯⟩)
    (fun (m : Nat)
        (ih :
          (p : ObeliskV6.Bridges.PairingGram.Pairing) →
            ObeliskV6.Bridges.PairingGram.isPairing p = true →
              ObeliskV6.Bridges.PairingGram.nonCrossing p = true →
                List.length p = 2 * m →
                  { w : ObeliskV6.Bridges.PairingDiagramNormalForm.CupWord m //
                    ObeliskV6.Bridges.PairingDiagramNormalForm.decode w = p })
        (p : ObeliskV6.Bridges.PairingGram.Pairing) (hp : ObeliskV6.Bridges.PairingGram.isPairing p = true)
        (hnc : ObeliskV6.Bridges.PairingGram.nonCrossing p = true) (hlen : List.length p = 2 * (m + 1)) =>
      have hex := ⋯;
      let r := Classical.choose hex;
      have hr := ⋯;
      have hcup := ⋯;
      have hsmall := ⋯;
      let v := ih (ObeliskV6.Bridges.PairingCapSurgery.cap p r) ⋯ ⋯ hsmall;
      ⟨ObeliskV6.Bridges.PairingDiagramNormalForm.CupWord.insert ⟨r, ⋯⟩ v.val, ⋯⟩)
    m p hp hnc hlen
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingDiagramNormalForm.encodeData

/--
info: def ObeliskV6.Bridges.PairingDiagramNormalForm.encode : (m : Nat) →
  (p : ObeliskV6.Bridges.PairingGram.Pairing) →
    ObeliskV6.Bridges.PairingGram.isPairing p = true →
      ObeliskV6.Bridges.PairingGram.nonCrossing p = true →
        List.length p = 2 * m → ObeliskV6.Bridges.PairingDiagramNormalForm.CupWord m :=
fun (m : Nat) (p : ObeliskV6.Bridges.PairingGram.Pairing) (hp : ObeliskV6.Bridges.PairingGram.isPairing p = true)
    (hnc : ObeliskV6.Bridges.PairingGram.nonCrossing p = true) (hlen : List.length p = 2 * m) =>
  (ObeliskV6.Bridges.PairingDiagramNormalForm.encodeData m p hp hnc hlen).val
-/
#guard_msgs in
#print ObeliskV6.Bridges.PairingDiagramNormalForm.encode

/--
info: 'ObeliskV6.Bridges.PairingDiagramNormalForm.decode_encode' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingDiagramNormalForm.decode_encode

/--
info: ObeliskV6.Bridges.PairingDiagramNormalForm.decode_encode (m : Nat) (p : ObeliskV6.Bridges.PairingGram.Pairing)
  (hp : ObeliskV6.Bridges.PairingGram.isPairing p = true) (hnc : ObeliskV6.Bridges.PairingGram.nonCrossing p = true)
  (hlen : List.length p = 2 * m) :
  ObeliskV6.Bridges.PairingDiagramNormalForm.decode
      (ObeliskV6.Bridges.PairingDiagramNormalForm.encode m p hp hnc hlen) =
    p
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingDiagramNormalForm.decode_encode

/--
info: 'ObeliskV6.Bridges.PairingDiagramNormalForm.encode_decode_related' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingDiagramNormalForm.encode_decode_related

/--
info: ObeliskV6.Bridges.PairingDiagramNormalForm.encode_decode_related {m : Nat}
  (w : ObeliskV6.Bridges.PairingDiagramNormalForm.CupWord m) :
  Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related
    (ObeliskV6.Bridges.PairingDiagramNormalForm.term
      (ObeliskV6.Bridges.PairingDiagramNormalForm.encode m (ObeliskV6.Bridges.PairingDiagramNormalForm.decode w) ⋯ ⋯ ⋯))
    (ObeliskV6.Bridges.PairingDiagramNormalForm.term w)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingDiagramNormalForm.encode_decode_related

/--
info: 'ObeliskV6.Bridges.PairingDiagramNormalForm.raw_pairing_normal_form' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.PairingDiagramNormalForm.raw_pairing_normal_form

/--
info: ObeliskV6.Bridges.PairingDiagramNormalForm.raw_pairing_normal_form (m : Nat) (p : ObeliskV6.Bridges.PairingGram.Pairing)
  (hp : ObeliskV6.Bridges.PairingGram.isPairing p = true) (hnc : ObeliskV6.Bridges.PairingGram.nonCrossing p = true)
  (hlen : List.length p = 2 * m) :
  ∃ (w : ObeliskV6.Bridges.PairingDiagramNormalForm.CupWord m),
    ObeliskV6.Bridges.PairingDiagramNormalForm.decode w = p ∧
      ∀ (v : ObeliskV6.Bridges.PairingDiagramNormalForm.CupWord m),
        ObeliskV6.Bridges.PairingDiagramNormalForm.decode v = p →
          Obelisk.Readings.Pairing.PairingIsing.Diagrams.Related (ObeliskV6.Bridges.PairingDiagramNormalForm.term v)
            (ObeliskV6.Bridges.PairingDiagramNormalForm.term w)
-/
#guard_msgs in
#check ObeliskV6.Bridges.PairingDiagramNormalForm.raw_pairing_normal_form
