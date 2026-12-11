import Obelisk.Readings.Pairing.PairingIsingDiagramSyntax
import ObeliskV6.Bridges.PairingIntervalLists
import ObeliskV6.Bridges.PairingCupInsertion

/-!
# Cup-word normal forms for raw noncrossing partner lists

Lean core only. **Stated choice:** canonical cup-word normal-form encoding of noncrossing raw partner lists (`PairingGram`) inside `PairingIsingDiagramSyntax`.

A cup word is built from the empty diagram by inserting adjacent cups.
Its interpretation is an actual raw partner list and a term in the independent
linear planar cup-cap presentation. The completeness proof uses only the
syntactic disjoint-cup relation, never equality in a path representation.
-/

namespace ObeliskV6.Bridges.PairingDiagramNormalForm

open Obelisk.Readings.Pairing.PairingIsing
open Obelisk.Readings.Pairing.PairingIsing.Diagrams
open ObeliskV6.Bridges.PairingGram
open ObeliskV6.Bridges.PairingCapSurgery
open ObeliskV6.Bridges.PairingIntervalLists
open ObeliskV6.Bridges.PairingCupInsertion

inductive CupWord : Nat → Type where
  | empty : CupWord 0
  | insert {m : Nat} (i : Fin (2 * m + 1)) (w : CupWord m) : CupWord (m + 1)

def decode : {m : Nat} → CupWord m → Pairing
  | _, .empty => []
  | _, .insert i w => insertCup (decode w) i.val

def term : {m : Nat} → CupWord m → Diagrams.Term 0 (2 * m)
  | _, .empty => .identity 0
  | m + 1, .insert i w => .comp (.cup (2 * m) i) (term w)

theorem decode_empty : decode .empty = [] := rfl

theorem decode_insert {m : Nat} (i : Fin (2 * m + 1)) (w : CupWord m) :
    decode (.insert i w) = insertCup (decode w) i.val := rfl

theorem term_empty : term .empty = .identity 0 := rfl

theorem term_insert {m : Nat} (i : Fin (2 * m + 1)) (w : CupWord m) :
    term (.insert i w) = .comp (.cup (2 * m) i) (term w) := rfl

theorem decode_length {m : Nat} (w : CupWord m) : (decode w).length = 2 * m := by
  induction w with
  | empty => rfl
  | @insert m i w ih =>
    rw [decode_insert, insertCup_length, ih]
    omega

theorem decode_valid {m : Nat} (w : CupWord m) : isPairing (decode w) = true := by
  induction w with
  | empty => rfl
  | @insert m i w ih =>
    apply insertCup_isPairing _ ih
    have hlen := decode_length w
    omega

theorem decode_nonCrossing {m : Nat} (w : CupWord m) :
    nonCrossing (decode w) = true := by
  induction w with
  | empty => rfl
  | @insert m i w ih =>
    apply insertCup_nonCrossing _ ih
    have hlen := decode_length w
    omega

/-- Reordering two disjoint cup insertions uses the syntactic planar relation. -/
theorem insert_related_comm {m : Nat} (i j : Fin (2 * m + 1))
    (hij : i.val ≤ j.val) (w : CupWord m) :
    Related (term (.insert (keepIndex i) (.insert j w)))
      (term (.insert (shiftIndex j) (.insert i w))) := by
  exact Related.trans
    (Related.symm (Related.comp_assoc _ _ _))
    (Related.trans
      (Related.comp_congr (Related.cup_cup (2 * m) i j hij) (Related.refl _))
      (Related.comp_assoc _ _ _))

/-- Any adjacent raw cup can be moved to the final insertion in a cup word. -/
theorem extract_cup (m : Nat) (w : CupWord (m + 1)) (r : Fin (2 * m + 1))
    (hcup : partner (decode w) r.val = r.val + 1) :
    ∃ v : CupWord m,
      decode w = insertCup (decode v) r.val ∧
      Related (term w) (term (.insert r v)) := by
  induction m with
  | zero =>
    cases w with
    | insert s v =>
      cases v
      have hs : s = r := by apply Fin.ext; omega
      subst s
      exact ⟨.empty, rfl, Related.refl _⟩
  | succ m ih =>
    cases w with
    | insert s tail =>
      have hlen := decode_length tail
      have hp := decode_valid tail
      have hs : s.val ≤ (decode tail).length := by omega
      have hr : r.val + 1 < (insertCup (decode tail) s.val).length := by
        rw [insertCup_length]
        omega
      obtain heq | hbefore | hafter :=
        cup_insertCup_cases (decode tail) hp s.val hs r.val hr hcup
      · have heqFin : r = s := Fin.ext heq
        subst r
        exact ⟨tail, rfl, Related.refl _⟩
      · let r₀ : Fin (2 * m + 1) := ⟨r.val, by omega⟩
        let s₀ : Fin (2 * m + 1) := ⟨s.val - 2, by omega⟩
        have hcup₀ : partner (decode tail) r₀.val = r₀.val + 1 := hbefore.2
        obtain ⟨v, hv, hrel⟩ := ih tail r₀ hcup₀
        refine ⟨.insert s₀ v, ?_, ?_⟩
        · have horder : r₀.val ≤ s₀.val := by dsimp [r₀, s₀]; omega
          have hbound : s₀.val ≤ (decode v).length := by
            have hvlen := decode_length v
            omega
          have hcomm := insertCup_comm (decode v) r₀.val s₀.val horder hbound
          have hs₂ : s₀.val + 2 = s.val := by dsimp [s₀]; omega
          rw [hs₂] at hcomm
          change insertCup (decode tail) s.val =
            insertCup (insertCup (decode v) s₀.val) r.val
          rw [hv]
          exact hcomm.symm
        · have hcontext : Related (term (.insert s tail))
              (term (.insert s (.insert r₀ v))) :=
            Related.comp_congr (Related.refl _) hrel
          apply Related.trans hcontext
          have hsIndex : s = shiftIndex s₀ := by apply Fin.ext; dsimp [s₀, shiftIndex]; omega
          have hrIndex : r = keepIndex r₀ := Fin.ext rfl
          rw [hsIndex, hrIndex]
          exact Related.symm (insert_related_comm r₀ s₀ (by dsimp [r₀, s₀]; omega) v)
      · let r₀ : Fin (2 * m + 1) := ⟨r.val - 2, by omega⟩
        let s₀ : Fin (2 * m + 1) := ⟨s.val, by omega⟩
        have hcup₀ : partner (decode tail) r₀.val = r₀.val + 1 := by
          dsimp [r₀]
          omega
        obtain ⟨v, hv, hrel⟩ := ih tail r₀ hcup₀
        refine ⟨.insert s₀ v, ?_, ?_⟩
        · have horder : s₀.val ≤ r₀.val := by dsimp [r₀, s₀]; omega
          have hbound : r₀.val ≤ (decode v).length := by
            have hvlen := decode_length v
            omega
          have hcomm := insertCup_comm (decode v) s₀.val r₀.val horder hbound
          have hr₂ : r₀.val + 2 = r.val := by dsimp [r₀]; omega
          rw [hr₂] at hcomm
          change insertCup (decode tail) s.val =
            insertCup (insertCup (decode v) s₀.val) r.val
          rw [hv]
          exact hcomm
        · have hcontext : Related (term (.insert s tail))
              (term (.insert s (.insert r₀ v))) :=
            Related.comp_congr (Related.refl _) hrel
          apply Related.trans hcontext
          have hsIndex : s = keepIndex s₀ := Fin.ext rfl
          have hrIndex : r = shiftIndex r₀ := by apply Fin.ext; dsimp [r₀, shiftIndex]; omega
          rw [hsIndex, hrIndex]
          exact insert_related_comm s₀ r₀ (by dsimp [r₀, s₀]; omega) v

/-- Equal raw partner lists give syntactically related cup expressions. -/
theorem same_decode_related {m : Nat} (w v : CupWord m)
    (h : decode w = decode v) : Related (term w) (term v) := by
  induction m with
  | zero =>
    cases w
    cases v
    exact Related.refl _
  | succ m ih =>
    cases w with
    | insert i w =>
      have hi : i.val ≤ (decode w).length := by
        have hwlen := decode_length w
        omega
      have hcup : partner (decode v) i.val = i.val + 1 := by
        rw [← h]
        exact partner_insertCup_left (decode w) i.val hi
      obtain ⟨u, hu, hrel⟩ := extract_cup m v i hcup
      have heq : decode w = decode u := by
        have huBound : i.val ≤ (decode u).length := by
          have hulen := decode_length u
          omega
        have hc := congrArg (fun p => cap p i.val) (h.trans hu)
        change cap (insertCup (decode w) i.val) i.val =
          cap (insertCup (decode u) i.val) i.val at hc
        rw [cap_insertCup _ _ hi, cap_insertCup _ _ huBound] at hc
        exact hc
      exact Related.trans (Related.comp_congr (Related.refl _) (ih w u heq))
        (Related.symm hrel)

/-- Recursive cap deletion constructs a word for every valid noncrossing pairing. -/
noncomputable def encodeData (m : Nat) (p : Pairing)
    (hp : isPairing p = true) (hnc : nonCrossing p = true)
    (hlen : p.length = 2 * m) : {w : CupWord m // decode w = p} := by
  classical
  induction m generalizing p with
  | zero =>
    have heq : p = [] := List.eq_nil_of_length_eq_zero hlen
    exact ⟨.empty, heq.symm⟩
  | succ m ih =>
    have hex := exists_adjacent_cup p hp hnc (by omega)
    let r := Classical.choose hex
    have hr := (Classical.choose_spec hex).1
    have hcup := (Classical.choose_spec hex).2
    have hsmall : (cap p r).length = 2 * m := by rw [cap_length, hlen]; omega
    let v := ih (cap p r) (cap_isPairing p hp hr) (cap_nonCrossing p hp hnc hr) hsmall
    refine ⟨.insert ⟨r, by omega⟩ v.val, ?_⟩
    change insertCup (decode v.val) r = p
    rw [v.property]
    exact insertCup_cap p hp r hr hcup

noncomputable def encode (m : Nat) (p : Pairing)
    (hp : isPairing p = true) (hnc : nonCrossing p = true)
    (hlen : p.length = 2 * m) : CupWord m :=
  (encodeData m p hp hnc hlen).val

theorem decode_encode (m : Nat) (p : Pairing)
    (hp : isPairing p = true) (hnc : nonCrossing p = true)
    (hlen : p.length = 2 * m) : decode (encode m p hp hnc hlen) = p :=
  (encodeData m p hp hnc hlen).property

/-- Re-encoding a word's raw pairing changes it only by syntactic planar moves. -/
theorem encode_decode_related {m : Nat} (w : CupWord m) :
    Related (term (encode m (decode w) (decode_valid w)
      (decode_nonCrossing w) (decode_length w))) (term w) := by
  apply same_decode_related
  exact decode_encode _ _ _ _ _

/-- Every valid raw pairing is realized by a word, uniquely up to planar relations. -/
theorem raw_pairing_normal_form (m : Nat) (p : Pairing)
    (hp : isPairing p = true) (hnc : nonCrossing p = true)
    (hlen : p.length = 2 * m) :
    ∃ w : CupWord m, decode w = p ∧
      ∀ v : CupWord m, decode v = p → Related (term v) (term w) := by
  refine ⟨encode m p hp hnc hlen, decode_encode m p hp hnc hlen, ?_⟩
  intro v hv
  apply same_decode_related
  rw [hv, decode_encode]

end ObeliskV6.Bridges.PairingDiagramNormalForm
