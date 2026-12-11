import Obelisk.Readings.Pairing.PairingIsingBasis
import ObeliskV6.Bridges.PairingCapSurgery

/-!
# Actual interval-cut partner lists

Lean core only. **Stated choice:** encodes interval pairings by a Boolean word recording cuts
between consecutive cells in the ordered endpoint labelling of `PairingGram`. Starting from one
cup, a true bit inserts a cup before the previous matching; a false bit
inserts a cup just inside its first endpoint. Both are concrete operations
on the repository's raw partner lists. Inserting a cup preserves validity
and noncrossing, and the existing cap operation removes it exactly.
-/

namespace ObeliskV6.Bridges.PairingIntervalLists

open Obelisk.Readings.Pairing.PairingIsing
open ObeliskV6.Bridges.PairingGram
open ObeliskV6.Bridges.PairingLoopSemantics
open ObeliskV6.Bridges.PairingCapSurgery

def insertPartner (p : Pairing) (r k : Nat) : Nat :=
  if k = r then r + 1
  else if k = r + 1 then r
  else skip r (partner p (drop r k))

def insertCup (p : Pairing) (r : Nat) : Pairing :=
  (List.range (p.length + 2)).map (insertPartner p r)

@[simp] theorem insertCup_length (p : Pairing) (r : Nat) :
    (insertCup p r).length = p.length + 2 := by simp [insertCup]

theorem partner_insertCup (p : Pairing) (r k : Nat)
    (hk : k < p.length + 2) :
    partner (insertCup p r) k = insertPartner p r k := by
  simp [partner, insertCup, hk]

theorem partner_insertCup_left (p : Pairing) (r : Nat)
    (hr : r ≤ p.length) : partner (insertCup p r) r = r + 1 := by
  rw [partner_insertCup p r r (by omega)]
  simp [insertPartner]

theorem partner_insertCup_right (p : Pairing) (r : Nat)
    (hr : r ≤ p.length) : partner (insertCup p r) (r + 1) = r := by
  rw [partner_insertCup p r (r + 1) (by omega)]
  simp [insertPartner]

theorem partner_insertCup_skip (p : Pairing) (r : Nat)
    (hr : r ≤ p.length) (k : Nat) (hk : k < p.length) :
    partner (insertCup p r) (skip r k) = skip r (partner p k) := by
  have hs : skip r k < p.length + 2 :=
    skip_lt (p.length + 2) r k (by omega) (by omega)
  rw [partner_insertCup p r (skip r k) hs]
  simp only [insertPartner, ite_eq_right (skip_ne_left r k),
    ite_eq_right (skip_ne_right r k), drop_skip]

theorem insertCup_isPairing (p : Pairing) (hp : isPairing p = true)
    (r : Nat) (hr : r ≤ p.length) : isPairing (insertCup p r) = true := by
  apply (isPairing_true_iff (insertCup p r)).mpr
  intro i hi
  have hi' : i < p.length + 2 := by simpa only [insertCup_length] using hi
  by_cases hl : i = r
  · subst i
    rw [partner_insertCup_left p r hr, partner_insertCup_right p r hr]
    refine ⟨?_, ?_, rfl⟩
    · simp only [insertCup_length]
      omega
    · omega
  by_cases hh : i = r + 1
  · subst i
    rw [partner_insertCup_right p r hr, partner_insertCup_left p r hr]
    refine ⟨?_, ?_, rfl⟩
    · simp only [insertCup_length]
      omega
    · omega
  have hk : drop r i < p.length := by
    have h := drop_lt (p.length + 2) r i (by omega) hi' hl hh
    simpa using h
  have hiEq := skip_drop r i hl hh
  have hpk := partner_lt p hp (drop r i) hk
  rw [← hiEq, partner_insertCup_skip p r hr _ hk,
    partner_insertCup_skip p r hr _ hpk, partner_involutive p hp _ hk]
  refine ⟨?_, ?_, rfl⟩
  · simp only [insertCup_length]
    exact skip_lt (p.length + 2) r _ (by omega) (by omega)
  · intro h
    exact partner_ne p hp _ hk (skip_injective r h)

theorem insertCup_nonCrossing (p : Pairing) (hnc : nonCrossing p = true)
    (r : Nat) (hr : r ≤ p.length) : nonCrossing (insertCup p r) = true := by
  apply (nonCrossing_true_iff (insertCup p r)).mpr
  intro i hi j hj hcross
  have hi' : i < p.length + 2 := by simpa only [insertCup_length] using hi
  have hj' : j < p.length + 2 := by simpa only [insertCup_length] using hj
  by_cases hil : i = r
  · subst i
    rw [partner_insertCup_left p r hr] at hcross
    omega
  by_cases hir : i = r + 1
  · subst i
    rw [partner_insertCup_right p r hr] at hcross
    omega
  by_cases hjl : j = r
  · subst j
    rw [partner_insertCup_left p r hr] at hcross
    omega
  by_cases hjr : j = r + 1
  · subst j
    rw [partner_insertCup_right p r hr] at hcross
    omega
  have hdi : drop r i < p.length := by
    have h := drop_lt (p.length + 2) r i (by omega) hi' hil hir
    simpa using h
  have hdj : drop r j < p.length := by
    have h := drop_lt (p.length + 2) r j (by omega) hj' hjl hjr
    simpa using h
  have hei := skip_drop r i hil hir
  have hej := skip_drop r j hjl hjr
  rw [← hei, ← hej, partner_insertCup_skip p r hr _ hdi,
    partner_insertCup_skip p r hr _ hdj] at hcross
  exact not_cross p hnc hdi hdj
    ((skip_lt_iff r _ _).mp hcross.1)
    ((skip_lt_iff r _ _).mp hcross.2.1)
    ((skip_lt_iff r _ _).mp hcross.2.2)

theorem cap_insertCup (p : Pairing) (r : Nat) (hr : r ≤ p.length) :
    cap (insertCup p r) r = p := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have hi' : i < p.length := hj
    have hc : i < (insertCup p r).length - 2 := by simpa using hi'
    have hpartner : partner (cap (insertCup p r) r) i = partner p i := by
      rw [partner_cap _ _ _ hc]
      simp only [capPartner, splice, partner_insertCup_skip p r hr i hi',
        ite_eq_right (skip_ne_left r (partner p i)),
        ite_eq_right (skip_ne_right r (partner p i)), drop_skip]
    simpa [partner, hi, hj] using hpartner

def intervalPairing : (n : Nat) → Basis.BitWord n → Pairing
  | 0, _ => [1, 0]
  | n + 1, (b, w) => insertCup (intervalPairing n w) (if b then 0 else 1)

theorem intervalPairing_length (n : Nat) (w : Basis.BitWord n) :
    (intervalPairing n w).length = 2 * (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases w with ⟨b, w⟩
    change (insertCup (intervalPairing n w) (if b then 0 else 1)).length = _
    rw [insertCup_length, ih]
    omega

theorem intervalPairing_isPairing (n : Nat) (w : Basis.BitWord n) :
    isPairing (intervalPairing n w) = true := by
  induction n with
  | zero =>
    change isPairing [1, 0] = true
    decide
  | succ n ih =>
    rcases w with ⟨b, w⟩
    apply insertCup_isPairing _ (ih w)
    have hlen := intervalPairing_length n w
    cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega

theorem intervalPairing_nonCrossing (n : Nat) (w : Basis.BitWord n) :
    nonCrossing (intervalPairing n w) = true := by
  induction n with
  | zero =>
    change nonCrossing [1, 0] = true
    decide
  | succ n ih =>
    rcases w with ⟨b, w⟩
    apply insertCup_nonCrossing _ (ih w)
    have hlen := intervalPairing_length n w
    cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega

theorem intervalPairing_cap (n : Nat) (b : Bool) (w : Basis.BitWord n) :
    cap (intervalPairing (n + 1) (b, w)) (if b then 0 else 1) =
      intervalPairing n w := by
  apply cap_insertCup
  have hlen := intervalPairing_length n w
  cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega

theorem intervalPairing_cup (n : Nat) (b : Bool) (w : Basis.BitWord n) :
    partner (intervalPairing (n + 1) (b, w)) (if b then 0 else 1) =
      (if b then 0 else 1) + 1 := by
  apply partner_insertCup_left
  have hlen := intervalPairing_length n w
  cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega

theorem intervalPairing_first_cut (n : Nat) (b : Bool) (w : Basis.BitWord n) :
    partner (intervalPairing (n + 1) (b, w)) 0 = 1 ↔ b = true := by
  have hlen := intervalPairing_length n w
  cases b
  · have hp := intervalPairing_isPairing n w
    have hk : 0 < (intervalPairing n w).length := by omega
    have hne := partner_ne _ hp 0 hk
    have hnot : ¬ partner (intervalPairing n w) 0 < 1 := by omega
    have h := partner_insertCup_skip (intervalPairing n w) 1 (by omega) 0 hk
    have hs : skip 1 0 = 0 := rfl
    rw [hs] at h
    simp only [skip, ite_eq_right hnot] at h
    change partner (insertCup (intervalPairing n w) 1) 0 = 1 ↔ false = true
    constructor
    · intro he
      omega
    · intro he
      cases he
  · have h := intervalPairing_cup n true w
    change partner (intervalPairing (n + 1) (true, w)) 0 = 1 at h
    exact ⟨fun _ => rfl, fun _ => h⟩

theorem intervalPairing_injective (n : Nat) :
    Function.Injective (intervalPairing n) := by
  induction n with
  | zero =>
    intro s t _
    cases s
    cases t
    rfl
  | succ n ih =>
    rintro ⟨a, s⟩ ⟨b, t⟩ h
    have hab : a = b := by
      have hbits : a = true ↔ b = true := by
        rw [← intervalPairing_first_cut n a s, ← intervalPairing_first_cut n b t, h]
      cases a <;> cases b <;> simp_all
    subst b
    have hcap := congrArg (fun p => cap p (if a then 0 else 1)) h
    rw [intervalPairing_cap, intervalPairing_cap] at hcap
    exact Prod.ext rfl (ih hcap)

end ObeliskV6.Bridges.PairingIntervalLists
