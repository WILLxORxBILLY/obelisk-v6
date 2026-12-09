import Obelisk.Readings.NullPermanent
import ObeliskV6.Tables

/-!
# Bridges — equality of `NullPermanent.permLap` and `ObeliskV6.Tables.perm`

Lean core only. Joins `Obelisk.Readings.NullPermanent.permLap` (row-0 Laplace expansion over `Rat`)
with `ObeliskV6.Tables.perm` (list-erasure row expansion over `Int`), proving they agree on every
`n × n` integer matrix `t : Nat → Nat → Int` (`permLap_eq_perm`) and transferring the all-`n`
border-hook permanent formula `permLap_border` directly onto `ObeliskV6.Tables.perm`.

**What this bridge chooses:** the standard embedding `Int → Rat` on matrix entries, keeping
`Obelisk/` core self-contained (`scripts/layers.py`).
-/
namespace ObeliskV6.Bridges.PermanentBridge

open Obelisk
open Obelisk.Readings.CellPermanent
open Obelisk.Readings.NullPermanent
open ObeliskV6.Tables

theorem factRat_eq_fact (n : Nat) : factRat n = (fact n : Rat) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [factRat, fact, ih]
    push_cast
    rfl

private theorem sumTo_rat_eq_lsum (cols : List Nat) (f : Nat → Int) :
    sumTo cols.length (fun j => (f (cols.getD j 0) : Rat)) = (lsum cols f : Rat) := by
  induction cols with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons, sumTo_shift xs.length (fun j => (f ((x :: xs).getD j 0) : Rat))]
    have h0 : (x :: xs).getD 0 0 = x := rfl
    have htail : sumTo xs.length (fun j => (f ((x :: xs).getD (j + 1) 0) : Rat)) =
        sumTo xs.length (fun j => (f (xs.getD j 0) : Rat)) := by
      apply sumTo_congr; intro j _
      rfl
    rw [h0, htail, ih, lsum_cons]
    push_cast
    rfl

private theorem erase_getD_of_nodup :
    ∀ (cols : List Nat) (j c : Nat),
      cols.Nodup → j < cols.length → c < cols.length - 1 →
      (cols.erase (cols.getD j 0)).getD c 0 = cols.getD (if c < j then c else c + 1) 0
  | [], _, _, _, hj, _ => absurd hj (Nat.not_lt_zero _)
  | x :: xs, 0, c, _, _, _ => by
    simp [List.erase_cons_head]
  | x :: xs, j + 1, c, hnd, hj, hc => by
    have hpair := List.nodup_cons.mp hnd
    have hmem : xs.getD j 0 ∈ xs := by
      have hj' : j < xs.length := by simpa using hj
      have hget : xs.getD j 0 = xs[j] := by simp [List.getD_eq_getElem?_getD, hj']
      rw [hget]
      exact List.getElem_mem hj'
    have hne : x ≠ xs.getD j 0 := fun h => hpair.1 (h ▸ hmem)
    have hbeq : (x == (x :: xs).getD (j + 1) 0) = false := by
      simpa using beq_false_of_ne hne
    rw [List.erase_cons, hbeq]
    cases c with
    | zero => simp
    | succ c' =>
      have hrec := erase_getD_of_nodup xs j c' hpair.2 (by simpa using hj) (by simp at hc; omega)
      by_cases hlt : c' < j
      · have hlt' : c' + 1 < j + 1 := by omega
        simpa [hlt, hlt'] using hrec
      · have hlt' : ¬ (c' + 1 < j + 1) := by omega
        simpa [hlt, hlt'] using hrec

private theorem permLap_eq_permAux (t : Nat → Nat → Int) :
    ∀ (k row : Nat) (cols : List Nat),
      cols.length = k → cols.Nodup →
      permLap k (fun r c => (t (row + r) (cols.getD c 0) : Rat)) =
        (permAux t k row cols : Rat)
  | 0, _, _, _, _ => rfl
  | k + 1, row, cols, hlen, hnd => by
    simp only [permLap]
    have hstep :
        sumTo (k + 1) (fun j =>
          (t (row + 0) (cols.getD j 0) : Rat) *
            permLap k (minor0 j (fun r c => (t (row + r) (cols.getD c 0) : Rat)))) =
        sumTo cols.length (fun j =>
          ((t row (cols.getD j 0) * permAux t k (row + 1) (cols.erase (cols.getD j 0)) : Int) : Rat)) := by
      rw [hlen]
      apply sumTo_congr; intro j hj
      have hj_len : j < cols.length := by omega
      have hmem : cols.getD j 0 ∈ cols := by
        have hget : cols.getD j 0 = cols[j] := by simp [List.getD_eq_getElem?_getD, hj_len]
        rw [hget]; exact List.getElem_mem hj_len
      have herase_len : (cols.erase (cols.getD j 0)).length = k := by
        rw [List.length_erase_of_mem hmem, hlen]; omega
      have herase_nd : (cols.erase (cols.getD j 0)).Nodup := hnd.erase _
      have hmin :
          permLap k (minor0 j (fun r c => (t (row + r) (cols.getD c 0) : Rat))) =
          permLap k (fun r c => (t ((row + 1) + r) ((cols.erase (cols.getD j 0)).getD c 0) : Rat)) := by
        apply permLap_congr; intro r c _ hc
        simp only [minor0]
        rw [erase_getD_of_nodup cols j c hnd hj_len (by omega)]
        have hadd : row + (r + 1) = (row + 1) + r := by omega
        rw [hadd]
      rw [hmin, permLap_eq_permAux t k (row + 1) (cols.erase (cols.getD j 0)) herase_len herase_nd]
      simp only [Nat.add_zero]
      push_cast
      rfl
    rw [hstep, sumTo_rat_eq_lsum cols (fun c => t row c * permAux t k (row + 1) (cols.erase c))]
    rfl

private theorem range_getD (n c : Nat) (hc : c < n) : (List.range n).getD c 0 = c := by
  simp [List.getD_eq_getElem?_getD, hc]

/-- **Main bridge theorem (`permLap = Tables.perm` for every `n` and every integer matrix `t`):**
the rational Laplace permanent `Obelisk.Readings.NullPermanent.permLap` agrees identically with
`ObeliskV6.Tables.perm` on all integer tables. -/
theorem permLap_eq_perm (n : Nat) (t : Nat → Nat → Int) :
    permLap n (fun r c => (t r c : Rat)) = (perm n t : Rat) := by
  have hcongr :
      permLap n (fun r c => (t r c : Rat)) =
      permLap n (fun r c => (t (0 + r) ((List.range n).getD c 0) : Rat)) := by
    apply permLap_congr; intro r c _ hc
    rw [Nat.zero_add, range_getD n c hc]
  rw [hcongr, permLap_eq_permAux t n 0 (List.range n) (List.length_range) (List.nodup_range)]
  rfl

private theorem sumTo_int_eq_S (k : Nat) (f : Nat → Int) :
    sumTo k (fun i => (f i : Rat)) = (ObeliskV6.Tables.S k f : Rat) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [sumTo, ObeliskV6.Tables.S, ih]
    push_cast
    rfl

/-- **All-`n` border-hook permanent directly on `ObeliskV6.Tables.perm`:**
transfers `NullPermanent.permLap_border` across `permLap_eq_perm` to integer border perturbations. -/
theorem perm_border_tables (m : Nat) (T : Nat → Nat → Int)
    (hsupp : ∀ a b, 0 < a → a < m + 2 → b < m + 1 → T a b = 0) :
    (perm (m + 2) (fun a b => 1 + T a b) : Rat) =
      (fact (m + 2) : Rat) +
        ((ObeliskV6.Tables.S (m + 1) (fun j => T 0 j) + T 0 (m + 1) +
          ObeliskV6.Tables.S (m + 1) (fun r => T (r + 1) (m + 1)) : Int) : Rat) *
          (fact (m + 1) : Rat) +
        (ObeliskV6.Tables.S (m + 1) (fun j => T 0 j) : Rat) *
          (ObeliskV6.Tables.S (m + 1) (fun r => T (r + 1) (m + 1)) : Rat) * (fact m : Rat) := by
  rw [← permLap_eq_perm]
  have hcast : (fun a b => ((1 + T a b : Int) : Rat)) = (fun a b => (1 : Rat) + (T a b : Rat)) := by
    funext a b; push_cast; rfl
  rw [hcast, permLap_border m (fun a b => (T a b : Rat)) (fun a b ha0 ha hb => by
    rw [hsupp a b ha0 ha hb]; rfl)]
  rw [factRat_eq_fact, factRat_eq_fact, factRat_eq_fact, sumTo_int_eq_S, sumTo_int_eq_S]
  push_cast
  rfl

end ObeliskV6.Bridges.PermanentBridge
