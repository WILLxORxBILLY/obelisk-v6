import ObeliskV6.Bridges.PairingPathEvaluation
import Obelisk.Readings.Pairing.PairingIsingCoordinates

/-!
# Arbitrary-position insertion of the concrete Ising paths

Lean core only. **Stated choice:** under the path-height encoding chosen in
`PairingOperationalJoin`, ordered Boolean coordinate insertion is identified with a detour in the
actual `PairingOperationalJoin.pathHeight` function. These are coordinate
identities; no Gram statement is assumed.
-/

namespace ObeliskV6.Bridges.PairingPathInsertion

open Obelisk.Readings.Pairing.PairingIsing
open Obelisk.Readings.Pairing.PairingIsing.Coordinates
open ObeliskV6.Bridges.PairingGram
open ObeliskV6.Bridges.PairingOperationalJoin
open ObeliskV6.Bridges.PairingCapSurgery
open ObeliskV6.Bridges.PairingPathEvaluation

variable {n : Nat}

/-- Insertion on the even vertices, including both fixed boundary vertices. -/
theorem evenHeight_insert (i : Fin (n + 1)) (b : Bool) (x : Cube n) (v : Nat) :
    evenHeight (n + 2) (insert i b x) v =
      if v ≤ i.val then evenHeight (n + 1) x v
      else if v = i.val + 1 then bitHeight b
      else evenHeight (n + 1) x (v - 1) := by
  have hi := i.isLt
  by_cases hbefore : v ≤ i.val
  · rw [ite_eq_left hbefore]
    by_cases hz : v = 0
    · subst v
      simp
    · have hold : 0 < v ∧ v < n + 1 := by constructor <;> omega
      have hnew : 0 < v ∧ v < n + 2 := by constructor <;> omega
      simp only [evenHeight, dite_eq_left hold, dite_eq_left hnew]
      have hread := insert_before i b x (⟨v - 1, by omega⟩ : Fin (n + 1))
        (by change v - 1 < i.val; omega)
      rw [hread]
  · rw [ite_eq_right hbefore]
    by_cases hat : v = i.val + 1
    · rw [ite_eq_left hat]
      have hnew : 0 < v ∧ v < n + 2 := by constructor <;> omega
      simp only [evenHeight, dite_eq_left hnew]
      have heq : (⟨v - 1, by omega⟩ : Fin (n + 1)) = i := by
        apply Fin.ext
        change v - 1 = i.val
        omega
      rw [heq, insert_at]
      rfl
    · rw [ite_eq_right hat]
      by_cases hv : v < n + 2
      · have hold : 0 < v - 1 ∧ v - 1 < n + 1 := by constructor <;> omega
        have hnew : 0 < v ∧ v < n + 2 := by constructor <;> omega
        simp only [evenHeight, dite_eq_left hold, dite_eq_left hnew]
        have hread := insert_after i b x (⟨v - 1, by omega⟩ : Fin (n + 1))
          (by change i.val < v - 1; omega)
        rw [hread]
      · rw [evenHeight_outside (n + 2) (insert i b x) v (by omega)]
        rw [evenHeight_outside (n + 1) x (v - 1) (by omega)]

private theorem even_or_odd (j : Nat) :
    (∃ v, j = 2 * v) ∨ (∃ v, j = 2 * v + 1) := by
  by_cases h : j % 2 = 0
  · exact Or.inl ⟨j / 2, by omega⟩
  · exact Or.inr ⟨j / 2, by omega⟩

/-- An odd-position cup inserts an arbitrary even height. -/
theorem pathHeight_insert_odd (i : Fin (n + 1)) (b : Bool) (x : Cube n) :
    pathHeight (n + 2) (insert i b x) =
      insertHeight (pathHeight (n + 1) x) (2 * i.val + 1) (bitHeight b) := by
  funext j
  rcases even_or_odd j with ⟨v, rfl⟩ | ⟨v, rfl⟩
  · rw [pathHeight_even, evenHeight_insert]
    by_cases hbefore : v ≤ i.val
    · have hle : 2 * v ≤ 2 * i.val + 1 := by omega
      simp only [ite_eq_left hbefore, insertHeight, ite_eq_left hle, pathHeight_even]
    · rw [ite_eq_right hbefore]
      by_cases hat : v = i.val + 1
      · have hle : ¬ 2 * v ≤ 2 * i.val + 1 := by omega
        have heq : 2 * v = (2 * i.val + 1) + 1 := by omega
        simp only [ite_eq_left hat, insertHeight, ite_eq_right hle, ite_eq_left heq]
      · have hle : ¬ 2 * v ≤ 2 * i.val + 1 := by omega
        have hne : 2 * v ≠ (2 * i.val + 1) + 1 := by omega
        have hshift : 2 * v - 2 = 2 * (v - 1) := by omega
        simp only [ite_eq_right hat, insertHeight, ite_eq_right hle,
          ite_eq_right hne, hshift, pathHeight_even]
  · rw [pathHeight_odd]
    by_cases hbefore : v ≤ i.val
    · have hle : 2 * v + 1 ≤ 2 * i.val + 1 := by omega
      simp only [insertHeight, ite_eq_left hle, pathHeight_odd]
    · have hle : ¬ 2 * v + 1 ≤ 2 * i.val + 1 := by omega
      have hne : 2 * v + 1 ≠ (2 * i.val + 1) + 1 := by omega
      have hshift : 2 * v + 1 - 2 = 2 * (v - 1) + 1 := by omega
      simp only [insertHeight, ite_eq_right hle, ite_eq_right hne,
        hshift, pathHeight_odd]

/-- An even-position cup repeats the even height immediately to its left. -/
theorem pathHeight_insert_even (i : Fin (n + 1)) (x : Cube n) :
    pathHeight (n + 2) (insert i (evenBit (n + 1) x i.val) x) =
      insertHeight (pathHeight (n + 1) x) (2 * i.val) 1 := by
  funext j
  rcases even_or_odd j with ⟨v, rfl⟩ | ⟨v, rfl⟩
  · rw [pathHeight_even, evenHeight_insert]
    by_cases hbefore : v ≤ i.val
    · have hle : 2 * v ≤ 2 * i.val := by omega
      simp only [ite_eq_left hbefore, insertHeight, ite_eq_left hle, pathHeight_even]
    · have hle : ¬ 2 * v ≤ 2 * i.val := by omega
      have hne : 2 * v ≠ 2 * i.val + 1 := by omega
      have hshift : 2 * v - 2 = 2 * (v - 1) := by omega
      simp only [ite_eq_right hbefore, insertHeight, ite_eq_right hle,
        ite_eq_right hne, hshift, pathHeight_even]
      by_cases hat : v = i.val + 1
      · rw [ite_eq_left hat]
        have hv : v - 1 = i.val := by omega
        rw [hv, evenHeight_eq_bit]
      · rw [ite_eq_right hat]
  · rw [pathHeight_odd]
    by_cases hbefore : v < i.val
    · have hle : 2 * v + 1 ≤ 2 * i.val := by omega
      simp only [insertHeight, ite_eq_left hle, pathHeight_odd]
    · have hle : ¬ 2 * v + 1 ≤ 2 * i.val := by omega
      by_cases hat : v = i.val
      · have heq : 2 * v + 1 = 2 * i.val + 1 := by omega
        simp only [insertHeight, ite_eq_right hle, ite_eq_left heq]
      · have hne : 2 * v + 1 ≠ 2 * i.val + 1 := by omega
        have hshift : 2 * v + 1 - 2 = 2 * (v - 1) + 1 := by omega
        simp only [insertHeight, ite_eq_right hle, ite_eq_right hne,
          hshift, pathHeight_odd]

/-- The final even cup repeats the fixed right boundary height zero. -/
theorem pathHeight_insert_last (x : Cube n) :
    pathHeight (n + 2) (insert (⟨n, by omega⟩ : Fin (n + 1)) false x) =
      insertHeight (pathHeight (n + 1) x) (2 * (n + 1)) 1 := by
  funext j
  rcases even_or_odd j with ⟨v, rfl⟩ | ⟨v, rfl⟩
  · rw [pathHeight_even, evenHeight_insert]
    by_cases hbefore : v ≤ n
    · have hle : 2 * v ≤ 2 * (n + 1) := by omega
      simp only [ite_eq_left hbefore, insertHeight, ite_eq_left hle, pathHeight_even]
    · rw [ite_eq_right hbefore]
      by_cases hat : v = n + 1
      · rw [ite_eq_left hat]
        have hle : 2 * v ≤ 2 * (n + 1) := by omega
        simp only [insertHeight, ite_eq_left hle, pathHeight_even, bitHeight]
        rw [evenHeight_outside (n + 1) x v (by omega)]
        simp
      · have hle : ¬ 2 * v ≤ 2 * (n + 1) := by omega
        have hne : 2 * v ≠ 2 * (n + 1) + 1 := by omega
        have hshift : 2 * v - 2 = 2 * (v - 1) := by omega
        simp only [ite_eq_right hat, insertHeight, ite_eq_right hle,
          ite_eq_right hne, hshift, pathHeight_even]
  · rw [pathHeight_odd]
    by_cases hbefore : v < n + 1
    · have hle : 2 * v + 1 ≤ 2 * (n + 1) := by omega
      simp only [insertHeight, ite_eq_left hle, pathHeight_odd]
    · have hle : ¬ 2 * v + 1 ≤ 2 * (n + 1) := by omega
      by_cases hat : v = n + 1
      · have heq : 2 * v + 1 = 2 * (n + 1) + 1 := by omega
        simp only [insertHeight, ite_eq_right hle, ite_eq_left heq]
      · have hne : 2 * v + 1 ≠ 2 * (n + 1) + 1 := by omega
        have hshift : 2 * v + 1 - 2 = 2 * (v - 1) + 1 := by omega
        simp only [insertHeight, ite_eq_right hle, ite_eq_right hne,
          hshift, pathHeight_odd]

/-- A compatible even cup selects precisely the repeated neighboring bit. -/
theorem compatible_even_insert (p : Pairing) (i : Fin (n + 1))
    (b : Bool) (x : Cube n) (hr : 2 * i.val < p.length)
    (hcup : partner p (2 * i.val) = 2 * i.val + 1)
    (hc : compatible (n + 2) p (insert i b x) = true) :
    b = evenBit (n + 1) x i.val := by
  have he := compatible_cup (n + 2) p (insert i b x) hc (2 * i.val) hr hcup
  have hnext : 2 * i.val + 2 = 2 * (i.val + 1) := by omega
  rw [hnext, pathHeight_even, pathHeight_even,
    evenHeight_insert, evenHeight_insert] at he
  have hn : ¬ i.val + 1 ≤ i.val := by omega
  simp only [Nat.le_refl, ite_true, ite_eq_right hn] at he
  rw [evenHeight_eq_bit] at he
  exact bitHeight_injective he.symm

/-- The final even cup selects the fixed right boundary bit. -/
theorem compatible_last_insert (p : Pairing) (b : Bool) (x : Cube n)
    (hr : 2 * (n + 1) < p.length)
    (hcup : partner p (2 * (n + 1)) = 2 * (n + 1) + 1)
    (hc : compatible (n + 2) p
      (insert (⟨n, by omega⟩ : Fin (n + 1)) b x) = true) : b = false := by
  have he := compatible_cup (n + 2) p
    (insert (⟨n, by omega⟩ : Fin (n + 1)) b x) hc (2 * (n + 1)) hr hcup
  have hnext : 2 * (n + 1) + 2 = 2 * (n + 2) := by omega
  rw [hnext, pathHeight_even, pathHeight_even,
    evenHeight_insert, evenHeight_insert] at he
  have h₁ : ¬ n + 1 ≤ n := by omega
  have h₂ : ¬ n + 2 ≤ n := by omega
  have hne : n + 2 ≠ n + 1 := by omega
  simp only [ite_eq_right h₁, ite_true, ite_eq_right h₂, ite_eq_right hne] at he
  have hs : n + 2 - 1 = n + 1 := by omega
  rw [hs, evenHeight_outside (n + 1) x (n + 1) (by omega)] at he
  apply bitHeight_injective
  simpa [bitHeight] using he

/-- The existing Boolean compatibility predicate is exactly the all-endpoint relation. -/
theorem compatible_iff_all (m : Nat) (p : Pairing) (hp : isPairing p = true)
    (x : Cube (m - 1)) :
    compatible m p x = true ↔ AllHeights p (pathHeight m x) :=
  (compatible_iff_heights m p x).trans (heightCompatible_iff_all p hp _)

/-- The unique bit selected by a nonshared odd cap. -/
def oddChoice (p : Pairing) (i : Fin (n + 1)) (x : Cube n) : Bool :=
  evenBit (n + 1) x (drop (2 * i.val + 1) (partner p (2 * i.val + 1)) / 2)

theorem compatible_odd_shared (p : Pairing) (hp : isPairing p = true)
    (i : Fin (n + 1)) (hr : (2 * i.val + 1) + 1 < p.length)
    (hshared : partner p (2 * i.val + 1) = (2 * i.val + 1) + 1)
    (b : Bool) (x : Cube n) :
    compatible (n + 2) p (insert i b x) = true ↔
      compatible (n + 1) (cap p (2 * i.val + 1)) x = true := by
  rw [compatible_iff_all (n + 2) p hp, pathHeight_insert_odd,
    inserted_shared_iff p hp hr hshared,
    ← compatible_iff_all (n + 1) (cap p (2 * i.val + 1)) (cap_isPairing p hp hr)]

theorem compatible_odd_nonshared (p : Pairing) (hp : isPairing p = true)
    (hnc : nonCrossing p = true) (i : Fin (n + 1))
    (hr : (2 * i.val + 1) + 1 < p.length)
    (hshared : partner p (2 * i.val + 1) ≠ (2 * i.val + 1) + 1)
    (b : Bool) (x : Cube n) :
    compatible (n + 2) p (insert i b x) = true ↔
      compatible (n + 1) (cap p (2 * i.val + 1)) x = true ∧ b = oddChoice p i x := by
  rw [compatible_iff_all (n + 2) p hp, pathHeight_insert_odd,
    inserted_nonshared_iff p hp hnc hr hshared,
    ← compatible_iff_all (n + 1) (cap p (2 * i.val + 1)) (cap_isPairing p hp hr)]
  have hpar := dropped_partner_opposite_parity p hp hnc hr hshared
  have hmod : drop (2 * i.val + 1) (partner p (2 * i.val + 1)) % 2 = 0 := by omega
  have hheight :
      pathHeight (n + 1) x (drop (2 * i.val + 1) (partner p (2 * i.val + 1))) =
        bitHeight (oddChoice p i x) := by
    simp only [pathHeight, hmod, ite_true, evenHeight_eq_bit, oddChoice]
  rw [hheight]
  constructor
  · rintro ⟨hc, hb⟩
    exact ⟨hc, bitHeight_injective hb⟩
  · rintro ⟨hc, hb⟩
    exact ⟨hc, congrArg bitHeight hb⟩

/-- At the repeated anchor height, every even cap has the reduced compatibility. -/
theorem compatible_even_anchor (p : Pairing) (hp : isPairing p = true)
    (hnc : nonCrossing p = true) (i : Fin (n + 1))
    (hr : 2 * i.val + 1 < p.length) (x : Cube n) :
    compatible (n + 2) p (insert i (evenBit (n + 1) x i.val) x) = true ↔
      compatible (n + 1) (cap p (2 * i.val)) x = true := by
  rw [compatible_iff_all (n + 2) p hp, pathHeight_insert_even]
  by_cases hshared : partner p (2 * i.val) = 2 * i.val + 1
  · rw [inserted_shared_iff p hp hr hshared,
      ← compatible_iff_all (n + 1) (cap p (2 * i.val)) (cap_isPairing p hp hr)]
  · rw [inserted_nonshared_iff p hp hnc hr hshared,
      ← compatible_iff_all (n + 1) (cap p (2 * i.val)) (cap_isPairing p hp hr)]
    have hpar := dropped_partner_opposite_parity p hp hnc hr hshared
    have hmod : drop (2 * i.val) (partner p (2 * i.val)) % 2 = 1 := by omega
    rw [pathHeight_of_odd (n + 1) x _ hmod]
    simp

theorem compatible_even_shared (p : Pairing) (hp : isPairing p = true)
    (i : Fin (n + 1)) (hr : 2 * i.val + 1 < p.length)
    (hshared : partner p (2 * i.val) = 2 * i.val + 1)
    (b : Bool) (x : Cube n) :
    compatible (n + 2) p (insert i b x) = true ↔
      b = evenBit (n + 1) x i.val ∧
        compatible (n + 1) (cap p (2 * i.val)) x = true := by
  have hanchor :
      compatible (n + 2) p (insert i (evenBit (n + 1) x i.val) x) = true ↔
        compatible (n + 1) (cap p (2 * i.val)) x = true := by
    rw [compatible_iff_all (n + 2) p hp, pathHeight_insert_even,
      inserted_shared_iff p hp hr hshared,
      ← compatible_iff_all (n + 1) (cap p (2 * i.val)) (cap_isPairing p hp hr)]
  constructor
  · intro hc
    have hb := compatible_even_insert p i b x (by omega) hshared hc
    refine ⟨hb, hanchor.mp ?_⟩
    simpa only [hb] using hc
  · rintro ⟨rfl, hc⟩
    exact hanchor.mpr hc

theorem compatible_last_anchor (p : Pairing) (hp : isPairing p = true)
    (hnc : nonCrossing p = true) (hr : 2 * (n + 1) + 1 < p.length) (x : Cube n) :
    compatible (n + 2) p (insert (⟨n, by omega⟩ : Fin (n + 1)) false x) = true ↔
      compatible (n + 1) (cap p (2 * (n + 1))) x = true := by
  rw [compatible_iff_all (n + 2) p hp, pathHeight_insert_last]
  by_cases hshared : partner p (2 * (n + 1)) = 2 * (n + 1) + 1
  · rw [inserted_shared_iff p hp hr hshared,
      ← compatible_iff_all (n + 1) (cap p (2 * (n + 1))) (cap_isPairing p hp hr)]
  · rw [inserted_nonshared_iff p hp hnc hr hshared,
      ← compatible_iff_all (n + 1) (cap p (2 * (n + 1))) (cap_isPairing p hp hr)]
    have hpar := dropped_partner_opposite_parity p hp hnc hr hshared
    have hmod : drop (2 * (n + 1)) (partner p (2 * (n + 1))) % 2 = 1 := by omega
    rw [pathHeight_of_odd (n + 1) x _ hmod]
    simp

theorem compatible_last_shared (p : Pairing) (hp : isPairing p = true)
    (hr : 2 * (n + 1) + 1 < p.length)
    (hshared : partner p (2 * (n + 1)) = 2 * (n + 1) + 1)
    (b : Bool) (x : Cube n) :
    compatible (n + 2) p (insert (⟨n, by omega⟩ : Fin (n + 1)) b x) = true ↔
      b = false ∧ compatible (n + 1) (cap p (2 * (n + 1))) x = true := by
  have hanchor :
      compatible (n + 2) p (insert (⟨n, by omega⟩ : Fin (n + 1)) false x) = true ↔
        compatible (n + 1) (cap p (2 * (n + 1))) x = true := by
    rw [compatible_iff_all (n + 2) p hp, pathHeight_insert_last,
      inserted_shared_iff p hp hr hshared,
      ← compatible_iff_all (n + 1) (cap p (2 * (n + 1))) (cap_isPairing p hp hr)]
  constructor
  · intro hc
    have hb := compatible_last_insert p b x (by omega) hshared hc
    refine ⟨hb, hanchor.mp ?_⟩
    simpa only [hb] using hc
  · rintro ⟨rfl, hc⟩
    exact hanchor.mpr hc

end ObeliskV6.Bridges.PairingPathInsertion
