import ObeliskV6.Bridges.PairingIntervalLists

/-!
# Raw cup insertion identities

Lean core only. **Forced given the stated `2m`-endpoint convention of `PairingGram`:** raw cup deletion and reinsertion identities on executable partner lists.

These statements concern the executable partner lists themselves. Removing
an existing adjacent cup and reinserting it is exact; disjoint insertions
commute with their required index shift. No operator equality is used.
-/

namespace ObeliskV6.Bridges.PairingCupInsertion

open ObeliskV6.Bridges.PairingGram
open ObeliskV6.Bridges.PairingCapSurgery
open ObeliskV6.Bridges.PairingIntervalLists

theorem insertCup_cap (p : Pairing) (hp : isPairing p = true)
    (r : Nat) (hr : r + 1 < p.length) (hcup : partner p r = r + 1) :
    insertCup (cap p r) r = p := by
  have hr' : r ≤ (cap p r).length := by rw [cap_length]; omega
  have hback := partner_involutive p hp r (by omega)
  rw [hcup] at hback
  apply List.ext_getElem
  · simp only [insertCup_length, cap_length]
    omega
  · intro k hk hk'
    have hpartner : partner (insertCup (cap p r) r) k = partner p k := by
      by_cases hkl : k = r
      · subst k
        rw [partner_insertCup_left _ _ hr', hcup]
      by_cases hkr : k = r + 1
      · subst k
        rw [partner_insertCup_right _ _ hr', hback]
      have hd := drop_lt p.length r k hr hk' hkl hkr
      have hd' : drop r k < (cap p r).length := by simpa using hd
      have hs := partner_insertCup_skip (cap p r) r hr' (drop r k) hd'
      rw [skip_drop r k hkl hkr, partner_cap p r _ hd,
        skip_capPartner p hp hr hd, skip_drop r k hkl hkr] at hs
      have hpi := partner_involutive p hp k hk'
      have hpl : partner p k ≠ r := by
        intro he
        rw [he, hcup] at hpi
        omega
      have hpr : partner p k ≠ r + 1 := by
        intro he
        rw [he, hback] at hpi
        omega
      simpa only [splice, ite_eq_right hpl, ite_eq_right hpr] using hs
    rw [List.getElem_eq_getD (l := insertCup (cap p r) r) (i := k) (h := hk) k,
      List.getElem_eq_getD (l := p) (i := k) (h := hk') k]
    exact hpartner

theorem skip_insert_comm (i j k : Nat) (hij : i ≤ j) :
    skip i (skip j k) = skip (j + 2) (skip i k) := by
  simp only [skip]
  split <;> split <;> split <;> (try split) <;> omega

private theorem partner_insertCup_before (p : Pairing) (r k : Nat)
    (hr : r ≤ p.length) (hk : k < r) :
    partner (insertCup p r) k = skip r (partner p k) := by
  have hs := partner_insertCup_skip p r hr k (by omega)
  simpa only [skip, ite_eq_left hk] using hs

private theorem partner_insertCup_after (p : Pairing) (r k : Nat)
    (hr : r ≤ p.length) (hrk : r ≤ k) (hk : k < p.length) :
    partner (insertCup p r) (k + 2) = skip r (partner p k) := by
  have hs := partner_insertCup_skip p r hr k hk
  have hn : ¬ k < r := by omega
  simpa only [skip, ite_eq_right hn] using hs

theorem insertCup_comm (p : Pairing) (i j : Nat)
    (hij : i ≤ j) (hj : j ≤ p.length) :
    insertCup (insertCup p j) i = insertCup (insertCup p i) (j + 2) := by
  have hi : i ≤ p.length := by omega
  have hli : i ≤ (insertCup p j).length := by simp only [insertCup_length]; omega
  have hrj : j + 2 ≤ (insertCup p i).length := by simp only [insertCup_length]; omega
  apply List.ext_getElem
  · simp
  · intro k hk hk'
    have hkBound : k < p.length + 4 := by
      simpa only [insertCup_length, Nat.add_assoc] using hk
    have hpartner :
        partner (insertCup (insertCup p j) i) k =
          partner (insertCup (insertCup p i) (j + 2)) k := by
      by_cases hki : k = i
      · subst k
        rw [partner_insertCup_left _ _ hli,
          partner_insertCup_before _ _ _ hrj (by omega), partner_insertCup_left p i hi]
        simp only [skip, ite_eq_left (show i + 1 < j + 2 by omega)]
      by_cases hki' : k = i + 1
      · subst k
        rw [partner_insertCup_right _ _ hli,
          partner_insertCup_before _ _ _ hrj (by omega), partner_insertCup_right p i hi]
        simp only [skip, ite_eq_left (show i < j + 2 by omega)]
      by_cases hkj : k = j + 2
      · subst k
        rw [partner_insertCup_after _ i j hli hij (by simp; omega),
          partner_insertCup_left p j hj, partner_insertCup_left _ _ hrj]
        simp only [skip, ite_eq_right (show ¬ j + 1 < i by omega)]
      by_cases hkj' : k = j + 3
      · subst k
        have he : j + 3 = (j + 1) + 2 := by omega
        rw [he, partner_insertCup_after _ i (j + 1) hli (by omega) (by simp; omega),
          partner_insertCup_right p j hj]
        have he' : j + 1 + 2 = (j + 2) + 1 := by omega
        rw [he', partner_insertCup_right _ _ hrj]
        simp only [skip, ite_eq_right (show ¬ j < i by omega)]
      have hdk : drop i k < p.length + 2 := by
        have hd := drop_lt (p.length + 4) i k (by omega) hkBound hki hki'
        omega
      have hkiEq := skip_drop i k hki hki'
      have hdj : drop i k ≠ j := by
        intro h
        rw [h] at hkiEq
        have hs : skip i j = j + 2 := by simp [skip]; omega
        rw [hs] at hkiEq
        omega
      have hdj' : drop i k ≠ j + 1 := by
        intro h
        rw [h] at hkiEq
        have hs : skip i (j + 1) = j + 3 := by simp [skip]; omega
        rw [hs] at hkiEq
        omega
      let t := drop j (drop i k)
      have ht : t < p.length := by
        have hd := drop_lt (p.length + 2) j (drop i k) (by omega) hdk hdj hdj'
        simpa only [Nat.add_sub_cancel] using hd
      have htEq : skip i (skip j t) = k := by
        dsimp only [t]
        rw [skip_drop j (drop i k) hdj hdj', hkiEq]
      have htEq' : skip (j + 2) (skip i t) = k := by
        rw [← skip_insert_comm i j t hij]
        exact htEq
      have hsj : skip j t < (insertCup p j).length := by
        simp only [insertCup_length]
        exact skip_lt (p.length + 2) j t (by omega) (by omega)
      have hsi : skip i t < (insertCup p i).length := by
        simp only [insertCup_length]
        exact skip_lt (p.length + 2) i t (by omega) (by omega)
      have hl := partner_insertCup_skip (insertCup p j) i hli (skip j t) hsj
      have hr := partner_insertCup_skip (insertCup p i) (j + 2) hrj (skip i t) hsi
      rw [htEq, partner_insertCup_skip p j hj t ht] at hl
      rw [htEq', partner_insertCup_skip p i hi t ht] at hr
      rw [hl, hr, skip_insert_comm i j (partner p t) hij]
    rw [List.getElem_eq_getD (l := insertCup (insertCup p j) i) (i := k) (h := hk) k,
      List.getElem_eq_getD (l := insertCup (insertCup p i) (j + 2)) (i := k) (h := hk') k]
    exact hpartner

theorem cup_insertCup_cases (p : Pairing) (hp : isPairing p = true)
    (s : Nat) (hs : s ≤ p.length) (r : Nat)
    (hr : r + 1 < (insertCup p s).length)
    (hcup : partner (insertCup p s) r = r + 1) :
    r = s ∨
      (r + 1 < s ∧ partner p r = r + 1) ∨
      (s + 1 < r ∧ partner p (r - 2) = r - 1) := by
  by_cases hrs : r = s
  · exact Or.inl hrs
  have hp' := insertCup_isPairing p hp s hs
  have hbound : r + 1 < p.length + 2 := by simpa only [insertCup_length] using hr
  have hrNot : r ≠ s + 1 := by
    intro he
    rw [he, partner_insertCup_right p s hs] at hcup
    omega
  have hrSuccNot : r + 1 ≠ s := by
    intro he
    have hback := partner_involutive (insertCup p s) hp' r (by omega)
    rw [hcup, he, partner_insertCup_left p s hs] at hback
    omega
  by_cases hlt : r < s
  · have hlt' : r + 1 < s := by omega
    right
    left
    refine ⟨hlt', ?_⟩
    have hh := partner_insertCup_skip p s hs r (by omega)
    have he₀ : skip s r = r := by simp [skip, hlt]
    have he₁ : skip s (r + 1) = r + 1 := by simp [skip, hlt']
    apply skip_injective s
    rw [he₁, ← hh, he₀, hcup]
  · have hgt : s + 1 < r := by omega
    right
    right
    refine ⟨hgt, ?_⟩
    have hh := partner_insertCup_skip p s hs (r - 2) (by omega)
    have he₀ : skip s (r - 2) = r := by simp only [skip]; split <;> omega
    have he₁ : skip s (r - 1) = r + 1 := by simp only [skip]; split <;> omega
    apply skip_injective s
    rw [he₁, ← hh, he₀, hcup]

end ObeliskV6.Bridges.PairingCupInsertion
