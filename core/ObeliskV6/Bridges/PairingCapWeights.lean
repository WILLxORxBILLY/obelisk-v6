import ObeliskV6.Bridges.PairingCapSurgery
import ObeliskV6.Bridges.PairingOperationalJoin

/-!
# Even-left-endpoint counts under actual cap surgery

Lean core only. **Forced given the stated choice of `PairingOperationalJoin`:** the count is the
chosen `PairingOperationalJoin.evenLeftCount` on raw
partner lists. The proofs compare its endpoint indicators through the explicit
skip/drop surgery, without assuming a recurrence for the count.
-/

namespace ObeliskV6.Bridges.PairingCapWeights

open ObeliskV6.Bridges.PairingGram
open ObeliskV6.Bridges.PairingCapSurgery
open ObeliskV6.Bridges.PairingOperationalJoin

private def prefixSum : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => prefixSum n f + f n

private theorem prefixSum_zero (n : Nat) :
    prefixSum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [prefixSum, ih, Nat.add_zero]

private theorem prefixSum_congr (n : Nat) (f g : Nat → Nat) :
    (∀ i, i < n → f i = g i) → prefixSum n f = prefixSum n g := by
  induction n with
  | zero => intro h; rfl
  | succ n ih =>
    intro h
    have he := ih (fun i hi => h i (by omega))
    simp only [prefixSum]
    rw [he, h n (by omega)]

private theorem prefixSum_add (n : Nat) (f g : Nat → Nat) :
    prefixSum n (fun i => f i + g i) = prefixSum n f + prefixSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [prefixSum, ih]
    omega

private theorem prefixSum_single (n t w : Nat) (ht : t < n) :
    prefixSum n (fun i => if i = t then w else 0) = w := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases he : t = n
    · subst t
      have hz : prefixSum n (fun i => if i = n then w else 0) = 0 := by
        calc
          _ = prefixSum n (fun _ => 0) := prefixSum_congr n _ _ (by
            intro i hi
            have hne : i ≠ n := by omega
            simp only [ite_eq_right hne])
          _ = 0 := prefixSum_zero n
      simp [prefixSum, hz]
    · have ht' : t < n := by omega
      have hne : n ≠ t := Ne.symm he
      simp only [prefixSum, ih ht', ite_eq_right hne, Nat.add_zero]

private theorem prefixSum_append (a b : Nat) (f : Nat → Nat) :
    prefixSum (a + b) f =
      prefixSum a f + prefixSum b (fun i => f (a + i)) := by
  induction b with
  | zero => simp only [Nat.add_zero, prefixSum]
  | succ b ih =>
    change prefixSum (a + b) f + f (a + b) =
      prefixSum a f + (prefixSum b (fun i => f (a + i)) + f (a + b))
    rw [ih]
    omega

private theorem prefixSum_skip (N r : Nat) (f : Nat → Nat)
    (hr : r + 1 < N) :
    prefixSum N f =
      prefixSum (N - 2) (fun i => f (skip r i)) + f r + f (r + 1) := by
  let t := N - (r + 2)
  have hN : N = (r + 2) + t := by dsimp [t]; omega
  have hM : N - 2 = r + t := by dsimp [t]; omega
  have hpre : prefixSum r (fun i => f (skip r i)) = prefixSum r f :=
    prefixSum_congr r _ _ (by
      intro i hi
      simp only [skip, ite_eq_left hi])
  have htail :
      prefixSum t (fun i => f (skip r (r + i))) =
        prefixSum t (fun i => f (r + 2 + i)) :=
    prefixSum_congr t _ _ (by
      intro i hi
      have hge : ¬ r + i < r := by omega
      simp only [skip, ite_eq_right hge]
      exact congrArg f (by omega))
  calc
    prefixSum N f =
        prefixSum (r + 2) f + prefixSum t (fun i => f (r + 2 + i)) := by
      rw [hN, prefixSum_append]
    _ = prefixSum (N - 2) (fun i => f (skip r i)) + f r + f (r + 1) := by
      rw [hM, prefixSum_append r t (fun i => f (skip r i)), hpre, htail]
      change (prefixSum r f + f r + f (r + 1)) +
          prefixSum t (fun i => f (r + 2 + i)) =
        (prefixSum r f + prefixSum t (fun i => f (r + 2 + i))) + f r + f (r + 1)
      omega

private theorem filter_range_count (n : Nat) (f : Nat → Bool) :
    ((List.range n).filter f).length =
      prefixSum n (fun i => if f i then 1 else 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih]
    cases hf : f n <;> simp [prefixSum, hf]

private def evenIndicator (p : Pairing) (i : Nat) : Nat :=
  if i < partner p i ∧ i % 2 = 0 then 1 else 0

private def cappedIndicator (p : Pairing) (r i : Nat) : Nat :=
  if i = r ∨ i = r + 1 then 0
  else if i < splice p r i ∧ i % 2 = 0 then 1 else 0

private theorem evenLeftCount_eq_sum (p : Pairing) :
    evenLeftCount p = prefixSum p.length (evenIndicator p) := by
  unfold evenLeftCount
  rw [filter_range_count]
  apply prefixSum_congr
  intro i hi
  simp [evenIndicator]

private theorem skip_parity (r i : Nat) : skip r i % 2 = i % 2 := by
  simp only [skip]
  split <;> omega

private theorem cap_indicator (p : Pairing) (hp : isPairing p = true)
    {r i : Nat} (hr : r + 1 < p.length) (hi : i < p.length - 2) :
    evenIndicator (cap p r) i = cappedIndicator p r (skip r i) := by
  have hholes : ¬ (skip r i = r ∨ skip r i = r + 1) := by
    intro h
    cases h with
    | inl h => exact skip_ne_left r i h
    | inr h => exact skip_ne_right r i h
  have horder :
      i < partner (cap p r) i ↔ skip r i < splice p r (skip r i) := by
    rw [partner_cap p r i hi, ← skip_capPartner p hp hr hi]
    exact (skip_lt_iff r i (capPartner p r i)).symm
  simp only [evenIndicator, cappedIndicator, ite_eq_right hholes]
  simp only [horder, skip_parity]

private theorem evenLeftCount_cap_eq_sum (p : Pairing)
    (hp : isPairing p = true) {r : Nat} (hr : r + 1 < p.length) :
    evenLeftCount (cap p r) = prefixSum p.length (cappedIndicator p r) := by
  have hchange :
      prefixSum (p.length - 2) (evenIndicator (cap p r)) =
        prefixSum (p.length - 2) (fun i => cappedIndicator p r (skip r i)) :=
    prefixSum_congr _ _ _ (fun i hi => cap_indicator p hp hr hi)
  have hskip := prefixSum_skip p.length r (cappedIndicator p r) hr
  have hleft : cappedIndicator p r r = 0 := by simp [cappedIndicator]
  have hright : cappedIndicator p r (r + 1) = 0 := by simp [cappedIndicator]
  simp only [hleft, hright, Nat.add_zero] at hskip
  rw [evenLeftCount_eq_sum, cap_length, hchange, hskip]

private theorem splice_eq_of_other (p : Pairing) (hp : isPairing p = true)
    {r i : Nat} (hi : i < p.length)
    (ha : i ≠ partner p r) (hb : i ≠ partner p (r + 1)) :
    splice p r i = partner p i := by
  have hinv := partner_involutive p hp i hi
  have hleft : partner p i ≠ r := by
    intro h
    rw [h] at hinv
    exact ha hinv.symm
  have hright : partner p i ≠ r + 1 := by
    intro h
    rw [h] at hinv
    exact hb hinv.symm
  simp only [splice, ite_eq_right hleft, ite_eq_right hright]

/-- Removing an actual shared cup changes the count exactly at its left endpoint. -/
theorem evenLeftCount_cap_shared (p : Pairing) (hp : isPairing p = true)
    {r : Nat} (hr : r + 1 < p.length) (hshared : partner p r = r + 1) :
    evenLeftCount p = evenLeftCount (cap p r) + (if r % 2 = 0 then 1 else 0) := by
  have hreverse : partner p (r + 1) = r := by
    have h := partner_involutive p hp r (by omega)
    simpa only [hshared] using h
  have hpoint : ∀ i, i < p.length →
      evenIndicator p i = cappedIndicator p r i +
        (if i = r then (if r % 2 = 0 then 1 else 0) else 0) := by
    intro i hi
    by_cases hil : i = r
    · subst i
      simp [evenIndicator, cappedIndicator, hshared]
    · by_cases hir : i = r + 1
      · subst i
        simp [evenIndicator, cappedIndicator, hreverse] <;> omega
      · have ha : i ≠ partner p r := by simpa only [hshared] using hir
        have hb : i ≠ partner p (r + 1) := by simpa only [hreverse] using hil
        have hs := splice_eq_of_other p hp hi ha hb
        simp [evenIndicator, cappedIndicator, hil, hir, hs]
  have hsum := prefixSum_congr p.length _ _ hpoint
  rw [prefixSum_add, prefixSum_single p.length r _ (by omega)] at hsum
  rw [evenLeftCount_eq_sum, evenLeftCount_cap_eq_sum p hp hr]
  exact hsum

private theorem nonshared_sum_balance (p : Pairing) (hp : isPairing p = true)
    {r : Nat} (hr : r + 1 < p.length) (hshared : partner p r ≠ r + 1) :
    prefixSum p.length (evenIndicator p) +
        cappedIndicator p r (partner p r) + cappedIndicator p r (partner p (r + 1)) =
      prefixSum p.length (cappedIndicator p r) +
        evenIndicator p r + evenIndicator p (r + 1) +
        evenIndicator p (partner p r) + evenIndicator p (partner p (r + 1)) := by
  let a := partner p r
  let b := partner p (r + 1)
  have ha : a < p.length := partner_lt p hp r (by omega)
  have hb : b < p.length := partner_lt p hp (r + 1) hr
  have hai : partner p a = r := partner_involutive p hp r (by omega)
  have hbi : partner p b = r + 1 := partner_involutive p hp (r + 1) hr
  have har : a ≠ r := partner_ne p hp r (by omega)
  have has : a ≠ r + 1 := hshared
  have hbs : b ≠ r + 1 := partner_ne p hp (r + 1) hr
  have hbr : b ≠ r := by
    intro h
    have h' : partner p r = r + 1 := by simpa only [h] using hbi
    exact hshared h'
  have hab : a ≠ b := by
    intro h
    have h' := partner_injective p hp (by omega) hr h
    omega
  have hgr : cappedIndicator p r r = 0 := by simp [cappedIndicator]
  have hgs : cappedIndicator p r (r + 1) = 0 := by simp [cappedIndicator]
  have hpoint : ∀ i, i < p.length →
      evenIndicator p i +
          (if i = a then cappedIndicator p r a else 0) +
          (if i = b then cappedIndicator p r b else 0) =
        cappedIndicator p r i +
          (if i = r then evenIndicator p r else 0) +
          (if i = r + 1 then evenIndicator p (r + 1) else 0) +
          (if i = a then evenIndicator p a else 0) +
          (if i = b then evenIndicator p b else 0) := by
    intro i hi
    by_cases hil : i = r
    · subst i
      simp [hgr, Ne.symm har, Ne.symm hbr]
    · by_cases hir : i = r + 1
      · subst i
        simp [hgs, Ne.symm has, Ne.symm hbs]
      · by_cases hia : i = a
        · subst i
          simp [har, has, hab, Nat.add_comm]
        · by_cases hib : i = b
          · subst i
            simp [hbr, hbs, Ne.symm hab, Nat.add_comm]
          · have hs := splice_eq_of_other p hp hi hia hib
            have hf : evenIndicator p i = cappedIndicator p r i := by
              simp [evenIndicator, cappedIndicator, hil, hir, hs]
            simp [hil, hir, hia, hib, hf]
  have hsum := prefixSum_congr p.length _ _ hpoint
  simp only [prefixSum_add] at hsum
  rw [prefixSum_single p.length a (cappedIndicator p r a) ha,
    prefixSum_single p.length b (cappedIndicator p r b) hb,
    prefixSum_single p.length r (evenIndicator p r) (by omega),
    prefixSum_single p.length (r + 1) (evenIndicator p (r + 1)) hr,
    prefixSum_single p.length a (evenIndicator p a) ha,
    prefixSum_single p.length b (evenIndicator p b) hb] at hsum
  exact hsum

private theorem nonshared_endpoint_balance (p : Pairing)
    (hp : isPairing p = true) (hnc : nonCrossing p = true)
    {r : Nat} (hr : r + 1 < p.length) (hshared : partner p r ≠ r + 1) :
    evenIndicator p r + evenIndicator p (r + 1) +
        evenIndicator p (partner p r) + evenIndicator p (partner p (r + 1)) =
      cappedIndicator p r (partner p r) + cappedIndicator p r (partner p (r + 1)) +
        (if r % 2 = 1 then 1 else 0) := by
  let a := partner p r
  let b := partner p (r + 1)
  have hai : partner p a = r := partner_involutive p hp r (by omega)
  have hbi : partner p b = r + 1 := partner_involutive p hp (r + 1) hr
  have har : a ≠ r := partner_ne p hp r (by omega)
  have has : a ≠ r + 1 := hshared
  have hbs : b ≠ r + 1 := partner_ne p hp (r + 1) hr
  have hbr : b ≠ r := by
    intro h
    have h' : partner p r = r + 1 := by simpa only [h] using hbi
    exact hshared h'
  have hga : cappedIndicator p r a = (if a < b ∧ a % 2 = 0 then 1 else 0) := by
    simp [cappedIndicator, splice, hai, har, has, b]
  have hgb : cappedIndicator p r b = (if b < a ∧ b % 2 = 0 then 1 else 0) := by
    simp [cappedIndicator, splice, hbi, hbr, hbs, a]
  have hpa : r % 2 ≠ a % 2 := partner_opposite_parity p hp hnc (by omega)
  have hpb : (r + 1) % 2 ≠ b % 2 := partner_opposite_parity p hp hnc hr
  have horder := nonshared_order_cases p hp hnc hr hshared
  change (r + 1 < b ∧ b < a) ∨ (b < a ∧ a < r) ∨ (a < r ∧ r + 1 < b) at horder
  change evenIndicator p r + evenIndicator p (r + 1) +
      evenIndicator p a + evenIndicator p b =
    cappedIndicator p r a + cappedIndicator p r b + (if r % 2 = 1 then 1 else 0)
  rw [hga, hgb]
  simp only [evenIndicator, hai, hbi]
  change (if r < a ∧ r % 2 = 0 then 1 else 0) +
      (if r + 1 < b ∧ (r + 1) % 2 = 0 then 1 else 0) +
      (if a < r ∧ a % 2 = 0 then 1 else 0) +
      (if b < r + 1 ∧ b % 2 = 0 then 1 else 0) =
    (if a < b ∧ a % 2 = 0 then 1 else 0) +
      (if b < a ∧ b % 2 = 0 then 1 else 0) + (if r % 2 = 1 then 1 else 0)
  by_cases he : r % 2 = 0
  · have hs : (r + 1) % 2 = 1 := by omega
    have hpa' : a % 2 = 1 := by omega
    have hpb' : b % 2 = 0 := by omega
    simp [he, hs, hpa', hpb'] <;> grind
  · have ho : r % 2 = 1 := by omega
    have hs : (r + 1) % 2 = 0 := by omega
    have hpa' : a % 2 = 0 := by omega
    have hpb' : b % 2 = 1 := by omega
    simp [ho, hs, hpa', hpb'] <;> grind

/-- Splicing a nonshared cap changes the actual count exactly at odd cap positions. -/
theorem evenLeftCount_cap_nonshared (p : Pairing)
    (hp : isPairing p = true) (hnc : nonCrossing p = true)
    {r : Nat} (hr : r + 1 < p.length) (hshared : partner p r ≠ r + 1) :
    evenLeftCount p = evenLeftCount (cap p r) + (if r % 2 = 1 then 1 else 0) := by
  have hsum := nonshared_sum_balance p hp hr hshared
  have hlocal := nonshared_endpoint_balance p hp hnc hr hshared
  rw [evenLeftCount_eq_sum, evenLeftCount_cap_eq_sum p hp hr]
  omega

end ObeliskV6.Bridges.PairingCapWeights
