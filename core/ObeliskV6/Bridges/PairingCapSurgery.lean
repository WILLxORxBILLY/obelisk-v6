import ObeliskV6.Bridges.PairingLoopSemantics

/-!
# Concrete cap surgery on endpoint partner lists

Lean core only. **Stated choice:** uses the ordered `2m`-endpoint convention and Boolean matching
tests of `PairingGram`, together with order-preserving skip/drop reindexing across an adjacent deleted
cup `r, r + 1`.
Deleting the adjacent endpoints `r,r+1` joins their former partners, using an
explicit order-preserving skip/drop reindexing. No Gram identity is assumed.

The interval lemmas apply to arbitrary height functions; the Ising path
coordinates are a later specialization of the same arc constraints.
-/

namespace ObeliskV6.Bridges.PairingCapSurgery

open ObeliskV6.Bridges.PairingGram
open ObeliskV6.Bridges.PairingLoopSemantics

theorem partner_lt (p : Pairing) (hp : isPairing p = true)
    (i : Nat) (hi : i < p.length) : partner p i < p.length :=
  ((isPairing_true_iff p).mp hp i hi).1

theorem partner_ne (p : Pairing) (hp : isPairing p = true)
    (i : Nat) (hi : i < p.length) : partner p i ≠ i :=
  ((isPairing_true_iff p).mp hp i hi).2.1

theorem partner_involutive (p : Pairing) (hp : isPairing p = true)
    (i : Nat) (hi : i < p.length) : partner p (partner p i) = i :=
  ((isPairing_true_iff p).mp hp i hi).2.2

theorem partner_injective (p : Pairing) (hp : isPairing p = true)
    {i j : Nat} (hi : i < p.length) (hj : j < p.length)
    (h : partner p i = partner p j) : i = j := by
  have hi' := partner_involutive p hp i hi
  have hj' := partner_involutive p hp j hj
  grind

theorem nonCrossing_true_iff (p : Pairing) :
    nonCrossing p = true ↔
      ∀ i, i < p.length → ∀ j, j < p.length →
        ¬ (i < j ∧ j < partner p i ∧ partner p i < partner p j) := by
  simp [nonCrossing]
  grind

theorem not_cross (p : Pairing) (hnc : nonCrossing p = true)
    {i j : Nat} (hi : i < p.length) (hj : j < p.length)
    (hij : i < j) (hjp : j < partner p i)
    (hpp : partner p i < partner p j) : False :=
  (nonCrossing_true_iff p).mp hnc i hi j hj ⟨hij, hjp, hpp⟩

/-- A closed half-open endpoint interval. -/
def IntervalClosed (p : Pairing) (a b : Nat) : Prop :=
  ∀ i, a ≤ i → i < b → a ≤ partner p i ∧ partner p i < b

/-- The two endpoint equalities imposed by every arc, for an arbitrary height type. -/
def HeightCompatible {α : Type} (p : Pairing) (H : Nat → α) : Prop :=
  ∀ i, i < p.length → i < partner p i →
    H i = H (partner p i + 1) ∧ H (i + 1) = H (partner p i)

theorem arc_interior (p : Pairing) (hp : isPairing p = true)
    (hnc : nonCrossing p = true) {a x : Nat}
    (ha : a < p.length) (hax : a < x) (hxb : x < partner p a) :
    a < partner p x ∧ partner p x < partner p a := by
  have hb := partner_lt p hp a ha
  have hx : x < p.length := by omega
  have hpx := partner_lt p hp x hx
  have hia := partner_involutive p hp a ha
  have hix := partner_involutive p hp x hx
  have hxa : partner p x ≠ a := by
    intro h
    rw [h] at hix
    omega
  have hxb' : partner p x ≠ partner p a := by
    intro h
    have h' := partner_injective p hp hx ha h
    omega
  constructor
  · apply Classical.byContradiction
    intro h
    have hlt : partner p x < a := by omega
    exact not_cross p hnc hpx ha hlt (by omega) (by omega)
  · apply Classical.byContradiction
    intro h
    have hlt : partner p a < partner p x := by omega
    exact not_cross p hnc ha hx hax hxb hlt

theorem arc_interior_closed (p : Pairing) (hp : isPairing p = true)
    (hnc : nonCrossing p = true) {a : Nat} (ha : a < p.length) :
    IntervalClosed p (a + 1) (partner p a) := by
  intro i hai hib
  have h := arc_interior p hp hnc ha (by omega) hib
  exact ⟨by omega, h.2⟩

theorem interval_tail_closed (p : Pairing) (hp : isPairing p = true)
    (hnc : nonCrossing p = true) {a b : Nat}
    (hab : a < b) (hb : b ≤ p.length) (hc : IntervalClosed p a b) :
    IntervalClosed p (partner p a + 1) b := by
  have ha : a < p.length := by omega
  have haa := hc a (by omega) hab
  have hna := partner_ne p hp a ha
  have hia := partner_involutive p hp a ha
  intro i hlow hib
  have hi : i < p.length := by omega
  have hci := hc i (by omega) hib
  have hii := partner_involutive p hp i hi
  refine ⟨?_, hci.2⟩
  apply Classical.byContradiction
  intro h
  have hpi_lt : partner p i < partner p a := by
    have hne : partner p i ≠ partner p a := by
      intro he
      have hie := partner_injective p hp hi ha he
      omega
    omega
  have hpi_gt : a < partner p i := by
    have hne : partner p i ≠ a := by
      intro he
      rw [he] at hii
      omega
    omega
  have inside := arc_interior p hp hnc ha hpi_gt hpi_lt
  rw [hii] at inside
  omega

/-- A compatible path returns to its initial height across every closed interval. -/
theorem closed_interval_return {α : Type} (p : Pairing)
    (hp : isPairing p = true) (hnc : nonCrossing p = true)
    (H : Nat → α) (hH : HeightCompatible p H)
    {a b : Nat} (hab : a ≤ b) (hb : b ≤ p.length)
    (hc : IntervalClosed p a b) : H a = H b := by
  have main : ∀ d a b, b - a = d → a ≤ b → b ≤ p.length →
      IntervalClosed p a b → H a = H b := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro a b hd hab hb hc
      by_cases he : a = b
      · rw [he]
      · have hab' : a < b := by omega
        have ha : a < p.length := by omega
        have hca := hc a (by omega) hab'
        have hna := partner_ne p hp a ha
        have hap : a < partner p a := by omega
        have harc := (hH a ha hap).1
        have htail := interval_tail_closed p hp hnc hab' hb hc
        have hsmall : b - (partner p a + 1) < d := by omega
        have hret := ih (b - (partner p a + 1)) hsmall
          (partner p a + 1) b rfl (by omega) hb htail
        exact harc.trans hret
  exact main (b - a) a b rfl hab hb hc

/-- Closed noncrossing matching intervals have even length. -/
theorem closed_interval_parity (p : Pairing)
    (hp : isPairing p = true) (hnc : nonCrossing p = true)
    {a b : Nat} (hab : a ≤ b) (hb : b ≤ p.length)
    (hc : IntervalClosed p a b) : a % 2 = b % 2 := by
  have main : ∀ d a b, b - a = d → a ≤ b → b ≤ p.length →
      IntervalClosed p a b → a % 2 = b % 2 := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro a b hd hab hb hc
      by_cases he : a = b
      · rw [he]
      · have hab' : a < b := by omega
        have ha : a < p.length := by omega
        have hca := hc a (by omega) hab'
        have hna := partner_ne p hp a ha
        have hap : a < partner p a := by omega
        have hiClosed := arc_interior_closed p hp hnc ha
        have htClosed := interval_tail_closed p hp hnc hab' hb hc
        have hismall : partner p a - (a + 1) < d := by omega
        have htsmall : b - (partner p a + 1) < d := by omega
        have hiParity := ih (partner p a - (a + 1)) hismall
          (a + 1) (partner p a) rfl (by omega) (by omega) hiClosed
        have htParity := ih (b - (partner p a + 1)) htsmall
          (partner p a + 1) b rfl (by omega) hb htClosed
        omega
  exact main (b - a) a b rfl hab hb hc

/-- Each noncrossing arc joins endpoints of opposite parity. -/
theorem arc_opposite_parity (p : Pairing)
    (hp : isPairing p = true) (hnc : nonCrossing p = true)
    {a : Nat} (ha : a < p.length) (hap : a < partner p a) :
    a % 2 ≠ partner p a % 2 := by
  have h := closed_interval_parity p hp hnc (a := a + 1)
    (b := partner p a) (by omega)
    (Nat.le_of_lt (partner_lt p hp a ha))
    (arc_interior_closed p hp hnc ha)
  omega

theorem partner_opposite_parity (p : Pairing)
    (hp : isPairing p = true) (hnc : nonCrossing p = true)
    {a : Nat} (ha : a < p.length) : a % 2 ≠ partner p a % 2 := by
  have hna := partner_ne p hp a ha
  by_cases hap : a < partner p a
  · exact arc_opposite_parity p hp hnc ha hap
  · have hpa := partner_lt p hp a ha
    have hia := partner_involutive p hp a ha
    have h := arc_opposite_parity p hp hnc hpa (by omega)
    rw [hia] at h
    exact Ne.symm h

private theorem adjacent_of_right (p : Pairing)
    (hp : isPairing p = true) (hnc : nonCrossing p = true) :
    ∀ j, j < p.length → partner p j < j →
      ∃ r, r + 1 < p.length ∧ partner p r = r + 1 := by
  classical
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro hj hright
    by_cases hprior : ∃ k, k < j ∧ partner p k < k
    · obtain ⟨k, hkj, hk⟩ := hprior
      exact ih k hkj (by omega) hk
    · have hjpos : 0 < j := by omega
      have hr : j - 1 < p.length := by omega
      have hnr := partner_ne p hp (j - 1) hr
      have hnot : ¬ partner p (j - 1) < j - 1 := by
        intro h
        exact hprior ⟨j - 1, by omega, h⟩
      have hpr : j - 1 < partner p (j - 1) := by omega
      by_cases he : partner p (j - 1) = j
      · exact ⟨j - 1, by omega, by omega⟩
      · have hipl := partner_involutive p hp j hj
        have hpj := partner_lt p hp j hj
        have hleft : partner p j < j - 1 := by
          have hne : partner p j ≠ j - 1 := by
            intro h
            rw [h] at hipl
            exact he hipl
          omega
        exact False.elim (not_cross p hnc hpj hr hleft (by omega) (by omega))

/-- Every nonempty noncrossing partner list has an adjacent cup. -/
theorem exists_adjacent_cup (p : Pairing)
    (hp : isPairing p = true) (hnc : nonCrossing p = true)
    (hne : 0 < p.length) :
    ∃ r, r + 1 < p.length ∧ partner p r = r + 1 := by
  have hb := partner_lt p hp 0 hne
  have hn := partner_ne p hp 0 hne
  have hi := partner_involutive p hp 0 hne
  exact adjacent_of_right p hp hnc (partner p 0) hb (by omega)

/-- Include the surviving endpoint labels, leaving a two-point gap. -/
def skip (r k : Nat) : Nat := if k < r then k else k + 2

/-- Remove a two-point gap; only used on surviving endpoint labels. -/
def drop (r k : Nat) : Nat := if k < r then k else k - 2

@[simp] theorem drop_skip (r k : Nat) : drop r (skip r k) = k := by
  by_cases h : k < r <;> simp [skip, drop, h] <;> omega

theorem skip_ne_left (r k : Nat) : skip r k ≠ r := by
  simp only [skip]
  split <;> omega

theorem skip_ne_right (r k : Nat) : skip r k ≠ r + 1 := by
  simp only [skip]
  split <;> omega

theorem skip_drop (r k : Nat) (hl : k ≠ r) (hr : k ≠ r + 1) :
    skip r (drop r k) = k := by
  by_cases h : k < r
  · simp [skip, drop, h]
  · have hge : r + 2 ≤ k := by omega
    have hd : ¬ k - 2 < r := by omega
    simp [skip, drop, h, hd]
    omega

theorem skip_lt (N r k : Nat) (hr : r + 1 < N) (hk : k < N - 2) :
    skip r k < N := by
  simp only [skip]
  split <;> omega

theorem drop_lt (N r k : Nat) (hr : r + 1 < N) (hk : k < N)
    (hl : k ≠ r) (hh : k ≠ r + 1) : drop r k < N - 2 := by
  simp only [drop]
  split <;> omega

theorem skip_lt_iff (r i j : Nat) : skip r i < skip r j ↔ i < j := by
  simp only [skip]
  split <;> split <;> omega

theorem skip_injective (r : Nat) : Function.Injective (skip r) := by
  intro i j h
  have hd := congrArg (drop r) h
  simpa only [drop_skip] using hd

theorem skip_parity (r k : Nat) : skip r k % 2 = k % 2 := by
  simp only [skip]
  split <;> omega

theorem drop_parity (r k : Nat) (hl : k ≠ r) (hr : k ≠ r + 1) :
    drop r k % 2 = k % 2 := by
  simp only [drop]
  split <;> omega

/-- The spliced partner, still in the old endpoint labels. -/
def splice (p : Pairing) (r i : Nat) : Nat :=
  let j := partner p i
  if j = r then partner p (r + 1)
  else if j = r + 1 then partner p r
  else j

theorem splice_lt (p : Pairing) (hp : isPairing p = true)
    {r i : Nat} (hr : r + 1 < p.length) (hi : i < p.length) :
    splice p r i < p.length := by
  have h₀ := partner_lt p hp r (by omega)
  have h₁ := partner_lt p hp (r + 1) hr
  have h₂ := partner_lt p hp i hi
  simp only [splice]
  split <;> first | assumption | (split <;> assumption)

theorem splice_survives (p : Pairing) (hp : isPairing p = true)
    {r i : Nat} (hr : r + 1 < p.length) (hi : i < p.length)
    (hil : i ≠ r) (hir : i ≠ r + 1) :
    splice p r i ≠ r ∧ splice p r i ≠ r + 1 := by
  have h₀ := partner_involutive p hp r (by omega)
  have h₁ := partner_involutive p hp (r + 1) hr
  have h₂ := partner_involutive p hp i hi
  have hn₀ := partner_ne p hp r (by omega)
  have hn₁ := partner_ne p hp (r + 1) hr
  by_cases hl : partner p i = r
  · simp only [splice, ite_eq_left hl]
    constructor <;> intro h <;> grind
  · by_cases hh : partner p i = r + 1
    · simp only [splice, ite_eq_right hl, ite_eq_left hh]
      constructor <;> intro h <;> grind
    · simpa only [splice, ite_eq_right hl, ite_eq_right hh] using And.intro hl hh

theorem splice_involutive (p : Pairing) (hp : isPairing p = true)
    {r i : Nat} (hr : r + 1 < p.length) (hi : i < p.length)
    (hil : i ≠ r) (hir : i ≠ r + 1) :
    splice p r (splice p r i) = i := by
  have h₀ := partner_involutive p hp r (by omega)
  have h₁ := partner_involutive p hp (r + 1) hr
  have h₂ := partner_involutive p hp i hi
  by_cases hl : partner p i = r
  · have hri : partner p r = i := by simpa only [hl] using h₂
    simp [splice, hl, h₁, hri]
  · by_cases hh : partner p i = r + 1
    · have hri : partner p (r + 1) = i := by simpa only [hh] using h₂
      simp [splice, hh, h₀, hri]
    · simp [splice, hl, hh, h₂, hil, hir]

theorem splice_ne (p : Pairing) (hp : isPairing p = true)
    {r i : Nat} (hr : r + 1 < p.length) (hi : i < p.length)
    (_hil : i ≠ r) (_hir : i ≠ r + 1) : splice p r i ≠ i := by
  have h₀ := partner_involutive p hp r (by omega)
  have h₁ := partner_involutive p hp (r + 1) hr
  have h₂ := partner_ne p hp i hi
  by_cases hl : partner p i = r
  · simp only [splice, ite_eq_left hl]
    intro h
    rw [h, hl] at h₁
    omega
  · by_cases hh : partner p i = r + 1
    · simp only [splice, ite_eq_right hl, ite_eq_left hh]
      intro h
      rw [h, hh] at h₀
      omega
    · simpa only [splice, ite_eq_right hl, ite_eq_right hh] using h₂

def capPartner (p : Pairing) (r k : Nat) : Nat :=
  drop r (splice p r (skip r k))

/-- Actual partner-list cap surgery, including the shared-cup case. -/
def cap (p : Pairing) (r : Nat) : Pairing :=
  (List.range (p.length - 2)).map (capPartner p r)

@[simp] theorem cap_length (p : Pairing) (r : Nat) :
    (cap p r).length = p.length - 2 := by simp [cap]

theorem partner_cap (p : Pairing) (r k : Nat) (hk : k < p.length - 2) :
    partner (cap p r) k = capPartner p r k := by
  simp [partner, cap, hk]

theorem capPartner_lt (p : Pairing) (hp : isPairing p = true)
    {r k : Nat} (hr : r + 1 < p.length) (hk : k < p.length - 2) :
    capPartner p r k < p.length - 2 := by
  have hi := skip_lt p.length r k hr hk
  have hsurv := splice_survives p hp hr hi (skip_ne_left r k) (skip_ne_right r k)
  exact drop_lt p.length r _ hr (splice_lt p hp hr hi) hsurv.1 hsurv.2

theorem skip_capPartner (p : Pairing) (hp : isPairing p = true)
    {r k : Nat} (hr : r + 1 < p.length) (hk : k < p.length - 2) :
    skip r (capPartner p r k) = splice p r (skip r k) := by
  have hi := skip_lt p.length r k hr hk
  have hsurv := splice_survives p hp hr hi (skip_ne_left r k) (skip_ne_right r k)
  exact skip_drop r _ hsurv.1 hsurv.2

/-- Cap surgery is an actual fixed-point-free involution after reindexing. -/
theorem cap_isPairing (p : Pairing) (hp : isPairing p = true)
    {r : Nat} (hr : r + 1 < p.length) : isPairing (cap p r) = true := by
  apply (isPairing_true_iff (cap p r)).mpr
  intro k hk
  have hk' : k < p.length - 2 := by simpa only [cap_length] using hk
  have hbound := capPartner_lt p hp hr hk'
  have hi := skip_lt p.length r k hr hk'
  refine ⟨?_, ?_, ?_⟩
  · simpa only [partner_cap p r k hk', cap_length] using hbound
  · rw [partner_cap p r k hk']
    intro h
    have heq := congrArg (skip r) h
    rw [skip_capPartner p hp hr hk'] at heq
    exact splice_ne p hp hr hi (skip_ne_left r k) (skip_ne_right r k) heq
  · rw [partner_cap p r k hk', partner_cap p r _ hbound]
    change drop r (splice p r (skip r (capPartner p r k))) = k
    rw [skip_capPartner p hp hr hk']
    rw [splice_involutive p hp hr hi (skip_ne_left r k) (skip_ne_right r k)]
    exact drop_skip r k

theorem splice_not_cross (p : Pairing) (hp : isPairing p = true)
    (hnc : nonCrossing p = true) {r i j : Nat}
    (hr : r + 1 < p.length) (hi : i < p.length) (hj : j < p.length)
    (hil : i ≠ r) (hir : i ≠ r + 1) (hjl : j ≠ r) (hjr : j ≠ r + 1)
    (hij : i < j) (hji : j < splice p r i)
    (hpi : splice p r i < splice p r j) : False := by
  have hn := (nonCrossing_true_iff p).mp hnc
  have h₀ := partner_involutive p hp r (by omega)
  have h₁ := partner_involutive p hp (r + 1) hr
  have h₂ := partner_involutive p hp i hi
  have h₃ := partner_involutive p hp j hj
  have hb₀ := partner_lt p hp r (by omega)
  have hb₁ := partner_lt p hp (r + 1) hr
  have hb₂ := partner_lt p hp i hi
  have hb₃ := partner_lt p hp j hj
  have hn₀ := partner_ne p hp r (by omega)
  have hn₁ := partner_ne p hp (r + 1) hr
  grind [splice]

/-- Cap surgery preserves the original Boolean noncrossing condition. -/
theorem cap_nonCrossing (p : Pairing) (hp : isPairing p = true)
    (hnc : nonCrossing p = true) {r : Nat} (hr : r + 1 < p.length) :
    nonCrossing (cap p r) = true := by
  apply (nonCrossing_true_iff (cap p r)).mpr
  intro i hi j hj hcross
  have hi' : i < p.length - 2 := by simpa only [cap_length] using hi
  have hj' : j < p.length - 2 := by simpa only [cap_length] using hj
  rw [partner_cap p r i hi', partner_cap p r j hj'] at hcross
  have h₀ := (skip_lt_iff r i j).mpr hcross.1
  have h₁ := (skip_lt_iff r j (capPartner p r i)).mpr hcross.2.1
  have h₂ := (skip_lt_iff r (capPartner p r i) (capPartner p r j)).mpr hcross.2.2
  rw [skip_capPartner p hp hr hi'] at h₁ h₂
  rw [skip_capPartner p hp hr hj'] at h₂
  exact splice_not_cross p hp hnc hr
    (skip_lt p.length r i hr hi') (skip_lt p.length r j hr hj')
    (skip_ne_left r i) (skip_ne_right r i)
    (skip_ne_left r j) (skip_ne_right r j) h₀ h₁ h₂

theorem nonshared_order_cases (p : Pairing) (hp : isPairing p = true)
    (hnc : nonCrossing p = true) {r : Nat} (hr : r + 1 < p.length)
    (hshared : partner p r ≠ r + 1) :
    (r + 1 < partner p (r + 1) ∧ partner p (r + 1) < partner p r) ∨
      (partner p (r + 1) < partner p r ∧ partner p r < r) ∨
      (partner p r < r ∧ r + 1 < partner p (r + 1)) := by
  have hn := (nonCrossing_true_iff p).mp hnc
  have h₀ := partner_involutive p hp r (by omega)
  have h₁ := partner_involutive p hp (r + 1) hr
  have hb₀ := partner_lt p hp r (by omega)
  have hb₁ := partner_lt p hp (r + 1) hr
  have hn₀ := partner_ne p hp r (by omega)
  have hn₁ := partner_ne p hp (r + 1) hr
  grind

/-- The same arc constraints stated at every endpoint, rather than only left ends. -/
def AllHeights {α : Type} (p : Pairing) (H : Nat → α) : Prop :=
  ∀ i, i < p.length →
    H i = H (partner p i + 1) ∧ H (i + 1) = H (partner p i)

theorem heightCompatible_iff_all {α : Type} (p : Pairing)
    (hp : isPairing p = true) (H : Nat → α) :
    HeightCompatible p H ↔ AllHeights p H := by
  constructor
  · intro h i hi
    by_cases hl : i < partner p i
    · exact h i hi hl
    · have hni := partner_ne p hp i hi
      have hpi := partner_lt p hp i hi
      have hii := partner_involutive p hp i hi
      have hc := h (partner p i) hpi (by omega)
      rw [hii] at hc
      exact ⟨hc.2.symm, hc.1.symm⟩
  · intro h i hi _
    exact h i hi

/-- Insert a detour `H r, v, H r` in a height function. -/
def insertHeight {α : Type} (H : Nat → α) (r : Nat) (v : α) (k : Nat) : α :=
  if k ≤ r then H k else if k = r + 1 then v else H (k - 2)

@[simp] theorem insertHeight_left {α : Type} (H : Nat → α) (r : Nat) (v : α) :
    insertHeight H r v r = H r := by simp [insertHeight]

@[simp] theorem insertHeight_middle {α : Type} (H : Nat → α) (r : Nat) (v : α) :
    insertHeight H r v (r + 1) = v := by
  have hle : ¬ r + 1 ≤ r := by omega
  simp [insertHeight, hle]

@[simp] theorem insertHeight_right {α : Type} (H : Nat → α) (r : Nat) (v : α) :
    insertHeight H r v (r + 2) = H r := by
  have hle : ¬ r + 2 ≤ r := by omega
  simp [insertHeight, hle]

@[simp] theorem insertHeight_skip {α : Type} (H : Nat → α)
    (r : Nat) (v : α) (k : Nat) : insertHeight H r v (skip r k) = H k := by
  by_cases h : k < r
  · have hle : k ≤ r := by omega
    simp [skip, insertHeight, h, hle]
  · have hle : ¬ k + 2 ≤ r := by omega
    have hne : k + 2 ≠ r + 1 := by omega
    simp [skip, insertHeight, h, hle, hne]

@[simp] theorem insertHeight_skip_succ {α : Type} (H : Nat → α)
    (r : Nat) (v : α) (k : Nat) :
    insertHeight H r v (skip r k + 1) = H (k + 1) := by
  by_cases h : k < r
  · have hle : k + 1 ≤ r := by omega
    simp [skip, insertHeight, h, hle]
  · have hle : ¬ k + 2 + 1 ≤ r := by omega
    have hne : k + 2 + 1 ≠ r + 1 := by omega
    have he : k + 2 + 1 - 2 = k + 1 := by omega
    simp only [skip, ite_eq_right h, insertHeight, ite_eq_right hle,
      ite_eq_right hne, he]

theorem allHeights_cap_forward {α : Type} (p : Pairing)
    (hp : isPairing p = true) {r : Nat} (hr : r + 1 < p.length)
    (H h : Nat → α)
    (hskip : ∀ k, H (skip r k) = h k)
    (hsucc : ∀ k, H (skip r k + 1) = h (k + 1))
    (hcup : H r = H (r + 2)) (hc : AllHeights p H) :
    AllHeights (cap p r) h := by
  intro k hk
  have hk' : k < p.length - 2 := by simpa only [cap_length] using hk
  have hi := skip_lt p.length r k hr hk'
  have hkArc := hc (skip r k) hi
  have hrArc := hc r (by omega)
  have hsArc := hc (r + 1) hr
  have hsp :
      H (skip r k) = H (splice p r (skip r k) + 1) ∧
        H (skip r k + 1) = H (splice p r (skip r k)) := by
    by_cases hl : partner p (skip r k) = r
    · simp only [splice, ite_eq_left hl]
      rw [hl] at hkArc
      grind
    · by_cases hh : partner p (skip r k) = r + 1
      · simp only [splice, ite_eq_right hl, ite_eq_left hh]
        rw [hh] at hkArc
        grind
      · simpa only [splice, ite_eq_right hl, ite_eq_right hh] using hkArc
  have hj₀ := hskip (capPartner p r k)
  have hj₁ := hsucc (capPartner p r k)
  rw [skip_capPartner p hp hr hk'] at hj₀ hj₁
  rw [partner_cap p r k hk']
  exact ⟨(hskip k).symm.trans (hsp.1.trans hj₁),
    (hsucc k).symm.trans (hsp.2.trans hj₀)⟩

theorem allHeights_cap_reverse {α : Type} (p : Pairing)
    (hp : isPairing p = true) {r : Nat} (hr : r + 1 < p.length)
    (H h : Nat → α)
    (hskip : ∀ k, H (skip r k) = h k)
    (hsucc : ∀ k, H (skip r k + 1) = h (k + 1))
    (hcup : H r = H (r + 2)) (hc : AllHeights (cap p r) h)
    (hrArc : H r = H (partner p r + 1) ∧ H (r + 1) = H (partner p r))
    (hsArc : H (r + 1) = H (partner p (r + 1) + 1) ∧
      H (r + 2) = H (partner p (r + 1))) :
    AllHeights p H := by
  intro i hi
  by_cases hil : i = r
  · subst i
    exact hrArc
  by_cases hir : i = r + 1
  · subst i
    simpa only [Nat.add_assoc] using hsArc
  have hk := drop_lt p.length r i hr hi hil hir
  have hk' : drop r i < (cap p r).length := by simpa only [cap_length] using hk
  have hkArc := hc (drop r i) hk'
  rw [partner_cap p r _ hk] at hkArc
  have hi₀ := hskip (drop r i)
  have hi₁ := hsucc (drop r i)
  rw [skip_drop r i hil hir] at hi₀ hi₁
  have hj₀ := hskip (capPartner p r (drop r i))
  have hj₁ := hsucc (capPartner p r (drop r i))
  rw [skip_capPartner p hp hr hk, skip_drop r i hil hir] at hj₀ hj₁
  have hsp : H i = H (splice p r i + 1) ∧ H (i + 1) = H (splice p r i) :=
    ⟨hi₀.trans (hkArc.1.trans hj₁.symm), hi₁.trans (hkArc.2.trans hj₀.symm)⟩
  by_cases hl : partner p i = r
  · simp only [splice, ite_eq_left hl] at hsp
    rw [hl]
    grind
  · by_cases hh : partner p i = r + 1
    · simp only [splice, ite_eq_right hl, ite_eq_left hh] at hsp
      rw [hh]
      grind
    · simpa only [splice, ite_eq_right hl, ite_eq_right hh] using hsp

/-- Exact transport: only the two removed endpoint constraints remain to check. -/
theorem inserted_allHeights_iff {α : Type} (p : Pairing)
    (hp : isPairing p = true) {r : Nat} (hr : r + 1 < p.length)
    (h : Nat → α) (v : α) :
    AllHeights p (insertHeight h r v) ↔
      AllHeights (cap p r) h ∧
        (h r = insertHeight h r v (partner p r + 1) ∧
          v = insertHeight h r v (partner p r)) ∧
        (v = insertHeight h r v (partner p (r + 1) + 1) ∧
          h r = insertHeight h r v (partner p (r + 1))) := by
  constructor
  · intro hc
    refine ⟨allHeights_cap_forward p hp hr _ _
      (insertHeight_skip h r v) (insertHeight_skip_succ h r v) (by simp) hc, ?_, ?_⟩
    · simpa only [insertHeight_left, insertHeight_middle] using hc r (by omega)
    · simpa only [Nat.add_assoc, insertHeight_middle, insertHeight_right] using hc (r + 1) hr
  · rintro ⟨hc, h₀, h₁⟩
    apply allHeights_cap_reverse p hp hr _ _
      (insertHeight_skip h r v) (insertHeight_skip_succ h r v) (by simp) hc
    · simpa only [insertHeight_left, insertHeight_middle] using h₀
    · simpa only [insertHeight_middle, insertHeight_right] using h₁

/-- A shared adjacent cup imposes no condition on the inserted middle height. -/
theorem inserted_shared_iff {α : Type} (p : Pairing)
    (hp : isPairing p = true) {r : Nat} (hr : r + 1 < p.length)
    (hshared : partner p r = r + 1) (h : Nat → α) (v : α) :
    AllHeights p (insertHeight h r v) ↔ AllHeights (cap p r) h := by
  have hback := partner_involutive p hp r (by omega)
  rw [hshared] at hback
  rw [inserted_allHeights_iff p hp hr]
  simp [hshared, hback, Nat.add_assoc]

/-- The interval return proof needs only the arc constraints inside that interval. -/
theorem closed_interval_return_local {α : Type} (p : Pairing)
    (hp : isPairing p = true) (hnc : nonCrossing p = true)
    (H : Nat → α) {a b : Nat} (hab : a ≤ b) (hb : b ≤ p.length)
    (hc : IntervalClosed p a b)
    (hH : ∀ i, a ≤ i → i < b → i < partner p i →
      H i = H (partner p i + 1) ∧ H (i + 1) = H (partner p i)) :
    H a = H b := by
  have main : ∀ d a b, b - a = d → a ≤ b → b ≤ p.length →
      IntervalClosed p a b →
      (∀ i, a ≤ i → i < b → i < partner p i →
        H i = H (partner p i + 1) ∧ H (i + 1) = H (partner p i)) →
      H a = H b := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro a b hd hab hb hc hH
      by_cases he : a = b
      · rw [he]
      · have hab' : a < b := by omega
        have ha : a < p.length := by omega
        have hca := hc a (by omega) hab'
        have hna := partner_ne p hp a ha
        have hap : a < partner p a := by omega
        have harc := (hH a (by omega) hab' hap).1
        have htail := interval_tail_closed p hp hnc hab' hb hc
        have hsmall : b - (partner p a + 1) < d := by omega
        have hret := ih (b - (partner p a + 1)) hsmall
          (partner p a + 1) b rfl (by omega) hb htail
          (fun i hi₀ hi₁ hi₂ => hH i (by omega) hi₁ hi₂)
        exact harc.trans hret
  exact main (b - a) a b rfl hab hb hc hH

/-- Lift a reduced matching constraint to the spliced arc in the old labels. -/
theorem allHeights_splice_of_cap {α : Type} (p : Pairing)
    (hp : isPairing p = true) {r : Nat} (hr : r + 1 < p.length)
    (H h : Nat → α)
    (hskip : ∀ k, H (skip r k) = h k)
    (hsucc : ∀ k, H (skip r k + 1) = h (k + 1))
    (hc : AllHeights (cap p r) h) {i : Nat} (hi : i < p.length)
    (hil : i ≠ r) (hir : i ≠ r + 1) :
    H i = H (splice p r i + 1) ∧ H (i + 1) = H (splice p r i) := by
  have hk := drop_lt p.length r i hr hi hil hir
  have hk' : drop r i < (cap p r).length := by simpa only [cap_length] using hk
  have hkArc := hc (drop r i) hk'
  rw [partner_cap p r _ hk] at hkArc
  have hi₀ := hskip (drop r i)
  have hi₁ := hsucc (drop r i)
  rw [skip_drop r i hil hir] at hi₀ hi₁
  have hj₀ := hskip (capPartner p r (drop r i))
  have hj₁ := hsucc (capPartner p r (drop r i))
  rw [skip_capPartner p hp hr hk, skip_drop r i hil hir] at hj₀ hj₁
  exact ⟨hi₀.trans (hkArc.1.trans hj₁.symm), hi₁.trans (hkArc.2.trans hj₀.symm)⟩

/-- An untouched closed interval returns under compatibility with the capped matching. -/
theorem unaffected_interval_return {α : Type} (p : Pairing)
    (hp : isPairing p = true) (hnc : nonCrossing p = true)
    {r : Nat} (hr : r + 1 < p.length) (h : Nat → α) (v : α)
    (hc : AllHeights (cap p r) h)
    {a b : Nat} (hab : a ≤ b) (hb : b ≤ p.length)
    (hclosed : IntervalClosed p a b)
    (havoid : ∀ i, a ≤ i → i < b → i ≠ r ∧ i ≠ r + 1) :
    insertHeight h r v a = insertHeight h r v b := by
  apply closed_interval_return_local p hp hnc _ hab hb hclosed
  intro i hai hib _
  have hi : i < p.length := by omega
  have hia := havoid i hai hib
  have hpinside := hclosed i hai hib
  have hpa := havoid (partner p i) hpinside.1 hpinside.2
  have hsp := allHeights_splice_of_cap p hp hr (insertHeight h r v) h
    (insertHeight_skip h r v) (insertHeight_skip_succ h r v) hc hi hia.1 hia.2
  simpa only [splice, ite_eq_right hpa.1, ite_eq_right hpa.2] using hsp

/-- Planarity supplies the distant outer-height equality in the nonshared case. -/
theorem nonshared_outer_return {α : Type} (p : Pairing)
    (hp : isPairing p = true) (hnc : nonCrossing p = true)
    {r : Nat} (hr : r + 1 < p.length) (hshared : partner p r ≠ r + 1)
    (h : Nat → α) (v : α) (hc : AllHeights (cap p r) h) :
    h r = insertHeight h r v (partner p r + 1) := by
  have hrl : r < p.length := by omega
  have ha := partner_lt p hp r hrl
  have hia := partner_involutive p hp r hrl
  have hna := partner_ne p hp r hrl
  have hsp := allHeights_splice_of_cap p hp hr (insertHeight h r v) h
    (insertHeight_skip h r v) (insertHeight_skip_succ h r v) hc ha hna hshared
  simp only [splice, hia, ite_true] at hsp
  by_cases hleft : partner p r < r
  · have hclosed : IntervalClosed p (partner p r + 1) r := by
      have h₀ := arc_interior_closed p hp hnc ha
      simpa only [hia] using h₀
    have hret := unaffected_interval_return p hp hnc hr h v hc
      (a := partner p r + 1) (b := r) (by omega) (by omega) hclosed
      (fun i hi₀ hi₁ => by constructor <;> omega)
    simpa only [insertHeight_left] using hret.symm
  · have hright : r + 1 < partner p r := by omega
    have hinside := arc_interior p hp hnc hrl (x := r + 1) (by omega) hright
    have hn₁ := partner_ne p hp (r + 1) hr
    have hb : r + 1 < partner p (r + 1) := by omega
    have hclosed : IntervalClosed p (r + 2) (partner p (r + 1)) := by
      simpa only [Nat.add_assoc] using arc_interior_closed p hp hnc hr
    have hret := unaffected_interval_return p hp hnc hr h v hc
      (a := r + 2) (b := partner p (r + 1)) (by omega)
      (Nat.le_of_lt (partner_lt p hp (r + 1) hr)) hclosed
      (fun i hi₀ hi₁ => by constructor <;> omega)
    have hret' : h r = insertHeight h r v (partner p (r + 1)) := by
      simpa only [insertHeight_right] using hret
    exact hret'.trans hsp.2.symm

/-- A nonshared cap has exactly one compatible inserted height. -/
theorem inserted_nonshared_iff {α : Type} (p : Pairing)
    (hp : isPairing p = true) (hnc : nonCrossing p = true)
    {r : Nat} (hr : r + 1 < p.length) (hshared : partner p r ≠ r + 1)
    (h : Nat → α) (v : α) :
    AllHeights p (insertHeight h r v) ↔
      AllHeights (cap p r) h ∧ v = h (drop r (partner p r)) := by
  have hrl : r < p.length := by omega
  have ha := partner_lt p hp r hrl
  have hia := partner_involutive p hp r hrl
  have hna := partner_ne p hp r hrl
  have hread : insertHeight h r v (partner p r) = h (drop r (partner p r)) := by
    have ht := insertHeight_skip h r v (drop r (partner p r))
    rw [skip_drop r (partner p r) hna hshared] at ht
    exact ht
  rw [inserted_allHeights_iff p hp hr]
  constructor
  · rintro ⟨hc, h₀, h₁⟩
    exact ⟨hc, h₀.2.trans hread⟩
  · rintro ⟨hc, hv⟩
    have houter := nonshared_outer_return p hp hnc hr hshared h v hc
    have hsp := allHeights_splice_of_cap p hp hr (insertHeight h r v) h
      (insertHeight_skip h r v) (insertHeight_skip_succ h r v) hc ha hna hshared
    simp only [splice, hia, ite_true] at hsp
    have hv' : v = insertHeight h r v (partner p r) := hv.trans hread.symm
    exact ⟨hc, ⟨houter, hv'⟩, ⟨hv'.trans hsp.1, houter.trans hsp.2⟩⟩

/-- The surviving vertex selected by a nonshared cap has the required parity. -/
theorem dropped_partner_opposite_parity (p : Pairing)
    (hp : isPairing p = true) (hnc : nonCrossing p = true)
    {r : Nat} (hr : r + 1 < p.length) (hshared : partner p r ≠ r + 1) :
    r % 2 ≠ drop r (partner p r) % 2 := by
  have hrl : r < p.length := by omega
  rw [drop_parity r (partner p r) (partner_ne p hp r hrl) hshared]
  exact partner_opposite_parity p hp hnc hrl

end ObeliskV6.Bridges.PairingCapSurgery
