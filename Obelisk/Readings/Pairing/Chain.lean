
/-! **Carried into v6** from the v5 locality workspace (kept unbuilt on branch `archive/arkenos-locality`). Proofs unchanged; namespaces renamed, agent names and scratch paths removed from comments. Reading: it adds a touching ratio `ρ`, a Hilbert space or a Hamiltonian, none of which the primitives give. Legal configurations when site `i` admits only label ranks `i − 1, i, i + 1`: non-touching neighbour exchanges, counted by Fibonacci numbers; the end-to-end response (v6 PR #3 has a later version). -/

/-!
# Chain: legal configurations when site `i` admits only label ranks `i-1, i, i+1`

`L` sites, `L` labels. A configuration is a bijection `c : Fin L → Fin L` with `c i` admitted at
`i` (`Adm`). A pair set `E : Nat → Bool` (`E i` = "pair {i, i+1} is in E") is valid when every
pair lies in range and no two pairs share a site (`ValidE`).

General (every `L`):
* (1) `tc` (E ↦ product of the transpositions in E) and `fc` (c ↦ its up-moves) are mutually
  inverse bijections between valid pair sets and legal configurations:
  `tc_legal`, `fc_valid`, `tc_fc`, `fc_tc`. Key steps: `up_pairs` / `down_pairs` (a move up is
  answered by a move down), proved from surjectivity by a descending chain (`left_chain`,
  `right_chain`).
* (2) `exchange_iff`: exchanging the labels at sites `i < j` is legal iff `j = i+1`, pair
  `{i-1,i}` is not in E and pair `{i+1,i+2}` is not in E. `exchange_toggles`: it then toggles
  `{i,i+1}`.

Instance (kernel computation): depths 2,3,4,5,8,9, labels 3,4,5,8,9,11, ρ = 2.
`instance_ranks`, `ranks_list`: site `i` admits exactly ranks `i-1, i, i+1`. `exactly_13`:
legal configurations are in bijection with the 13 non-adjacent 5-bit tuples.

**Counting convention.** In §1–5 `L` counts *sites*. A legal chain with `n` sites has `n − 1`
links (neighbour pairs); the PXP literature (and Codex's note) writes `L` for the number of
*links*. §6 uses `Lk` = links = sites − 1, so its configurations are the `Lk`-bit strings with no
two consecutive 1s (the pair sets `E` of §3).

§6 (instance, kernel): end response of the PXP chain for `Lk = 1..5` links: the `[a,b]` entry of
`ad_H^k P` vanishes for `k < 2Lk − 1` and equals `−(2Lk−1)!!` (−1, −3, −15, −105, −945) at
`k = 2Lk − 1`. Each commutator is checked as one kernel step on literal integer matrices.

§7 (general): `construction`: depths `x_i = a^i b^(n−i)`, labels `y_j = x_(j+1)` (step `s = a/b`),
with `s² ≤ ρ < s³` (`ρ = p/q`): site `i` admits label `j` iff `|i − j| ≤ 1`. Instance ρ = 2,
`s = 4/3`, `n = 6` (`inst_construction`).

Lean core only, no `sorry`.
-/
namespace ObeliskPairing.Chain.Chain

variable {L : Nat}

/-! ## 1. Configurations and their Nat view -/

def Adm (i y : Fin L) : Prop := i.val ≤ y.val + 1 ∧ y.val ≤ i.val + 1
instance (i y : Fin L) : Decidable (Adm i y) := inferInstanceAs (Decidable (_ ∧ _))

structure Legal (c : Fin L → Fin L) : Prop where
  inj : ∀ a b, c a = c b → a = b
  surj : ∀ y, ∃ x, c x = y
  adm : ∀ i, Adm i (c i)

def cv (c : Fin L → Fin L) (i : Nat) : Nat := if h : i < L then (c ⟨i, h⟩).val else i

theorem cv_of {c : Fin L → Fin L} {i : Nat} (h : i < L) : cv c i = (c ⟨i, h⟩).val := dif_pos h

structure NLegal (L : Nat) (g : Nat → Nat) : Prop where
  lt : ∀ i, i < L → g i < L
  inj : ∀ i j, i < L → j < L → g i = g j → i = j
  surj : ∀ y, y < L → ∃ k, k < L ∧ g k = y
  adm : ∀ i, i < L → i ≤ g i + 1 ∧ g i ≤ i + 1

theorem nlegal_of_legal {c : Fin L → Fin L} (hc : Legal c) : NLegal L (cv c) :=
  ⟨fun i h => by rw [cv_of h]; exact (c _).isLt,
   fun i j hi hj e => by
     rw [cv_of hi, cv_of hj] at e
     exact congrArg Fin.val (hc.inj _ _ (Fin.ext e)),
   fun y hy => by
     obtain ⟨x, hx⟩ := hc.surj ⟨y, hy⟩
     exact ⟨x.val, x.isLt, by rw [cv_of x.isLt]; exact congrArg Fin.val hx⟩,
   fun i hi => by rw [cv_of hi]; exact hc.adm ⟨i, hi⟩⟩

/-! ## 2. Moves pair up -/

section N
variable {g : Nat → Nat} (hg : NLegal L g)
include hg

/-- Two consecutive up-moves starting at `j` are impossible: nobody can map to `j`. -/
theorem left_chain : ∀ j, j + 1 < L → g j = j + 1 → g (j + 1) = j + 2 → False := by
  intro j
  induction j with
  | zero =>
    intro hL h0 h1
    have h1' : g 1 = 2 := h1
    have h0' : g 0 = 1 := h0
    obtain ⟨k, hk, hkv⟩ := hg.surj 0 (by omega)
    have a := hg.adm k hk
    have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl | rfl <;> omega
  | succ j ih =>
    intro hL h0 h1
    have h0' : g (j + 1) = j + 2 := h0
    have h1' : g (j + 2) = j + 3 := h1
    obtain ⟨k, hk, hkv⟩ := hg.surj (j + 1) (by omega)
    have a := hg.adm k hk
    have hk3 : k = j ∨ k = j + 1 ∨ k = j + 2 := by omega
    rcases hk3 with rfl | rfl | rfl
    · exact ih (by omega) hkv h0'
    · omega
    · omega

/-- Two consecutive down-moves ending at `j+2` are impossible: nobody can map to `j+2`. -/
theorem right_chain : ∀ m j, j + m = L → j + 2 < L → g (j + 1) = j → g (j + 2) = j + 1 → False := by
  intro m
  induction m with
  | zero => intro j hm hL _ _; omega
  | succ m ih =>
    intro j hm hL h1 h2
    obtain ⟨k, hk, hkv⟩ := hg.surj (j + 2) hL
    have a := hg.adm k hk
    have hk3 : k = j + 1 ∨ k = j + 2 ∨ k = j + 3 := by omega
    rcases hk3 with rfl | rfl | rfl
    · omega
    · omega
    · exact ih (j + 1) (by omega) (by omega) h2 hkv

/-- A move up is answered by a move down. -/
theorem up_pairs (i : Nat) (hi : i + 1 < L) (h : g i = i + 1) : g (i + 1) = i := by
  have a := hg.adm (i + 1) hi
  have n1 : g (i + 1) ≠ i + 1 := fun e => by
    have := hg.inj i (i + 1) (by omega) hi (by rw [h, e])
    omega
  have n2 : g (i + 1) ≠ i + 2 := fun e => left_chain hg i hi h e
  omega

/-- A move down is answered by a move up. -/
theorem down_pairs (i : Nat) (hi : i + 1 < L) (h : g (i + 1) = i) : g i = i + 1 := by
  have a := hg.adm i (by omega)
  have n1 : g i ≠ i := fun e => by
    have := hg.inj i (i + 1) (by omega) hi (by rw [h, e])
    omega
  have n2 : ¬ (0 < i ∧ g i + 1 = i) := fun ⟨h0, e⟩ => by
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    exact right_chain hg (L - j) j (by omega) (by omega) (by omega) h
  omega

end N

/-! ## 3. Pair sets and the bijection -/

def ValidE (L : Nat) (E : Nat → Bool) : Prop :=
  (∀ i, E i = true → i + 1 < L) ∧ (∀ i, ¬ (E i = true ∧ E (i + 1) = true))

/-- Product of the transpositions in `E`, as a map on site numbers. -/
def tN (E : Nat → Bool) (i : Nat) : Nat :=
  if E i = true then i + 1 else if 0 < i ∧ E (i - 1) = true then i - 1 else i

def tc (L : Nat) (E : Nat → Bool) (i : Fin L) : Fin L :=
  ⟨min (tN E i.val) (L - 1), by have := i.isLt; omega⟩

/-- The pair set of a configuration: its up-moves. -/
def fc (c : Fin L → Fin L) (i : Nat) : Bool := decide (i + 1 < L ∧ cv c i = i + 1)

theorem fc_true {c : Fin L → Fin L} {i : Nat} : fc c i = true ↔ (i + 1 < L ∧ cv c i = i + 1) := by
  simp [fc]

theorem fc_false {c : Fin L → Fin L} {i : Nat} :
    fc c i = false ↔ ¬ (i + 1 < L ∧ cv c i = i + 1) := by
  rw [← Bool.not_eq_true, fc_true]

theorem tN_up {E : Nat → Bool} {i : Nat} (h : E i = true) : tN E i = i + 1 := by simp [tN, h]

theorem tN_down {E : Nat → Bool} {i : Nat} (h0 : E (i + 1) = false) (h1 : E i = true) :
    tN E (i + 1) = i := by simp [tN, h0, h1]

theorem tN_fix {E : Nat → Bool} {i : Nat} (h0 : E i = false) (h1 : i = 0 ∨ E (i - 1) = false) :
    tN E i = i := by
  unfold tN
  have hn : ¬ (0 < i ∧ E (i - 1) = true) := by
    intro ⟨hp, he⟩
    rcases h1 with h1 | h1
    · omega
    · rw [h1] at he
      exact absurd he (by decide)
  have e0 : ¬ (E i = true) := by rw [h0]; decide
  rw [if_neg e0, if_neg hn]

theorem tN_le {E : Nat → Bool} {i : Nat} (h : E i = false) : tN E i ≤ i := by
  unfold tN
  split
  · rename_i h'
    rw [h] at h'
    exact absurd h' (by decide)
  · split <;> omega

theorem tN_adm (E : Nat → Bool) (i : Nat) : i ≤ tN E i + 1 ∧ tN E i ≤ i + 1 := by
  unfold tN
  split
  · omega
  · split <;> omega

theorem tN_lt {E : Nat → Bool} (hE : ValidE L E) {i : Nat} (hi : i < L) : tN E i < L := by
  unfold tN
  split
  · exact hE.1 i (by assumption)
  · split <;> omega

theorem tN_invol {E : Nat → Bool} (hE : ValidE L E) (i : Nat) : tN E (tN E i) = i := by
  cases hi : E i with
  | true =>
    have h2 : E (i + 1) = false := by
      cases h : E (i + 1) with
      | false => rfl
      | true => exact absurd ⟨hi, h⟩ (hE.2 i)
    rw [tN_up hi, tN_down h2 hi]
  | false =>
    by_cases hd : 0 < i ∧ E (i - 1) = true
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      have hj : E j = true := hd.2
      rw [tN_down hi hj, tN_up hj]
    · have hf : i = 0 ∨ E (i - 1) = false := by
        by_cases h0 : i = 0
        · exact Or.inl h0
        · right
          cases h : E (i - 1) with
          | false => rfl
          | true => exact absurd ⟨by omega, h⟩ hd
      rw [tN_fix hi hf, tN_fix hi hf]

theorem tc_val {E : Nat → Bool} (hE : ValidE L E) (a : Fin L) : (tc L E a).val = tN E a.val := by
  show min (tN E a.val) (L - 1) = tN E a.val
  have := tN_lt hE a.isLt
  omega

theorem cv_tc {E : Nat → Bool} (hE : ValidE L E) {i : Nat} (hi : i < L) :
    cv (tc L E) i = tN E i := by
  rw [cv_of hi]
  exact tc_val hE ⟨i, hi⟩

/-- **(1a)** A valid pair set gives a legal configuration. -/
theorem tc_legal {E : Nat → Bool} (hE : ValidE L E) : Legal (tc L E) :=
  ⟨fun a b h => by
    have e := congrArg Fin.val h
    rw [tc_val hE, tc_val hE] at e
    apply Fin.ext
    calc a.val = tN E (tN E a.val) := (tN_invol hE _).symm
      _ = tN E (tN E b.val) := by rw [e]
      _ = b.val := tN_invol hE _,
   fun y => ⟨tc L E y, Fin.ext (by rw [tc_val hE, tc_val hE, tN_invol hE])⟩,
   fun i => by
    show i.val ≤ (tc L E i).val + 1 ∧ (tc L E i).val ≤ i.val + 1
    rw [tc_val hE]
    exact tN_adm E i.val⟩

/-- **(1b)** A legal configuration gives a valid pair set. -/
theorem fc_valid {c : Fin L → Fin L} (hc : Legal c) : ValidE L (fc c) :=
  ⟨fun _ h => (fc_true.mp h).1, fun i ⟨h1, h2⟩ => by
    have a := fc_true.mp h1
    have b := fc_true.mp h2
    have := up_pairs (nlegal_of_legal hc) i a.1 a.2
    omega⟩

theorem tN_fc {c : Fin L → Fin L} (hc : Legal c) (n : Nat) (hn : n < L) :
    tN (fc c) n = cv c n := by
  have hg := nlegal_of_legal hc
  have a := hg.adm n hn
  have lt := hg.lt n hn
  by_cases hu : cv c n = n + 1
  · have : fc c n = true := fc_true.mpr ⟨by omega, hu⟩
    rw [tN_up this, hu]
  · by_cases hd : 0 < n ∧ cv c n + 1 = n
    · obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
      have hgj : cv c (j + 1) = j := by omega
      have h1 : fc c j = true := fc_true.mpr ⟨hn, down_pairs hg j hn hgj⟩
      have h0 : fc c (j + 1) = false := fc_false.mpr (fun h => by omega)
      rw [tN_down h0 h1, hgj]
    · have hfix : cv c n = n := by omega
      have h0 : fc c n = false := fc_false.mpr (fun h => by omega)
      have h1 : n = 0 ∨ fc c (n - 1) = false := by
        by_cases hz : n = 0
        · exact Or.inl hz
        · right
          obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
          apply fc_false.mpr
          intro h
          simp only [Nat.add_sub_cancel] at h
          have := up_pairs hg j h.1 h.2
          omega
      rw [tN_fix h0 h1, hfix]

/-- **(1c)** Every legal configuration is the product of the transpositions in its pair set. -/
theorem tc_fc {c : Fin L → Fin L} (hc : Legal c) : tc L (fc c) = c := by
  funext i
  apply Fin.ext
  rw [tc_val (fc_valid hc)]
  have e : (c i).val = cv c i.val := (cv_of i.isLt).symm
  rw [e]
  exact tN_fc hc i.val i.isLt

/-- **(1d)** The pair set of `tc E` is `E`. -/
theorem fc_tc {E : Nat → Bool} (hE : ValidE L E) : fc (tc L E) = E := by
  funext i
  by_cases hi : i + 1 < L
  · have hc := cv_tc hE (show i < L by omega)
    cases hEi : E i with
    | true => exact fc_true.mpr ⟨hi, by rw [hc, tN_up hEi]⟩
    | false =>
      apply fc_false.mpr
      intro h
      have := tN_le hEi
      rw [hc] at h
      omega
  · have : E i = false := by
      cases h : E i with
      | false => rfl
      | true => exact absurd (hE.1 i h) hi
    rw [this]
    apply fc_false.mpr
    intro h
    exact hi h.1

/-! ## 4. Exchanging the labels at two sites -/

def tsw (i j k : Fin L) : Fin L := if k = i then j else if k = j then i else k

theorem tsw_invol (i j k : Fin L) : tsw i j (tsw i j k) = k := by
  unfold tsw
  by_cases h1 : k = i <;> by_cases h2 : k = j <;> by_cases h3 : j = i <;> simp_all

def exch (c : Fin L → Fin L) (i j : Fin L) (k : Fin L) : Fin L := c (tsw i j k)

theorem exch_i (c : Fin L → Fin L) (i j : Fin L) : exch c i j i = c j := by simp [exch, tsw]

theorem exch_j (c : Fin L → Fin L) {i j : Fin L} (hne : i ≠ j) : exch c i j j = c i := by
  simp [exch, tsw, Ne.symm hne]

theorem exch_o (c : Fin L → Fin L) {i j k : Fin L} (h1 : k ≠ i) (h2 : k ≠ j) :
    exch c i j k = c k := by simp [exch, tsw, h1, h2]

theorem exch_legal {c : Fin L → Fin L} (hc : Legal c) (i j : Fin L) (hi : Adm i (c j))
    (hj : Adm j (c i)) : Legal (exch c i j) :=
  ⟨fun a b h => by
    have h1 := congrArg (tsw i j) (hc.inj _ _ h)
    rwa [tsw_invol, tsw_invol] at h1,
   fun y => by
    obtain ⟨x, hx⟩ := hc.surj y
    exact ⟨tsw i j x, by show c (tsw i j (tsw i j x)) = y; rw [tsw_invol]; exact hx⟩,
   fun k => by
    show Adm k (c (tsw i j k))
    unfold tsw
    by_cases h1 : k = i
    · subst h1
      rw [if_pos rfl]
      exact hi
    · by_cases h2 : k = j
      · subst h2
        rw [if_neg h1, if_pos rfl]
        exact hj
      · rw [if_neg h1, if_neg h2]
        exact hc.adm k⟩

/-- **(2)** Exchanging the labels at sites `i < j` is legal iff `j = i+1`, `{i-1,i} ∉ E` and
`{i+1,i+2} ∉ E`, where `E` is the configuration's pair set. -/
theorem exchange_iff {c : Fin L → Fin L} (hc : Legal c) (i j : Fin L) (hij : i.val < j.val) :
    Legal (exch c i j) ↔
      (j.val = i.val + 1 ∧ (i.val = 0 ∨ fc c (i.val - 1) = false) ∧ fc c (i.val + 1) = false) := by
  have hg := nlegal_of_legal hc
  have hiL := i.isLt
  have hjL := j.isLt
  have hne : i ≠ j := fun e => by rw [e] at hij; omega
  have ci : (c i).val = cv c i.val := (cv_of i.isLt).symm
  have cj : (c j).val = cv c j.val := (cv_of j.isLt).symm
  have ai := hg.adm i.val hiL
  have aj := hg.adm j.val hjL
  constructor
  · intro hl
    have a1 : Adm i (exch c i j i) := hl.adm i
    have a2 : Adm j (exch c i j j) := hl.adm j
    rw [exch_i] at a1
    rw [exch_j c hne] at a2
    unfold Adm at a1 a2
    rw [cj] at a1
    rw [ci] at a2
    have hj1 : j.val = i.val + 1 := by
      have h2 : j.val = i.val + 1 ∨ j.val = i.val + 2 := by omega
      rcases h2 with h2 | h2
      · exact h2
      · exfalso
        have e1 : cv c i.val = i.val + 1 := by omega
        have e2 : cv c j.val = i.val + 1 := by omega
        have := hg.inj i.val j.val hiL hjL (by rw [e1, e2])
        omega
    refine ⟨hj1, ?_, ?_⟩
    · by_cases hz : i.val = 0
      · exact Or.inl hz
      · right
        apply fc_false.mpr
        intro h
        obtain ⟨m, hm⟩ : ∃ m, i.val = m + 1 := ⟨i.val - 1, by omega⟩
        rw [hm] at h
        simp only [Nat.add_sub_cancel] at h
        have := up_pairs hg m h.1 h.2
        rw [← hm] at this
        omega
    · apply fc_false.mpr
      intro h
      rw [← hj1] at h
      omega
  · rintro ⟨hj1, hlo, hhi⟩
    apply exch_legal hc i j
    · show i.val ≤ (c j).val + 1 ∧ (c j).val ≤ i.val + 1
      rw [cj]
      have : ¬ (cv c j.val = j.val + 1) := fun e => by
        have := hg.lt j.val hjL
        exact fc_false.mp hhi ⟨by rw [← hj1]; omega, by rw [← hj1]; exact e⟩
      omega
    · show j.val ≤ (c i).val + 1 ∧ (c i).val ≤ j.val + 1
      rw [ci]
      have : ¬ (0 < i.val ∧ cv c i.val + 1 = i.val) := fun ⟨hp, e⟩ => by
        obtain ⟨m, hm⟩ : ∃ m, i.val = m + 1 := ⟨i.val - 1, by omega⟩
        rw [hm] at e
        have h2 := down_pairs hg m (by omega) (by omega)
        rcases hlo with hz | hlo
        · omega
        · apply fc_false.mp hlo
          rw [hm]
          simp only [Nat.add_sub_cancel]
          exact ⟨by omega, h2⟩
      omega

/-- **(2), toggle.** A legal exchange of `i, i+1` toggles the pair `{i,i+1}` and nothing else. -/
theorem exchange_toggles {c : Fin L → Fin L} (hc : Legal c) (i j : Fin L)
    (hj1 : j.val = i.val + 1) (hl : Legal (exch c i j)) :
    fc (exch c i j) = fun k => if k = i.val then !(fc c k) else fc c k := by
  have hg := nlegal_of_legal hc
  have hiL := i.isLt
  have hjL := j.isLt
  have hne : i ≠ j := fun e => by rw [e] at hj1; omega
  have ci : (c i).val = cv c i.val := (cv_of i.isLt).symm
  have cj : (c j).val = cv c j.val := (cv_of j.isLt).symm
  have ai := hg.adm i.val hiL
  have aj := hg.adm j.val hjL
  have a1 : Adm i (exch c i j i) := hl.adm i
  have a2 : Adm j (exch c i j j) := hl.adm j
  rw [exch_i] at a1
  rw [exch_j c hne] at a2
  unfold Adm at a1 a2
  rw [cj] at a1
  rw [ci] at a2
  have hneq : cv c i.val ≠ cv c j.val := fun e => by
    have := hg.inj _ _ hiL hjL e
    omega
  have ei : cv (exch c i j) i.val = cv c j.val := by
    rw [cv_of hiL, cv_of hjL]
    exact congrArg Fin.val (exch_i c i j)
  have ej : cv (exch c i j) j.val = cv c i.val := by
    rw [cv_of hjL, cv_of hiL]
    exact congrArg Fin.val (exch_j c hne)
  have eo : ∀ k, k < L → k ≠ i.val → k ≠ j.val → cv (exch c i j) k = cv c k := by
    intro k hk h1 h2
    rw [cv_of hk, cv_of hk]
    exact congrArg Fin.val (exch_o c (i := i) (j := j) (k := ⟨k, hk⟩)
      (fun e => h1 (congrArg Fin.val e)) (fun e => h2 (congrArg Fin.val e)))
  funext k
  show fc (exch c i j) k = if k = i.val then !(fc c k) else fc c k
  by_cases hk : k = i.val
  · subst hk
    rw [if_pos rfl]
    unfold fc
    rw [ei]
    have hi1 : i.val + 1 < L := by omega
    by_cases h : cv c i.val = i.val + 1
    · have : cv c j.val ≠ i.val + 1 := fun e => hneq (by rw [h, e])
      simp [h, this, hi1]
    · have : cv c j.val = i.val + 1 := by omega
      simp [h, this, hi1]
  · rw [if_neg hk]
    by_cases hk2 : k = j.val
    · subst hk2
      unfold fc
      rw [ej]
      have n1 : cv c i.val ≠ j.val + 1 := by omega
      have n2 : cv c j.val ≠ j.val + 1 := by omega
      simp [n1, n2]
    · by_cases hkL : k < L
      · unfold fc
        rw [eo k hkL hk hk2]
      · unfold fc
        have : ¬ (k + 1 < L) := by omega
        simp [this]

/-! ## 5. Instance: depths 2,3,4,5,8,9, labels 3,4,5,8,9,11, ρ = 2 -/

def dep : List Nat := [2, 3, 4, 5, 8, 9]
def lab : List Nat := [3, 4, 5, 8, 9, 11]

/-- Site at depth `d` admits label `y` iff `d ≤ y ≤ 2d` (ρ = 2). -/
def admits (d y : Nat) : Prop := d ≤ y ∧ y ≤ 2 * d
instance (d y : Nat) : Decidable (admits d y) := inferInstanceAs (Decidable (_ ∧ _))

/-- **(3)** Site `i` admits exactly label ranks `i-1, i, i+1`. -/
theorem instance_ranks : ∀ i j : Fin 6, admits (dep.getD i.val 0) (lab.getD j.val 0) ↔ Adm i j := by
  decide

theorem ranks_list :
    (List.finRange 6).map (fun i => ((List.finRange 6).filter
      (fun j => decide (admits (dep.getD i.val 0) (lab.getD j.val 0)))).map Fin.val) =
      [[0, 1], [0, 1, 2], [1, 2, 3], [2, 3, 4], [3, 4, 5], [4, 5]] := by
  decide +kernel

def InstLegal (c : Fin 6 → Fin 6) : Prop :=
  (∀ a b, c a = c b → a = b) ∧ (∀ y, ∃ x, c x = y) ∧
    ∀ i, admits (dep.getD i.val 0) (lab.getD (c i).val 0)

theorem inst_iff (c : Fin 6 → Fin 6) : InstLegal c ↔ Legal c :=
  ⟨fun ⟨a, b, d⟩ => ⟨a, b, fun i => (instance_ranks i (c i)).mp (d i)⟩,
   fun h => ⟨h.inj, h.surj, fun i => (instance_ranks i (c i)).mpr (h.adm i)⟩⟩

def bools : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (bools n).flatMap (fun l => [false :: l, true :: l])

def nonadjL : List Bool → Bool
  | a :: b :: l => !(a && b) && nonadjL (b :: l)
  | _ => true

def good : List (List Bool) := (bools 5).filter nonadjL

def tupleOf (E : Nat → Bool) : List Bool := [E 0, E 1, E 2, E 3, E 4]

theorem valid6_iff (E : Nat → Bool) :
    ValidE 6 E ↔ (∀ k, 5 ≤ k → E k = false) ∧ nonadjL (tupleOf E) = true := by
  constructor
  · intro hE
    refine ⟨fun k hk => ?_, ?_⟩
    · cases h : E k with
      | false => rfl
      | true => have := hE.1 k h; omega
    · have a0 : ¬ (E 0 = true ∧ E 1 = true) := hE.2 0
      have a1 : ¬ (E 1 = true ∧ E 2 = true) := hE.2 1
      have a2 : ¬ (E 2 = true ∧ E 3 = true) := hE.2 2
      have a3 : ¬ (E 3 = true ∧ E 4 = true) := hE.2 3
      show nonadjL [E 0, E 1, E 2, E 3, E 4] = true
      revert a0 a1 a2 a3
      generalize E 0 = b0
      generalize E 1 = b1
      generalize E 2 = b2
      generalize E 3 = b3
      generalize E 4 = b4
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide
  · rintro ⟨hz, hn⟩
    have key : ∀ b0 b1 b2 b3 b4 : Bool, nonadjL [b0, b1, b2, b3, b4] = true →
        ¬ (b0 = true ∧ b1 = true) ∧ ¬ (b1 = true ∧ b2 = true) ∧ ¬ (b2 = true ∧ b3 = true) ∧
          ¬ (b3 = true ∧ b4 = true) := by
      intro b0 b1 b2 b3 b4
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide
    have k := key _ _ _ _ _ hn
    constructor
    · intro i h
      apply Classical.byContradiction
      intro hi
      have := hz i (by omega)
      rw [this] at h
      exact absurd h (by decide)
    · intro i hi
      obtain ⟨h1, h2⟩ := hi
      match i, h1, h2 with
      | 0, h1, h2 => exact k.1 ⟨h1, h2⟩
      | 1, h1, h2 => exact k.2.1 ⟨h1, h2⟩
      | 2, h1, h2 => exact k.2.2.1 ⟨h1, h2⟩
      | 3, h1, h2 => exact k.2.2.2 ⟨h1, h2⟩
      | n + 4, _, h2 =>
        have := hz (n + 4 + 1) (by omega)
        rw [this] at h2
        exact absurd h2 (by decide)

theorem tuple_inj {E E' : Nat → Bool} (hE : ValidE 6 E) (hE' : ValidE 6 E')
    (h : tupleOf E = tupleOf E') : E = E' := by
  have z := ((valid6_iff E).mp hE).1
  have z' := ((valid6_iff E').mp hE').1
  funext k
  match k with
  | 0 => exact congrArg (fun l => l.getD 0 false) h
  | 1 => exact congrArg (fun l => l.getD 1 false) h
  | 2 => exact congrArg (fun l => l.getD 2 false) h
  | 3 => exact congrArg (fun l => l.getD 3 false) h
  | 4 => exact congrArg (fun l => l.getD 4 false) h
  | n + 5 => rw [z (n + 5) (by omega), z' (n + 5) (by omega)]

theorem all_in : ∀ b0 b1 b2 b3 b4 : Bool, [b0, b1, b2, b3, b4] ∈ bools 5 := by
  intro b0 b1 b2 b3 b4
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide

theorem tuple_mem {E : Nat → Bool} (hE : ValidE 6 E) : tupleOf E ∈ good :=
  List.mem_filter.mpr ⟨all_in _ _ _ _ _, ((valid6_iff E).mp hE).2⟩

theorem bools_len : ∀ t, t ∈ bools 5 → t.length = 5 := by decide

theorem tuple_surj (t : List Bool) (ht : t ∈ good) :
    ∃ E, ValidE 6 E ∧ tupleOf E = t := by
  obtain ⟨hb, hn⟩ := List.mem_filter.mp ht
  have hlen := bools_len t hb
  have ht5 : tupleOf (fun k => t.getD k false) = t := by
    match t, hlen with
    | [_, _, _, _, _], _ => rfl
  refine ⟨fun k => t.getD k false, (valid6_iff _).mpr ⟨fun k hk => ?_, ?_⟩, ht5⟩
  · show t.getD k false = false
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [hlen]; omega)]
    rfl
  · rw [ht5]
    exact hn

/-- **(3) Exactly 13.** Legal configurations of the instance correspond bijectively (via their
pair sets) to the 13 non-adjacent 5-bit tuples. -/
theorem exactly_13 :
    good.length = 13 ∧ good.Nodup ∧
    (∀ c, InstLegal c → tupleOf (fc c) ∈ good) ∧
    (∀ c c', InstLegal c → InstLegal c' → tupleOf (fc c) = tupleOf (fc c') → c = c') ∧
    (∀ t, t ∈ good → ∃ c, InstLegal c ∧ tupleOf (fc c) = t) := by
  refine ⟨by decide, by decide, fun c hc => tuple_mem (fc_valid ((inst_iff c).mp hc)), ?_, ?_⟩
  · intro c c' h h' e
    have hc := (inst_iff c).mp h
    have hc' := (inst_iff c').mp h'
    have := tuple_inj (fc_valid hc) (fc_valid hc') e
    calc c = tc 6 (fc c) := (tc_fc hc).symm
      _ = tc 6 (fc c') := by rw [this]
      _ = c' := tc_fc hc'
  · intro t ht
    obtain ⟨E, hE, hEt⟩ := tuple_surj t ht
    exact ⟨tc 6 E, (inst_iff _).mpr (tc_legal hE), by rw [fc_tc hE]; exact hEt⟩


/-! ## 6. The PXP end response (instance, `Lk = 1..5` links) -/

abbrev Mat := List (List Int)

/-- Legal configurations as bit masks (bit `t` = link `t` in E): no two consecutive 1s. -/
def states (Lk : Nat) : List Nat := (List.range (2 ^ Lk)).filter (fun m => m &&& (m >>> 1) == 0)

def single1 (x : Nat) : Bool := x != 0 && (x &&& (x - 1)) == 0

/-- `H`: unit adjacency of legal toggles (`u, v` legal and differing in one bit; by (2) these are
exactly the legal label exchanges). -/
def Hm (Lk : Nat) : Mat :=
  (states Lk).map (fun u => (states Lk).map (fun v => if single1 (u ^^^ v) then 1 else 0))

/-- `P`: projector "last link empty". -/
def Pm (Lk : Nat) : Mat :=
  (states Lk).map (fun u => (states Lk).map (fun v =>
    if u == v && !(u.testBit (Lk - 1)) then 1 else 0))

def sumL : List Int → Int
  | [] => 0
  | x :: l => x + sumL l

def mmul (A B : Mat) : Mat :=
  A.map (fun r => (List.range (B.headD []).length).map (fun k =>
    sumL (List.zipWith (· * ·) r (B.map (fun row => row.getD k 0)))))

def msub (A B : Mat) : Mat := List.zipWith (List.zipWith (· - ·)) A B

/-- `ad_H(O) = HO − OH`. -/
def comm (H O : Mat) : Mat := msub (mmul H O) (mmul O H)

def adPow (H O : Mat) : Nat → Mat
  | 0 => O
  | k + 1 => comm H (adPow H O k)

def entry (M : Mat) (i j : Nat) : Int := (M.getD i []).getD j 0

def dfact : Nat → Nat
  | 0 => 1
  | 1 => 1
  | n + 2 => (n + 2) * dfact n

/-! ### 1 link (2 configurations) -/

def H1 : Mat := [[0, 1],
    [1, 0]]
theorem H1_eq : Hm 1 = H1 := by decide +kernel
def M1_0 : Mat := [[1, 0],
    [0, 0]]
def M1_1 : Mat := [[0, -1],
    [1, 0]]
theorem P1_eq : Pm 1 = M1_0 := by decide +kernel
theorem s1_0 : comm H1 M1_0 = M1_1 := by decide +kernel
theorem a1_0 : adPow H1 M1_0 0 = M1_0 := rfl
theorem a1_1 : adPow H1 M1_0 1 = M1_1 := by
  show comm H1 (adPow H1 M1_0 0) = _
  rw [a1_0]; exact s1_0
/-- **1 link.** `(ad_H^k P)[a,b] = 0` for `k < 1` and `= −1!!` at `k = 1`. -/
theorem pxp_1 : (states 1).length = 2 ∧ (states 1).take 2 = [0, 1] ∧
    (∀ k, k < 1 → entry (adPow (Hm 1) (Pm 1) k) 0 1 = 0) ∧
    entry (adPow (Hm 1) (Pm 1) 1) 0 1 = -(dfact 1 : Int) := by
  rw [H1_eq, P1_eq]
  refine ⟨by decide +kernel, by decide +kernel, ?_, by rw [a1_1]; decide +kernel⟩
  intro k hk
  have hk' : k = 0 := by omega
  rcases hk' with rfl
  · rw [a1_0]; decide +kernel

/-! ### 2 links (3 configurations) -/

def H2 : Mat := [[0, 1, 1],
    [1, 0, 0],
    [1, 0, 0]]
theorem H2_eq : Hm 2 = H2 := by decide +kernel
def M2_0 : Mat := [[1, 0, 0],
    [0, 1, 0],
    [0, 0, 0]]
def M2_1 : Mat := [[0, 0, -1],
    [0, 0, 0],
    [1, 0, 0]]
def M2_2 : Mat := [[2, 0, 0],
    [0, 0, -1],
    [0, -1, -2]]
def M2_3 : Mat := [[0, -3, -5],
    [3, 0, 0],
    [5, 0, 0]]
theorem P2_eq : Pm 2 = M2_0 := by decide +kernel
theorem s2_0 : comm H2 M2_0 = M2_1 := by decide +kernel
theorem s2_1 : comm H2 M2_1 = M2_2 := by decide +kernel
theorem s2_2 : comm H2 M2_2 = M2_3 := by decide +kernel
theorem a2_0 : adPow H2 M2_0 0 = M2_0 := rfl
theorem a2_1 : adPow H2 M2_0 1 = M2_1 := by
  show comm H2 (adPow H2 M2_0 0) = _
  rw [a2_0]; exact s2_0
theorem a2_2 : adPow H2 M2_0 2 = M2_2 := by
  show comm H2 (adPow H2 M2_0 1) = _
  rw [a2_1]; exact s2_1
theorem a2_3 : adPow H2 M2_0 3 = M2_3 := by
  show comm H2 (adPow H2 M2_0 2) = _
  rw [a2_2]; exact s2_2
/-- **2 links.** `(ad_H^k P)[a,b] = 0` for `k < 3` and `= −3!!` at `k = 3`. -/
theorem pxp_2 : (states 2).length = 3 ∧ (states 2).take 2 = [0, 1] ∧
    (∀ k, k < 3 → entry (adPow (Hm 2) (Pm 2) k) 0 1 = 0) ∧
    entry (adPow (Hm 2) (Pm 2) 3) 0 1 = -(dfact 3 : Int) := by
  rw [H2_eq, P2_eq]
  refine ⟨by decide +kernel, by decide +kernel, ?_, by rw [a2_3]; decide +kernel⟩
  intro k hk
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk' with rfl | rfl | rfl
  · rw [a2_0]; decide +kernel
  · rw [a2_1]; decide +kernel
  · rw [a2_2]; decide +kernel

/-! ### 3 links (5 configurations) -/

def H3 : Mat := [[0, 1, 1, 1, 0],
    [1, 0, 0, 0, 1],
    [1, 0, 0, 0, 0],
    [1, 0, 0, 0, 1],
    [0, 1, 0, 1, 0]]
theorem H3_eq : Hm 3 = H3 := by decide +kernel
def M3_0 : Mat := [[1, 0, 0, 0, 0],
    [0, 1, 0, 0, 0],
    [0, 0, 1, 0, 0],
    [0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0]]
def M3_1 : Mat := [[0, 0, 0, -1, 0],
    [0, 0, 0, 0, -1],
    [0, 0, 0, 0, 0],
    [1, 0, 0, 0, 0],
    [0, 1, 0, 0, 0]]
def M3_2 : Mat := [[2, 0, 0, 0, 0],
    [0, 2, 0, 0, 0],
    [0, 0, 0, -1, 0],
    [0, 0, -1, -2, 0],
    [0, 0, 0, 0, -2]]
def M3_3 : Mat := [[0, 0, -3, -5, 0],
    [0, 0, 0, 0, -4],
    [3, 0, 0, 0, 1],
    [5, 0, 0, 0, 0],
    [0, 4, -1, 0, 0]]
def M3_4 : Mat := [[16, 0, 0, 0, 2],
    [0, 8, -4, -1, 0],
    [0, -4, -6, -9, 0],
    [0, -1, -9, -10, 0],
    [2, 0, 0, 0, -8]]
def M3_5 : Mat := [[0, -15, -35, -38, 0],
    [15, 0, 0, 0, -13],
    [35, 0, 0, 0, 15],
    [38, 0, 0, 0, 5],
    [0, 13, -15, -5, 0]]
theorem P3_eq : Pm 3 = M3_0 := by decide +kernel
theorem s3_0 : comm H3 M3_0 = M3_1 := by decide +kernel
theorem s3_1 : comm H3 M3_1 = M3_2 := by decide +kernel
theorem s3_2 : comm H3 M3_2 = M3_3 := by decide +kernel
theorem s3_3 : comm H3 M3_3 = M3_4 := by decide +kernel
theorem s3_4 : comm H3 M3_4 = M3_5 := by decide +kernel
theorem a3_0 : adPow H3 M3_0 0 = M3_0 := rfl
theorem a3_1 : adPow H3 M3_0 1 = M3_1 := by
  show comm H3 (adPow H3 M3_0 0) = _
  rw [a3_0]; exact s3_0
theorem a3_2 : adPow H3 M3_0 2 = M3_2 := by
  show comm H3 (adPow H3 M3_0 1) = _
  rw [a3_1]; exact s3_1
theorem a3_3 : adPow H3 M3_0 3 = M3_3 := by
  show comm H3 (adPow H3 M3_0 2) = _
  rw [a3_2]; exact s3_2
theorem a3_4 : adPow H3 M3_0 4 = M3_4 := by
  show comm H3 (adPow H3 M3_0 3) = _
  rw [a3_3]; exact s3_3
theorem a3_5 : adPow H3 M3_0 5 = M3_5 := by
  show comm H3 (adPow H3 M3_0 4) = _
  rw [a3_4]; exact s3_4
/-- **3 links.** `(ad_H^k P)[a,b] = 0` for `k < 5` and `= −5!!` at `k = 5`. -/
theorem pxp_3 : (states 3).length = 5 ∧ (states 3).take 2 = [0, 1] ∧
    (∀ k, k < 5 → entry (adPow (Hm 3) (Pm 3) k) 0 1 = 0) ∧
    entry (adPow (Hm 3) (Pm 3) 5) 0 1 = -(dfact 5 : Int) := by
  rw [H3_eq, P3_eq]
  refine ⟨by decide +kernel, by decide +kernel, ?_, by rw [a3_5]; decide +kernel⟩
  intro k hk
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hk' with rfl | rfl | rfl | rfl | rfl
  · rw [a3_0]; decide +kernel
  · rw [a3_1]; decide +kernel
  · rw [a3_2]; decide +kernel
  · rw [a3_3]; decide +kernel
  · rw [a3_4]; decide +kernel

/-! ### 4 links (8 configurations) -/

def H4 : Mat := [[0, 1, 1, 1, 0, 1, 0, 0],
    [1, 0, 0, 0, 1, 0, 1, 0],
    [1, 0, 0, 0, 0, 0, 0, 1],
    [1, 0, 0, 0, 1, 0, 0, 0],
    [0, 1, 0, 1, 0, 0, 0, 0],
    [1, 0, 0, 0, 0, 0, 1, 1],
    [0, 1, 0, 0, 0, 1, 0, 0],
    [0, 0, 1, 0, 0, 1, 0, 0]]
theorem H4_eq : Hm 4 = H4 := by decide +kernel
def M4_0 : Mat := [[1, 0, 0, 0, 0, 0, 0, 0],
    [0, 1, 0, 0, 0, 0, 0, 0],
    [0, 0, 1, 0, 0, 0, 0, 0],
    [0, 0, 0, 1, 0, 0, 0, 0],
    [0, 0, 0, 0, 1, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0]]
def M4_1 : Mat := [[0, 0, 0, 0, 0, -1, 0, 0],
    [0, 0, 0, 0, 0, 0, -1, 0],
    [0, 0, 0, 0, 0, 0, 0, -1],
    [0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0],
    [1, 0, 0, 0, 0, 0, 0, 0],
    [0, 1, 0, 0, 0, 0, 0, 0],
    [0, 0, 1, 0, 0, 0, 0, 0]]
def M4_2 : Mat := [[2, 0, 0, 0, 0, 0, 0, 0],
    [0, 2, 0, 0, 0, 0, 0, 0],
    [0, 0, 2, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, -1, 0, 0],
    [0, 0, 0, 0, 0, 0, -1, 0],
    [0, 0, 0, -1, 0, -2, 0, 0],
    [0, 0, 0, 0, -1, 0, -2, 0],
    [0, 0, 0, 0, 0, 0, 0, -2]]
def M4_3 : Mat := [[0, 0, 0, -3, 0, -5, 0, 0],
    [0, 0, 0, 0, -3, 0, -5, 0],
    [0, 0, 0, 0, 0, 0, 0, -4],
    [3, 0, 0, 0, 0, 0, 0, 1],
    [0, 3, 0, 0, 0, 0, 0, 0],
    [5, 0, 0, 0, 0, 0, 0, 0],
    [0, 5, 0, 0, 0, 0, 0, 0],
    [0, 0, 4, -1, 0, 0, 0, 0]]
def M4_4 : Mat := [[16, 0, 0, 0, 0, 0, 0, 2],
    [0, 16, 0, 0, 0, 0, 0, 0],
    [0, 0, 8, -4, 0, -1, 0, 0],
    [0, 0, -4, -6, 0, -9, 0, 0],
    [0, 0, 0, 0, -6, 0, -8, 1],
    [0, 0, -1, -9, 0, -10, 0, 0],
    [0, 0, 0, 0, -8, 0, -10, 0],
    [2, 0, 0, 0, 1, 0, 0, -8]]
def M4_5 : Mat := [[0, 0, -15, -35, 0, -38, 0, 0],
    [0, 0, 0, 0, -30, 0, -34, 3],
    [15, 0, 0, 0, 5, 0, 1, -13],
    [35, 0, 0, 0, 0, 0, 1, 16],
    [0, 30, -5, 0, 0, -2, 0, 0],
    [38, 0, 0, 0, 2, 0, 0, 5],
    [0, 34, -1, -1, 0, 0, 0, 0],
    [0, -3, 13, -16, 0, -5, 0, 0]]
def M4_6 : Mat := [[176, 0, 0, 0, 12, 0, 6, 64],
    [0, 128, -24, -6, 0, -9, 0, 0],
    [0, -24, -4, -71, 0, -46, 0, 0],
    [0, -6, -71, -70, 0, -92, 0, 0],
    [12, 0, 0, 0, -60, 0, -61, 26],
    [0, -9, -46, -92, 0, -86, 0, 0],
    [6, 0, 0, 0, -61, 0, -68, 9],
    [64, 0, 0, 0, 26, 0, 9, -16]]
def M4_7 : Mat := [[0, -105, -385, -427, 0, -479, 0, 0],
    [105, 0, 0, 0, -231, 0, -242, 132],
    [385, 0, 0, 0, 133, 0, 85, 98],
    [427, 0, 0, 0, 28, 0, 43, 253],
    [0, 231, -133, -28, 0, -78, 0, 0],
    [479, 0, 0, 0, 78, 0, 42, 189],
    [0, 242, -85, -43, 0, -42, 0, 0],
    [0, -132, -98, -253, 0, -189, 0, 0]]
theorem P4_eq : Pm 4 = M4_0 := by decide +kernel
theorem s4_0 : comm H4 M4_0 = M4_1 := by decide +kernel
theorem s4_1 : comm H4 M4_1 = M4_2 := by decide +kernel
theorem s4_2 : comm H4 M4_2 = M4_3 := by decide +kernel
theorem s4_3 : comm H4 M4_3 = M4_4 := by decide +kernel
theorem s4_4 : comm H4 M4_4 = M4_5 := by decide +kernel
theorem s4_5 : comm H4 M4_5 = M4_6 := by decide +kernel
theorem s4_6 : comm H4 M4_6 = M4_7 := by decide +kernel
theorem a4_0 : adPow H4 M4_0 0 = M4_0 := rfl
theorem a4_1 : adPow H4 M4_0 1 = M4_1 := by
  show comm H4 (adPow H4 M4_0 0) = _
  rw [a4_0]; exact s4_0
theorem a4_2 : adPow H4 M4_0 2 = M4_2 := by
  show comm H4 (adPow H4 M4_0 1) = _
  rw [a4_1]; exact s4_1
theorem a4_3 : adPow H4 M4_0 3 = M4_3 := by
  show comm H4 (adPow H4 M4_0 2) = _
  rw [a4_2]; exact s4_2
theorem a4_4 : adPow H4 M4_0 4 = M4_4 := by
  show comm H4 (adPow H4 M4_0 3) = _
  rw [a4_3]; exact s4_3
theorem a4_5 : adPow H4 M4_0 5 = M4_5 := by
  show comm H4 (adPow H4 M4_0 4) = _
  rw [a4_4]; exact s4_4
theorem a4_6 : adPow H4 M4_0 6 = M4_6 := by
  show comm H4 (adPow H4 M4_0 5) = _
  rw [a4_5]; exact s4_5
theorem a4_7 : adPow H4 M4_0 7 = M4_7 := by
  show comm H4 (adPow H4 M4_0 6) = _
  rw [a4_6]; exact s4_6
/-- **4 links.** `(ad_H^k P)[a,b] = 0` for `k < 7` and `= −7!!` at `k = 7`. -/
theorem pxp_4 : (states 4).length = 8 ∧ (states 4).take 2 = [0, 1] ∧
    (∀ k, k < 7 → entry (adPow (Hm 4) (Pm 4) k) 0 1 = 0) ∧
    entry (adPow (Hm 4) (Pm 4) 7) 0 1 = -(dfact 7 : Int) := by
  rw [H4_eq, P4_eq]
  refine ⟨by decide +kernel, by decide +kernel, ?_, by rw [a4_7]; decide +kernel⟩
  intro k hk
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
  rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [a4_0]; decide +kernel
  · rw [a4_1]; decide +kernel
  · rw [a4_2]; decide +kernel
  · rw [a4_3]; decide +kernel
  · rw [a4_4]; decide +kernel
  · rw [a4_5]; decide +kernel
  · rw [a4_6]; decide +kernel

/-! ### 5 links (13 configurations) -/

def H5 : Mat := [[0, 1, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0],
    [1, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0],
    [1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0],
    [1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0],
    [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    [1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0],
    [0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    [1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0],
    [0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1],
    [0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
    [0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1],
    [0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0]]
theorem H5_eq : Hm 5 = H5 := by decide +kernel
def M5_0 : Mat := [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
def M5_1 : Mat := [[0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]]
def M5_2 : Mat := [[2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0],
    [0, 0, 0, 0, 0, -1, 0, 0, -2, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, -1, 0, 0, -2, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, -1, 0, 0, -2, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2]]
def M5_3 : Mat := [[0, 0, 0, 0, 0, -3, 0, 0, -5, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, -3, 0, 0, -5, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, -3, 0, 0, -5, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4],
    [3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
    [0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    [0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 4, 0, -1, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 4, 0, -1, 0, 0, 0, 0, 0, 0]]
def M5_4 : Mat := [[16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0],
    [0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2],
    [0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 8, 0, -4, 0, 0, -1, 0, 0, 0, 0],
    [0, 0, 0, 0, 8, 0, -4, 0, 0, -1, 0, 0, 0],
    [0, 0, 0, -4, 0, -6, 0, 0, -9, 0, 0, 0, 0],
    [0, 0, 0, 0, -4, 0, -6, 0, 0, -9, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, -6, 0, 0, -8, 1, 0],
    [0, 0, 0, -1, 0, -9, 0, 0, -10, 0, 0, 0, 0],
    [0, 0, 0, 0, -1, 0, -9, 0, 0, -10, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, -8, 0, 0, -10, 0, 0],
    [2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -8, 0],
    [0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -8]]
def M5_5 : Mat := [[0, 0, 0, -15, 0, -35, 0, 0, -38, 0, 0, 0, 0],
    [0, 0, 0, 0, -15, 0, -35, 0, 0, -38, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, -30, 0, 0, -34, 3, 0],
    [15, 0, 0, 0, 0, 0, 0, 5, 0, 0, 1, -13, 0],
    [0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -13],
    [35, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 16, 0],
    [0, 35, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15],
    [0, 0, 30, -5, 0, 0, 0, 0, -2, 0, 0, 0, -1],
    [38, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 5, 0],
    [0, 38, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5],
    [0, 0, 34, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, -3, 13, 0, -16, 0, 0, -5, 0, 0, 0, 0],
    [0, 0, 0, 0, 13, 0, -15, 1, 0, -5, 0, 0, 0]]
def M5_6 : Mat := [[176, 0, 0, 0, 0, 0, 0, 12, 0, 0, 6, 64, 0],
    [0, 176, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 60],
    [0, 0, 128, -24, 0, -6, 0, 0, -9, 0, 0, 0, -4],
    [0, 0, -24, -4, 0, -71, 0, 0, -46, 0, 0, 0, 0],
    [0, 0, 0, 0, -4, 0, -65, 6, 0, -45, 1, 0, 0],
    [0, 0, -6, -71, 0, -70, 0, 0, -92, 0, 0, 0, -2],
    [0, 0, 0, 0, -65, 0, -70, 0, 0, -88, 1, 1, 0],
    [12, 0, 0, 0, 6, 0, 0, -60, 0, 3, -61, 27, 0],
    [0, 0, -9, -46, 0, -92, 0, 0, -86, 0, 0, 0, 0],
    [0, 0, 0, 0, -45, 0, -88, 3, 0, -86, 0, 0, 0],
    [6, 0, 0, 0, 1, 0, 1, -61, 0, 0, -68, 9, 0],
    [64, 0, 0, 0, 0, 0, 1, 27, 0, 0, 9, -16, 0],
    [0, 60, -4, 0, 0, -2, 0, 0, 0, 0, 0, 0, -16]]
def M5_7 : Mat := [[0, 0, -105, -385, 0, -427, 0, 0, -479, 0, 0, 0, -10],
    [0, 0, 0, 0, -350, 0, -399, 21, 0, -455, 8, 5, 0],
    [105, 0, 0, 0, 35, 0, 7, -231, 0, 16, -242, 137, 0],
    [385, 0, 0, 0, 0, 0, 7, 140, 0, 1, 86, 98, 0],
    [0, 350, -35, 0, 0, -14, 0, 0, -2, 0, 0, 0, 93],
    [427, 0, 0, 0, 14, 0, 0, 28, 0, 9, 44, 257, 0],
    [0, 399, -7, -7, 0, 0, 0, 0, -6, 0, 0, 0, 210],
    [0, -21, 231, -140, 0, -28, 0, 0, -82, 0, 0, 0, -42],
    [479, 0, 0, 0, 2, 0, 6, 82, 0, 0, 42, 189, 0],
    [0, 455, -16, -1, 0, -9, 0, 0, 0, 0, 0, 0, 175],
    [0, -8, 242, -86, 0, -44, 0, 0, -42, 0, 0, 0, -14],
    [0, -5, -137, -98, 0, -257, 0, 0, -189, 0, 0, 0, 0],
    [10, 0, 0, 0, -93, 0, -210, 42, 0, -175, 14, 0, 0]]
def M5_8 : Mat := [[2792, 0, 0, 0, 96, 0, 48, 572, 0, 60, 522, 1560, 0],
    [0, 2408, -192, -48, 0, -72, 0, 0, -45, 0, 0, 0, 1268],
    [0, -192, 736, -888, 0, -380, 0, 0, -619, 0, 0, 0, -254],
    [0, -48, -888, -966, 0, -1230, 0, 0, -1240, 0, 0, 0, -16],
    [96, 0, 0, 0, -886, 0, -938, 252, 0, -1070, 145, 12, 0],
    [0, -72, -380, -1230, 0, -910, 0, 0, -1304, 0, 0, 0, -122],
    [48, 0, 0, 0, -938, 0, -798, 56, 0, -1049, 65, 65, 0],
    [572, 0, 0, 0, 252, 0, 56, -406, 0, 170, -347, 658, 0],
    [0, -45, -619, -1240, 0, -1304, 0, 0, -1420, 0, 0, 0, -40],
    [60, 0, 0, 0, -1070, 0, -1049, 170, 0, -1260, 80, 20, 0],
    [522, 0, 0, 0, 145, 0, 65, -347, 0, 80, -400, 468, 0],
    [1560, 0, 0, 0, 12, 0, 65, 658, 0, 20, 468, 574, 0],
    [0, 1268, -254, -16, 0, -122, 0, 0, -40, 0, 0, 0, 536]]
def M5_9 : Mat := [[0, -945, -5229, -8820, 0, -7308, 0, 0, -9562, 0, 0, 0, -880],
    [945, 0, 0, 0, -6426, 0, -5073, 1314, 0, -6950, 1049, 482, 0],
    [5229, 0, 0, 0, 1827, 0, 741, -537, 0, 1375, -342, 4447, 0],
    [8820, 0, 0, 0, 252, 0, 453, 3600, 0, 314, 3263, 4368, 0],
    [0, 6426, -1827, -252, 0, -834, 0, 0, -508, 0, 0, 0, 3732],
    [7308, 0, 0, 0, 834, 0, 288, 1512, 0, 679, 1924, 4939, 0],
    [0, 5073, -741, -453, 0, -288, 0, 0, -478, 0, 0, 0, 3068],
    [0, -1314, 537, -3600, 0, -1512, 0, 0, -2976, 0, 0, 0, -1456],
    [9562, 0, 0, 0, 508, 0, 478, 2976, 0, 405, 2709, 5322, 0],
    [0, 6950, -1375, -314, 0, -679, 0, 0, -405, 0, 0, 0, 4074],
    [0, -1049, 342, -3263, 0, -1924, 0, 0, -2709, 0, 0, 0, -987],
    [0, -482, -4447, -4368, 0, -4939, 0, 0, -5322, 0, 0, 0, -126],
    [880, 0, 0, 0, -3732, 0, -3068, 1456, 0, -4074, 987, 126, 0]]
theorem P5_eq : Pm 5 = M5_0 := by decide +kernel
theorem s5_0 : comm H5 M5_0 = M5_1 := by decide +kernel
theorem s5_1 : comm H5 M5_1 = M5_2 := by decide +kernel
theorem s5_2 : comm H5 M5_2 = M5_3 := by decide +kernel
theorem s5_3 : comm H5 M5_3 = M5_4 := by decide +kernel
theorem s5_4 : comm H5 M5_4 = M5_5 := by decide +kernel
theorem s5_5 : comm H5 M5_5 = M5_6 := by decide +kernel
theorem s5_6 : comm H5 M5_6 = M5_7 := by decide +kernel
theorem s5_7 : comm H5 M5_7 = M5_8 := by decide +kernel
theorem s5_8 : comm H5 M5_8 = M5_9 := by decide +kernel
theorem a5_0 : adPow H5 M5_0 0 = M5_0 := rfl
theorem a5_1 : adPow H5 M5_0 1 = M5_1 := by
  show comm H5 (adPow H5 M5_0 0) = _
  rw [a5_0]; exact s5_0
theorem a5_2 : adPow H5 M5_0 2 = M5_2 := by
  show comm H5 (adPow H5 M5_0 1) = _
  rw [a5_1]; exact s5_1
theorem a5_3 : adPow H5 M5_0 3 = M5_3 := by
  show comm H5 (adPow H5 M5_0 2) = _
  rw [a5_2]; exact s5_2
theorem a5_4 : adPow H5 M5_0 4 = M5_4 := by
  show comm H5 (adPow H5 M5_0 3) = _
  rw [a5_3]; exact s5_3
theorem a5_5 : adPow H5 M5_0 5 = M5_5 := by
  show comm H5 (adPow H5 M5_0 4) = _
  rw [a5_4]; exact s5_4
theorem a5_6 : adPow H5 M5_0 6 = M5_6 := by
  show comm H5 (adPow H5 M5_0 5) = _
  rw [a5_5]; exact s5_5
theorem a5_7 : adPow H5 M5_0 7 = M5_7 := by
  show comm H5 (adPow H5 M5_0 6) = _
  rw [a5_6]; exact s5_6
theorem a5_8 : adPow H5 M5_0 8 = M5_8 := by
  show comm H5 (adPow H5 M5_0 7) = _
  rw [a5_7]; exact s5_7
theorem a5_9 : adPow H5 M5_0 9 = M5_9 := by
  show comm H5 (adPow H5 M5_0 8) = _
  rw [a5_8]; exact s5_8
/-- **5 links.** `(ad_H^k P)[a,b] = 0` for `k < 9` and `= −9!!` at `k = 9`. -/
theorem pxp_5 : (states 5).length = 13 ∧ (states 5).take 2 = [0, 1] ∧
    (∀ k, k < 9 → entry (adPow (Hm 5) (Pm 5) k) 0 1 = 0) ∧
    entry (adPow (Hm 5) (Pm 5) 9) 0 1 = -(dfact 9 : Int) := by
  rw [H5_eq, P5_eq]
  refine ⟨by decide +kernel, by decide +kernel, ?_, by rw [a5_9]; decide +kernel⟩
  intro k hk
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by omega
  rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [a5_0]; decide +kernel
  · rw [a5_1]; decide +kernel
  · rw [a5_2]; decide +kernel
  · rw [a5_3]; decide +kernel
  · rw [a5_4]; decide +kernel
  · rw [a5_5]; decide +kernel
  · rw [a5_6]; decide +kernel
  · rw [a5_7]; decide +kernel
  · rw [a5_8]; decide +kernel

/-! ## 7. Which depths and labels realize the chain (general construction) -/

def xs (a b n i : Nat) : Nat := a ^ i * b ^ (n - i)
def ys (a b n j : Nat) : Nat := a ^ (j + 1) * b ^ (n - 1 - j)

/-- Depth `x` admits label `y` under `ρ = p/q`: `x ≤ y ≤ ρ x`. -/
def AdmR (p q x y : Nat) : Prop := x ≤ y ∧ q * y ≤ p * x
instance (p q x y : Nat) : Decidable (AdmR p q x y) := inferInstanceAs (Decidable (_ ∧ _))

theorem pw_iff {a b p q : Nat} (hb : 0 < b) (hab : b < a) (h2 : q * a ^ 2 ≤ p * b ^ 2)
    (h3 : p * b ^ 3 < q * a ^ 3) (e : Nat) : q * a ^ e ≤ p * b ^ e ↔ e ≤ 2 := by
  match e with
  | 0 =>
    simp only [Nat.pow_zero, Nat.mul_one]
    refine ⟨fun _ => by omega, fun _ => ?_⟩
    apply Nat.le_of_not_lt
    intro hlt
    have h1 : p * b ^ 2 < q * b ^ 2 := Nat.mul_lt_mul_of_pos_right hlt (Nat.pow_pos hb)
    have h4 : q * b ^ 2 ≤ q * a ^ 2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_of_lt hab) 2)
    exact absurd h2 (Nat.not_le_of_lt (Nat.lt_of_lt_of_le h1 h4))
  | 1 =>
    simp only [Nat.pow_one]
    refine ⟨fun _ => by omega, fun _ => ?_⟩
    apply Nat.le_of_not_lt
    intro hlt
    have e1 : p * b * b < q * a * b := Nat.mul_lt_mul_of_pos_right hlt hb
    have e2 : q * a * b ≤ q * a * a := Nat.mul_le_mul_left _ (Nat.le_of_lt hab)
    have e3 : p * b ^ 2 = p * b * b := by rw [Nat.pow_two, Nat.mul_assoc]
    have e4 : q * a ^ 2 = q * a * a := by rw [Nat.pow_two, Nat.mul_assoc]
    rw [e3, e4] at h2
    exact absurd h2 (Nat.not_le_of_lt (Nat.lt_of_lt_of_le e1 e2))
  | 2 => exact ⟨fun _ => by omega, fun _ => h2⟩
  | f + 3 =>
    refine ⟨fun h => ?_, fun h => by omega⟩
    exfalso
    have e1 : p * b ^ (f + 3) = p * b ^ 3 * b ^ f := by
      rw [Nat.pow_add, Nat.mul_comm (b ^ f), Nat.mul_assoc]
    have e2 : q * a ^ (f + 3) = q * a ^ 3 * a ^ f := by
      rw [Nat.pow_add, Nat.mul_comm (a ^ f), Nat.mul_assoc]
    have l1 : p * b ^ 3 * b ^ f < q * a ^ 3 * b ^ f := Nat.mul_lt_mul_of_pos_right h3 (Nat.pow_pos hb)
    have l2 : q * a ^ 3 * b ^ f ≤ q * a ^ 3 * a ^ f :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_of_lt hab) f)
    rw [e1, e2] at h
    exact absurd h (Nat.not_le_of_lt (Nat.lt_of_lt_of_le l1 l2))

theorem cancel3 (p q A B C D : Nat) (hA : 0 < A) (hC : 0 < C) :
    q * (A * B * C) ≤ p * (A * (D * C)) ↔ q * B ≤ p * D := by
  have e1 : q * (A * B * C) = (A * C) * (q * B) := by ac_rfl
  have e2 : p * (A * (D * C)) = (A * C) * (p * D) := by ac_rfl
  rw [e1, e2]
  exact Nat.mul_le_mul_left_iff (Nat.mul_pos hA hC)

/-- **Construction (general).** Step `s = a/b > 1`, aspect bound `ρ = p/q` with `s² ≤ ρ < s³`.
Depths `x_i = a^i b^(n−i)`, labels `y_j = x_(j+1)`. Then depth `x_i` admits label `y_j` iff
`|i − j| ≤ 1`. -/
theorem construction (a b p q n : Nat) (hb : 0 < b) (hab : b < a) (h2 : q * a ^ 2 ≤ p * b ^ 2)
    (h3 : p * b ^ 3 < q * a ^ 3) (i j : Nat) (hi : i < n) (hj : j < n) :
    AdmR p q (xs a b n i) (ys a b n j) ↔ (i ≤ j + 1 ∧ j ≤ i + 1) := by
  have ha : 0 < a := Nat.lt_trans hb hab
  by_cases hji : j + 1 < i
  · obtain ⟨d, hd⟩ : ∃ d, i = j + 1 + (d + 1) := ⟨i - (j + 2), by omega⟩
    have hn : n - 1 - j = (d + 1) + (n - i) := by omega
    unfold AdmR xs ys
    rw [hn]
    generalize n - i = r
    rw [hd, Nat.pow_add a (j + 1) (d + 1), Nat.pow_add b (d + 1) r]
    have lt : a ^ (j + 1) * (b ^ (d + 1) * b ^ r) < a ^ (j + 1) * a ^ (d + 1) * b ^ r := by
      rw [Nat.mul_assoc (a ^ (j + 1))]
      exact Nat.mul_lt_mul_of_pos_left
        (Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left hab (by omega)) (Nat.pow_pos hb))
        (Nat.pow_pos ha)
    constructor
    · intro h
      exact absurd h.1 (Nat.not_le_of_lt lt)
    · intro h
      exact absurd h.1 (by omega)
  · obtain ⟨e, he⟩ : ∃ e, j + 1 = i + e := ⟨j + 1 - i, by omega⟩
    have hn : n - i = e + (n - 1 - j) := by omega
    unfold AdmR xs ys
    rw [hn, he]
    generalize n - 1 - j = r
    rw [Nat.pow_add b e r, Nat.pow_add a i e]
    rw [cancel3 p q _ _ _ _ (Nat.pow_pos ha) (Nat.pow_pos hb), pw_iff hb hab h2 h3 e]
    have le : a ^ i * (b ^ e * b ^ r) ≤ a ^ i * a ^ e * b ^ r := by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_of_lt hab) e))
    constructor
    · intro h
      obtain ⟨_, he2⟩ := h
      exact ⟨by omega, by omega⟩
    · intro h
      obtain ⟨_, hj2⟩ := h
      exact ⟨le, by omega⟩

/-- Instance: ρ = 2, `s = 4/3`, 6 sites. -/
theorem inst_values :
    (List.range 6).map (xs 4 3 6) = [729, 972, 1296, 1728, 2304, 3072] ∧
    (List.range 6).map (ys 4 3 6) = [972, 1296, 1728, 2304, 3072, 4096] := by decide

theorem inst_construction : ∀ i j : Fin 6,
    AdmR 2 1 (xs 4 3 6 i.val) (ys 4 3 6 j.val) ↔ Adm i j := fun i j =>
  construction 4 3 2 1 6 (by decide) (by decide) (by decide) (by decide) i.val j.val i.isLt j.isLt

theorem inst_construction_ranks :
    (List.finRange 6).map (fun i => ((List.finRange 6).filter
      (fun j => decide (AdmR 2 1 (xs 4 3 6 i.val) (ys 4 3 6 j.val)))).map Fin.val) =
      [[0, 1], [0, 1, 2], [1, 2, 3], [2, 3, 4], [3, 4, 5], [4, 5]] := by
  decide +kernel


/-! ## 8. Label exchanges are mask bit flips (general), and `Hm` is the label adjacency -/

/-- `c'` is `c` with the labels at two sites `i < j` exchanged, and the result is legal. -/
def OneExchange (c c' : Fin L → Fin L) : Prop :=
  ∃ i j : Fin L, i.val < j.val ∧ Legal (exch c i j) ∧ c' = exch c i j

/-- `E'` is `E` with exactly one bit flipped. -/
def OneBit (E E' : Nat → Bool) : Prop := ∃ i, ∀ k, E' k = if k = i then !(E k) else E k

/-- **General (every `L`).** Two legal configurations differ by one legal label exchange iff their
pair sets differ in exactly one bit. From `exchange_iff`, `exchange_toggles` and the bijection. -/
theorem one_exchange_iff_one_bit {c c' : Fin L → Fin L} (hc : Legal c) (hc' : Legal c') :
    OneExchange c c' ↔ OneBit (fc c) (fc c') := by
  constructor
  · rintro ⟨i, j, hij, hl, rfl⟩
    have h := (exchange_iff hc i j hij).mp hl
    refine ⟨i.val, fun k => ?_⟩
    rw [exchange_toggles hc i j h.1 hl]
  · rintro ⟨i, hi⟩
    have vc := fc_valid hc
    have vc' := fc_valid hc'
    have o1 : fc c (i + 1) = fc c' (i + 1) := by rw [hi (i + 1), if_neg (by omega)]
    have o0 : 0 < i → fc c (i - 1) = fc c' (i - 1) := fun _ => by
      rw [hi (i - 1), if_neg (by omega)]
    have nbr : ∀ E : Nat → Bool, ValidE L E → E i = true →
        (i = 0 ∨ E (i - 1) = false) ∧ E (i + 1) = false := by
      intro E hE h
      refine ⟨?_, ?_⟩
      · by_cases hz : i = 0
        · exact Or.inl hz
        · right
          obtain ⟨m, hm⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
          have hm' : i - 1 = m := by omega
          rw [hm']
          cases h2 : E m with
          | false => rfl
          | true => exact absurd ⟨h2, by rw [← hm]; exact h⟩ (hE.2 m)
      · cases h2 : E (i + 1) with
        | false => rfl
        | true => exact absurd ⟨h, h2⟩ (hE.2 i)
    have key : i + 1 < L ∧ (i = 0 ∨ fc c (i - 1) = false) ∧ fc c (i + 1) = false := by
      cases h : fc c i with
      | true => exact ⟨vc.1 i h, nbr _ vc h⟩
      | false =>
        have e := hi i
        rw [if_pos rfl, h] at e
        have e' : fc c' i = true := e
        obtain ⟨n1, n2⟩ := nbr _ vc' e'
        refine ⟨vc'.1 i e', ?_, by rw [o1]; exact n2⟩
        rcases n1 with n1 | n1
        · exact Or.inl n1
        · by_cases hz : i = 0
          · exact Or.inl hz
          · right
            rw [o0 (by omega)]
            exact n1
    let I : Fin L := ⟨i, by omega⟩
    let J : Fin L := ⟨i + 1, key.1⟩
    have hl : Legal (exch c I J) :=
      (exchange_iff hc I J (show i < i + 1 by omega)).mpr ⟨rfl, key.2.1, key.2.2⟩
    refine ⟨I, J, show i < i + 1 by omega, hl, ?_⟩
    have e : fc c' = fc (exch c I J) := by
      rw [exchange_toggles hc I J rfl hl]
      funext k
      exact hi k
    calc c' = tc L (fc c') := (tc_fc hc').symm
      _ = tc L (fc (exch c I J)) := by rw [e]
      _ = exch c I J := tc_fc hl

/-- Mask of a bit tuple (head = bit 0, i.e. link `t` = bit `t`, as in `states`). -/
def maskT (t : List Bool) : Nat := t.foldr (fun b acc => (if b then 1 else 0) + 2 * acc) 0

def oneBitT (t t' : List Bool) : Bool :=
  (List.range 5).any (fun i => (List.range 5).all (fun k =>
    t'.getD k false == (if k = i then !(t.getD k false) else t.getD k false)))

theorem tuple_getD (E : Nat → Bool) : ∀ k, k < 5 → (tupleOf E).getD k false = E k
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | _ + 5, h => absurd h (by omega)

theorem onebit_iff_T {E E' : Nat → Bool} (hE : ValidE 6 E) (hE' : ValidE 6 E') :
    OneBit E E' ↔ oneBitT (tupleOf E) (tupleOf E') = true := by
  have z := ((valid6_iff E).mp hE).1
  have z' := ((valid6_iff E').mp hE').1
  unfold oneBitT
  rw [List.any_eq_true]
  constructor
  · rintro ⟨i, hi⟩
    have hi5 : i < 5 := by
      apply Nat.lt_of_not_le
      intro h5
      have e := hi i
      rw [if_pos rfl, z i h5, z' i h5] at e
      exact absurd e (by decide)
    refine ⟨i, List.mem_range.mpr hi5, List.all_eq_true.mpr fun k hk => ?_⟩
    have hk5 := List.mem_range.mp hk
    rw [tuple_getD E k hk5, tuple_getD E' k hk5, hi k]
    exact beq_iff_eq.mpr rfl
  · rintro ⟨i, hi, hall⟩
    have hi5 := List.mem_range.mp hi
    refine ⟨i, fun k => ?_⟩
    by_cases hk5 : k < 5
    · have e := List.all_eq_true.mp hall k (List.mem_range.mpr hk5)
      rw [tuple_getD E k hk5, tuple_getD E' k hk5] at e
      exact beq_iff_eq.mp e
    · rw [if_neg (by omega), z k (by omega), z' k (by omega)]

/-- Kernel table over the 13 × 13 pairs of pair-set tuples. -/
theorem flip_table :
    good.all (fun t => good.all (fun t' => single1 (maskT t ^^^ maskT t') == oneBitT t t')) = true := by
  decide +kernel

/-- The tuples of the 13 configurations, as masks, are exactly `states 5`, in the same order. -/
theorem good_masks : good.map maskT = states 5 := by decide +kernel

theorem inst_mask_mem {c : Fin 6 → Fin 6} (h : InstLegal c) : maskT (tupleOf (fc c)) ∈ states 5 := by
  rw [← good_masks]
  exact List.mem_map.mpr ⟨_, tuple_mem (fc_valid ((inst_iff c).mp h)), rfl⟩

/-- **Instance (depths 2,3,4,5,8,9, labels 3,4,5,8,9,11, ρ = 2; 5 links).** For legal label
configurations `c, c'`, one legal label exchange takes `c` to `c'` iff their masks differ in exactly
one bit, i.e. iff `Hm 5` has entry 1 at (mask c, mask c').

Hence `Hm 5` *is* the adjacency matrix of legal label exchanges on the 13 legal configurations,
indexed through the bijection `fc`/`tc` (`good_masks`, `inst_mask_mem`), and `pxp_5` is the entry
of the label-model end response: `a` = mask 0 = the identity labelling, `b` = mask 1 = the labelling
with the labels of the two shallowest sites exchanged, `P` = "labels at the two deepest sites not
exchanged". -/
theorem inst_adjacency {c c' : Fin 6 → Fin 6} (h : InstLegal c) (h' : InstLegal c') :
    OneExchange c c' ↔ single1 (maskT (tupleOf (fc c)) ^^^ maskT (tupleOf (fc c'))) = true := by
  have hc := (inst_iff c).mp h
  have hc' := (inst_iff c').mp h'
  rw [one_exchange_iff_one_bit hc hc', onebit_iff_T (fc_valid hc) (fc_valid hc')]
  have e := List.all_eq_true.mp (List.all_eq_true.mp flip_table _ (tuple_mem (fc_valid hc))) _
    (tuple_mem (fc_valid hc'))
  rw [beq_iff_eq.mp e]

/-! ## 9. All-`L` even-order parity vanishing and higher-order end-response formulas (PR #3 delta) -/

namespace EndResponse

abbrev Cfg := List Bool

/-- All lists of `L` bits with no two neighbours both `true`. -/
def cfgs : Nat → List Cfg
  | 0 => [[]]
  | 1 => [[false], [true]]
  | n + 2 => (cfgs (n + 1)).map (false :: ·) ++ (cfgs n).map (fun t => true :: false :: t)

/-- No two neighbours are both `true`. -/
def ok : Cfg → Bool
  | x :: y :: t => !(x && y) && ok (y :: t)
  | _ => true

def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib n + fib (n + 1)

theorem cfgs_length : ∀ L, (cfgs L).length = fib (L + 2)
  | 0 => rfl
  | 1 => rfl
  | L + 2 => by
      have h1 := cfgs_length (L + 1)
      have h0 := cfgs_length L
      simp only [cfgs, List.length_append, List.length_map, h1, h0]
      show fib (L + 1 + 2) + fib (L + 2) = fib (L + 2 + 2)
      simp only [fib]
      omega

theorem ok_tail : ∀ (x : Bool) (t : Cfg), ok (x :: t) = true → ok t = true
  | _, [], _ => rfl
  | _, _ :: _, h => by
      simp only [ok, Bool.and_eq_true] at h
      exact h.2

theorem ok_false_cons : ∀ t : Cfg, ok t = true → ok (false :: t) = true
  | [], _ => rfl
  | _ :: _, h => by simp [ok, h]

theorem mem_cfgs : ∀ (L : Nat) (c : Cfg), c ∈ cfgs L ↔ (c.length = L ∧ ok c = true)
  | 0, c => by
      cases c <;> simp [cfgs, ok]
  | 1, c => by
      match c with
      | [] => simp [cfgs]
      | [x] => cases x <;> simp [cfgs, ok]
      | _ :: _ :: _ => simp [cfgs]
  | L + 2, c => by
      have ih1 := mem_cfgs (L + 1)
      have ih0 := mem_cfgs L
      simp only [cfgs, List.mem_append, List.mem_map]
      constructor
      · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
        · have := (ih1 t).1 ht
          exact ⟨by simp [this.1], ok_false_cons t this.2⟩
        · have := (ih0 t).1 ht
          exact ⟨by simp [this.1], by simp [ok, ok_false_cons t this.2]⟩
      · rintro ⟨hl, hok⟩
        match c, hl, hok with
        | [], hl, _ => simp at hl
        | [_], hl, _ => simp at hl
        | false :: y :: t, hl, hok =>
            left
            refine ⟨y :: t, (ih1 _).2 ⟨by simp at hl ⊢; omega, ok_tail _ _ hok⟩, rfl⟩
        | true :: true :: _, _, hok => simp [ok] at hok
        | true :: false :: t, hl, hok =>
            right
            refine ⟨t, (ih0 _).2 ⟨by simp at hl ⊢; omega, ?_⟩, rfl⟩
            exact ok_tail _ _ (ok_tail _ _ hok)

/-- The label list of a chain: bit `j` set means sites `j` and `j + 1` are exchanged. -/
def dec : Nat → Cfg → List Nat
  | k, [] => [k]
  | k, false :: t => k :: dec (k + 1) t
  | k, [true] => [k + 1, k]
  | k, true :: _ :: t => (k + 1) :: k :: dec (k + 2) t

/-- The number of `true` bits. -/
def pop : Cfg → Nat
  | [] => 0
  | x :: t => (if x then 1 else 0) + pop t

/-- The number of places where two chains of the same length differ (`≥ 2` if lengths differ). -/
def diff : Cfg → Cfg → Nat
  | [], [] => 0
  | x :: xs, y :: ys => (if x = y then 0 else 1) + diff xs ys
  | _, _ => 2

/-- One step: the two chains differ in exactly one bit. -/
def adj (c d : Cfg) : Bool := diff c d == 1

theorem diff_parity : ∀ c d : Cfg, 2 ≤ diff c d ∨ (pop c + pop d + diff c d) % 2 = 0
  | [], [] => by simp [diff, pop]
  | [], _ :: _ => by simp [diff]
  | _ :: _, [] => by simp [diff]
  | x :: xs, y :: ys => by
      rcases diff_parity xs ys with h | h
      · left
        simp only [diff]
        omega
      · right
        cases x <;> cases y <;> simp [diff, pop] <;> omega

theorem adj_parity {c d : Cfg} (h : adj c d = true) : pop d % 2 = (pop c + 1) % 2 := by
  have h1 : diff c d = 1 := by simpa [adj] using h
  rcases diff_parity c d with h2 | h2 <;> omega

abbrev St := List (Cfg × Int)

def init (L : Nat) (a : Cfg) : St := (cfgs L).map fun c => (c, if c = a then 1 else 0)

def step (L : Nat) (s : St) : St :=
  (cfgs L).map fun d => (d, (s.map fun x => if adj x.1 d then x.2 else 0).sum)

def walks (L : Nat) (a : Cfg) : Nat → St
  | 0 => init L a
  | r + 1 => step L (walks L a r)

def recv (c : Cfg) : Bool := c.getLast? != some true

def pair (A B : St) : Int :=
  (List.zipWith (fun x y => if recv x.1 then x.2 * y.2 else 0) A B).sum

def pascal : Nat → List Int
  | 0 => [1]
  | n + 1 => List.zipWith (· + ·) (0 :: pascal n) (pascal n ++ [0])

def a (L : Nat) : Cfg := List.replicate L false
def b (L : Nat) : Cfg := true :: List.replicate (L - 1) false

/-- The binomial form of `⟨a| ad_H^k (P) |b⟩`. -/
def entry (L k : Nat) : Int :=
  ((List.range (k + 1)).map fun r =>
    (if (k - r) % 2 = 0 then 1 else -1) * (pascal k).getD r 0
      * pair (walks L (a L) r) (walks L (b L) (k - r))).sum

theorem sum_eq_zero : ∀ l : List Int, (∀ x ∈ l, x = 0) → l.sum = 0
  | [], _ => rfl
  | x :: l, h => by
      rw [List.sum_cons, h x (by simp), sum_eq_zero l (fun y hy => h y (by simp [hy]))]
      rfl

theorem exists_ne_zero {l : List Int} (h : l.sum ≠ 0) : ∃ x ∈ l, x ≠ 0 :=
  Classical.byContradiction fun hn =>
    h (sum_eq_zero l fun x hx => Classical.byContradiction fun hx0 => hn ⟨x, hx, hx0⟩)

def Par (p : Nat) (s : St) : Prop := ∀ x ∈ s, x.2 ≠ 0 → pop x.1 % 2 = p % 2

theorem par_init (L : Nat) (a : Cfg) : Par (pop a) (init L a) := by
  intro x hx hne
  obtain ⟨c, _, rfl⟩ := List.mem_map.1 hx
  by_cases hc : c = a
  · simp [hc]
  · simp [hc] at hne

theorem par_step {L p : Nat} {s : St} (h : Par p s) : Par (p + 1) (step L s) := by
  intro x hx hne
  obtain ⟨d, _, rfl⟩ := List.mem_map.1 hx
  obtain ⟨v, hv, hv0⟩ := exists_ne_zero hne
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hv
  by_cases hadj : adj y.1 d = true
  · simp only [hadj, ↓reduceIte] at hv0
    have h1 := h y hy hv0
    have h2 := adj_parity hadj
    show pop d % 2 = (p + 1) % 2
    omega
  · simp [hadj] at hv0

theorem par_walks (L : Nat) (a : Cfg) : ∀ r, Par (pop a + r) (walks L a r)
  | 0 => par_init L a
  | r + 1 => par_step (par_walks L a r)

theorem walks_form (L : Nat) (a : Cfg) :
    ∀ r, ∃ w : Cfg → Int, walks L a r = (cfgs L).map fun c => (c, w c)
  | 0 => ⟨_, rfl⟩
  | _ + 1 => ⟨_, rfl⟩

theorem zipWith_map_same {α β γ δ : Type} (f : β → γ → δ) (g : α → β) (h : α → γ) :
    ∀ l : List α, List.zipWith f (l.map g) (l.map h) = l.map fun c => f (g c) (h c)
  | [] => rfl
  | _ :: l => by simp [zipWith_map_same f g h l]

theorem pair_zero {L p q : Nat} {A B : St} (hA : Par p A) (hB : Par q B) (hpq : (p + q) % 2 = 1)
    (fA : ∃ w : Cfg → Int, A = (cfgs L).map fun c => (c, w c))
    (fB : ∃ w : Cfg → Int, B = (cfgs L).map fun c => (c, w c)) : pair A B = 0 := by
  obtain ⟨wA, rfl⟩ := fA
  obtain ⟨wB, rfl⟩ := fB
  unfold pair
  rw [zipWith_map_same]
  apply sum_eq_zero
  intro v hv
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hv
  by_cases h1 : wA c = 0
  · simp [h1]
  · by_cases h2 : wB c = 0
    · simp [h2]
    · have e1 := hA (c, wA c) (List.mem_map.2 ⟨c, hc, rfl⟩) h1
      have e2 := hB (c, wB c) (List.mem_map.2 ⟨c, hc, rfl⟩) h2
      simp only at e1 e2
      omega

theorem pop_replicate : ∀ n, pop (List.replicate n false) = 0
  | 0 => rfl
  | n + 1 => by simp [List.replicate_succ, pop, pop_replicate n]

theorem pop_a (L : Nat) : pop (a L) = 0 := pop_replicate L
theorem pop_b (L : Nat) : pop (b L) = 1 := by simp [b, pop, pop_replicate]

/-- **Parity lemma, every `L`:** `a` and `b` differ by one step, so every even order vanishes. -/
theorem even_orders_vanish (L k : Nat) (hk : k % 2 = 0) : entry L k = 0 := by
  unfold entry
  apply sum_eq_zero
  intro v hv
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hv
  have hr' : r < k + 1 := List.mem_range.1 hr
  have hz : pair (walks L (a L) r) (walks L (b L) (k - r)) = 0 :=
    pair_zero (par_walks L (a L) r) (par_walks L (b L) (k - r))
      (by rw [pop_a, pop_b]; omega) (walks_form L (a L) r) (walks_form L (b L) (k - r))
  rw [hz]
  exact Int.mul_zero _

def dfact : Nat → Int
  | 0 => 1
  | 1 => 1
  | n + 2 => ((n + 2 : Nat) : Int) * dfact n

theorem below_first_order :
    ∀ L ∈ [1, 2, 3, 4, 5, 6, 7], ∀ k ∈ List.range (2 * L - 1), entry L k = 0 := by
  decide +kernel

theorem first_order :
    ∀ L ∈ [1, 2, 3, 4, 5, 6, 7], entry L (2 * L - 1) = -dfact (2 * L - 1) := by
  decide +kernel

def secondVals : List Int := [-4, -30, -350, -4914, -78804, -1414842, -28102230]

theorem second_order_values :
    (List.range 7).map (fun i => entry (i + 1) (2 * i + 3)) = secondVals := by
  decide +kernel

def oddHarm : Nat → Int × Int
  | 0 => (0, 1)
  | m + 1 =>
      let s := oddHarm m
      (s.1 * (2 * (m : Int) + 1) + s.2, s.2 * (2 * (m : Int) + 1))

/-- Closed form at order `2L + 1` (`L = 1, …, 7`), denominators cleared:
`E = −(2L+1)!!/12 · (3L² + 2L + 11 − 3·Σ_{r=1}^{L−1} 1/(2r−1))`. -/
theorem second_order :
    ∀ L ∈ [1, 2, 3, 4, 5, 6, 7],
      12 * (oddHarm (L - 1)).2 * secondVals.getD (L - 1) 0
        = -dfact (2 * L + 1)
            * ((3 * (L : Int) * L + 2 * L + 11) * (oddHarm (L - 1)).2 - 3 * (oddHarm (L - 1)).1) := by
  decide +kernel

theorem third_order_values :
    (List.range 6).map (fun i => entry (i + 1) (2 * i + 5))
      = [-16, -252, -6615, -169290, -4516941, -125968440] := by
  decide +kernel

theorem fourth_order_values :
    (List.range 6).map (fun i => entry (i + 1) (2 * i + 7))
      = [-64, -2040, -120450, -5274984, -224695276, -9404409724] := by
  decide +kernel

def diffN : List Nat → List Nat → Nat
  | x :: xs, y :: ys => (if x = y then 0 else 1) + diffN xs ys
  | _, _ => 0

theorem exchange_is_flip :
    ∀ L ∈ List.range 8, ∀ c ∈ cfgs L, ∀ d ∈ cfgs L,
      adj c d = (diffN (dec 0 c) (dec 0 d) == 2) := by
  decide +kernel

abbrev Mat := List (List Int)

def Hm (L : Nat) : Mat := (cfgs L).map fun c => (cfgs L).map fun d => if adj c d then 1 else 0

def Pm (L : Nat) : Mat :=
  (cfgs L).map fun c => (cfgs L).map fun d => if c = d ∧ recv c = true then 1 else 0

def mmul (A B : Mat) : Mat :=
  A.map fun row =>
    (List.zip row B).foldl (fun acc x => List.zipWith (· + ·) acc (x.2.map (x.1 * ·)))
      (List.replicate A.length 0)

def comm (H X : Mat) : Mat :=
  List.zipWith (List.zipWith (· - ·)) (mmul H X) (mmul X H)

def adk (L : Nat) : Nat → Mat
  | 0 => Pm L
  | k + 1 => comm (Hm L) (adk L k)

def entryC (L k : Nat) : Int :=
  ((List.zip (cfgs L) ((adk L k).headD [])).map fun x => if x.1 = b L then x.2 else 0).sum

theorem a_is_first : ∀ L ∈ List.range 9, (cfgs L).head? = some (a L) := by decide +kernel

theorem entry_is_commutator :
    ∀ L ∈ [1, 2, 3, 4], ∀ k ∈ List.range (2 * L + 6), entryC L k = entry L k := by
  decide +kernel

end EndResponse

end ObeliskPairing.Chain.Chain

