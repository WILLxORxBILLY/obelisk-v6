import Mathlib

/-!
# Observation budgets: what a compatibility-only oracle costs, and what any yes/no oracle costs

A deterministic adaptive observer is a decision tree whose internal nodes ask a yes/no question
`q` about a hidden state `s` and whose leaves name a state (`Tree`, `Tree.run`). It identifies a
set `C` of candidates when it names every `s ∈ C` correctly (`Solves`). Its cost is its depth.

The observation models are kept explicit: an observation model is the answer map
`ans : Q → S → Bool`.

**Proved.**
* `card_le_two_pow`: **for every yes/no observation model, a tree identifying `C` has
  `|C| ≤ 2^depth`.** For `n`-bit states, `n` observations are necessary whatever is observed.
* `equality_card_le`: **under the compatibility-only model** (`ans q s = (q = s)`: "is the
  hidden state compatible with the probe `q`", with compatibility an equivalence whose classes are
  the states) **a tree identifying `C` has `|C| ≤ depth + 1`**: each "no" removes one candidate.
  `equality_lower`: on `n`-bit states, `2ⁿ − 1` observations are necessary.
* `equality_upper`: the probe-every-state-but-one tree reaches `2ⁿ − 1`; `coord_upper`: the
  coordinate model (`ans i s = s i`) identifies `n`-bit states with `n` observations. So the two
  models are separated exactly: `2ⁿ − 1` against `n`.
* `memory_lower`: **a memory sufficient for all future compatibility observations has at least
  `2ⁿ` states**: if `m s = m s'` forces `s` and `s'` to agree on every later probe, `m` is
  injective, so `n` bits are necessary; the identity memory (the signature itself) meets it.

**The rival.** `card_le_two_pow` holds for every observation model with yes/no answers, the
classical ones included (a valuation-parity readout, trial division by one prime per query, a
finite-state reader of the digits answering one bit per step). The coordinate model meets that
bound with equality, so a yes/no observation that returns one coordinate per query is optimal and
no model of this kind does better; a classical valuation algorithm with the same access to the
input also attains `n`. The separation `2ⁿ − 1` against `n` is between two observation models,
not between the geometry and classical arithmetic.
-/

namespace ObeliskV6.Analysis.Substrate.QueryBudget

/-- A deterministic adaptive observer: ask `q`, branch on the yes/no answer, name a state. -/
inductive Tree (Q S : Type) where
  | leaf : S → Tree Q S
  | node : Q → Tree Q S → Tree Q S → Tree Q S

namespace Tree

variable {Q S : Type}

/-- The number of observations on the longest branch. -/
def depth : Tree Q S → ℕ
  | leaf _ => 0
  | node _ y n => max y.depth n.depth + 1

/-- Run the observer on the hidden state `s` under the observation model `ans`. -/
def run (ans : Q → S → Bool) : Tree Q S → S → S
  | leaf g, _ => g
  | node q y n, s => if ans q s then y.run ans s else n.run ans s

end Tree

open Tree

/-- The observer names every candidate in `C` correctly. -/
def Solves {Q S : Type} (ans : Q → S → Bool) (t : Tree Q S) (C : Finset S) : Prop :=
  ∀ s ∈ C, t.run ans s = s

/-- **Any yes/no observation model: `|C| ≤ 2^depth`.** -/
theorem card_le_two_pow {Q S : Type} [DecidableEq S] (ans : Q → S → Bool) :
    ∀ (t : Tree Q S) (C : Finset S), Solves ans t C → C.card ≤ 2 ^ t.depth
  | .leaf g, C, h => by
    have : C ⊆ {g} := fun s hs => by
      have := h s hs; simp only [Tree.run] at this; simp [← this]
    simpa [Tree.depth] using Finset.card_le_card this
  | .node q y n, C, h => by
    have hy := card_le_two_pow ans y (C.filter (fun s => ans q s = true)) (fun s hs => by
      rw [Finset.mem_filter] at hs
      have := h s hs.1; simp only [Tree.run, hs.2, ite_true] at this; exact this)
    have hn := card_le_two_pow ans n (C.filter (fun s => ¬ ans q s = true)) (fun s hs => by
      rw [Finset.mem_filter] at hs
      have := h s hs.1; simp only [Tree.run, hs.2] at this; exact this)
    have hsplit := Finset.card_filter_add_card_filter_not (s := C)
      (fun s => ans q s = true)
    have h1 : 2 ^ y.depth ≤ 2 ^ max y.depth n.depth :=
      Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
    have h2 : 2 ^ n.depth ≤ 2 ^ max y.depth n.depth :=
      Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
    simp only [Tree.depth, pow_succ]
    omega

/-- The compatibility-only observation model: is the hidden state the probe's class? -/
def equalityAns {S : Type} [DecidableEq S] (q s : S) : Bool := decide (q = s)

/-- **Compatibility-only model: `|C| ≤ depth + 1`.** -/
theorem equality_card_le {S : Type} [DecidableEq S] :
    ∀ (t : Tree S S) (C : Finset S), Solves equalityAns t C → C.card ≤ t.depth + 1
  | .leaf g, C, h => by
    have : C ⊆ {g} := fun s hs => by
      have := h s hs; simp only [Tree.run] at this; simp [← this]
    simpa [Tree.depth] using Finset.card_le_card this
  | .node q y n, C, h => by
    have hn := equality_card_le n (C.erase q) (fun s hs => by
      have hsq : s ≠ q := Finset.ne_of_mem_erase hs
      have := h s (Finset.mem_of_mem_erase hs)
      have hqs : ¬ (q = s) := fun e => hsq e.symm
      simpa [Tree.run, equalityAns, hqs] using this)
    have hc : C.card ≤ (C.erase q).card + 1 := by
      have := Finset.pred_card_le_card_erase (s := C) (a := q); omega
    simp only [Tree.depth]
    have := le_max_right y.depth n.depth
    omega

/-- **`2ⁿ − 1` observations are necessary under the compatibility-only model.** -/
theorem equality_lower (n : ℕ) (t : Tree (Fin n → Bool) (Fin n → Bool))
    (h : Solves equalityAns t Finset.univ) : 2 ^ n - 1 ≤ t.depth := by
  have := equality_card_le t _ h
  simp only [Finset.card_univ, Fintype.card_pi, Fintype.card_bool, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin] at this
  omega

/-- **`n` observations are necessary under every yes/no model.** -/
theorem any_lower {Q : Type} {n : ℕ} (ans : Q → (Fin n → Bool) → Bool) (t : Tree Q (Fin n → Bool))
    (h : Solves ans t Finset.univ) : n ≤ t.depth := by
  have := card_le_two_pow ans t _ h
  simp only [Finset.card_univ, Fintype.card_pi, Fintype.card_bool, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin] at this
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp this

/-! ## The two observers that meet the bounds -/

/-- Probe the listed states in turn; name `d` if none matches. -/
def listTree {S : Type} (d : S) : List S → Tree S S
  | [] => .leaf d
  | a :: l => .node a (.leaf a) (listTree d l)

theorem listTree_depth {S : Type} (d : S) (l : List S) : (listTree d l).depth = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [listTree, Tree.depth, ih, Tree.depth]

theorem listTree_solves {S : Type} [DecidableEq S] (d : S) (l : List S) :
    Solves equalityAns (listTree d l) (insert d l.toFinset) := by
  induction l with
  | nil => intro s hs; simp at hs; subst hs; rfl
  | cons a l ih =>
    intro s hs
    by_cases hsa : s = a
    · subst hsa; simp [listTree, Tree.run, equalityAns]
    · simp only [listTree, Tree.run, equalityAns, decide_eq_true_eq]
      rw [if_neg (Ne.symm hsa)]
      apply ih
      simp only [List.toFinset_cons, Finset.mem_insert] at hs ⊢
      rcases hs with h | h | h
      · exact Or.inl h
      · exact absurd h hsa
      · exact Or.inr h

/-- **`2ⁿ − 1` observations suffice under the compatibility-only model.** -/
theorem equality_upper (n : ℕ) :
    ∃ t : Tree (Fin n → Bool) (Fin n → Bool),
      Solves equalityAns t Finset.univ ∧ t.depth = 2 ^ n - 1 := by
  classical
  let d : Fin n → Bool := fun _ => false
  let l := ((Finset.univ : Finset (Fin n → Bool)).erase d).toList
  refine ⟨listTree d l, ?_, ?_⟩
  · intro s _
    apply listTree_solves
    by_cases hs : s = d
    · simp [hs]
    · simp [l, hs]
  · rw [listTree_depth]
    simp [l, Finset.length_toList, Finset.card_erase_of_mem, Fintype.card_pi]

/-- The coordinate observation model: the `i`-th bit of the hidden state. -/
def coordAns {n : ℕ} (i : Fin n) (s : Fin n → Bool) : Bool := s i

/-- Read coordinates `k, k+1, …` into the accumulator `acc`. -/
def coordTree (n : ℕ) : (k : ℕ) → (Fin n → Bool) → Tree (Fin n) (Fin n → Bool)
  | k, acc =>
    if hk : k < n then
      .node ⟨k, hk⟩ (coordTree n (k + 1) (Function.update acc ⟨k, hk⟩ true))
        (coordTree n (k + 1) (Function.update acc ⟨k, hk⟩ false))
    else .leaf acc
  termination_by k => n - k

theorem coordTree_depth (n : ℕ) : ∀ k acc, (coordTree n k acc).depth = n - k := by
  intro k
  induction h : n - k generalizing k with
  | zero =>
    intro acc; rw [coordTree]; rw [dif_neg (by omega)]; rfl
  | succ m ih =>
    intro acc; rw [coordTree, dif_pos (by omega)]
    simp only [Tree.depth, ih (k + 1) (by omega)]; omega

/-- The coordinate observer returns the hidden state when the accumulator already agrees with it
below `k`. -/
theorem coordTree_run (n : ℕ) (s : Fin n → Bool) :
    ∀ k (acc : Fin n → Bool), (∀ i : Fin n, i.val < k → acc i = s i) →
      (coordTree n k acc).run coordAns s = s := by
  intro k
  induction h : n - k generalizing k with
  | zero =>
    intro acc hacc; rw [coordTree, dif_neg (by omega)]
    funext i; exact hacc i (by omega)
  | succ m ih =>
    intro acc hacc; rw [coordTree, dif_pos (by omega)]
    simp only [Tree.run, coordAns]
    have key : ∀ b, s ⟨k, by omega⟩ = b →
        (coordTree n (k + 1) (Function.update acc ⟨k, by omega⟩ b)).run coordAns s = s := by
      intro b hb
      apply ih (k + 1) (by omega)
      intro i hi
      by_cases hik : i = ⟨k, by omega⟩
      · rw [hik]; simp [hb]
      · rw [Function.update_of_ne hik]
        apply hacc
        have : i.val ≠ k := fun e => hik (Fin.ext e)
        omega
    by_cases hsk : s ⟨k, by omega⟩ = true
    · simp only [hsk, ite_true]; exact key true hsk
    · have hf : s ⟨k, by omega⟩ = false := by simpa using hsk
      simp only [hf, Bool.false_eq_true, ite_false]; exact key false hf

/-- **`n` observations suffice under the coordinate model.** -/
theorem coord_upper (n : ℕ) :
    ∃ t : Tree (Fin n) (Fin n → Bool), Solves coordAns t Finset.univ ∧ t.depth = n :=
  ⟨coordTree n 0 (fun _ => false), fun s _ => coordTree_run n s 0 _ (by omega),
    by rw [coordTree_depth]; rfl⟩

/-- **The separation, exactly.** -/
theorem separation (n : ℕ) :
    (∀ t : Tree (Fin n → Bool) (Fin n → Bool), Solves equalityAns t Finset.univ →
        2 ^ n - 1 ≤ t.depth) ∧
      (∃ t : Tree (Fin n → Bool) (Fin n → Bool),
        Solves equalityAns t Finset.univ ∧ t.depth = 2 ^ n - 1) ∧
      (∀ (Q : Type) (ans : Q → (Fin n → Bool) → Bool) (t : Tree Q (Fin n → Bool)),
        Solves ans t Finset.univ → n ≤ t.depth) ∧
      (∃ t : Tree (Fin n) (Fin n → Bool), Solves coordAns t Finset.univ ∧ t.depth = n) :=
  ⟨equality_lower n, equality_upper n, fun _ ans t h => any_lower ans t h, coord_upper n⟩

/-! ## Memory -/

/-- **A memory sufficient for every future compatibility observation has at least `2ⁿ` states.** -/
theorem memory_lower {M : Type} [Fintype M] (n : ℕ) (m : (Fin n → Bool) → M)
    (hsuff : ∀ s s', m s = m s' → ∀ q, equalityAns q s = equalityAns q s') :
    2 ^ n ≤ Fintype.card M := by
  have hinj : Function.Injective m := fun s s' h => by
    have := hsuff s s' h s
    simpa [equalityAns] using this
  have := Fintype.card_le_of_injective m hinj
  simpa [Fintype.card_pi] using this

end ObeliskV6.Analysis.Substrate.QueryBudget
