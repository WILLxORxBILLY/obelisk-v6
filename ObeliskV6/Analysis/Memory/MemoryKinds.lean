import Mathlib
import Obelisk.Readings.Dynamics.Interface

/-!
# A deterministic contract costs the same in every kind of memory; the approval workflow

Mathlib. Continues `Obelisk.Readings.Dynamics.Interface` (the least memory for an interface is the
quotient by interchange, with `n` classes) and `Analysis.Information.MemoryRank` (`rank H ≤ k`
classical, `≤ d²` quantum). For a **deterministic** contract, where every observation is fixed by
the history, any two of the `n` classes are told apart with certainty by some replay. That forces:

**Proved.**
* `bits_needed`: a fixed-width record of `b` bits keeping `n` classes apart has `n ≤ 2^b`.
* `support_one`, `support_zero`: a mixture whose answer is certain has every state in its support
  answering with that certainty.
* `classical_ge`: **a classical stochastic memory needs `n` states.** If `n` distributions on `k`
  states are pairwise separated with certainty (for each pair a test, a chance in `[0, 1]` for each
  state, with mean `1` on one and `0` on the other), their supports are disjoint, so `n ≤ k`.
* `quantum_ge`: **a quantum memory needs dimension `n`.** If `n` nonzero Hermitian matrices of size
  `d` have pairwise products `0` (orthogonal supports, which a separation with certainty forces),
  then `n ≤ d`. The proof picks a nonzero column of each: these are pairwise orthogonal.
* So `⌈log₂ n⌉` bits (or qubits) is a lower bound for every kind of memory. Only a *signed* linear
  memory, which is not a physical one, can go lower:
* `approval_index`: the approval workflow of the language note (two versions; approval none, v1,
  v2; actions select v1, select v2, approve, revoke; observed: may execute) has six pairwise
  separable states, so index 6 and at least 3 bits (`approval_bits`); `boolean_fails`: storing only
  the permission merges `(v1, approved v2)` and `(v1, none)`, separated by `select v2`.
* `hankel_relation`, `hankel_rank_five`: its Hankel table (states × words) satisfies exactly one
  linear relation, `2 f₁ − f₂ − f₃ − 2 f₄ + f₅ + f₆ = 0`, so its rank is 5: a signed linear
  realisation of dimension 5 exists, while every classical or quantum one needs 6.

**Prior work.** Perfectly distinguishable quantum states are orthogonal and `n` of them need
dimension `n` (Holevo 1973; Nielsen and Chuang §9.2); the linear dimension of a rational series is
its Hankel rank (Schützenberger 1961; Carlyle and Paz 1971; Fliess 1974). The quantum memory
advantage for stochastic processes (Gu, Wiesner, Rieper and Vedral 2012) is therefore a property of
non-certain observations. Everything in this module is classical; the new part of this line is the
per-port accounting (`Analysis.Memory.PortHolonomy`).
-/

namespace ObeliskV6.Analysis.Memory.MemoryKinds

open Matrix

/-- **Bits:** an injective record of `n` classes in `b` bits has `n ≤ 2^b`. -/
theorem bits_needed (n b : ℕ) (f : Fin n → Fin (2 ^ b)) (hf : Function.Injective f) :
    n ≤ 2 ^ b := by
  simpa using Fintype.card_le_of_injective f hf

section Classical

variable {k : ℕ}

/-- A certain answer from a mixture: every state in the support answers `1`. -/
theorem support_one (p f : Fin k → ℝ) (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    (hf : ∀ x, f x ≤ 1) (h : ∑ x, p x * f x = 1) (x : Fin k) (hx : 0 < p x) : f x = 1 := by
  by_contra hne
  have hlt : f x < 1 := lt_of_le_of_ne (hf x) hne
  have hle : ∀ y, p y * f y ≤ p y := fun y => by nlinarith [hp y, hf y]
  have hstrict : p x * f x < p x := by nlinarith
  have : ∑ y, p y * f y < ∑ y, p y :=
    Finset.sum_lt_sum (fun y _ => hle y) ⟨x, Finset.mem_univ x, hstrict⟩
  linarith

/-- A certain `0` from a mixture: every state in the support answers `0`. -/
theorem support_zero (p f : Fin k → ℝ) (hp : ∀ x, 0 ≤ p x) (hf : ∀ x, 0 ≤ f x)
    (h : ∑ x, p x * f x = 0) (x : Fin k) (hx : 0 < p x) : f x = 0 := by
  have hnn : ∀ y ∈ Finset.univ, 0 ≤ p y * f y := fun y _ => mul_nonneg (hp y) (hf y)
  have := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h x (Finset.mem_univ x)
  rcases mul_eq_zero.mp this with e | e
  · linarith
  · exact e

/-- **A classical stochastic memory needs `n` states.** -/
theorem classical_ge (n : ℕ) (P : Fin n → Fin k → ℝ) (hp : ∀ i x, 0 ≤ P i x)
    (hs : ∀ i, ∑ x, P i x = 1)
    (hsep : ∀ i j, i ≠ j → ∃ f : Fin k → ℝ, (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧
      ∑ x, P i x * f x = 1 ∧ ∑ x, P j x * f x = 0) : n ≤ k := by
  have hsupp : ∀ i, ∃ x, 0 < P i x := by
    intro i
    by_contra h
    push Not at h
    have : ∑ x, P i x = 0 := Finset.sum_eq_zero fun x _ => le_antisymm (h x) (hp i x)
    linarith [hs i]
  choose g hg using hsupp
  have hinj : Function.Injective g := by
    intro i j hij
    by_contra hne
    obtain ⟨f, hf, h1, h0⟩ := hsep i j hne
    have e1 := support_one (P i) f (hp i) (hs i) (fun x => (hf x).2) h1 (g i) (hg i)
    have e0 := support_zero (P j) f (hp j) (fun x => (hf x).1) h0 (g i) (hij ▸ hg j)
    linarith
  simpa using Fintype.card_le_of_injective g hinj

end Classical

section Quantum

open scoped ComplexOrder

variable {d n : ℕ}

/-- **A quantum memory needs dimension `n`.** -/
theorem quantum_ge (ρ : Fin n → Matrix (Fin d) (Fin d) ℂ) (hH : ∀ i, (ρ i).IsHermitian)
    (hne : ∀ i, ρ i ≠ 0) (horth : ∀ i j, i ≠ j → ρ i * ρ j = 0) : n ≤ d := by
  have hcol : ∀ i, ∃ b, (fun a => ρ i a b) ≠ 0 := by
    intro i
    by_contra h
    push Not at h
    apply hne i
    ext a b
    exact congrFun (h b) a
  choose col hcol using hcol
  let v : Fin n → Fin d → ℂ := fun i a => ρ i a (col i)
  have hdot : ∀ i j, i ≠ j → star (v i) ⬝ᵥ v j = 0 := by
    intro i j hij
    have hm := congrFun (congrFun (horth i j hij) (col i)) (col j)
    simp only [Matrix.mul_apply, Matrix.zero_apply] at hm
    rw [← hm]
    simp only [dotProduct, v, Pi.star_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    have := congrFun (congrFun (hH i) (col i)) a
    simp only [Matrix.conjTranspose_apply] at this
    rw [← this]
  have hself : ∀ i, star (v i) ⬝ᵥ v i ≠ 0 := fun i h =>
    hcol i (dotProduct_star_self_eq_zero.mp h)
  have hli : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    have h := congrArg (fun u => star (v j) ⬝ᵥ u) hg
    simp only [dotProduct_sum, dotProduct_smul, dotProduct_zero] at h
    rw [Finset.sum_eq_single j (fun i _ hij => by rw [hdot j i (Ne.symm hij), smul_zero])
      (fun h' => absurd (Finset.mem_univ j) h')] at h
    rcases smul_eq_zero.mp h with e | e
    · exact e
    · exact absurd e (hself j)
  have := hli.fintype_card_le_finrank
  simpa using this

end Quantum

/-! ## The approval workflow -/

open Obelisk.Readings.Dynamics.Interface

/-- State: target (`0` = v1, `1` = v2) and approval (`0` none, `1` v1, `2` v2). Actions: `0`
select v1, `1` select v2, `2` approve, `3` revoke. Observed: may execute (approval = target). -/
def approval : Component (Fin 2 × Fin 3) (Fin 4) Bool where
  allowed _ _ := true
  upd s a := match a with
    | 0 => (0, s.2)
    | 1 => (1, s.2)
    | 2 => (s.1, if s.1 = 0 then 1 else 2)
    | 3 => (s.1, 0)
  out s := s.2.val == s.1.val + 1

/-- Five words that tell the six states apart. -/
def tests : List (List (Fin 4)) := [[], [0], [1], [2], [2, 0]]

theorem separated : ∀ s t : Fin 2 × Fin 3, s ≠ t →
    ∃ w ∈ tests, approval.out (approval.run s w) ≠ approval.out (approval.run t w) := by
  decide

/-- **Index 6:** no two of the six states are interchangeable. -/
theorem approval_index (s t : Fin 2 × Fin 3) (h : approval.Equiv s t) : s = t := by
  by_contra hne
  obtain ⟨w, -, hw⟩ := separated s t hne
  exact hw (congrArg Prod.fst (h w))

theorem approval_bits (b : ℕ) (h : 6 ≤ 2 ^ b) : 3 ≤ b := by
  by_contra hb
  push Not at hb
  interval_cases b <;> simp at h

/-- **Storing only the permission fails:** both deny, and `select v2` separates them. -/
theorem boolean_fails :
    approval.out (0, 2) = approval.out (0, 0) ∧
      approval.out (approval.run (0, 2) [1]) ≠ approval.out (approval.run (0, 0) [1]) := by
  decide

/-- The Hankel table: `1` when the word ends permitted. -/
def f (s : Fin 2 × Fin 3) (w : List (Fin 4)) : ℚ := if approval.out (approval.run s w) then 1 else 0

/-- **The one linear relation** among the six rows. -/
theorem hankel_relation (w : List (Fin 4)) :
    2 * f (0, 0) w - f (0, 1) w - f (0, 2) w - 2 * f (1, 0) w + f (1, 1) w + f (1, 2) w = 0 := by
  cases w with
  | nil => simp [f, Component.run, approval]
  | cons a w =>
    have h : ∀ s, f s (a :: w) = f (approval.next s a) w := fun _ => rfl
    have n0 : ∀ s, approval.next s 0 = (0, s.2) := fun _ => rfl
    have n1 : ∀ s, approval.next s 1 = (1, s.2) := fun _ => rfl
    have n2 : ∀ s, approval.next s 2 = (s.1, if s.1 = 0 then 1 else 2) := fun _ => rfl
    have n3 : ∀ s, approval.next s 3 = (s.1, 0) := fun _ => rfl
    simp only [h]
    fin_cases a <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, n0, n1, n2,
      n3] <;> (try simp only [Fin.isValue, ite_true, Fin.one_eq_zero_iff]) <;> ring

/-- **Rank 5:** every relation is a multiple of that one. -/
theorem hankel_rank_five (c : Fin 2 × Fin 3 → ℚ)
    (h : ∀ w, ∑ s, c s * f s w = 0) :
    ∃ l : ℚ, c (0, 0) = 2 * l ∧ c (0, 1) = -l ∧ c (0, 2) = -l ∧ c (1, 0) = -2 * l ∧
      c (1, 1) = l ∧ c (1, 2) = l := by
  have e : ∀ w ∈ tests, ∑ s, c s * f s w = 0 := fun w _ => h w
  simp only [tests, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at e
  obtain ⟨e1, e2, e3, e4, e5⟩ := e
  simp [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, f, Component.run,
    Component.next, approval] at e1 e2 e3 e4 e5
  refine ⟨c (1, 1), by linarith, by linarith, by linarith, by linarith, rfl, by linarith⟩

end ObeliskV6.Analysis.Memory.MemoryKinds
