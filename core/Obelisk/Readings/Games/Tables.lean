/-!
# Game tables, zero-sum and common-interest games, and the triangle-sum criterion

Lean core only. Reading: it adds a payoff, a function on pairs of strategies, to the primitives.
Uses plus, minus and equality; no distance, angle, measure or step in time.

A *game table* `A : S → S → β` gives the payoff to a player who uses strategy `i` against an
opponent who uses `j`. In the symmetric two-player game it defines, the opponent's payoff at the
same play is `A j i`.

* `ZeroSum`, `CommonInterest`: `A i j + A j i = 0`, and `A i j = A j i`.
* `Gradient`: `A i j = r i − r j` for one rating `r`. The game is decided by the rating alone.
* `IsPotential`: an exact potential for a two-player game (Monderer–Shapley): one function `P` of
  the play whose change under any one player's change of strategy is that player's change of payoff.
  `commonInterest_potential`, `gradient_potential`, `potential_zeroSum_gradient`: a zero-sum
  symmetric game has an exact potential exactly when its table is a gradient.
* `triangle`, `cob`: the triangle sum `A i j + A j k + A k i`, and the coboundary
  `(δA)(i,j,k) = A j k − A i k + A i j` of `A` read as a 1-cochain on the full simplex on `S`.
  `cob_eq_triangle`: on a zero-sum table they agree.
* `gradient_iff_cocycle` (**the cocycle criterion**): a table is a gradient exactly when every
  triangle sum vanishes. Over `ℤ` or `ℚ` (`NoNatZeroDivisors`), the vanishing of every triangle
  sum already forces the table to be zero-sum. So the full simplex has no first cohomology: every
  1-cocycle is a coboundary.
* `separable_zeroSum_gradient`: a zero-sum table that is a sum `g i + h j` is a gradient.
* `rps`, `rps_zeroSum`, `rps_not_gradient`, `two_strategies_gradient`: rock–paper–scissors is a
  zero-sum table on three strategies with triangle sum `3`, so no rating decides it; on two
  strategies every zero-sum table is a gradient. Three strategies is the least number with a
  cyclic part.

The cyclic part of a general zero-sum table, and its orthogonality to the gradient part, are in
`Obelisk.Readings.Games.Split`.
-/
namespace Obelisk.Games
open Lean.Grind

/-- A game table: `A i j` is the payoff to strategy `i` played against strategy `j`. -/
abbrev Table (S β : Type) := S → S → β

section Defs
variable {S β : Type} [CommRing β]

/-- Zero-sum: what one player gains the other loses. -/
def ZeroSum (A : Table S β) : Prop := ∀ i j, A i j + A j i = 0

/-- Common interest: both players receive the same payoff at every play. -/
def CommonInterest (A : Table S β) : Prop := ∀ i j, A i j = A j i

/-- A gradient table: one rating `r` decides every play. -/
def Gradient (A : Table S β) : Prop := ∃ r : S → β, ∀ i j, A i j = r i - r j

/-- An exact potential for the two-player game with payoffs `A` (first player, row) and
`B` (second player, column). -/
def IsPotential (A B : Table S β) (P : Table S β) : Prop :=
  (∀ i i' j, A i j - A i' j = P i j - P i' j) ∧ (∀ i j j', B i j - B i j' = P i j - P i j')

/-- The symmetric game of a table: the second player's payoff at the play `(i, j)` is `A j i`. -/
def opp (A : Table S β) : Table S β := fun i j => A j i

/-- The triangle sum round `i → j → k → i`. -/
def triangle (A : Table S β) (i j k : S) : β := A i j + A j k + A k i

/-- The coboundary of the 1-cochain `A` on the full simplex on `S`. -/
def cob (A : Table S β) (i j k : S) : β := A j k - A i k + A i j

theorem cob_eq_triangle (A : Table S β) (h : ZeroSum A) (i j k : S) :
    cob A i j k = triangle A i j k := by
  have := h i k
  simp only [cob, triangle]; grind

theorem zeroSum_iff_opp (A : Table S β) : ZeroSum A ↔ ∀ i j, A i j + opp A i j = 0 := by
  simp only [ZeroSum, opp]

omit [CommRing β] in
theorem commonInterest_iff_opp (A : Table S β) : CommonInterest A ↔ ∀ i j, A i j = opp A i j := by
  simp only [CommonInterest, opp]

theorem gradient_zeroSum (A : Table S β) (h : Gradient A) : ZeroSum A := by
  obtain ⟨r, hr⟩ := h
  intro i j; rw [hr i j, hr j i]; grind

/-- A common-interest game has its own table as an exact potential. -/
theorem commonInterest_potential (A : Table S β) (h : CommonInterest A) :
    IsPotential A (opp A) A := by
  refine ⟨fun i i' j => rfl, fun i j j' => ?_⟩
  simp only [opp]; rw [h j i, h j' i]

/-- A gradient table is an exact potential game, with potential `r i + r j`. -/
theorem gradient_potential (A : Table S β) (r : S → β) (hr : ∀ i j, A i j = r i - r j) :
    IsPotential A (opp A) (fun i j => r i + r j) := by
  refine ⟨fun i i' j => ?_, fun i j j' => ?_⟩
  · rw [hr i j, hr i' j]; grind
  · simp only [opp]; rw [hr j i, hr j' i]; grind

end Defs

section Criterion
variable {S β : Type} [CommRing β] [NoNatZeroDivisors β]

theorem zeroSum_diag (A : Table S β) (h : ZeroSum A) (i : S) : A i i = 0 := by
  have := h i i; grind

/-- A zero-sum table that is a sum of a function of each strategy is a gradient. -/
theorem separable_zeroSum_gradient (A : Table S β) (h : ZeroSum A) (g k : S → β)
    (hs : ∀ i j, A i j = g i + k j) : Gradient A := by
  refine ⟨g, fun i j => ?_⟩
  have h1 := zeroSum_diag A h j
  rw [hs j j] at h1
  rw [hs i j]; grind

/-- **The cocycle criterion.** A table is a gradient exactly when every triangle sum vanishes. -/
theorem gradient_iff_cocycle (A : Table S β) :
    Gradient A ↔ ∀ i j k, triangle A i j k = 0 := by
  constructor
  · intro ⟨r, hr⟩ i j k
    simp only [triangle]; rw [hr i j, hr j k, hr k i]; grind
  · intro ht
    have hd : ∀ i, A i i = 0 := by
      intro i; have := ht i i i; simp only [triangle] at this; grind
    have hz : ZeroSum A := by
      intro i j; have := ht i i j; have := hd i; simp only [triangle] at *; grind
    by_cases hne : Nonempty S
    · obtain ⟨s⟩ := hne
      refine ⟨fun i => A i s, fun i j => ?_⟩
      have h1 := ht i j s
      have h2 := hz s i
      simp only [triangle] at h1
      grind
    · exact ⟨fun _ => 0, fun i _ => absurd ⟨i⟩ hne⟩

/-- In the cochain words: a 1-cochain whose coboundary vanishes is a coboundary
(`A = −δr`, `(δr)(i,j) = r j − r i`). -/
theorem cocycle_iff_coboundary (A : Table S β) :
    (∀ i j k, cob A i j k = 0) ↔ ∃ r : S → β, ∀ i j, A i j = -(r j - r i) := by
  constructor
  · intro hc
    have hd : ∀ i, A i i = 0 := by
      intro i; have := hc i i i; simp only [cob] at this; grind
    have hz : ZeroSum A := by
      intro i j; have := hc i j i; have := hd i; simp only [cob] at *; grind
    have : Gradient A := (gradient_iff_cocycle A).2 (fun i j k => by
      rw [← cob_eq_triangle A hz]; exact hc i j k)
    obtain ⟨r, hr⟩ := this
    exact ⟨r, fun i j => by rw [hr i j]; grind⟩
  · intro ⟨r, hr⟩ i j k
    simp only [cob]; rw [hr j k, hr i k, hr i j]; grind

/-- **Potential and gradient.** A zero-sum symmetric game has an exact potential exactly when its
table is a gradient. -/
theorem potential_zeroSum_gradient (A : Table S β) (h : ZeroSum A) :
    (∃ P, IsPotential A (opp A) P) ↔ Gradient A := by
  constructor
  · intro ⟨P, h1, h2⟩
    have hsep : ∀ i i' j j', A i j - A i' j - A i j' + A i' j' = 0 := by
      intro i i' j j'
      have a1 := h1 i i' j
      have a2 := h1 i i' j'
      have b1 := h2 i j j'
      have b2 := h2 i' j j'
      have z1 := h i j; have z2 := h i' j; have z3 := h i j'; have z4 := h i' j'
      simp only [opp] at b1 b2
      grind
    by_cases hne : Nonempty S
    · obtain ⟨s⟩ := hne
      refine separable_zeroSum_gradient A h (fun i => A i s) (fun j => A s j - A s s) ?_
      intro i j
      have := hsep i s j s
      grind
    · exact ⟨fun _ => 0, fun i _ => absurd ⟨i⟩ hne⟩
  · intro ⟨r, hr⟩
    exact ⟨_, gradient_potential A r hr⟩

end Criterion

/-! ## The smallest cyclic table -/

/-- Rock–paper–scissors: strategy `i + 1` beats strategy `i` (indices mod 3). -/
def rps (i j : Fin 3) : Int :=
  if j = i + 1 then -1 else if i = j + 1 then 1 else 0

theorem rps_zeroSum : ZeroSum rps := by
  unfold ZeroSum rps; decide

theorem rps_triangle : triangle rps 0 1 2 = -3 := by decide

theorem rps_not_gradient : ¬ Gradient rps := by
  rw [gradient_iff_cocycle]
  intro h
  have := h 0 1 2
  rw [rps_triangle] at this
  exact absurd this (by decide)

/-- On two strategies every zero-sum table is a gradient. -/
theorem two_strategies_gradient {β : Type} [CommRing β] [NoNatZeroDivisors β]
    (A : Table Bool β) (h : ZeroSum A) : Gradient A := by
  rw [gradient_iff_cocycle]
  have d1 := zeroSum_diag A h true
  have d2 := zeroSum_diag A h false
  have z := h true false
  intro i j k
  cases i <;> cases j <;> cases k <;> simp only [triangle] <;> grind

end Obelisk.Games
