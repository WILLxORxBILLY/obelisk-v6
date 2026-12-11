import Mathlib
import ObeliskV6.Analysis.Memory.BoundaryMemory

/-!
# A forced reversible gate architecture

Mathlib, over `ℝ`. After BM-011 ("An exact minimax curve and a forced reversible gate
architecture"). On the product boundary `b = c/a`, `c = 1/√3`, `λ = 1/2`, for
`377/500 ≤ a ≤ 383/500`, BM-011 proves by computer (on top of BM-010) that the minimax distance is
`r(a)/4` and that every minimising model, up to a common relabelling of the three states, has gates
of one form `U = T(z_U)`, `V = T(z_V)`,

  `T(z) = [[1 − ρz/p, 0, ρz/p], [0, 1 − ρ(1 − z)/q, ρ(1 − z)/q], [z, 1 − z, 0]]`,

with a strictly positive law `π = (p, q, ρ)` and `z_U ≠ z_V` (`z_V − z_U = 1/(t₁ − t₀)`). That
classification is a named certificate here (`GateClassification`), not proved in Lean. What it
forces is proved: the competing models were arbitrary stochastic gates, with no stationarity or
reversibility assumed.

**Proved.**
* `tgate_detailed_balance`: every `T(z)` satisfies detailed balance with respect to `π`:
  `π_i T_ij = π_j T_ji`.
* `tgate_stationary`: `π` is stationary for every `T(z)` with rows summing to one.
* `tgate_noncommute`: `T(z) T(w) ≠ T(w) T(z)` whenever `z ≠ w` (entry `(1, 2)` of the commutator is
  `(ρ/p)(z − w)`).
* `minimisers_reversible`: under `GateClassification`, the two gates of every minimiser share one
  strictly positive stationary law, both satisfy detailed balance with respect to it, and they do
  not commute.
-/

namespace ObeliskV6.Analysis.Memory.ReversibleArchitecture

open ObeliskV6.Analysis.Memory.BoundaryMemory

noncomputable section

/-- BM-011's common gate form. -/
def tgate (p q ρ z : ℝ) : Fin 3 → Fin 3 → ℝ :=
  ![![1 - ρ * z / p, 0, ρ * z / p], ![0, 1 - ρ * (1 - z) / q, ρ * (1 - z) / q], ![z, 1 - z, 0]]

/-- The law `π = (p, q, ρ)`. -/
def lawOf (p q ρ : ℝ) : Fin 3 → ℝ := ![p, q, ρ]

theorem tgate_rows (p q ρ z : ℝ) (i : Fin 3) : ∑ j, tgate p q ρ z i j = 1 := by
  fin_cases i <;> simp [tgate, Fin.sum_univ_three] <;> ring

/-- **Detailed balance.** -/
theorem tgate_detailed_balance (p q ρ z : ℝ) (hp : p ≠ 0) (hq : q ≠ 0) (i j : Fin 3) :
    lawOf p q ρ i * tgate p q ρ z i j = lawOf p q ρ j * tgate p q ρ z j i := by
  fin_cases i <;> fin_cases j <;> simp [lawOf, tgate] <;> field_simp <;> ring

/-- **Stationarity**, from detailed balance and row sums. -/
theorem tgate_stationary (p q ρ z : ℝ) (hp : p ≠ 0) (hq : q ≠ 0) (j : Fin 3) :
    ∑ i, lawOf p q ρ i * tgate p q ρ z i j = lawOf p q ρ j := by
  rw [Finset.sum_congr rfl fun i _ => tgate_detailed_balance p q ρ z hp hq i j, ← Finset.mul_sum,
    tgate_rows, mul_one]

/-- The product of two gates. -/
def tmul (S T : Fin 3 → Fin 3 → ℝ) : Fin 3 → Fin 3 → ℝ := fun i j => ∑ k, S i k * T k j

/-- **Two different gates of the form do not commute.** -/
theorem tgate_noncommute (p q ρ z w : ℝ) (hp : p ≠ 0) (hρ : ρ ≠ 0) (hzw : z ≠ w) :
    tmul (tgate p q ρ z) (tgate p q ρ w) ≠ tmul (tgate p q ρ w) (tgate p q ρ z) := by
  intro h
  have := congrFun (congrFun h 0) 1
  simp [tmul, tgate, Fin.sum_univ_three] at this
  have e : ρ / p * (z - w) = 0 := by linear_combination this
  rcases mul_eq_zero.1 e with h1 | h1
  · exact div_ne_zero hρ hp h1
  · exact hzw (sub_eq_zero.1 h1)

/-- `M` minimises the distance at the design `(a, c/a, 1/2)`. -/
def Minimiser (a : ℝ) (M : Model) : Prop :=
  Admissible M ∧ err a (1 / Real.sqrt 3 / a) (1 / 2) M = dist a (1 / Real.sqrt 3 / a) (1 / 2)

/-- **BM-011's gate classification** (computer-assisted, a named certificate): on
`377/500 ≤ a ≤ 383/500` there are a strictly positive law `(p, q, ρ)` and weights `z_U ≠ z_V` with
`U = T(z_U)`, `V = T(z_V)` for every minimiser after a common relabelling `σ` of the states. -/
def GateClassification : Prop :=
  ∀ a : ℝ, 377 / 500 ≤ a → a ≤ 383 / 500 →
    ∃ p q ρ zU zV : ℝ, 0 < p ∧ 0 < q ∧ 0 < ρ ∧ p + q + ρ = 1 ∧ zU ≠ zV ∧
      ∀ M : Model, Minimiser a M → ∃ σ : Equiv.Perm (Fin 3),
        (∀ i j, M.U (σ i) (σ j) = tgate p q ρ zU i j) ∧ (∀ i j, M.V (σ i) (σ j) = tgate p q ρ zV i j)

/-- **The forced reversible architecture.** Under BM-011's classification, the two gates of every
minimiser share a strictly positive stationary law, satisfy detailed balance with respect to it, and
do not commute. -/
theorem minimisers_reversible (hcert : GateClassification) (a : ℝ) (h1 : 377 / 500 ≤ a)
    (h2 : a ≤ 383 / 500) (M : Model) (hM : Minimiser a M) :
    ∃ π : Fin 3 → ℝ, (∀ i, 0 < π i) ∧ ∑ i, π i = 1 ∧
      (∀ i j, π i * M.U i j = π j * M.U j i) ∧ (∀ i j, π i * M.V i j = π j * M.V j i) ∧
      (∀ j, ∑ i, π i * M.U i j = π j) ∧ (∀ j, ∑ i, π i * M.V i j = π j) ∧
      (fun i j => ∑ k, M.U i k * M.V k j) ≠ (fun i j => ∑ k, M.V i k * M.U k j) := by
  obtain ⟨p, q, ρ, zU, zV, hp, hq, hρ, hsum, hz, hall⟩ := hcert a h1 h2
  obtain ⟨σ, hU, hV⟩ := hall M hM
  -- relabel: `π = law ∘ σ⁻¹`
  set π : Fin 3 → ℝ := fun i => lawOf p q ρ (σ.symm i)
  have hU' : ∀ i j, M.U i j = tgate p q ρ zU (σ.symm i) (σ.symm j) := fun i j => by
    rw [← hU]; simp
  have hV' : ∀ i j, M.V i j = tgate p q ρ zV (σ.symm i) (σ.symm j) := fun i j => by
    rw [← hV]; simp
  have lawpos : ∀ k, 0 < lawOf p q ρ k := fun k => by
    fin_cases k <;> simp [lawOf, hp, hq, hρ]
  have pos : ∀ i, 0 < π i := fun i => lawpos _
  have hsum' : ∑ i, π i = 1 := by
    simp only [π]
    rw [Equiv.sum_comp σ.symm (lawOf p q ρ)]
    simp [lawOf, Fin.sum_univ_three, hsum]
  have dbU : ∀ i j, π i * M.U i j = π j * M.U j i := fun i j => by
    simp only [π, hU']; exact tgate_detailed_balance p q ρ zU hp.ne' hq.ne' _ _
  have dbV : ∀ i j, π i * M.V i j = π j * M.V j i := fun i j => by
    simp only [π, hV']; exact tgate_detailed_balance p q ρ zV hp.ne' hq.ne' _ _
  have rowsU : ∀ i, ∑ j, M.U i j = 1 := hM.1.2.1.2
  have rowsV : ∀ i, ∑ j, M.V i j = 1 := hM.1.2.2.1.2
  refine ⟨π, pos, hsum', dbU, dbV, fun j => ?_, fun j => ?_, ?_⟩
  · rw [Finset.sum_congr rfl fun i _ => dbU i j, ← Finset.mul_sum, rowsU, mul_one]
  · rw [Finset.sum_congr rfl fun i _ => dbV i j, ← Finset.mul_sum, rowsV, mul_one]
  · intro h
    apply tgate_noncommute p q ρ zU zV hp.ne' hρ.ne' hz
    funext i j
    have := congrFun (congrFun h (σ i)) (σ j)
    simp only [hU', hV', Equiv.symm_apply_apply] at this
    simp only [tmul]
    have e1 := Equiv.sum_comp σ.symm (fun k => tgate p q ρ zU i k * tgate p q ρ zV k j)
    have e2 := Equiv.sum_comp σ.symm (fun k => tgate p q ρ zV i k * tgate p q ρ zU k j)
    rw [← e1, ← e2]; exact this

end

end ObeliskV6.Analysis.Memory.ReversibleArchitecture
