import ObeliskV6.Analysis.Games.Kelly

/-!
# Kelly on ports: what a shared port is worth

Reading, on Mathlib: real numbers and logarithms. Uses `Information.Shannon`'s `ent` and
`sharedInfo`, and `Games.Kelly`.

An agent with ports `p, q` bets each round on which of its two ports is live; the live port has law
`(s, 1 − s)` and a unit staked on a port returns `o` of it. A second agent can tell it something.

* `known_gain`: a bettor who knows the outcome stakes everything on it; that knowledge is worth
  exactly the entropy of the outcome, `ent p`, in growth per round.
* `shared_port_worth` (**a shared port**): an agent that shares the port `p` reads whether `p` is
  live, and for the first agent that reading is the outcome itself. So a shared port is worth the
  whole entropy of the agent's choice of port, `H(s) = −s log s − (1 − s) log (1 − s)`, and
  `shared_port_half`: at the half-and-half mix exactly `log 2`, one bit.
* `independent_worth_zero` (**no shared port**): a reading whose joint law with the outcome is a
  product (an agent with no port in common and nothing else joining them) is worth nothing:
  `sideInfo_gain` gives `sharedInfo P`, which is zero on products.
-/
namespace ObeliskV6.Analysis.Games
open Finset Real ObeliskV6.Analysis.Information.Shannon

noncomputable section

section Known
variable {ι : Type*} [Fintype ι]

/-- The growth of a bettor who knows the outcome and stakes everything on it. -/
def knownGrowth (p o : ι → ℝ) : ℝ := ∑ i, p i * Real.log (o i)

/-- Knowing the outcome is worth exactly its entropy. -/
theorem known_gain (p o : ι → ℝ) (hp : ∀ i, 0 < p i) (ho : ∀ i, 0 < o i) :
    knownGrowth p o - growth p o p = ent p := by
  simp only [knownGrowth, growth, ent, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [Real.log_mul (hp i).ne' (ho i).ne', negMulLog]; ring

end Known

/-- The law of an agent's live port: `s` on its first port, `1 − s` on its second. -/
def portLaw (s : ℝ) : Fin 2 → ℝ := fun i => if i = 0 then s else 1 - s

/-- **A shared port is worth the whole entropy of the agent's choice of port.** -/
theorem shared_port_worth (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (o : Fin 2 → ℝ) (ho : ∀ i, 0 < o i) :
    knownGrowth (portLaw s) o - growth (portLaw s) o (portLaw s) = negMulLog s + negMulLog (1 - s) := by
  have hp : ∀ i, 0 < portLaw s i := by
    intro i; fin_cases i <;> simp [portLaw] <;> linarith
  rw [known_gain _ o hp ho]
  simp [ent, portLaw, Fin.sum_univ_two]

/-- At the half-and-half mix a shared port is worth exactly one bit, `log 2`. -/
theorem shared_port_half (o : Fin 2 → ℝ) (ho : ∀ i, 0 < o i) :
    knownGrowth (portLaw (1 / 2)) o - growth (portLaw (1 / 2)) o (portLaw (1 / 2)) = Real.log 2 := by
  rw [shared_port_worth (1 / 2) (by norm_num) (by norm_num) o ho]
  have : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [this, negMulLog, one_div, Real.log_inv]
  ring

/-- **No shared port, nothing joining them: worth nothing.** -/
theorem independent_worth_zero {I J : Type*} [Fintype I] [Fintype J] (P : I × J → ℝ)
    (o : I → ℝ) (hP : ∀ z, 0 < P z) (ho : ∀ i, 0 < o i) (hg : grand P = 1) (a : I → ℝ) (b : J → ℝ)
    (hprod : ∀ z, P z = a z.1 * b z.2) :
    informedGrowth P o - growth (rowTot P) o (rowTot P) = 0 := by
  rw [sideInfo_gain P o hP ho hg]
  exact (sharedInfo_eq_zero_iff hP).2 ⟨a, b, hprod⟩

end

end ObeliskV6.Analysis.Games
