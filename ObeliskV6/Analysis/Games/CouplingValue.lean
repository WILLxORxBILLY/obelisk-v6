import ObeliskV6.Analysis.Games.Kelly

/-!
# The value of revealing the relation: a coupling is worth the shared information it creates

Reading, on Mathlib. Uses `Games.Kelly` and `Information.Shannon`.

Two preparations `(I ± Q)/4` of two cells, equally likely, are told apart by no local game
(`ObeliskV6.Bridges.Games.TwoCells.local_blind`). After the coupling `cI + s(J ⊗ X)`, a local `Z`
reading on the second cell agrees with the preparation's sign with chance `(1 + β)/2`,
`β = 2cs` up to sign (`TwoCells.coupled_bias`). The joint law of (preparation, reading) is
`P_β(i, j) = (1 + β)/4` on agreement and `(1 − β)/4` otherwise (`couplingLaw`).

* `coupling_value`: a bettor on the preparation who sees the reading gains, over the best bettor
  who does not, exactly the shared information `sharedInfo P_β` (`Kelly.sideInfo_gain`).
* `coupling_value_pos_iff`: that value is positive exactly when `β ≠ 0`, that is when the coupling
  actually turns (`c s ≠ 0`); with no coupling (`s = 0`) it is zero. So the move pays exactly when
  `sharedInfo P_β` exceeds its cost per round.
-/
namespace ObeliskV6.Analysis.Games
open Finset Real ObeliskV6.Analysis.Information.Shannon

noncomputable section

/-- The joint law of the preparation's sign and the coupled local reading. -/
def couplingLaw (β : ℝ) : Fin 2 × Fin 2 → ℝ := fun z => (1 + (if z.1 = z.2 then β else -β)) / 4

theorem couplingLaw_pos (β : ℝ) (h1 : β < 1) (h2 : -1 < β) : ∀ z, 0 < couplingLaw β z := by
  intro z; simp only [couplingLaw]; split <;> linarith

theorem couplingLaw_grand (β : ℝ) : grand (couplingLaw β) = 1 := by
  simp [grand, couplingLaw, Fintype.sum_prod_type, Fin.sum_univ_two]; ring

/-- **The value of the coupling is the shared information it creates.** -/
theorem coupling_value (β : ℝ) (h1 : β < 1) (h2 : -1 < β) (o : Fin 2 → ℝ) (ho : ∀ i, 0 < o i) :
    informedGrowth (couplingLaw β) o - growth (rowTot (couplingLaw β)) o (rowTot (couplingLaw β)) =
      sharedInfo (couplingLaw β) :=
  sideInfo_gain _ o (couplingLaw_pos β h1 h2) ho (couplingLaw_grand β)

/-- **It is positive exactly when the coupling turns.** -/
theorem coupling_value_pos_iff (β : ℝ) (h1 : β < 1) (h2 : -1 < β) :
    0 < sharedInfo (couplingLaw β) ↔ β ≠ 0 := by
  have hP := couplingLaw_pos β h1 h2
  have h0 := sharedInfo_nonneg (P := couplingLaw β) (fun z => (hP z).le)
  have hz := sharedInfo_eq_zero_iff hP
  constructor
  · intro hpos hb
    subst hb
    have : sharedInfo (couplingLaw 0) = 0 :=
      hz.2 ⟨fun _ => 1 / 2, fun _ => 1 / 2, fun z => by simp [couplingLaw]; norm_num⟩
    linarith
  · intro hb
    rcases h0.lt_or_eq with h | h
    · exact h
    · obtain ⟨a, b, hab⟩ := hz.1 h.symm
      have e00 := hab (0, 0); have e11 := hab (1, 1); have e01 := hab (0, 1); have e10 := hab (1, 0)
      simp [couplingLaw] at e00 e11 e01 e10
      have : (1 + β) / 4 * ((1 + β) / 4) = (1 + -β) / 4 * ((1 + -β) / 4) := by
        linear_combination e00 * ((1 + β) / 4) + (a 0 * b 0) * e11 - e01 * ((1 + -β) / 4) -
          (a 0 * b 1) * e10
      exact absurd (by nlinarith : β = 0) hb

end

end ObeliskV6.Analysis.Games
