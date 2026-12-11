
/-! **Carried into v6** from obelisk-v5 `Obelisk/Sandwich/NonInvertibility.lean`, branch `claude/project-thread-b0eazd` (v5 PR #70, open). Proofs unchanged; only imports changed, and names that v6 had already defined are taken from v6. Adds a rigid fusion-multiplicity table `N a b c` and the four-endpoint TQFT pairing-dimension formula `Σ_c (N^c_{a ā})²`: the sandwich non-invertibility criterion. -/
/-!
# Non-invertibility: when a cell's pairing carries information

Lean core, no Mathlib.

**The claim (sandwich theory, 5 December 2026, theorem 1).** v5's founding sentence says two
configurations can agree at every endpoint and still differ in which endpoints go together. In
the sandwich reading, four endpoints labelled `a, ā, a, ā` have a pairing space of dimension
`Σ_c (N^c_{a ā})²`. The sentence has content exactly when that dimension exceeds one.

**What this file proves.** For fusion rules with a unit `0` that occurs once in `a ⊗ ā`
(rigidity), `Σ_c (N^c_{a ā})² = 1` if and only if `a ⊗ ā = 1`, that is, `a` is invertible.

**What it assumes and does not prove.**
- That the pairing space of four endpoints `a, ā, a, ā` has dimension `Σ_c (N^c_{a ā})²`. That is
  the standard TQFT count (Verlinde / Hom-space dimension). It is an input here, not a theorem.
- Fusion rules are given as a table `N a b c` on simples `0, …, rank`. No associativity or other
  fusion-ring axiom is used: only that the unit occurs once in `a ⊗ ā`.

Once rigidity is assumed the arithmetic is short. The reading holds inside fusion-rule models
only: there, "pairing information" and "non-invertible label" are the same condition. It does not
hold for the invariants read as configurations of cells. Two admissible preparations can have
the same endpoint record and different pairings with no label at all: a concrete case with a
reading that separates them is `Obelisk.fourBin_paired_pooled_witness`
(`Readings/Counterexamples.lean`, on the flat slice), and the general case on the cells is
`Obelisk.SetpointPairing.setpoint_pairing_without_labels` (first stated as a hand argument in a
Codex audit of 5 December). So, with pairings read as configurations of cells, the founding
sentence holds with no non-invertible label. With pairings read as vectors of a fusion space,
these cases do not apply, and this file is the relevant one. Which reading Obelisk uses is not
settled here.
-/
namespace Obelisk.Sandwich

/-- `sumBelow g m = g 0 + g 1 + … + g (m - 1)`. -/
def sumBelow (g : Nat → Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => sumBelow g m + g m

theorem sumBelow_ge_first (g : Nat → Nat) : ∀ m, g 0 ≤ sumBelow g (m + 1)
  | 0 => by simp [sumBelow]
  | m + 1 => by
      have ih := sumBelow_ge_first g m
      have hs : sumBelow g (m + 1 + 1) = sumBelow g (m + 1) + g (m + 1) := rfl
      rw [hs]
      omega

/-- A sum of naturals whose first term is one equals one exactly when every later term is zero. -/
theorem sumBelow_eq_one_iff (g : Nat → Nat) (h0 : g 0 = 1) :
    ∀ m, sumBelow g (m + 1) = 1 ↔ ∀ c, 0 < c → c < m + 1 → g c = 0
  | 0 => by
      have hs : sumBelow g (0 + 1) = 1 := by simp [sumBelow, h0]
      rw [hs]
      exact ⟨fun _ c hc hc1 => by omega, fun _ => rfl⟩
  | m + 1 => by
      have ih := sumBelow_eq_one_iff g h0 m
      have hge := sumBelow_ge_first g m
      rw [h0] at hge
      have hs : sumBelow g (m + 1 + 1) = sumBelow g (m + 1) + g (m + 1) := rfl
      rw [hs]
      constructor
      · intro h c hc hcm
        have hlast : g (m + 1) = 0 := by omega
        have hfirst : sumBelow g (m + 1) = 1 := by omega
        by_cases hc' : c = m + 1
        · subst hc'
          exact hlast
        · exact ih.mp hfirst c hc (by omega)
      · intro h
        have hfirst := ih.mpr (fun c hc hcm => h c hc (by omega))
        have hlast := h (m + 1) (by omega) (by omega)
        omega

/-- Fusion rules on simples `0, …, rank`, with `0` the unit. `N a b c` is the multiplicity of
`c` in `a ⊗ b`. Only one axiom: the unit occurs once in `a ⊗ ā`. -/
structure FusionRules where
  rank : Nat
  N : Nat → Nat → Nat → Nat
  dual : Nat → Nat
  unit_once : ∀ a, a ≤ rank → N a (dual a) 0 = 1

/-- `Σ_c (N^c_{a ā})²`: the dimension of the pairing space of endpoints `a, ā, a, ā`
(by the TQFT count, which is assumed). -/
def FusionRules.pairingDim (F : FusionRules) (a : Nat) : Nat :=
  sumBelow (fun c => F.N a (F.dual a) c * F.N a (F.dual a) c) (F.rank + 1)

/-- `a ⊗ ā = 1`: no simple other than the unit occurs in `a ⊗ ā`. -/
def FusionRules.Invertible (F : FusionRules) (a : Nat) : Prop :=
  ∀ c, 0 < c → c ≤ F.rank → F.N a (F.dual a) c = 0

/-- **Non-invertibility theorem.** Inside a fusion-rule model, the pairing space of `a, ā, a, ā`
is one-dimensional exactly when `a` is invertible. So, in such a model, two fusion channels with
equal endpoint labels can differ only for a non-invertible label. This is not a statement about
Obelisk's cells: `Obelisk.SetpointPairing.setpoint_pairing_without_labels` gives two pairings with
equal endpoints and no label. -/
theorem pairingDim_eq_one_iff (F : FusionRules) (a : Nat) (ha : a ≤ F.rank) :
    F.pairingDim a = 1 ↔ F.Invertible a := by
  let g : Nat → Nat := fun c => F.N a (F.dual a) c * F.N a (F.dual a) c
  have h0 : g 0 = 1 := by simp [g, F.unit_once a ha]
  refine (sumBelow_eq_one_iff g h0 F.rank).trans ⟨fun h c hc hcr => ?_, fun h c hc hcr => ?_⟩
  · have hz : F.N a (F.dual a) c * F.N a (F.dual a) c = 0 := h c hc (by omega)
    exact (Nat.mul_eq_zero.mp hz).elim id id
  · show F.N a (F.dual a) c * F.N a (F.dual a) c = 0
    rw [h c hc (by omega)]

/-- Ising fusion rules: `0 = 1`, `1 = σ`, `2 = ψ`; `σ ⊗ σ = 1 + ψ`, `σ ⊗ ψ = σ`, `ψ ⊗ ψ = 1`. -/
def isingN : Nat → Nat → Nat → Nat
  | 0, b, c => if b = c then 1 else 0
  | a, 0, c => if a = c then 1 else 0
  | 1, 1, c => if c = 0 ∨ c = 2 then 1 else 0
  | 1, 2, c => if c = 1 then 1 else 0
  | 2, 1, c => if c = 1 then 1 else 0
  | 2, 2, c => if c = 0 then 1 else 0
  | _, _, _ => 0

def ising : FusionRules where
  rank := 2
  N := isingN
  dual := id
  unit_once := by
    intro a ha
    have h : a = 0 ∨ a = 1 ∨ a = 2 := by omega
    rcases h with rfl | rfl | rfl <;> decide

/-- Ising counts 1, 2, 1 for `a = 1, σ, ψ` (the wave 1 bulk count). -/
theorem ising_pairingDims :
    ising.pairingDim 0 = 1 ∧ ising.pairingDim 1 = 2 ∧ ising.pairingDim 2 = 1 := by
  decide

/-- σ is non-invertible and carries one qubit of pairing information; ψ is invertible. -/
theorem ising_sigma_not_invertible : ¬ ising.Invertible 1 := by
  intro h
  have := (pairingDim_eq_one_iff ising 1 (by decide)).mpr h
  rw [ising_pairingDims.2.1] at this
  exact absurd this (by decide)

theorem ising_psi_invertible : ising.Invertible 2 :=
  (pairingDim_eq_one_iff ising 2 (by decide)).mp ising_pairingDims.2.2

end Obelisk.Sandwich
