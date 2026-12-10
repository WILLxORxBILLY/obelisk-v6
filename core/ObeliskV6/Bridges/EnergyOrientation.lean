import ObeliskV6.Bridges.DualityOrientation
import ObeliskV6.Cited.EnergySign

/-!
# Join: positive energy picks the root, and with it the orientation of the identification

Lean core only, over `ℚ`, using order and no metric. `Bridges.DualityOrientation` showed that the
orientation of the identification of 4-vectors with Hermitian forms is the choice of root of the
response, `J₋` against `−J₋`, and that neither the duality's handedness nor the toric braiding
makes it. Here the sign of the energy makes it.

**1. The energy form.** In `DualityResponse`'s basis `e₀₁, e₀₂, e₀₃, e₂₃, e₃₁, e₁₂`, with the
time function `σ = x⁰` and the split `F = E ∧ dσ + B`, `H = −ℋ ∧ dσ + D` (`Cited.EnergySign`), a
2-form `F` has `E = −(F₀, F₁, F₂)`, `B = (F₃, F₄, F₅)`, and `H = κF` has
`ℋ = ((κF)₀, (κF)₁, (κF)₂)`, `D = ((κF)₃, (κF)₄, (κF)₅)`. The energy density
`u = ½ (E ∧ D + B ∧ ℋ)` is `½ energy κ F` times `dx¹ ∧ dx² ∧ dx³`, with
`energy κ F = Σᵢ (−Fᵢ (κF)ᵢ₊₃ + Fᵢ₊₃ (κF)ᵢ)` (`energy`). It uses sums, products and signs only.

**2. The energy of the duality response** (`resp α λ = αI + λJ₋`, the general response of an
interior generator, `DualityResponse` §1):
* `energy_resp`: `energy (αI + λJ₋) F = λ Σₖ Fₖ²`. The part `α` carries no energy.
* `positive_iff`: the energy is positive on every nonzero 2-form exactly when `λ > 0`;
  `negative_iff`: negative on every nonzero 2-form exactly when `λ < 0`. It is never indefinite.
* `root_selected`: of the two roots `J₋` and `−J₋` of `κ² = −1`, only `J₋` has positive energy.

**3. The orientation follows.** `parity_flips_energy`: the space inversion `par` of
`DualityOrientation` (which carries `J₋` to `−J₋`) carries the energy form to its negative, for
every response: `energy (par κ par) (par F) = −energy κ F`. So the same physical response read
through the two orientations of the identification has positive energy in exactly one of them.
`pauli_orientation`: the identification `v ↦ tI + xX + yY + zZ` sends `dx¹ ∧ dx² ∧ dx³` to the
Pauli frame with `XYZ = iI`, and space inversion to the frame with `XYZ = −iI`: the spatial
orientation is the sign of `i` in the matrix algebra. The time orientation is already fixed by the
derivation: the interior is the positive definite forms (`LorentzCone.timelike_iff_posDef`), so
`v ↦ −v`, which sends them to the negative definite forms, is excluded as well.

**4. The join.** `orientation_from_energy`: under `Cited.EnergySign.PositiveEnergy` (physical
responses have positive energy), a physical duality response `αI + λJ₋` has `λ > 0`. With
`Bridges.SpinorTwoForms` §5 and `DualityOrientation`, the identification of 4-vectors with
Hermitian forms is then fixed by the sandwich's data (the wedge pairing, the interior response and
the sign of its energy), together with the classical stabiliser of the Hodge star (not proved
here), up to a proper orthochronous Lorentz transformation and a positive scale.
The orientation is closed. The scale is the one gap left; it is the same gap as the Information
lane's vacuum condition for Unruh's `2π` (`OPEN.md`, target (i)).

**Prior work.** The decomposition `κ = α + λ #` (axion part `α`, admittance `λ`) and the positivity
of `λ` from the energy are in premetric electrodynamics (Obukhov–Hehl, arXiv:gr-qc/9904067 (Phys. Lett. B 458 (1999) 466); Rubilar–Obukhov–Hehl, arXiv:gr-qc/0109012; Hehl–Obukhov, arXiv:physics/0404101 (Found. Phys. 35 (2005) 2007–2025); Hehl–Obukhov, *Foundations of
Classical Electrodynamics*, Birkhäuser 2003, not re-opened here). So the selection of the root by
the energy is classical; this module adds the finite proof by order only and its consequence for
the orientation of the identification of 4-vectors with Hermitian forms.
-/
namespace ObeliskV6.Bridges.EnergyOrientation

open ObeliskV6.Forms.Gauss
open ObeliskV6.Forms.Gauss.GQ (I)
open ObeliskV6.Forms.HarmonicQuadruple (M2)
open ObeliskV6.Forms.Hermitian

abbrev F6 := Nat → Rat

/-- `J₋` on real 2-forms: `(J₋F)ᵢ = Fᵢ₊₃`, `(J₋F)ᵢ₊₃ = −Fᵢ` (`DualityResponse.jMinus`). -/
def jm (F : F6) : F6 := fun k => if k < 3 then F (k + 3) else if k < 6 then -F (k - 3) else 0

/-- `jm` has the matrix `DualityResponse.jMinus`. -/
theorem jm_matrix :
    ObeliskV6.Bridges.DualityResponse.six.all (fun r =>
      ObeliskV6.Bridges.DualityResponse.six.all fun c =>
        ObeliskV6.Bridges.DualityResponse.jMinus r c ==
          (if r < 3 ∧ c = r + 3 then 1 else if 3 ≤ r ∧ c + 3 = r then -1 else 0)) = true := by
  decide

/-- The response `αI + λJ₋`. -/
def resp (α l : Rat) (F : F6) : F6 := fun k => α * F k + l * jm F k

/-- Twice the energy density `E ∧ D + B ∧ ℋ`, in units of `dx¹ ∧ dx² ∧ dx³`. -/
def energy (κ : F6 → F6) (F : F6) : Rat :=
  (-F 0 * κ F 3 + F 3 * κ F 0) + (-F 1 * κ F 4 + F 4 * κ F 1) + (-F 2 * κ F 5 + F 5 * κ F 2)

def sumSq (F : F6) : Rat :=
  F 0 * F 0 + F 1 * F 1 + F 2 * F 2 + F 3 * F 3 + F 4 * F 4 + F 5 * F 5

theorem energy_resp (α l : Rat) (F : F6) : energy (resp α l) F = l * sumSq F := by
  simp only [energy, resp, jm, sumSq]; simp; grind

theorem sq_pos (a : Rat) (h : a ≠ 0) : 0 < a * a := by
  by_cases hl : a < 0
  · have h1 : 0 < -a := by grind
    have := Rat.mul_pos h1 h1; grind
  · have h1 : 0 < a := by grind
    exact Rat.mul_pos h1 h1

theorem sq_nn (a : Rat) : 0 ≤ a * a := by
  by_cases h : a = 0
  · subst h; grind
  · have := sq_pos a h; grind

theorem sumSq_pos (F : F6) (h : ∃ k, k < 6 ∧ F k ≠ 0) : 0 < sumSq F := by
  obtain ⟨k, hk, hF⟩ := h
  have h0 := sq_nn (F 0); have h1 := sq_nn (F 1); have h2 := sq_nn (F 2)
  have h3 := sq_nn (F 3); have h4 := sq_nn (F 4); have h5 := sq_nn (F 5)
  have hp := sq_pos (F k) hF
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  simp only [sumSq]
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> grind

/-- The 2-form `e₀₁`. -/
def e01 : F6 := fun k => if k = 0 then 1 else 0

theorem e01_ne : ∃ k, k < 6 ∧ e01 k ≠ 0 := ⟨0, by decide, by simp [e01]⟩

theorem sumSq_e01 : sumSq e01 = 1 := by simp [sumSq, e01]; grind

def PositiveOn (κ : F6 → F6) : Prop := ∀ F, (∃ k, k < 6 ∧ F k ≠ 0) → 0 < energy κ F

def NegativeOn (κ : F6 → F6) : Prop := ∀ F, (∃ k, k < 6 ∧ F k ≠ 0) → energy κ F < 0

/-- **Positive energy exactly for `λ > 0`.** -/
theorem positive_iff (α l : Rat) : PositiveOn (resp α l) ↔ 0 < l := by
  constructor
  · intro h
    have := h e01 e01_ne
    rw [energy_resp, sumSq_e01] at this; grind
  · intro hl F hF
    rw [energy_resp]; exact Rat.mul_pos hl (sumSq_pos F hF)

theorem negative_iff (α l : Rat) : NegativeOn (resp α l) ↔ l < 0 := by
  constructor
  · intro h
    have := h e01 e01_ne
    rw [energy_resp, sumSq_e01] at this; grind
  · intro hl F hF
    rw [energy_resp]
    have h1 : 0 < -l := by grind
    have := Rat.mul_pos h1 (sumSq_pos F hF); grind

/-- Of the two roots `±J₋`, only `J₋` has positive energy. -/
theorem root_selected : PositiveOn (resp 0 1) ∧ ¬ PositiveOn (resp 0 (-1)) := by
  rw [positive_iff, positive_iff]; constructor <;> decide

/-- Space inversion on 2-forms: `e₀ᵢ ↦ −e₀ᵢ`, `e_{jk} ↦ e_{jk}` (`DualityOrientation.par`). -/
def parF (F : F6) : F6 := fun k => if k < 3 then -F k else F k

theorem parity_flips_energy (κ : F6 → F6) (F : F6) :
    energy (fun G => parF (κ (parF G))) (parF F) = -energy κ F := by
  have e : parF (parF F) = F := by
    funext k; simp only [parF]; split <;> grind
  simp only [energy]; rw [e]; simp only [parF]; simp; grind

/-- The Pauli frame's orientation: `XYZ = iI`; under space inversion `(−X)(−Y)(−Z) = −iI`. -/
theorem pauli_orientation :
    (Xc.mul Yc).mul Zc = smulM I Ic ∧
      ((M2.neg Xc).mul (M2.neg Yc)).mul (M2.neg Zc) = smulM (-I) Ic := by
  have hI : I * I = -1 := GQ.I_sq
  simp only [Xc, Yc, Zc, Ic, M2.mul, M2.neg, smulM, M2.mk.injEq]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;> grind

/-- **The join.** Under the cited sign of the energy, a physical duality response has `λ > 0`:
the root `J₋`, hence the orientation, is fixed. -/
theorem orientation_from_energy (physical : (F6 → F6) → Prop)
    (hcite : ObeliskV6.Cited.EnergySign.PositiveEnergy physical PositiveOn)
    (α l : Rat) (hphys : physical (resp α l)) : 0 < l :=
  (positive_iff α l).mp (hcite _ hphys)

end ObeliskV6.Bridges.EnergyOrientation
