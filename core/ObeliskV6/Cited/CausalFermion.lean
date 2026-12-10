/-!
# Cited — causal fermion systems: the set `F`, the causal structure, the causal Lagrangian

Lean core only. Rules of the layer as in `Cited.ENO`. Read on 2026-12-10.

## The quotations

**Finster–Kleiner, arXiv:1502.03587** ("Causal Fermion Systems as a Candidate for a Unified Physical
Theory", J. Phys.: Conf. Ser. 626 (2015) 012020).
* Definition 1.1 (causal fermion system): "Given a parameter n∈ℕ (the spin dimension)", `F ⊂ L(H)`
  is "the set of all self-adjoint operators on H of finite rank, which (counting multiplicities)
  have at most n positive and at most n negative eigenvalues"; `ρ` is "a positive measure on F
  (the universal measure)".
* Section 1, before (1.1): "We introduce the spectral weight |.| of an operator as the sum of the
  absolute values of its eigenvalues." For `x, y ∈ F`, `xy` has rank at most `2n`, with
  eigenvalues `λ₁^{xy}, …, λ_{2n}^{xy}`.
* (1.1): "Next, the Lagrangian ℒ:ℱ×ℱ→ℝ_0^+ is defined by"
  `ℒ(x, y) := |(xy)²| − (1/(2n)) |xy|² = (1/(4n)) Σ_{i,j} (|λ_i^{xy}| − |λ_j^{xy}|)²`.
* Definition 1.2 (causal action principle): "The causal action 𝒮 is obtained by integrating the
  Lagrangian with respect to the universal measure", `𝒮(ρ) = ∬ ℒ(x, y) dρ(x) dρ(y)`.
* Definition 3.1 (causality): `x` and `y` are spacelike separated if "all the λ_j^{xy} have the same
  absolute value"; timelike if they "do not all have the same absolute value and are all real";
  lightlike if they "do not all have the same absolute value and are not all real".

The same definitions are Definitions 2.1 and 2.2 of Finster, "Causal Fermion Systems: A Primer for
Lorentzian Geometers", arXiv:1709.04781 (J. Phys.: Conf. Ser. 968 (2018) 012004).

## What is stated

* `lagrangian n a`: (1.1) for eigenvalues given by their absolute values `a = (|λᵢ|)`:
  `Σ aᵢ² − (Σ aᵢ)² / (2n)`.
* `Spacelike`, `Timelike`, `Lightlike`: Definition 3.1 on the list of absolute values and the
  proposition that all eigenvalues are real.
-/
namespace ObeliskV6.Cited.CausalFermion

/-- Finster–Kleiner (1.1), on the absolute values of the eigenvalues of `xy`. -/
def lagrangian (n : Nat) (a : List Rat) : Rat :=
  (a.map (fun x => x * x)).sum - (a.sum * a.sum) / (2 * n)

/-- Definition 3.1: all the eigenvalues have the same absolute value. -/
def Spacelike (a : List Rat) : Prop := ∀ x ∈ a, ∀ y ∈ a, x = y

/-- Definition 3.1: not all of the same absolute value, and all real. -/
def Timelike (allReal : Prop) (a : List Rat) : Prop := ¬ Spacelike a ∧ allReal

/-- Definition 3.1: not all of the same absolute value, and not all real. -/
def Lightlike (allReal : Prop) (a : List Rat) : Prop := ¬ Spacelike a ∧ ¬ allReal

end ObeliskV6.Cited.CausalFermion
