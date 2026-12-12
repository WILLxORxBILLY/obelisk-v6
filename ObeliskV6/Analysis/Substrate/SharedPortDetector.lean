import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.Complex.Polynomial.Basic
import ObeliskV6.Forms.TracelessThree

/-!
# Analysis — the detector of a shared port: Shemesh's criterion

Mathlib. Continues `Forms.TracelessThree` (the rung `n = 3`: sharing one port gives a singular
commutator, but a singular commutator can come from two elements with no shared port), whose next
item is a detector of a shared port at `n = 3`: a common eigenvector.

* `shemesh`: over an algebraically closed field, two endomorphisms `A`, `B` of a
  finite-dimensional space have a common eigenvector exactly when the subspace
  `N = ⋂_{k, l ≥ 1} ker [Aᵏ, Bˡ]` is nonzero (Shemesh 1984, *Common eigenvectors of two
  matrices*, Linear Algebra Appl. 62; proved here, not cited). The commutator alone does not
  decide it (that is the closed half of `TracelessThree`); all the commutators of powers do.
* `N_invariant`: `A` and `B` keep `N` and commute on it.
* `common_of_commuting`: commuting endomorphisms on a nonzero invariant subspace have a common
  eigenvector there.
* `shemesh_matrix`: the same for complex `n × n` matrices, so in particular for the `3 × 3`
  changes of directions of the rung `n = 3`: a shared port exists exactly when some nonzero
  vector is killed by every `[Aᵏ, Bˡ]`.
-/

namespace ObeliskV6.Analysis.Substrate.SharedPortDetector

open Module

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

/-- `N = ⋂_{k, l ≥ 1} ker [Aᵏ, Bˡ]`. -/
def N (A B : End K V) : Submodule K V :=
  ⨅ k : ℕ, ⨅ l : ℕ, LinearMap.ker (A ^ (k + 1) * B ^ (l + 1) - B ^ (l + 1) * A ^ (k + 1))

theorem mem_N (A B : End K V) (v : V) :
    v ∈ N A B ↔ ∀ k l : ℕ, (A ^ (k + 1)) ((B ^ (l + 1)) v) = (B ^ (l + 1)) ((A ^ (k + 1)) v) := by
  simp only [N, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, mul_apply_eq_comp,
    sub_eq_zero]

/-- **`A` and `B` keep `N` and commute on it.** -/
theorem N_invariant (A B : End K V) :
    (∀ v ∈ N A B, A v ∈ N A B) ∧ (∀ v ∈ N A B, B v ∈ N A B) ∧
      (∀ v ∈ N A B, A (B v) = B (A v)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    rw [mem_N] at hv ⊢
    intro k l
    have h1 := hv 0 l
    have h2 := hv (k + 1) l
    simp only [zero_add, pow_one] at h1
    calc (A ^ (k + 1)) ((B ^ (l + 1)) (A v)) = (A ^ (k + 1)) (A ((B ^ (l + 1)) v)) := by rw [h1]
      _ = (A ^ (k + 1 + 1)) ((B ^ (l + 1)) v) := by
          rw [← mul_apply_eq_comp (A ^ (k + 1)), ← pow_succ]
      _ = (B ^ (l + 1)) ((A ^ (k + 1 + 1)) v) := h2
      _ = (B ^ (l + 1)) ((A ^ (k + 1)) (A v)) := by
          rw [← mul_apply_eq_comp (A ^ (k + 1)), ← pow_succ]
  · intro v hv
    rw [mem_N] at hv ⊢
    intro k l
    have h1 := hv k 0
    have h2 := hv k (l + 1)
    simp only [zero_add, pow_one] at h1
    calc (A ^ (k + 1)) ((B ^ (l + 1)) (B v)) = (A ^ (k + 1)) ((B ^ (l + 1 + 1)) v) := by
          rw [← mul_apply_eq_comp (B ^ (l + 1)), ← pow_succ]
      _ = (B ^ (l + 1 + 1)) ((A ^ (k + 1)) v) := h2
      _ = (B ^ (l + 1)) (B ((A ^ (k + 1)) v)) := by
          rw [← mul_apply_eq_comp (B ^ (l + 1)), ← pow_succ]
      _ = (B ^ (l + 1)) ((A ^ (k + 1)) (B v)) := by rw [← h1]
  · intro v hv
    have := (mem_N A B v).1 hv 0 0
    simpa using this

/-- **Commuting endomorphisms on a nonzero invariant subspace have a common eigenvector there.** -/
theorem common_of_commuting [IsAlgClosed K] [FiniteDimensional K V] (A B : End K V)
    (W : Submodule K V) (hW : W ≠ ⊥) (hA : ∀ v ∈ W, A v ∈ W) (hB : ∀ v ∈ W, B v ∈ W)
    (hc : ∀ v ∈ W, A (B v) = B (A v)) :
    ∃ v ∈ W, v ≠ 0 ∧ ∃ α β : K, A v = α • v ∧ B v = β • v := by
  have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hW
  let Ar : End K W := A.restrict hA
  let Br : End K W := B.restrict hB
  obtain ⟨α, hα⟩ := Module.End.exists_eigenvalue Ar
  let E := Ar.eigenspace α
  have hE : E ≠ ⊥ := Module.End.hasEigenvalue_iff.mp hα
  have hBE : ∀ w ∈ E, Br w ∈ E := by
    intro w hw
    rw [Module.End.mem_eigenspace_iff] at hw ⊢
    apply Subtype.ext
    have := hc w w.2
    simp only [Ar, Br, LinearMap.restrict_apply, SetLike.val_smul] at hw ⊢
    have hw' : A (w : V) = α • (w : V) := by
      have := congrArg Subtype.val hw; simpa using this
    rw [this, hw', map_smul]
  have : Nontrivial E := Submodule.nontrivial_iff_ne_bot.mpr hE
  obtain ⟨β, hβ⟩ := Module.End.exists_eigenvalue (Br.restrict hBE)
  obtain ⟨u, hu⟩ := hβ.exists_hasEigenvector
  refine ⟨((u : W) : V), (u : W).2, ?_, α, β, ?_, ?_⟩
  · intro h0
    apply hu.2
    apply Subtype.ext; apply Subtype.ext; simpa using h0
  · have := (u : W) |> fun w => (Module.End.mem_eigenspace_iff.mp u.2)
    have := congrArg Subtype.val this
    simpa [Ar] using this
  · have h := Module.End.mem_eigenspace_iff.mp hu.1
    have := congrArg (fun x : E => ((x : W) : V)) h
    simpa [Br] using this

/-- **Shemesh's criterion.** -/
theorem shemesh [IsAlgClosed K] [FiniteDimensional K V] (A B : End K V) :
    (∃ v : V, v ≠ 0 ∧ ∃ α β : K, A v = α • v ∧ B v = β • v) ↔ N A B ≠ ⊥ := by
  constructor
  · rintro ⟨v, hv, α, β, hA, hB⟩ hbot
    apply hv
    have hmem : v ∈ N A B := by
      rw [mem_N]
      intro k l
      have pA : ∀ j : ℕ, (A ^ j) v = α ^ j • v := by
        intro j; induction j with
        | zero => simp
        | succ j ih => rw [pow_succ, mul_apply_eq_comp, hA, map_smul, ih, smul_smul, pow_succ,
            mul_comm]
      have pB : ∀ j : ℕ, (B ^ j) v = β ^ j • v := by
        intro j; induction j with
        | zero => simp
        | succ j ih => rw [pow_succ, mul_apply_eq_comp, hB, map_smul, ih, smul_smul, pow_succ,
            mul_comm]
      rw [pB, map_smul, pA, map_smul, pB, smul_smul, smul_smul, mul_comm]
    rw [hbot] at hmem
    exact (Submodule.mem_bot K).mp hmem
  · intro hN
    obtain ⟨h1, h2, h3⟩ := N_invariant A B
    obtain ⟨v, -, hv, α, β, hA, hB⟩ := common_of_commuting A B (N A B) hN h1 h2 h3
    exact ⟨v, hv, α, β, hA, hB⟩

/-- **For complex matrices**: `A`, `B` share an eigenvector exactly when some nonzero vector is
killed by every `[Aᵏ, Bˡ]`, `k, l ≥ 1`. At `n = 3` this is the shared-port detector. -/
theorem shemesh_matrix (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ) :
    (∃ v : Fin n → ℂ, v ≠ 0 ∧ ∃ α β : ℂ, A.mulVec v = α • v ∧ B.mulVec v = β • v) ↔
      ∃ v : Fin n → ℂ, v ≠ 0 ∧ ∀ k l : ℕ,
        (A ^ (k + 1) * B ^ (l + 1)).mulVec v = (B ^ (l + 1) * A ^ (k + 1)).mulVec v := by
  have key := shemesh (Matrix.toLin' A) (Matrix.toLin' B)
  simp only [Matrix.toLin'_apply] at key
  rw [key, Submodule.ne_bot_iff]
  constructor
  · rintro ⟨v, hv, hv0⟩
    refine ⟨v, hv0, fun k l => ?_⟩
    have := (mem_N _ _ v).1 hv k l
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    simpa [← Matrix.toLin'_pow, Matrix.toLin'_apply] using this
  · rintro ⟨v, hv0, hv⟩
    refine ⟨v, ?_, hv0⟩
    rw [mem_N]
    intro k l
    have := hv k l
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at this
    simpa [← Matrix.toLin'_pow, Matrix.toLin'_apply] using this

end ObeliskV6.Analysis.Substrate.SharedPortDetector
