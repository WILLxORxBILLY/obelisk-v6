import Mathlib

/-!
# Any non-unique Gram completion leaves the untested pairs free

Mathlib. Ports are involutions `U i` in a real algebra; a certified pair `(i, j)` is a scalar
relation `U i U j + U j U i = 2 g_ij`, the Gram entry (`Forms.ResponseSufficiency`). Here the
pattern of certified pairs is any set `E` of pairs among any finite set of ports, which extends
`Forms.GramCompletion` (three ports, two certified pairs, and the witness `Z ⊗ I`, `X ⊗ I`, `Z ⊗ Z`).

* `realise`: every symmetric matrix `G` with unit diagonal is realised. In the Clifford algebra
  of the form `x ↦ xᵀ G x`, the generators `U i = ι(e_i)` are involutions with
  `U i U j + U j U i = 2 G_ij` for **every** pair.
* **`not_forced`**: if two such matrices `G, G'` agree on the certified pattern `E` and differ at
  an untested pair `(p, q)`, the ports `V i = (U i, U' i)` in the product of the two Clifford
  algebras are involutions. They meet every certified relation with the common scalar, and their
  untested anticommutator `V p V q + V q V p` is **not a scalar**.

So whenever the positive semidefinite completion of the certified data is not unique, the data
do not force the untested pairs: some realisation has a non-scalar untested anticommutator. The
direction where a unique completion forces scalars in every finite-dimensional realisation (the
three-port edge case is `GramCompletion.forced_scalar`) is not proved here.
-/

namespace ObeliskV6.Analysis.Substrate.GramRealisation

open CliffordAlgebra Matrix

variable {k : Type*} [Fintype k] [DecidableEq k]

/-- The quadratic form `x ↦ xᵀ G x`. -/
noncomputable def Q (G : Matrix k k ℝ) : QuadraticForm ℝ (k → ℝ) :=
  LinearMap.BilinMap.toQuadraticMap (Matrix.toLinearMap₂' ℝ G : LinearMap.BilinForm ℝ (k → ℝ))

/-- The port `U i = ι(e_i)` in the Clifford algebra of `G`. -/
noncomputable def U (G : Matrix k k ℝ) (i : k) : CliffordAlgebra (Q G) :=
  ι (Q G) (Pi.single i 1)

theorem form_single (G : Matrix k k ℝ) (i j : k) :
    (Matrix.toLinearMap₂' ℝ G : LinearMap.BilinForm ℝ (k → ℝ)) (Pi.single i 1) (Pi.single j 1)
      = G i j := by
  rw [Matrix.toLinearMap₂'_apply']; simp [Matrix.mulVec_single]

/-- **Realisation**: `U i U j + U j U i = 2 G_ij` for every pair. -/
theorem realise_pair (G : Matrix k k ℝ) (hG : Gᵀ = G) (i j : k) :
    U G i * U G j + U G j * U G i = (2 * G i j) • (1 : CliffordAlgebra (Q G)) := by
  unfold U
  rw [ι_mul_ι_add_swap, Q, LinearMap.BilinMap.polar_toQuadraticMap]
  rw [form_single, form_single]
  rw [Algebra.algebraMap_eq_smul_one]
  have : G j i = G i j := by simpa using congrFun (congrFun hG i) j
  rw [this]; ring_nf

/-- **Realisation**: with unit diagonal, each `U i` is an involution. -/
theorem realise_sq (G : Matrix k k ℝ) (hd : ∀ i, G i i = 1) (i : k) :
    U G i * U G i = 1 := by
  unfold U
  rw [ι_sq_scalar, Q, LinearMap.BilinMap.toQuadraticMap_apply]
  rw [form_single]
  rw [hd, map_one]

/-- **Any non-unique completion leaves the untested pair free.** -/
theorem not_forced (G G' : Matrix k k ℝ) (hG : Gᵀ = G) (hG' : G'ᵀ = G')
    (hd : ∀ i, G i i = 1) (hd' : ∀ i, G' i i = 1) (E : Set (k × k))
    (hE : ∀ e ∈ E, G e.1 e.2 = G' e.1 e.2) (p q : k) (hpq : G p q ≠ G' p q) :
    let V : k → CliffordAlgebra (Q G) × CliffordAlgebra (Q G') := fun i => (U G i, U G' i)
    (∀ i, V i * V i = 1) ∧
      (∀ e ∈ E, V e.1 * V e.2 + V e.2 * V e.1 = (2 * G e.1 e.2) • 1) ∧
      ¬ ∃ c : ℝ, V p * V q + V q * V p = c • 1 := by
  intro V
  refine ⟨fun i => Prod.ext (realise_sq G hd i) (realise_sq G' hd' i), fun e he => ?_, ?_⟩
  · refine Prod.ext ?_ ?_
    · simpa [V] using realise_pair G hG e.1 e.2
    · simpa [V, hE e he] using realise_pair G' hG' e.1 e.2
  · rintro ⟨c, hc⟩
    have h1 := congrArg Prod.fst hc
    have h2 := congrArg Prod.snd hc
    simp only [V, Prod.fst_add, Prod.snd_add, Prod.fst_mul, Prod.snd_mul, Prod.smul_fst,
      Prod.smul_snd, Prod.fst_one, Prod.snd_one] at h1 h2
    rw [realise_pair G hG, ← sub_eq_zero, ← sub_smul] at h1
    rw [realise_pair G' hG', ← sub_eq_zero, ← sub_smul] at h2
    have e1 := (smul_eq_zero.1 h1).resolve_right one_ne_zero
    have e2 := (smul_eq_zero.1 h2).resolve_right one_ne_zero
    exact hpq (by linarith)

end ObeliskV6.Analysis.Substrate.GramRealisation
