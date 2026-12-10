import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Obelisk.Readings.ConeJointPBH

/-!
# Analysis: no blind eigenvector implies no blind vector over time, on `Cone3D(n)`

Mathlib is used for linear algebra over `ℂ`: a nonzero subspace carried into itself by an
operator contains an eigenvector. Everything about the grid `Cone3D(n)` is imported from
`Obelisk.Readings.ConeJointPBH`. This file adds no distance, Hamiltonian, transport law or chart
to that reading. It adds the passage from rational vectors to complex ones, and one named
hypothesis, `SheetsDisjoint n`.

Before this file Lean had the eigenvector form only: an eigenvector of `L0 true n` that the
pooled sensor does not see is zero (`cone_pbh_of_sheet_disjoint`, over `ℚ`, under a hypothesis
on rational eigenvalues). Track T's claim is about time: a rational vector `v` with
`finePooled n (L0^k v) = 0` on every bin, for every `k`, is zero. Nothing joined the two.

Results
- `eq_zero_of_forall_pow_mem_ker`: over an algebraically closed field, in finite dimension, if
  no eigenvector of `L` lies in `ker R` then no nonzero `v` has `R (L^k v) = 0` for every `k`.
- `rational_blind_eq_zero_of_complex_pbh`: the same conclusion for a rational operator, from
  its complex eigenvectors at nonzero eigenvalues and its rational kernel.
- `cone_blind_over_time_eq_zero`: for `n ≥ 2`, **given `SheetsDisjoint n`**, a rational `v`
  with `finePooled n (L0^k v) = 0` for every `k` is zero on every valid site.
  `cone_blindFlag_all_eq_zero` is the same statement with `ConeBlindFlag`.
- `sheetsDisjoint_two`, `cone_blind_over_time_eq_zero_two`: at `n = 2` the hypothesis is proved
  and the statement holds with no hypothesis.

Not proved: `SheetsDisjoint n` for `n ≥ 3`. That is the two-sheet condition (S2) of `OPEN.md`,
Track T: no nonzero complex number is an eigenvalue of both sheet operators. It is checked
exactly at `n = 3..25` (`engine/arena/certs/s2/`). The theorem for `n ≥ 3` is conditional on it.

Detailed balance and self-adjointness are not used. The eigenvalue is allowed to be any complex
number, and `λ = 0` is handled by the rational two-sheet closure
`cone_L0_ker_cap_finePooled_eq_zero`, carried to `ℂ` by a left inverse.

Engine gate, run before the Lean was written (`engine/arena/check_certs.py`,
`check_pbh_krylov_gate`): Lean's `L0` and `finePooled` are the arena's generator and sensor,
not their transposes (`n = 2..6`); on `Cone3D(n)` hypothesis and conclusion hold at sizes; on
the rival `FlatMeridian(n)` both fail, since `ker R` is carried into itself by `L0`.
-/

namespace ObeliskV6.Analysis.KrylovPBH

/-! ## 1. Linear algebra: no blind eigenvector implies no blind vector over time -/

/-- Over an algebraically closed field, in finite dimension: if no eigenvector of `L` lies in
`ker R`, then no nonzero vector is sent into `ker R` by every power of `L`. -/
theorem eq_zero_of_forall_pow_mem_ker {K V U : Type*} [Field K] [IsAlgClosed K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] [AddCommGroup U] [Module K U]
    (L : Module.End K V) (R : V →ₗ[K] U)
    (hpbh : ∀ (μ : K) (w : V), L w = μ • w → R w = 0 → w = 0)
    (v : V) (hv : ∀ k : ℕ, R ((L ^ k) v) = 0) : v = 0 := by
  let W : Submodule K V := ⨅ k : ℕ, LinearMap.ker (R ∘ₗ (L ^ k))
  have hmem : ∀ w : V, w ∈ W ↔ ∀ k : ℕ, R ((L ^ k) w) = 0 := by
    intro w
    simp only [W, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.comp_apply]
  have hW : ∀ w ∈ W, L w ∈ W := by
    intro w hw
    rw [hmem] at hw ⊢
    intro k
    have h := hw (k + 1)
    rwa [pow_succ, mul_apply_eq_comp] at h
  by_contra hne
  have hvW : v ∈ W := (hmem v).mpr hv
  have : Nontrivial W := ⟨⟨⟨v, hvW⟩, 0, fun h => hne (congrArg Subtype.val h)⟩⟩
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (L.restrict hW)
  obtain ⟨w, hw⟩ := hμ.exists_hasEigenvector
  have h1 : L (w : V) = μ • (w : V) := by
    have h := congrArg Subtype.val hw.apply_eq_smul
    simpa using h
  have h2 : R (w : V) = 0 := by
    have h := (hmem w).mp w.2 0
    simpa using h
  exact hw.2 (Subtype.ext (hpbh μ w h1 h2))

/-! ## 2. From a rational operator to its complex eigenvectors -/

section Rational
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

private theorem toLin'_map_cast {m n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix m n ℚ) (u : n → ℚ) :
    Matrix.toLin' (M.map (algebraMap ℚ ℂ)) (fun j => (u j : ℂ)) =
      fun i => ((Matrix.toLin' M u i : ℚ) : ℂ) := by
  funext i
  simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct]

/-- A complex operator pair that extends a rational pair `(f, r)` has no common kernel vector
when the rational pair has none. -/
theorem complex_ker_trivial_of_rational
    (f : (ι → ℚ) →ₗ[ℚ] (ι → ℚ)) (r : (ι → ℚ) →ₗ[ℚ] (κ → ℚ))
    (F : (ι → ℂ) →ₗ[ℂ] (ι → ℂ)) (Rr : (ι → ℂ) →ₗ[ℂ] (κ → ℂ))
    (hF : ∀ v : ι → ℚ, F (fun i => (v i : ℂ)) = fun i => ((f v i : ℚ) : ℂ))
    (hR : ∀ v : ι → ℚ, Rr (fun i => (v i : ℂ)) = fun j => ((r v j : ℚ) : ℂ))
    (hker : ∀ v : ι → ℚ, f v = 0 → r v = 0 → v = 0)
    (w : ι → ℂ) (h1 : F w = 0) (h2 : Rr w = 0) : w = 0 := by
  have hinj : LinearMap.ker (f.prod r) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro v hv
    have hv' := Prod.ext_iff.mp hv
    exact hker v hv'.1 hv'.2
  obtain ⟨h, hh⟩ := (f.prod r).exists_leftInverse_of_injective hinj
  let g1 : (ι → ℚ) →ₗ[ℚ] (ι → ℚ) := h ∘ₗ LinearMap.inl ℚ (ι → ℚ) (κ → ℚ)
  let g2 : (κ → ℚ) →ₗ[ℚ] (ι → ℚ) := h ∘ₗ LinearMap.inr ℚ (ι → ℚ) (κ → ℚ)
  have hsplit : ∀ v : ι → ℚ, g1 (f v) + g2 (r v) = v := by
    intro v
    have hv := LinearMap.congr_fun hh v
    have e : ((f v, r v) : (ι → ℚ) × (κ → ℚ)) =
        LinearMap.inl ℚ (ι → ℚ) (κ → ℚ) (f v) + LinearMap.inr ℚ (ι → ℚ) (κ → ℚ) (r v) := by simp
    simp only [g1, g2, LinearMap.comp_apply]
    rw [← map_add, ← e]
    simpa using hv
  let G : (ι → ℂ) →ₗ[ℂ] (ι → ℂ) :=
    Matrix.toLin' ((LinearMap.toMatrix' g1).map (algebraMap ℚ ℂ)) ∘ₗ F +
      Matrix.toLin' ((LinearMap.toMatrix' g2).map (algebraMap ℚ ℂ)) ∘ₗ Rr
  have hcast : ∀ v : ι → ℚ, G (fun i => (v i : ℂ)) = fun i => (v i : ℂ) := by
    intro v
    simp only [G, LinearMap.add_apply, LinearMap.comp_apply, hF, hR, toLin'_map_cast,
      Matrix.toLin'_toMatrix']
    funext i
    have hi := congrFun (hsplit v) i
    simp only [Pi.add_apply] at hi ⊢
    exact_mod_cast hi
  have hG : G = LinearMap.id := by
    apply LinearMap.pi_ext
    intro i x
    have hx : (Pi.single i x : ι → ℂ) = x • (fun j => ((Pi.single i (1 : ℚ) : ι → ℚ) j : ℂ)) := by
      funext j
      by_cases hij : j = i
      · subst hij; simp
      · simp [hij]
    rw [hx, map_smul, hcast]
    rfl
  have hw : w = G w := by rw [hG]; rfl
  rw [hw]
  simp [G, h1, h2]

/-- **Rational blind vectors from complex eigenvectors.** Let `(f, r)` be a rational operator
and sensor on `ι → ℚ`, and `(F, Rr)` complex-linear maps that agree with them on rational
vectors. If the rational pair has no common kernel vector, and no complex eigenvector of `F`
with nonzero eigenvalue lies in `ker Rr`, then a rational `v` with `r (f^k v) = 0` for every
`k` is zero. -/
theorem rational_blind_eq_zero_of_complex_pbh
    (f : (ι → ℚ) →ₗ[ℚ] (ι → ℚ)) (r : (ι → ℚ) →ₗ[ℚ] (κ → ℚ))
    (F : (ι → ℂ) →ₗ[ℂ] (ι → ℂ)) (Rr : (ι → ℂ) →ₗ[ℂ] (κ → ℂ))
    (hF : ∀ v : ι → ℚ, F (fun i => (v i : ℂ)) = fun i => ((f v i : ℚ) : ℂ))
    (hR : ∀ v : ι → ℚ, Rr (fun i => (v i : ℂ)) = fun j => ((r v j : ℚ) : ℂ))
    (hker : ∀ v : ι → ℚ, f v = 0 → r v = 0 → v = 0)
    (hpbh : ∀ μ : ℂ, μ ≠ 0 → ∀ w : ι → ℂ, F w = μ • w → Rr w = 0 → w = 0)
    (v : ι → ℚ) (hv : ∀ k : ℕ, r ((f ^ k) v) = 0) : v = 0 := by
  have hpow : ∀ k : ℕ, (F ^ k) (fun i => (v i : ℂ)) = fun i => (((f ^ k) v i : ℚ) : ℂ) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', mul_apply_eq_comp, ih, hF, pow_succ', mul_apply_eq_comp]
  have hblind : ∀ k : ℕ, Rr ((F ^ k) (fun i => (v i : ℂ))) = 0 := by
    intro k
    rw [hpow k, hR, hv k]
    funext j
    simp
  have h0 := eq_zero_of_forall_pow_mem_ker F Rr (fun μ w h1 h2 => by
    by_cases hμ : μ = 0
    · subst hμ
      rw [zero_smul] at h1
      exact complex_ker_trivial_of_rational f r F Rr hF hR hker w h1 h2
    · exact hpbh μ hμ w h1 h2) _ hblind
  funext i
  have hi := congrFun h0 i
  simpa using hi

end Rational

/-! ## 3. The two sheets of `Cone3D(n)` on a finite index set -/

open Obelisk.Readings.ProductChannel Obelisk.Readings.ConeReductions
open Obelisk.Readings.ConeSpectralPBH Obelisk.Readings.ConePBHClosure
open Obelisk.Readings.ConeJointPBH

/-- The cells of the triangle `T_n = {(p, q) : q ≤ p < n}`. -/
abbrev Tri (n : ℕ) : Type := {x : Fin n × Fin n // x.2 ≤ x.1}

section Poly
variable {α : Type} [Lean.Grind.CommRing α]

/-- A function on `T_n`, extended by zero to all pairs of naturals. -/
def extTri {n : ℕ} (u : Tri n → α) (p q : ℕ) : α :=
  if h : q ≤ p ∧ p < n then u ⟨(⟨p, h.2⟩, ⟨q, Nat.lt_of_le_of_lt h.1 h.2⟩), h.1⟩ else 0

theorem extTri_cell {n : ℕ} (u : Tri n → α) (x : Tri n) :
    extTri u (x.1.1 : ℕ) (x.1.2 : ℕ) = u x := by
  unfold extTri
  rw [dite_eq_left ⟨x.2, x.1.1.2⟩]

theorem extTri_of_inTri {n : ℕ} (u : Tri n → α) (p q : ℕ) (h : inTri n p q) :
    extTri u p q = u ⟨(⟨p, h.2⟩, ⟨q, Nat.lt_of_le_of_lt h.1 h.2⟩), h.1⟩ := by
  unfold extTri
  exact dite_eq_left h

theorem extTri_add {n : ℕ} (u v : Tri n → α) (p q : ℕ) :
    extTri (fun y => u y + v y) p q = extTri u p q + extTri v p q := by
  unfold extTri
  split
  · rfl
  · grind

theorem extTri_mul_left {n : ℕ} (c : α) (u : Tri n → α) (p q : ℕ) :
    extTri (fun y => c * u y) p q = c * extTri u p q := by
  unfold extTri
  split
  · rfl
  · grind

theorem extTri_map {n : ℕ} (φ : RatHom α) (u : Tri n → ℚ) (p q : ℕ) :
    extTri (fun y => φ.toFun (u y)) p q = φ.toFun (extTri u p q) := by
  unfold extTri
  split
  · rfl
  · exact φ.map_zero.symm

theorem triOp_add (n : ℕ) (C : ℕ → ℕ → ℕ → ℕ → α) (u v : ℕ → ℕ → α) (p q : ℕ) :
    triOp n C (fun a b => u a b + v a b) p q = triOp n C u p q + triOp n C v p q := by
  unfold triOp
  rw [← sumTri_add]
  apply sumTri_congr
  intro a b _
  grind

theorem triOp_mul_left (n : ℕ) (C : ℕ → ℕ → ℕ → ℕ → α) (c : α) (u : ℕ → ℕ → α) (p q : ℕ) :
    triOp n C (fun a b => c * u a b) p q = c * triOp n C u p q := by
  unfold triOp
  rw [← sumTri_mul_left]
  apply sumTri_congr
  intro a b _
  grind

theorem triP_add (half : α) (n : ℕ) (u v : ℕ → ℕ → α) (k : ℕ) :
    triP half n (fun a b => u a b + v a b) k = triP half n u k + triP half n v k := by
  unfold triP
  by_cases hk : k < n
  · rw [ite_eq_left hk, ite_eq_left hk, ite_eq_left hk]
    have hs : sumTri n (fun p q =>
          ((if p = k then (1 : α) else 0) + (if q = k then (1 : α) else 0)) * (u p q + v p q)) =
        sumTri n (fun p q =>
          ((if p = k then (1 : α) else 0) + (if q = k then (1 : α) else 0)) * u p q) +
        sumTri n (fun p q =>
          ((if p = k then (1 : α) else 0) + (if q = k then (1 : α) else 0)) * v p q) := by
      rw [← sumTri_add]
      apply sumTri_congr
      intro p q _
      grind
    rw [hs]
    grind
  · rw [ite_eq_right hk, ite_eq_right hk, ite_eq_right hk]
    grind

theorem triP_mul_left (half : α) (n : ℕ) (c : α) (u : ℕ → ℕ → α) (k : ℕ) :
    triP half n (fun a b => c * u a b) k = c * triP half n u k := by
  unfold triP
  by_cases hk : k < n
  · rw [ite_eq_left hk, ite_eq_left hk]
    have hs : sumTri n (fun p q =>
          ((if p = k then (1 : α) else 0) + (if q = k then (1 : α) else 0)) * (c * u p q)) =
        c * sumTri n (fun p q =>
          ((if p = k then (1 : α) else 0) + (if q = k then (1 : α) else 0)) * u p q) := by
      rw [← sumTri_mul_left]
      apply sumTri_congr
      intro p q _
      grind
    rw [hs]
    grind
  · rw [ite_eq_right hk, ite_eq_right hk]
    grind

theorem ratHom_map_triOp (φ : RatHom α) (n : ℕ) (K : ℕ → ℕ → ℕ → ℕ → ℚ) (u : ℕ → ℕ → ℚ)
    (p q : ℕ) :
    φ.toFun (triOp n K u p q) =
      triOp n (liftKernel φ.toFun K) (fun a b => φ.toFun (u a b)) p q := by
  unfold triOp
  rw [φ.map_sumTri]
  apply sumTri_congr
  intro a b _
  rw [φ.map_mul]
  rfl

theorem ratHom_map_triP (φ : RatHom α) (n : ℕ) (u : ℕ → ℕ → ℚ) (k : ℕ) :
    φ.toFun (triP (1 / 2 : ℚ) n u k) =
      triP (φ.toFun (1 / 2 : ℚ)) n (fun a b => φ.toFun (u a b)) k := by
  unfold triP
  by_cases hk : k < n
  · rw [ite_eq_left hk, ite_eq_left hk, φ.map_mul, φ.map_sumTri]
    congr 1
    apply sumTri_congr
    intro p q _
    rw [φ.map_mul, φ.map_add]
    by_cases h1 : p = k <;> by_cases h2 : q = k <;>
      simp only [h1, h2, ite_true, ite_false, φ.map_one, φ.map_zero]
  · rw [ite_eq_right hk, ite_eq_right hk, φ.map_zero]

/-- The two sheet operators, acting on a pair of functions on `T_n`: the exterior sheet, and
the interior sheet with its two indices exchanged. -/
def sheetPair (φ : RatHom α) (n : ℕ) (w : Tri n ⊕ Tri n → α) : Tri n ⊕ Tri n → α
  | Sum.inl x => triOp n (liftKernel φ.toFun (sheetLEKernel n))
      (extTri fun y => w (Sum.inl y)) (x.1.1 : ℕ) (x.1.2 : ℕ)
  | Sum.inr x => triOp n (liftKernel φ.toFun (sheetLITKernel n))
      (extTri fun y => w (Sum.inr y)) (x.1.1 : ℕ) (x.1.2 : ℕ)

/-- The pooled sensor on such a pair: the sum of the two sheets' `triP`. -/
def pooledPair (φ : RatHom α) (n : ℕ) (w : Tri n ⊕ Tri n → α) (k : Fin n) : α :=
  triP (φ.toFun (1 / 2 : ℚ)) n (extTri fun y => w (Sum.inl y)) (k : ℕ) +
    triP (φ.toFun (1 / 2 : ℚ)) n (extTri fun y => w (Sum.inr y)) (k : ℕ)

theorem sheetPair_add (φ : RatHom α) (n : ℕ) (w w' : Tri n ⊕ Tri n → α) :
    sheetPair φ n (fun i => w i + w' i) = fun i => sheetPair φ n w i + sheetPair φ n w' i := by
  funext i
  cases i with
  | inl x =>
    simp only [sheetPair]
    rw [← triOp_add]
    apply triOp_congr
    intro a b _
    exact extTri_add _ _ a b
  | inr x =>
    simp only [sheetPair]
    rw [← triOp_add]
    apply triOp_congr
    intro a b _
    exact extTri_add _ _ a b

theorem sheetPair_mul_left (φ : RatHom α) (n : ℕ) (c : α) (w : Tri n ⊕ Tri n → α) :
    sheetPair φ n (fun i => c * w i) = fun i => c * sheetPair φ n w i := by
  funext i
  cases i with
  | inl x =>
    simp only [sheetPair]
    rw [← triOp_mul_left]
    apply triOp_congr
    intro a b _
    exact extTri_mul_left c _ a b
  | inr x =>
    simp only [sheetPair]
    rw [← triOp_mul_left]
    apply triOp_congr
    intro a b _
    exact extTri_mul_left c _ a b

theorem pooledPair_add (φ : RatHom α) (n : ℕ) (w w' : Tri n ⊕ Tri n → α) :
    pooledPair φ n (fun i => w i + w' i) = fun k => pooledPair φ n w k + pooledPair φ n w' k := by
  funext k
  simp only [pooledPair]
  have hE := triP_add (φ.toFun (1 / 2 : ℚ)) n (extTri fun y => w (Sum.inl y))
    (extTri fun y => w' (Sum.inl y)) (k : ℕ)
  have hI := triP_add (φ.toFun (1 / 2 : ℚ)) n (extTri fun y => w (Sum.inr y))
    (extTri fun y => w' (Sum.inr y)) (k : ℕ)
  rw [triP_congr _ n _ _ (fun a b _ => extTri_add (fun y => w (Sum.inl y)) (fun y => w' (Sum.inl y)) a b),
    triP_congr _ n _ _ (fun a b _ => extTri_add (fun y => w (Sum.inr y)) (fun y => w' (Sum.inr y)) a b),
    hE, hI]
  grind

theorem pooledPair_mul_left (φ : RatHom α) (n : ℕ) (c : α) (w : Tri n ⊕ Tri n → α) :
    pooledPair φ n (fun i => c * w i) = fun k => c * pooledPair φ n w k := by
  funext k
  simp only [pooledPair]
  rw [triP_congr _ n _ _ (fun a b _ => extTri_mul_left c (fun y => w (Sum.inl y)) a b),
    triP_congr _ n _ _ (fun a b _ => extTri_mul_left c (fun y => w (Sum.inr y)) a b),
    triP_mul_left, triP_mul_left]
  grind

theorem sheetPair_map (φ : RatHom α) (n : ℕ) (v : Tri n ⊕ Tri n → ℚ) :
    sheetPair φ n (fun i => φ.toFun (v i)) = fun i => φ.toFun (sheetPair RatHom.id n v i) := by
  funext i
  cases i with
  | inl x =>
    simp only [sheetPair]
    have h := ratHom_map_triOp φ n (sheetLEKernel n) (extTri fun y => v (Sum.inl y))
      (x.1.1 : ℕ) (x.1.2 : ℕ)
    refine Eq.trans ?_ h.symm
    apply triOp_congr
    intro a b _
    exact extTri_map φ _ a b
  | inr x =>
    simp only [sheetPair]
    have h := ratHom_map_triOp φ n (sheetLITKernel n) (extTri fun y => v (Sum.inr y))
      (x.1.1 : ℕ) (x.1.2 : ℕ)
    refine Eq.trans ?_ h.symm
    apply triOp_congr
    intro a b _
    exact extTri_map φ _ a b

theorem pooledPair_map (φ : RatHom α) (n : ℕ) (v : Tri n ⊕ Tri n → ℚ) :
    pooledPair φ n (fun i => φ.toFun (v i)) = fun k => φ.toFun (pooledPair RatHom.id n v k) := by
  funext k
  simp only [pooledPair]
  have hE := ratHom_map_triP φ n (extTri fun y => v (Sum.inl y)) (k : ℕ)
  have hI := ratHom_map_triP φ n (extTri fun y => v (Sum.inr y)) (k : ℕ)
  rw [triP_congr _ n _ _ (fun a b _ => extTri_map φ (fun y => v (Sum.inl y)) a b),
    triP_congr _ n _ _ (fun a b _ => extTri_map φ (fun y => v (Sum.inr y)) a b)]
  have hsum := φ.map_add (triP (1 / 2 : ℚ) n (extTri fun y => v (Sum.inl y)) (k : ℕ))
    (triP (1 / 2 : ℚ) n (extTri fun y => v (Sum.inr y)) (k : ℕ))
  rw [hE, hI] at hsum
  exact hsum.symm

end Poly

/-! ## 4. The rational pair, the complex pair, and the theorem on `Cone3D(n)` -/

/-- The embedding of `ℚ` in `ℂ`, as a `RatHom`. -/
def ratHomComplex : RatHom ℂ where
  toFun := fun q => (q : ℂ)
  map_zero := Rat.cast_zero
  map_one := Rat.cast_one
  map_add := Rat.cast_add
  map_mul := Rat.cast_mul

/-- **The two-sheet condition (S2) at size `n`.** No nonzero complex number is an eigenvalue
of both sheet operators `sheetLE n` and `sheetLIT n`. Proved here at `n = 2`
(`sheetsDisjoint_two`), and at `n = 3, 4` in `KrylovPBHSmall`; checked exactly at
`n = 3..25` (`engine/arena/certs/s2/`). -/
def SheetsDisjoint (n : ℕ) : Prop :=
  ∀ lam : ℂ, lam ≠ 0 →
    ¬ (HasSheetEig ratHomComplex n lam (sheetLEKernel n) ∧
       HasSheetEig ratHomComplex n lam (sheetLITKernel n))

/-- The two sheet operators over `ℚ`, as a linear map. -/
def sheetPairQ (n : ℕ) : (Tri n ⊕ Tri n → ℚ) →ₗ[ℚ] (Tri n ⊕ Tri n → ℚ) where
  toFun := sheetPair RatHom.id n
  map_add' := fun w w' => sheetPair_add RatHom.id n w w'
  map_smul' := fun c w => sheetPair_mul_left RatHom.id n c w

/-- The pooled sensor over `ℚ`, as a linear map. -/
def pooledPairQ (n : ℕ) : (Tri n ⊕ Tri n → ℚ) →ₗ[ℚ] (Fin n → ℚ) where
  toFun := pooledPair RatHom.id n
  map_add' := fun w w' => pooledPair_add RatHom.id n w w'
  map_smul' := fun c w => pooledPair_mul_left RatHom.id n c w

/-- The two sheet operators over `ℂ`, as a linear map. -/
noncomputable def sheetPairC (n : ℕ) : (Tri n ⊕ Tri n → ℂ) →ₗ[ℂ] (Tri n ⊕ Tri n → ℂ) where
  toFun := sheetPair ratHomComplex n
  map_add' := fun w w' => sheetPair_add ratHomComplex n w w'
  map_smul' := fun c w => sheetPair_mul_left ratHomComplex n c w

/-- The pooled sensor over `ℂ`, as a linear map. -/
noncomputable def pooledPairC (n : ℕ) : (Tri n ⊕ Tri n → ℂ) →ₗ[ℂ] (Fin n → ℂ) where
  toFun := pooledPair ratHomComplex n
  map_add' := fun w w' => pooledPair_add ratHomComplex n w w'
  map_smul' := fun c w => pooledPair_mul_left ratHomComplex n c w

/-- A two-sided vector, read on the two sheets: exterior as it is, interior with its two
indices exchanged. -/
def res (n : ℕ) (v : Vec) : Tri n ⊕ Tri n → ℚ
  | Sum.inl x => v Side.E (x.1.1 : ℕ) (x.1.2 : ℕ)
  | Sum.inr x => v Side.I (x.1.2 : ℕ) (x.1.1 : ℕ)

/-- A pair of functions on `T_n`, as a two-sided vector that is zero off the valid sites. -/
def unres (n : ℕ) (u : Tri n ⊕ Tri n → ℚ) : Vec := fun s i j =>
  match s with
  | Side.E => extTri (fun y => u (Sum.inl y)) i j
  | Side.I => extTri (fun y => u (Sum.inr y)) j i

theorem res_unres (n : ℕ) (u : Tri n ⊕ Tri n → ℚ) : res n (unres n u) = u := by
  funext i
  cases i with
  | inl x => exact extTri_cell (fun y => u (Sum.inl y)) x
  | inr x => exact extTri_cell (fun y => u (Sum.inr y)) x

/-- On the valid sites, `L0 true n` is the pair of sheet operators. -/
theorem res_L0 (n : ℕ) (hn : 1 ≤ n) (v : Vec) :
    res n (L0 true n v) = sheetPairQ n (res n v) := by
  funext i
  cases i with
  | inl x =>
    have hpq : inTri n (x.1.1 : ℕ) (x.1.2 : ℕ) := ⟨x.2, x.1.1.2⟩
    change L0 true n v Side.E (x.1.1 : ℕ) (x.1.2 : ℕ) =
      triOp n (liftKernel RatHom.id.toFun (sheetLEKernel n))
        (extTri fun y => res n v (Sum.inl y)) (x.1.1 : ℕ) (x.1.2 : ℕ)
    rw [L0_E_eq_sheetLE n hn v _ _ hpq, sheetLE_eq_triOp n hn _ _ _ hpq]
    apply triOp_congr
    intro a b hab
    exact (extTri_of_inTri (fun y => res n v (Sum.inl y)) a b hab).symm
  | inr x =>
    have hpq : inTri n (x.1.1 : ℕ) (x.1.2 : ℕ) := ⟨x.2, x.1.1.2⟩
    change L0 true n v Side.I (x.1.2 : ℕ) (x.1.1 : ℕ) =
      triOp n (liftKernel RatHom.id.toFun (sheetLITKernel n))
        (extTri fun y => res n v (Sum.inr y)) (x.1.1 : ℕ) (x.1.2 : ℕ)
    rw [L0_I_eq_sheetLIT n hn v _ _ hpq, sheetLIT_eq_triOp n hn _ _ _ hpq]
    apply triOp_congr
    intro a b hab
    exact (extTri_of_inTri (fun y => res n v (Sum.inr y)) a b hab).symm

/-- `finePooled` is the pooled sensor of the pair. -/
theorem pooledPairQ_res (n : ℕ) (v : Vec) (k : Fin n) :
    pooledPairQ n (res n v) k = finePooled n v (k : ℕ) := by
  rw [finePooled_eq_triP n v (k : ℕ)]
  change triP (1 / 2 : ℚ) n (extTri fun y => res n v (Sum.inl y)) (k : ℕ) +
      triP (1 / 2 : ℚ) n (extTri fun y => res n v (Sum.inr y)) (k : ℕ) = _
  have hE : ∀ a b, inTri n a b →
      extTri (fun y => res n v (Sum.inl y)) a b = v Side.E a b := by
    intro a b hab
    exact extTri_of_inTri _ a b hab
  have hI : ∀ a b, inTri n a b →
      extTri (fun y => res n v (Sum.inr y)) a b = v Side.I b a := by
    intro a b hab
    exact extTri_of_inTri _ a b hab
  rw [triP_congr _ n _ _ hE, triP_congr _ n _ _ hI]

theorem res_iterOp (n : ℕ) (hn : 1 ≤ n) (v : Vec) (k : ℕ) :
    res n (iterOp (L0 true n) k v) = ((sheetPairQ n) ^ k) (res n v) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ← ih]
    exact res_L0 n hn _

/-- Over `ℚ` the pair has no common kernel vector: the two-sheet `λ = 0` closure. -/
theorem sheetPairQ_ker (n : ℕ) (hn : 2 ≤ n) (u : Tri n ⊕ Tri n → ℚ)
    (h1 : sheetPairQ n u = 0) (h2 : pooledPairQ n u = 0) : u = 0 := by
  have hn1 : 1 ≤ n := by omega
  have hL : res n (L0 true n (unres n u)) = 0 := by
    rw [res_L0 n hn1, res_unres, h1]
  have hzero := cone_L0_ker_cap_finePooled_eq_zero n hn (unres n u)
    (by
      intro s i j hs
      cases s with
      | E =>
        exact congrFun hL (Sum.inl ⟨(⟨i, hs.2⟩, ⟨j, Nat.lt_of_le_of_lt hs.1 hs.2⟩), hs.1⟩)
      | I =>
        exact congrFun hL (Sum.inr ⟨(⟨j, hs.2⟩, ⟨i, Nat.lt_of_le_of_lt hs.1 hs.2⟩), hs.1⟩))
    (by
      intro k hk
      have h := pooledPairQ_res n (unres n u) ⟨k, hk⟩
      rw [res_unres, h2] at h
      exact h.symm)
  funext i
  have hi := congrFun (res_unres n u) i
  rw [← hi]
  cases i with
  | inl x => exact hzero Side.E _ _ ⟨x.2, x.1.1.2⟩
  | inr x => exact hzero Side.I _ _ ⟨x.2, x.1.1.2⟩

theorem sheetPairC_cast (n : ℕ) (v : Tri n ⊕ Tri n → ℚ) :
    sheetPairC n (fun i => (v i : ℂ)) = fun i => ((sheetPairQ n v i : ℚ) : ℂ) :=
  sheetPair_map ratHomComplex n v

theorem pooledPairC_cast (n : ℕ) (v : Tri n ⊕ Tri n → ℚ) :
    pooledPairC n (fun i => (v i : ℂ)) = fun k => ((pooledPairQ n v k : ℚ) : ℂ) :=
  pooledPair_map ratHomComplex n v

/-- Over `ℂ`, at a nonzero eigenvalue: a blind eigenvector of the pair is zero when the two
sheets share no nonzero eigenvalue. This is `sheets_pbh_of_disjoint` on the finite index set. -/
theorem sheetPairC_pbh (n : ℕ) (hn : 2 ≤ n) (hS2 : SheetsDisjoint n) (μ : ℂ) (hμ : μ ≠ 0)
    (w : Tri n ⊕ Tri n → ℂ) (h1 : sheetPairC n w = μ • w) (h2 : pooledPairC n w = 0) :
    w = 0 := by
  have hcellE : ∀ p q (hpq : inTri n p q),
      extTri (fun y => w (Sum.inl y)) p q =
        w (Sum.inl ⟨(⟨p, hpq.2⟩, ⟨q, Nat.lt_of_le_of_lt hpq.1 hpq.2⟩), hpq.1⟩) := by
    intro p q hpq
    exact extTri_of_inTri _ p q hpq
  have hcellI : ∀ p q (hpq : inTri n p q),
      extTri (fun y => w (Sum.inr y)) p q =
        w (Sum.inr ⟨(⟨p, hpq.2⟩, ⟨q, Nat.lt_of_le_of_lt hpq.1 hpq.2⟩), hpq.1⟩) := by
    intro p q hpq
    exact extTri_of_inTri _ p q hpq
  have hzero := sheets_pbh_of_disjoint ratHomComplex n hn μ
    (extTri fun y => w (Sum.inl y)) (extTri fun y => w (Sum.inr y))
    (fun a b h => mul_eq_zero.mp h)
    (by
      intro p q hpq
      rw [hcellE p q hpq]
      exact congrFun h1 (Sum.inl ⟨(⟨p, hpq.2⟩, ⟨q, Nat.lt_of_le_of_lt hpq.1 hpq.2⟩), hpq.1⟩))
    (by
      intro p q hpq
      rw [hcellI p q hpq]
      exact congrFun h1 (Sum.inr ⟨(⟨p, hpq.2⟩, ⟨q, Nat.lt_of_le_of_lt hpq.1 hpq.2⟩), hpq.1⟩))
    (by
      intro k hk
      exact congrFun h2 ⟨k, hk⟩)
    (hS2 μ hμ)
  funext i
  cases i with
  | inl x =>
    have h := hzero.1 _ _ ⟨x.2, x.1.1.2⟩
    rwa [extTri_cell] at h
  | inr x =>
    have h := hzero.2 _ _ ⟨x.2, x.1.1.2⟩
    rwa [extTri_cell] at h

/-- **No blind vector over time on `Cone3D(n)`, given the two-sheet condition.**
Let `n ≥ 2` and suppose the two sheet operators share no nonzero complex eigenvalue
(`SheetsDisjoint n`, the condition (S2)). If a rational two-sided vector `v` has
`finePooled n (L0^k v) = 0` on every bin for every `k`, then `v` is zero on every valid site.

For `n ≥ 3` the hypothesis `SheetsDisjoint n` is not proved; this theorem is conditional on it.
At `n = 2` it is proved (`cone_blind_over_time_eq_zero_two`). -/
theorem cone_blind_over_time_eq_zero (n : ℕ) (hn : 2 ≤ n) (hS2 : SheetsDisjoint n) (v : Vec)
    (hblind : ∀ k m, m < n → finePooled n (iterOp (L0 true n) k v) m = 0) :
    ∀ s i j, validSite n s i j → v s i j = 0 := by
  have hn1 : 1 ≤ n := by omega
  have h := rational_blind_eq_zero_of_complex_pbh (sheetPairQ n) (pooledPairQ n)
    (sheetPairC n) (pooledPairC n) (sheetPairC_cast n) (pooledPairC_cast n)
    (sheetPairQ_ker n hn) (sheetPairC_pbh n hn hS2) (res n v)
    (by
      intro k
      rw [← res_iterOp n hn1 v k]
      funext m
      rw [pooledPairQ_res]
      exact hblind k m m.2)
  intro s i j hs
  cases s with
  | E => exact congrFun h (Sum.inl ⟨(⟨i, hs.2⟩, ⟨j, Nat.lt_of_le_of_lt hs.1 hs.2⟩), hs.1⟩)
  | I => exact congrFun h (Sum.inr ⟨(⟨j, hs.2⟩, ⟨i, Nat.lt_of_le_of_lt hs.1 hs.2⟩), hs.1⟩)

/-- The same statement in the vocabulary of `ConeBlindFlag`: a vector in every `W_k` is zero. -/
theorem cone_blindFlag_all_eq_zero (n : ℕ) (hn : 2 ≤ n) (hS2 : SheetsDisjoint n) (v : Vec)
    (hv : ∀ k, ConeBlindFlag n k v) :
    ∀ s i j, validSite n s i j → v s i j = 0 :=
  cone_blind_over_time_eq_zero n hn hS2 v (fun k m hm => hv k k (Nat.le_refl k) m hm)

/-! ## 5. Size 2: the two-sheet condition holds, so the theorem is unconditional there -/

private theorem volE_cast_ne_zero (a b : ℕ) : ((volE 2 a b : ℚ) : ℂ) ≠ 0 := by
  exact_mod_cast (volE_pos 2 a b (by omega)).ne'

private theorem volIT_cast_ne_zero (a b : ℕ) : ((volIT 2 a b : ℚ) : ℂ) ≠ 0 := by
  exact_mod_cast (volIT_pos 2 a b (by omega)).ne'

/-- A nonzero eigenvalue of `sheetLE 2` over `ℂ` is a root of `3λ² + 23λ + 40`. -/
theorem sheetLE_two_eigenvalue (lam : ℂ) (hlam : lam ≠ 0)
    (h : HasSheetEig ratHomComplex 2 lam (sheetLEKernel 2)) :
    3 * lam ^ 2 + 23 * lam + 40 = 0 := by
  obtain ⟨u, heig, p, q, hpq, hne⟩ := h
  have e00 := sheetLE_eigen_density_eq ratHomComplex 2 (by omega) lam u heig 0 0
    ⟨Nat.le_refl 0, by omega⟩
  have e10 := sheetLE_eigen_density_eq ratHomComplex 2 (by omega) lam u heig 1 0
    ⟨by omega, by omega⟩
  have e11 := sheetLE_eigen_density_eq ratHomComplex 2 (by omega) lam u heig 1 1
    ⟨Nat.le_refl 1, by omega⟩
  simp only [ratHomComplex] at e00 e10 e11
  norm_num at e00 e10 e11
  by_contra hpoly
  have hchar : lam * (3 * lam ^ 2 + 23 * lam + 40) * (u 0 0 * ((volE 2 0 0 : ℚ) : ℂ)⁻¹) = 0 := by
    linear_combination (6 * lam ^ 2 + 22 * lam + 8) * e00 + (4 * lam + 8) * e10 + 8 * e11
  have hx00 : u 0 0 * ((volE 2 0 0 : ℚ) : ℂ)⁻¹ = 0 := by
    rcases mul_eq_zero.mp hchar with h1 | h1
    · rcases mul_eq_zero.mp h1 with h2 | h2
      · exact absurd h2 hlam
      · exact absurd h2 hpoly
    · exact h1
  have hx10 : u 1 0 * ((volE 2 1 0 : ℚ) : ℂ)⁻¹ = 0 := by
    linear_combination (-1 / 2 : ℂ) * e00 + (lam / 4 + 1) * hx00
  have hx11 : u 1 1 * ((volE 2 1 1 : ℚ) : ℂ)⁻¹ = 0 := by
    linear_combination (-1 / 3 : ℂ) * e10 + ((3 * lam + 5) / 3) * hx10 - (2 / 3 : ℂ) * hx00
  have hcell : (p = 0 ∧ q = 0) ∨ (p = 1 ∧ q = 0) ∨ (p = 1 ∧ q = 1) := by
    unfold inTri at hpq
    omega
  have hzero : ∀ a b, u a b * ((volE 2 a b : ℚ) : ℂ)⁻¹ = 0 → u a b = 0 := by
    intro a b hab
    rcases mul_eq_zero.mp hab with h1 | h1
    · exact h1
    · exact absurd (inv_eq_zero.mp h1) (volE_cast_ne_zero a b)
  rcases hcell with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hne (hzero 0 0 hx00)
  · exact hne (hzero 1 0 hx10)
  · exact hne (hzero 1 1 hx11)

/-- A nonzero eigenvalue of `sheetLIT 2` over `ℂ` is a root of `3λ² + 19λ + 24`. -/
theorem sheetLIT_two_eigenvalue (lam : ℂ) (hlam : lam ≠ 0)
    (h : HasSheetEig ratHomComplex 2 lam (sheetLITKernel 2)) :
    3 * lam ^ 2 + 19 * lam + 24 = 0 := by
  obtain ⟨u, heig, p, q, hpq, hne⟩ := h
  have e00 := sheetLIT_eigen_density_eq ratHomComplex 2 (by omega) lam u heig 0 0
    ⟨Nat.le_refl 0, by omega⟩
  have e10 := sheetLIT_eigen_density_eq ratHomComplex 2 (by omega) lam u heig 1 0
    ⟨by omega, by omega⟩
  have e11 := sheetLIT_eigen_density_eq ratHomComplex 2 (by omega) lam u heig 1 1
    ⟨Nat.le_refl 1, by omega⟩
  simp only [ratHomComplex] at e00 e10 e11
  norm_num at e00 e10 e11
  by_contra hpoly
  have hchar : lam * (3 * lam ^ 2 + 19 * lam + 24) * (u 0 0 * ((volIT 2 0 0 : ℚ) : ℂ)⁻¹) = 0 := by
    linear_combination (6 * lam ^ 2 + 26 * lam + 8) * e00 + (6 * lam + 8) * e10 + 8 * e11
  have hy00 : u 0 0 * ((volIT 2 0 0 : ℚ) : ℂ)⁻¹ = 0 := by
    rcases mul_eq_zero.mp hchar with h1 | h1
    · rcases mul_eq_zero.mp h1 with h2 | h2
      · exact absurd h2 hlam
      · exact absurd h2 hpoly
    · exact h1
  have hy10 : u 1 0 * ((volIT 2 1 0 : ℚ) : ℂ)⁻¹ = 0 := by
    linear_combination (-1 : ℂ) * e00 + (lam / 2 + 1) * hy00
  have hy11 : u 1 1 * ((volIT 2 1 1 : ℚ) : ℂ)⁻¹ = 0 := by
    linear_combination (-1 / 2 : ℂ) * e10 + ((lam + 3) / 2) * hy10 - (1 / 2 : ℂ) * hy00
  have hcell : (p = 0 ∧ q = 0) ∨ (p = 1 ∧ q = 0) ∨ (p = 1 ∧ q = 1) := by
    unfold inTri at hpq
    omega
  have hzero : ∀ a b, u a b * ((volIT 2 a b : ℚ) : ℂ)⁻¹ = 0 → u a b = 0 := by
    intro a b hab
    rcases mul_eq_zero.mp hab with h1 | h1
    · exact h1
    · exact absurd (inv_eq_zero.mp h1) (volIT_cast_ne_zero a b)
  rcases hcell with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hne (hzero 0 0 hy00)
  · exact hne (hzero 1 0 hy10)
  · exact hne (hzero 1 1 hy11)

/-- **The two-sheet condition at `n = 2`.** From
`(3λ + 7)(3λ² + 23λ + 40) − (3λ + 11)(3λ² + 19λ + 24) = 16`. -/
theorem sheetsDisjoint_two : SheetsDisjoint 2 := by
  intro lam hlam hboth
  have hE := sheetLE_two_eigenvalue lam hlam hboth.1
  have hI := sheetLIT_two_eigenvalue lam hlam hboth.2
  have h16 : (16 : ℂ) = 0 := by
    linear_combination (3 * lam + 7) * hE - (3 * lam + 11) * hI
  norm_num at h16

/-- **No blind vector over time on `Cone3D(2)`**, with no hypothesis. -/
theorem cone_blind_over_time_eq_zero_two (v : Vec)
    (hblind : ∀ k m, m < 2 → finePooled 2 (iterOp (L0 true 2) k v) m = 0) :
    ∀ s i j, validSite 2 s i j → v s i j = 0 :=
  cone_blind_over_time_eq_zero 2 (by omega) sheetsDisjoint_two v hblind

end ObeliskV6.Analysis.KrylovPBH
