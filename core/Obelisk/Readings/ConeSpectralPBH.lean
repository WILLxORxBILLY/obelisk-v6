import Obelisk.Readings.ConeReductions

/-!
# Reading: Part 3 spectral PBH reductions for `Cone3D(n)` single and two-sheet operators

Lean core only (`Obelisk.*` + Lean core; zero Mathlib/Physlib).
Inherits the discrete `Cone3D(n)` transport generator `L0`, 1D path generator `K1D`,
meridian pooled sensor `finePooled`, grid defect `coneD`, single-sheet operators
`sheetLE` / `sheetLIT`, triangle sensor `triP`, and Schur operator `schurOp` from
`ProductChannel`, `Observability`, and `ConeReductions`, and adds:

1. **Schur-Defect Outer Compatibility (`schur_outer_defect_compat_LE`,
   `schur_outer_defect_compat_LIT`, all `n ≥ 2`)**:
   On the Schur lift `v_O = -P_O⁻¹ P_I v_I` of an eigenvector `S_C v_I = λ v_I`,
   `P_O ((C v)_O - λ v_O) = coneD_C v`, hence `C v = λ v ∧ triP v = 0 ↔ S_C v_I = λ v_I ∧ coneD_C v = 0`.
2. **Exact Density-Coordinate Defect Identities (`bondCoord_coneDE_density`,
   `bondCoord_coneDIT_density`, all `n ≥ 2`)**:
   In density coordinates `x(p, q) = u(p, q) / volE(p, q)` (`L_E`) and
   `y(p, q) = u(p, q) / volIT(p, q)` (`L_I^T`), all `(2j + 1)` / `(2j + 3)` weights cancel:
   * `4n * bondCoord (coneDE n u) j = ∑_{q ≤ j} (x j q + x (j + 1) q)` (`j + 1 < n`),
   * `4n * bondCoord (coneDIT n u) j = ∑_{p = j + 1}^{n - 1} (y p j + y p (j + 1))` (`j + 1 < n`).
3. **General-`n` Triangular Spectral-Restriction & Partial PBH Closure for `sheetLE`**
   (polymorphic over `[Lean.Grind.CommRing α]` with a ring homomorphism `φ : Rat → α`,
   covering `ℚ`, `ℝ`, `ℂ`, `ℚ̄`):
   * Forward parameterization in `p` forces any blind nonzero-eigenvalue pair `(λ, v)` to satisfy
     `φ(2j + 1) * λ + φ(8(j + 1)) = 0` for some `0 ≤ j < n - 1` (`sheetLE_blind_no_other_eigenvalue`).
   * Exact exclusion of `j = 0` (`λ = -8`, `sheetLE_blind_neg8_eq_zero`) via the closed-form
     interior profile `(-1)^{p - q} (2q + 1)` and `sumTo_alt_odd`.
   * Exact exclusion of `(n - 1)/2 ≤ j ≤ n - 2` (`sheetLE_blind_upper_j_eq_zero`) via anti-diagonal
     propagation from `(j, j)` and single-term `triP` nonvanishing at `q₀ = 2j - (n - 1)`.
   * Unconditional PBH closure of `sheetLE 2` and `sheetLE 3` (`sheetLE_pbh_n2`, `sheetLE_pbh_n3`).
4. **General-`n` Triangular Spectral-Restriction & Partial PBH Closure for `sheetLIT`**:
   * Backward-in-`q` parameterization forces any blind nonzero-eigenvalue pair `(λ, v)` to satisfy
     `φ(2j + 3) * λ + φ(8(j + 1)) = 0` for some `0 ≤ j < n - 1` (`sheetLIT_blind_eigenvalue_restriction`,
     which states it together with the lower-`j` exclusion below as `n ≤ 2j + 2`).
   * Exact exclusion of `0 ≤ j ≤ (n - 3)/2` (`sheetLIT_blind_lower_j_eq_zero`) via anti-diagonal
     support vanishing and single-term `triP` nonvanishing at `k = 2j + 2`.
   * Unconditional PBH closure of `sheetLIT 2` (`sheetLIT_pbh_n2`) and full two-sheet `Cone3D(2)`
     PBH closure (`cone_pbh_n2`).
5. **Blind-Candidate Spectral Separation (`sheetLE_sheetLIT_candidates_disjoint`)**:
   `-8(j + 1)/(2j + 1) < -4 < -8(k + 1)/(2k + 3)` for all `j, k : Nat`.
-/
namespace Obelisk.Readings.ConeSpectralPBH

open Obelisk Obelisk.EndpointKernel Obelisk.Readings.CellPermanent
open Obelisk.Readings.ProductChannel Obelisk.Readings.Observability
open Obelisk.Readings.ConeReductions

/-! ## 1. Single-Sheet Embeddings, Defects, and Schur-Defect Outer Compatibility -/

/-- Embed a triangle array `u : Nat → Nat → Rat` onto `Side.E` of `Cone3D`. -/
def sheetE_Vec (u : Nat → Nat → Rat) : Vec :=
  fun s p q => match s with | Side.E => u p q | Side.I => 0

/-- Embed a transposed triangle array `u : Nat → Nat → Rat` onto `Side.I` of `Cone3D`. -/
def sheetIT_Vec (u : Nat → Nat → Rat) : Vec :=
  fun s i j => match s with | Side.E => 0 | Side.I => u j i

/-- Single-sheet grid defect `coneDE` for `sheetLE`. -/
def coneDE (n : Nat) (u : Nat → Nat → Rat) (k : Nat) : Rat :=
  coneD n (sheetE_Vec u) k

/-- Single-sheet grid defect `coneDIT` for `sheetLIT`. -/
def coneDIT (n : Nat) (u : Nat → Nat → Rat) (k : Nat) : Rat :=
  coneD n (sheetIT_Vec u) k

private theorem colL0_E_to_I_zero' (n a b p q : Nat) :
    colL0 true n Side.E a b Side.I p q = 0 := by
  have hIE : Side.I ≠ Side.E := by decide
  unfold colL0 dipole addVec scaleVec unitVec zeroVec
  dsimp only
  split <;> split <;> split <;> split <;> simp [hIE]

private theorem colL0_I_to_E_zero' (n a b p q : Nat) :
    colL0 true n Side.I a b Side.E p q = 0 := by
  have hEI : Side.E ≠ Side.I := by decide
  unfold colL0 dipole addVec scaleVec unitVec zeroVec
  dsimp only
  split <;> split <;> split <;> split <;> simp [hEI]

private theorem triP_zero_of_zero (n : Nat) (k : Nat) :
    triP (1 / 2 : Rat) n (fun _ _ => (0 : Rat)) k = 0 := by
  unfold triP
  split
  · rw [sumTri_zero n _ (fun _ _ _ => by grind)]; grind
  · rfl

theorem finePooled_sheetE_Vec (n : Nat) (u : Nat → Nat → Rat) (k : Nat) :
    finePooled n (sheetE_Vec u) k = triP (1 / 2 : Rat) n u k := by
  rw [finePooled_eq_triP n (sheetE_Vec u) k]
  have hz : triP (1 / 2 : Rat) n (fun a b => sheetE_Vec u Side.I b a) k = 0 := by
    simpa [sheetE_Vec] using triP_zero_of_zero n k
  rw [hz]
  simp [sheetE_Vec]

theorem finePooled_sheetIT_Vec (n : Nat) (u : Nat → Nat → Rat) (k : Nat) :
    finePooled n (sheetIT_Vec u) k = triP (1 / 2 : Rat) n u k := by
  rw [finePooled_eq_triP n (sheetIT_Vec u) k]
  have hz : triP (1 / 2 : Rat) n (fun a b => sheetIT_Vec u Side.E a b) k = 0 := by
    simpa [sheetIT_Vec] using triP_zero_of_zero n k
  rw [hz]
  simp [sheetIT_Vec]

theorem L0_sheetE_Vec_E (n : Nat) (hn : 1 ≤ n) (u : Nat → Nat → Rat)
    (p q : Nat) (hpq : inTri n p q) :
    L0 true n (sheetE_Vec u) Side.E p q = sheetLE n u p q := by
  rw [L0_E_eq_sheetLE n hn (sheetE_Vec u) p q hpq]
  rfl

theorem L0_sheetE_Vec_I (n : Nat) (u : Nat → Nat → Rat) (p q : Nat) :
    L0 true n (sheetE_Vec u) Side.I p q = 0 := by
  unfold L0 applyCols
  apply sumSites_zero; intro s a b _
  cases s with
  | E => rw [colL0_E_to_I_zero']; grind
  | I => simp [sheetE_Vec]

theorem L0_sheetIT_Vec_I (n : Nat) (hn : 1 ≤ n) (u : Nat → Nat → Rat)
    (p q : Nat) (hpq : inTri n p q) :
    L0 true n (sheetIT_Vec u) Side.I q p = sheetLIT n u p q := by
  rw [L0_I_eq_sheetLIT n hn (sheetIT_Vec u) p q hpq]
  rfl

theorem L0_sheetIT_Vec_E (n : Nat) (u : Nat → Nat → Rat) (p q : Nat) :
    L0 true n (sheetIT_Vec u) Side.E p q = 0 := by
  unfold L0 applyCols
  apply sumSites_zero; intro s a b _
  cases s with
  | E => simp [sheetIT_Vec]
  | I => rw [colL0_I_to_E_zero']; grind

theorem triP_sheetLE_decomp (n : Nat) (hn : 1 ≤ n) (u : Nat → Nat → Rat) (k : Nat) :
    triP (1 / 2 : Rat) n (sheetLE n u) k =
      K1D false n (triP (1 / 2 : Rat) n u) k + coneDE n u k := by
  have h1 : triP (1 / 2 : Rat) n (sheetLE n u) k = finePooled n (L0 true n (sheetE_Vec u)) k := by
    rw [finePooled_eq_triP n (L0 true n (sheetE_Vec u)) k]
    have hE : triP (1 / 2 : Rat) n (fun a b => L0 true n (sheetE_Vec u) Side.E a b) k =
        triP (1 / 2 : Rat) n (sheetLE n u) k :=
      triP_congr (1 / 2 : Rat) n _ _ (fun p q hpq => L0_sheetE_Vec_E n hn u p q hpq) k
    have hI : triP (1 / 2 : Rat) n (fun a b => L0 true n (sheetE_Vec u) Side.I b a) k = 0 := by
      rw [triP_congr (1 / 2 : Rat) n _ (fun _ _ => (0 : Rat))
        (fun p q _ => L0_sheetE_Vec_I n u q p) k]
      exact triP_zero_of_zero n k
    rw [hE, hI]; grind
  rw [h1, finePooled_L0_cone_decomp]
  have hK : K1D false n (finePooled n (sheetE_Vec u)) k =
      K1D false n (triP (1 / 2 : Rat) n u) k :=
    K1D_congr false n _ _ (fun c _ => finePooled_sheetE_Vec n u c) k
  rw [hK]; rfl

theorem triP_sheetLIT_decomp (n : Nat) (hn : 1 ≤ n) (u : Nat → Nat → Rat) (k : Nat) :
    triP (1 / 2 : Rat) n (sheetLIT n u) k =
      K1D false n (triP (1 / 2 : Rat) n u) k + coneDIT n u k := by
  have h1 : triP (1 / 2 : Rat) n (sheetLIT n u) k = finePooled n (L0 true n (sheetIT_Vec u)) k := by
    rw [finePooled_eq_triP n (L0 true n (sheetIT_Vec u)) k]
    have hE : triP (1 / 2 : Rat) n (fun a b => L0 true n (sheetIT_Vec u) Side.E a b) k = 0 := by
      rw [triP_congr (1 / 2 : Rat) n _ (fun _ _ => (0 : Rat))
        (fun p q _ => L0_sheetIT_Vec_E n u p q) k]
      exact triP_zero_of_zero n k
    have hI : triP (1 / 2 : Rat) n (fun a b => L0 true n (sheetIT_Vec u) Side.I b a) k =
        triP (1 / 2 : Rat) n (sheetLIT n u) k :=
      triP_congr (1 / 2 : Rat) n _ _ (fun p q hpq => L0_sheetIT_Vec_I n hn u p q hpq) k
    rw [hE, hI]; grind
  rw [h1, finePooled_L0_cone_decomp]
  have hK : K1D false n (finePooled n (sheetIT_Vec u)) k =
      K1D false n (triP (1 / 2 : Rat) n u) k :=
    K1D_congr false n _ _ (fun c _ => finePooled_sheetIT_Vec n u c) k
  rw [hK]; rfl

/-- Helper: Schur lift vector `v` from interior `vI` via `v_O = - P_O⁻¹ P_I v_I`. -/
def schurLift (n : Nat) (vI : Nat → Nat → Rat) (p q : Nat) : Rat :=
  if p + 1 = n then - POInvApply n (triPI (1 / 2 : Rat) n vI) q else vI p q

theorem triP_schurLift_zero (n : Nat) (hn : 1 ≤ n) (vI : Nat → Nat → Rat)
    (k : Nat) (hk : k < n) :
    triP (1 / 2 : Rat) n (schurLift n vI) k = 0 := by
  have hhalf : (2 : Rat) * (1 / 2 : Rat) = 1 := by grind
  rw [triP_eq_triPI_add_triPO (1 / 2 : Rat) hhalf n hn (schurLift n vI) k hk]
  have hpi : triPI (1 / 2 : Rat) n (schurLift n vI) k = triPI (1 / 2 : Rat) n vI k := by
    apply triPI_congr; intro p q hpq
    have hne : p + 1 ≠ n := by have := hpq.2; omega
    simp [schurLift, hne]
  have hpo : triPO (1 / 2 : Rat) n (schurLift n vI) k = - triPI (1 / 2 : Rat) n vI k := by
    unfold triPO POApply
    simp only [hk, ↓reduceIte]
    have hcongr : sumToG n (fun j => PO (1 / 2 : Rat) n k j * schurLift n vI (n - 1) j) =
        - sumToG n (fun j => PO (1 / 2 : Rat) n k j * POInvApply n (triPI (1 / 2 : Rat) n vI) j) := by
      rw [← sumToG_neg]
      apply sumToG_congr; intro j _
      have hlast : n - 1 + 1 = n := by omega
      simp [schurLift, hlast]; grind
    rw [hcongr]
    have happ := POApply_POInvApply (1 / 2 : Rat) hhalf n hn (triPI (1 / 2 : Rat) n vI) k hk
    unfold POApply at happ
    simp only [hk, ↓reduceIte] at happ
    rw [happ]
  rw [hpi, hpo]; grind

private theorem triP_add (n : Nat) (u v : Nat → Nat → Rat) (k : Nat) :
    triP (1 / 2 : Rat) n (fun p q => u p q + v p q) k =
      triP (1 / 2 : Rat) n u k + triP (1 / 2 : Rat) n v k := by
  unfold triP
  split
  · have hsum : sumTri n (fun p q =>
        ((if p = k then (1 : Rat) else 0) + (if q = k then 1 else 0)) * (u p q + v p q)) =
        sumTri n (fun p q =>
          ((if p = k then (1 : Rat) else 0) + (if q = k then 1 else 0)) * u p q) +
        sumTri n (fun p q =>
          ((if p = k then (1 : Rat) else 0) + (if q = k then 1 else 0)) * v p q) := by
      rw [← sumTri_add]; apply sumTri_congr; intro p q _; grind
    rw [hsum]; grind
  · grind

private theorem triP_sub (n : Nat) (u v : Nat → Nat → Rat) (k : Nat) :
    triP (1 / 2 : Rat) n (fun p q => u p q - v p q) k =
      triP (1 / 2 : Rat) n u k - triP (1 / 2 : Rat) n v k := by
  unfold triP
  split
  · have hsum : sumTri n (fun p q =>
        ((if p = k then (1 : Rat) else 0) + (if q = k then 1 else 0)) * (u p q - v p q)) =
        sumTri n (fun p q =>
          ((if p = k then (1 : Rat) else 0) + (if q = k then 1 else 0)) * u p q) -
        sumTri n (fun p q =>
          ((if p = k then (1 : Rat) else 0) + (if q = k then 1 else 0)) * v p q) := by
      rw [← sumTri_sub]; apply sumTri_congr; intro p q _; grind
    rw [hsum]; grind
  · grind

private theorem triP_scale {β : Type} [Lean.Grind.CommRing β] (half : β)
    (n : Nat) (c : β) (u : Nat → Nat → β) (k : Nat) :
    triP half n (fun p q => c * u p q) k = c * triP half n u k := by
  unfold triP
  split
  · have hsum : sumTri n (fun p q =>
        ((if p = k then (1 : β) else 0) + (if q = k then 1 else 0)) * (c * u p q)) =
        c * sumTri n (fun p q =>
          ((if p = k then (1 : β) else 0) + (if q = k then 1 else 0)) * u p q) := by
      rw [← sumTri_mul_left]; apply sumTri_congr; intro p q _; grind
    rw [hsum]; grind
  · grind

private theorem triOp_schurLift_eq_schurOp (n : Nat) (hn : 1 ≤ n)
    (C : Nat → Nat → Nat → Nat → Rat) (vI : Nat → Nat → Rat)
    (p q : Nat) :
    triOp n C (schurLift n vI) p q = schurOp (1 / 2 : Rat) n C vI p q := by
  unfold triOp schurOp
  rw [sumTri_split_outer n hn]
  have h1 : sumIntTri n (fun a b => C p q a b * schurLift n vI a b) =
      sumIntTri n (fun a b => C p q a b * vI a b) := by
    apply sumIntTri_congr; intro a b hab
    have hne : a + 1 ≠ n := by have := hab.2; omega
    simp [schurLift, hne]
  have h2 : sumToG n (fun j => C p q (n - 1) j * schurLift n vI (n - 1) j) =
      - sumToG n (fun j => C p q (n - 1) j * POInvApply n (triPI (1 / 2 : Rat) n vI) j) := by
    rw [← sumToG_neg]
    apply sumToG_congr; intro j _
    have hlast : n - 1 + 1 = n := by omega
    simp [schurLift, hlast]; grind
  rw [h1, h2]; grind

/-- **Schur-Defect Outer Compatibility (`sheetLE`, all `n ≥ 2`):**
on the Schur lift `v = schurLift n vI` of an interior eigenvector `S_{L_E} vI = λ vI`,
`P_O ((L_E v)_O - λ v_O) = coneDE n v`, so `v` lifts to an eigenvector of `L_E` iff `coneDE n v = 0`. -/
theorem schur_outer_defect_compat_LE (n : Nat) (hn : 2 ≤ n)
    (vI : Nat → Nat → Rat) (lam : Rat)
    (hS : ∀ p q, inIntTri n p q → schurOp (1 / 2 : Rat) n (sheetLEKernel n) vI p q = lam * vI p q) :
    let v := schurLift n vI
    (∀ k, k < n → POApply (1 / 2 : Rat) n (fun j => sheetLE n v (n - 1) j - lam * v (n - 1) j) k =
      coneDE n v k) ∧
    ((∀ p q, inTri n p q → sheetLE n v p q = lam * v p q) ↔
      (∀ k, k < n → coneDE n v k = 0)) := by
  intro v
  have hn1 : 1 ≤ n := by omega
  have hhalf : (2 : Rat) * (1 / 2 : Rat) = 1 := by grind
  have hInt : ∀ p q, inIntTri n p q → sheetLE n v p q = lam * v p q := by
    intro p q hpq
    have hpq_tri : inTri n p q := ⟨hpq.1, by have := hpq.2; omega⟩
    have hne : p + 1 ≠ n := by have := hpq.2; omega
    rw [sheetLE_eq_triOp n hn1 v p q hpq_tri, triOp_schurLift_eq_schurOp n hn1, hS p q hpq]
    simp [v, schurLift, hne]
  have hPO : ∀ k, k < n →
      POApply (1 / 2 : Rat) n (fun j => sheetLE n v (n - 1) j - lam * v (n - 1) j) k =
        coneDE n v k := by
    intro k hk
    have hsplit := triP_eq_triPI_add_triPO (1 / 2 : Rat) hhalf n hn1
      (fun p q => sheetLE n v p q - lam * v p q) k hk
    have hpi : triPI (1 / 2 : Rat) n (fun p q => sheetLE n v p q - lam * v p q) k = 0 := by
      unfold triPI
      simp only [hk, ↓reduceIte]
      rw [sumIntTri_zero n _ (fun p q hpq => by rw [hInt p q hpq]; grind)]
      grind
    unfold triPO at hsplit
    rw [hpi] at hsplit
    have hsub : triP (1 / 2 : Rat) n (fun p q => sheetLE n v p q - lam * v p q) k = coneDE n v k := by
      rw [triP_sub, triP_scale, triP_sheetLE_decomp n hn1 v k,
          K1D_zero_of_zero false n _ (fun c hc => triP_schurLift_zero n hn1 vI c hc),
          triP_schurLift_zero n hn1 vI k hk]
      grind
    rw [hsub] at hsplit
    grind
  refine ⟨hPO, ?_⟩
  constructor
  · intro heig k hk
    rw [← hPO k hk]
    unfold POApply
    simp only [hk, ↓reduceIte]
    apply sumToG_zero; intro j hj
    rw [heig (n - 1) j ⟨by omega, by omega⟩]; grind
  · intro hD p q hpq
    by_cases hI : p + 1 < n
    · exact hInt p q ⟨hpq.1, hI⟩
    · have hpn : p = n - 1 := by have := hpq.2; omega
      subst hpn
      have hq : q < n := by have := hpq.1; have := hpq.2; omega
      have hzero : ∀ k, k < n →
          POApply (1 / 2 : Rat) n (fun j => sheetLE n v (n - 1) j - lam * v (n - 1) j) k = 0 :=
        fun k hk => (hPO k hk).trans (hD k hk)
      have hz := (POApply_eq_zero_iff (1 / 2 : Rat) hhalf n hn1 _).mp hzero q hq
      grind

/-- **Schur-Defect Outer Compatibility (`sheetLIT`, all `n ≥ 2`):**
on the Schur lift `v = schurLift n vI` of an interior eigenvector `S_{L_I^T} vI = λ vI`,
`P_O ((L_I^T v)_O - λ v_O) = coneDIT n v`, so `v` lifts to an eigenvector of `L_I^T` iff `coneDIT n v = 0`. -/
theorem schur_outer_defect_compat_LIT (n : Nat) (hn : 2 ≤ n)
    (vI : Nat → Nat → Rat) (lam : Rat)
    (hS : ∀ p q, inIntTri n p q → schurOp (1 / 2 : Rat) n (sheetLITKernel n) vI p q = lam * vI p q) :
    let v := schurLift n vI
    (∀ k, k < n → POApply (1 / 2 : Rat) n (fun j => sheetLIT n v (n - 1) j - lam * v (n - 1) j) k =
      coneDIT n v k) ∧
    ((∀ p q, inTri n p q → sheetLIT n v p q = lam * v p q) ↔
      (∀ k, k < n → coneDIT n v k = 0)) := by
  intro v
  have hn1 : 1 ≤ n := by omega
  have hhalf : (2 : Rat) * (1 / 2 : Rat) = 1 := by grind
  have hInt : ∀ p q, inIntTri n p q → sheetLIT n v p q = lam * v p q := by
    intro p q hpq
    have hpq_tri : inTri n p q := ⟨hpq.1, by have := hpq.2; omega⟩
    have hne : p + 1 ≠ n := by have := hpq.2; omega
    rw [sheetLIT_eq_triOp n hn1 v p q hpq_tri, triOp_schurLift_eq_schurOp n hn1, hS p q hpq]
    simp [v, schurLift, hne]
  have hPO : ∀ k, k < n →
      POApply (1 / 2 : Rat) n (fun j => sheetLIT n v (n - 1) j - lam * v (n - 1) j) k =
        coneDIT n v k := by
    intro k hk
    have hsplit := triP_eq_triPI_add_triPO (1 / 2 : Rat) hhalf n hn1
      (fun p q => sheetLIT n v p q - lam * v p q) k hk
    have hpi : triPI (1 / 2 : Rat) n (fun p q => sheetLIT n v p q - lam * v p q) k = 0 := by
      unfold triPI
      simp only [hk, ↓reduceIte]
      rw [sumIntTri_zero n _ (fun p q hpq => by rw [hInt p q hpq]; grind)]
      grind
    unfold triPO at hsplit
    rw [hpi] at hsplit
    have hsub : triP (1 / 2 : Rat) n (fun p q => sheetLIT n v p q - lam * v p q) k = coneDIT n v k := by
      rw [triP_sub, triP_scale, triP_sheetLIT_decomp n hn1 v k,
          K1D_zero_of_zero false n _ (fun c hc => triP_schurLift_zero n hn1 vI c hc),
          triP_schurLift_zero n hn1 vI k hk]
      grind
    rw [hsub] at hsplit
    grind
  refine ⟨hPO, ?_⟩
  constructor
  · intro heig k hk
    rw [← hPO k hk]
    unfold POApply
    simp only [hk, ↓reduceIte]
    apply sumToG_zero; intro j hj
    rw [heig (n - 1) j ⟨by omega, by omega⟩]; grind
  · intro hD p q hpq
    by_cases hI : p + 1 < n
    · exact hInt p q ⟨hpq.1, hI⟩
    · have hpn : p = n - 1 := by have := hpq.2; omega
      subst hpn
      have hq : q < n := by have := hpq.1; have := hpq.2; omega
      have hzero : ∀ k, k < n →
          POApply (1 / 2 : Rat) n (fun j => sheetLIT n v (n - 1) j - lam * v (n - 1) j) k = 0 :=
        fun k hk => (hPO k hk).trans (hD k hk)
      have hz := (POApply_eq_zero_iff (1 / 2 : Rat) hhalf n hn1 _).mp hzero q hq
      grind

/-! ## 2. Exact Density-Coordinate Defect Identities (`bondCoord_coneDE_density`, `bondCoord_coneDIT_density`) -/

private theorem rat_div_cancel' {a b : Rat} (hb : b ≠ 0) : (a / b) * b = a :=
  Rat.div_mul_cancel hb

private theorem rat_mul_div_cancel' (a b : Rat) (hb : b ≠ 0) : (a * b) / b = a := by
  have h1 : ((a * b) / b) * b = a * b := Rat.div_mul_cancel hb
  have hdiff : ((a * b) / b - a) * b = 0 := by grind
  rcases Rat.mul_eq_zero.mp hdiff with hz | hb0
  · grind
  · exact absurd hb0 hb

private theorem rat_div_div' (a b c : Rat) (hb : b ≠ 0) (hc : c ≠ 0) :
    (a / b) / c = a / (b * c) := by
  have hbc : b * c ≠ 0 := by
    intro h
    rcases Rat.mul_eq_zero.mp h with h1 | h2
    · exact hb h1
    · exact hc h2
  have h1 := Rat.div_mul_cancel hc (a := a / b)
  have h2 := Rat.div_mul_cancel hb (a := a)
  have h3 := Rat.div_mul_cancel hbc (a := a)
  have hdiff : ((a / b) / c - a / (b * c)) * (b * c) = 0 := by
    have : ((a / b) / c) * (b * c) = (((a / b) / c) * c) * b := by grind
    rw [this, h1, h2] at *
    grind
  rcases Rat.mul_eq_zero.mp hdiff with hz | h0
  · grind
  · exact absurd h0 hbc

private theorem sumTo_le_eq_sumTo_succ' (n i : Nat) (hi : i < n) (f : Nat → Rat) :
    sumTo n (fun j => if j ≤ i then f j else 0) = sumTo (i + 1) f := by
  have hsplit : n = (i + 1) + (n - (i + 1)) := by omega
  rw [hsplit, sumTo_split (i + 1) (n - (i + 1))]
  have h1 : sumTo (i + 1) (fun j => if j ≤ i then f j else 0) = sumTo (i + 1) f := by
    apply sumTo_congr; intro j hj; simp [show j ≤ i by omega]
  have h2 : sumRange (i + 1) (n - (i + 1)) (fun j => if j ≤ i then f j else 0) = 0 := by
    apply sumRange_zero; intro j hlo _; simp [show ¬ (j ≤ i) by omega]
  rw [h1, h2]; grind

private theorem sumTo_ge_eq_sumRange' (n i : Nat) (hi : i < n) (f : Nat → Rat) :
    sumTo n (fun j => if i ≤ j then f j else 0) = sumRange i (n - i) f := by
  have hsplit : n = i + (n - i) := by omega
  rw [hsplit, sumTo_split i (n - i)]
  have h1 : sumTo i (fun j => if i ≤ j then f j else 0) = 0 := by
    apply sumTo_zero; intro j hj; simp [show ¬ (i ≤ j) by omega]
  have h2 : sumRange i (n - i) (fun j => if i ≤ j then f j else 0) = sumRange i (n - i) f := by
    apply sumRange_congr; intro j hj _; simp [hj]
  rw [h1, h2]; grind

private theorem margI_sheetE_eq (n : Nat) (u : Nat → Nat → Rat) (p : Nat) (hp : p < n) :
    margI n (sheetE_Vec u) p = sumTo (p + 1) (u p) := by
  unfold margI
  simp only [hp, ↓reduceIte]
  rw [← sumTo_le_eq_sumTo_succ' n p hp (u p)]
  apply sumTo_congr; intro q _
  simp [sheetE_Vec]

private theorem margI_sheetIT_eq (n : Nat) (u : Nat → Nat → Rat) (p : Nat) (hp : p < n) :
    margI n (sheetIT_Vec u) p = sumRange p (n - p) (fun a => u a p) := by
  unfold margI
  simp only [hp, ↓reduceIte]
  rw [← sumTo_ge_eq_sumRange' n p hp (fun a => u a p)]
  apply sumTo_congr; intro a _
  simp [sheetIT_Vec]

private theorem coneR_div_two_odd (n k : Nat) (hn : 1 ≤ n) :
    coneR n k / ((2 * (2 * k + 1) : Nat) : Rat) = 1 / ((4 * n : Nat) : Rat) := by
  unfold coneR
  have h2k1 : ((2 * k + 1 : Nat) : Rat) ≠ 0 := by exact_mod_cast (by omega : 2 * k + 1 ≠ 0)
  have h2n : ((2 * n : Nat) : Rat) ≠ 0 := by exact_mod_cast (by omega : 2 * n ≠ 0)
  have h4n : ((4 * n : Nat) : Rat) ≠ 0 := by exact_mod_cast (by omega : 4 * n ≠ 0)
  have hmul_ne : ((2 * k + 1 : Nat) : Rat) * ((4 * n : Nat) : Rat) ≠ 0 := by
    intro h; rcases Rat.mul_eq_zero.mp h with a | b; exact h2k1 a; exact h4n b
  rw [rat_div_div' _ _ _ h2n (by exact_mod_cast (by omega : 2 * (2 * k + 1) ≠ 0))]
  have hden : ((2 * n : Nat) : Rat) * ((2 * (2 * k + 1) : Nat) : Rat) =
      ((2 * k + 1 : Nat) : Rat) * ((4 * n : Nat) : Rat) := by push_cast; grind
  rw [hden]
  have ha := Rat.div_mul_cancel hmul_ne (a := ((2 * k + 1 : Nat) : Rat))
  have hb := Rat.div_mul_cancel h4n (a := (1 : Rat))
  have hc : (1 / ((4 * n : Nat) : Rat)) * (((2 * k + 1 : Nat) : Rat) * ((4 * n : Nat) : Rat)) =
      ((2 * k + 1 : Nat) : Rat) := by
    calc _ = ((1 / ((4 * n : Nat) : Rat)) * ((4 * n : Nat) : Rat)) * ((2 * k + 1 : Nat) : Rat) := by grind
      _ = 1 * ((2 * k + 1 : Nat) : Rat) := by rw [hb]
      _ = _ := by grind
  have hdiff : (((2 * k + 1 : Nat) : Rat) / (((2 * k + 1 : Nat) : Rat) * ((4 * n : Nat) : Rat)) -
      1 / ((4 * n : Nat) : Rat)) * (((2 * k + 1 : Nat) : Rat) * ((4 * n : Nat) : Rat)) = 0 := by
    have hsub : (((2 * k + 1 : Nat) : Rat) / (((2 * k + 1 : Nat) : Rat) * ((4 * n : Nat) : Rat)) -
        1 / ((4 * n : Nat) : Rat)) * (((2 * k + 1 : Nat) : Rat) * ((4 * n : Nat) : Rat)) =
        (((2 * k + 1 : Nat) : Rat) / (((2 * k + 1 : Nat) : Rat) * ((4 * n : Nat) : Rat))) *
          (((2 * k + 1 : Nat) : Rat) * ((4 * n : Nat) : Rat)) -
        (1 / ((4 * n : Nat) : Rat)) * (((2 * k + 1 : Nat) : Rat) * ((4 * n : Nat) : Rat)) := by grind
    rw [hsub, ha, hc]; grind
  rcases Rat.mul_eq_zero.mp hdiff with hz | h0
  · grind
  · exact absurd h0 hmul_ne

/-- **Exact density-coordinate defect formula for `sheetLE` (all `n ≥ 2`, `j + 1 < n`):**
with `x p q = u p q / volE n p q`, all `(2j + 1)` and `(2j + 3)` weights cancel:
`bondCoord (coneDE n u) j = (∑_{q ≤ j} (x j q + x (j + 1) q)) / (4 * n)`. -/
theorem bondCoord_coneDE_density (n : Nat) (hn : 2 ≤ n) (u : Nat → Nat → Rat)
    (j : Nat) (hj : j + 1 < n) :
    let x := fun p q => u p q / volE n p q
    bondCoord (coneDE n u) j =
      (sumTo (j + 1) (fun q => x j q + x (j + 1) q)) / ((4 * n : Nat) : Rat) := by
  intro x
  have hn1 : 1 ≤ n := by omega
  unfold coneDE
  rw [bondCoord_coneD n (sheetE_Vec u) j hj,
      margI_sheetE_eq n u j (by omega),
      margI_sheetE_eq n u (j + 1) hj]
  have hE1 : sheetE_Vec u Side.E j j = u j j := rfl
  have hI1 : sheetE_Vec u Side.I j j = 0 := rfl
  have hE2 : sheetE_Vec u Side.E (j + 1) (j + 1) = u (j + 1) (j + 1) := rfl
  have hI2 : sheetE_Vec u Side.I (j + 1) (j + 1) = 0 := rfl
  rw [hE1, hI1, hE2, hI2]
  have hu_eq : ∀ p q, u p q = x p q * volE n p q := fun p q => by
    have hv : volE n p q ≠ 0 := by have := volE_pos n p q hn1; grind
    exact (Rat.div_mul_cancel hv).symm
  have hs1 : sumTo (j + 1) (u j) + u j j = coneR n j * sumTo (j + 1) (fun q => x j q) := by
    rw [sumTo_split j 1]
    have hpref : sumTo j (u j) = coneR n j * sumTo j (fun q => x j q) := by
      rw [← sumTo_mul]
      apply sumTo_congr; intro q hq
      rw [hu_eq j q]
      have hne : j ≠ q := by omega
      simp [volE, hne]; grind
    have htail : sumRange j 1 (u j) = u j j := by
      unfold sumRange; simp [sumTo]
    have htail_x : sumRange j 1 (fun q => x j q) = x j j := by
      unfold sumRange; simp [sumTo]
    rw [htail, sumTo_split j 1, htail_x, hpref, hu_eq j j]
    simp [volE]; grind
  have hs2 : sumTo (j + 1 + 1) (u (j + 1)) - u (j + 1) (j + 1) =
      coneR n (j + 1) * sumTo (j + 1) (fun q => x (j + 1) q) := by
    rw [sumTo]
    have hpref : sumTo (j + 1) (u (j + 1)) = coneR n (j + 1) * sumTo (j + 1) (fun q => x (j + 1) q) := by
      rw [← sumTo_mul]
      apply sumTo_congr; intro q hq
      rw [hu_eq (j + 1) q]
      have hne : j + 1 ≠ q := by omega
      simp [volE, hne]; grind
    rw [hpref]; grind
  have hr1 : coneR n j / ((2 * (2 * j + 1) : Nat) : Rat) = 1 / ((4 * n : Nat) : Rat) :=
    coneR_div_two_odd n j hn1
  have hr2 : coneR n (j + 1) / ((2 * (2 * j + 3) : Nat) : Rat) = 1 / ((4 * n : Nat) : Rat) := by
    have heq : 2 * (j + 1) + 1 = 2 * j + 3 := by omega
    rw [← heq]
    exact coneR_div_two_odd n (j + 1) hn1
  have hs1' : sumTo (j + 1) (u j) + u j j - 0 = coneR n j * sumTo (j + 1) (fun q => x j q) := by
    rw [← hs1]; grind
  have hs2' : sumTo (j + 1 + 1) (u (j + 1)) - u (j + 1) (j + 1) + 0 =
      coneR n (j + 1) * sumTo (j + 1) (fun q => x (j + 1) q) := by
    rw [← hs2]; grind
  rw [hs1', hs2']
  have hmul1 : (coneR n j * sumTo (j + 1) (fun q => x j q)) / ((2 * (2 * j + 1) : Nat) : Rat) =
      (coneR n j / ((2 * (2 * j + 1) : Nat) : Rat)) * sumTo (j + 1) (fun q => x j q) := by grind
  have hmul2 : (coneR n (j + 1) * sumTo (j + 1) (fun q => x (j + 1) q)) / ((2 * (2 * j + 3) : Nat) : Rat) =
      (coneR n (j + 1) / ((2 * (2 * j + 3) : Nat) : Rat)) * sumTo (j + 1) (fun q => x (j + 1) q) := by grind
  rw [hmul1, hmul2, hr1, hr2, sumTo_add_eq]
  grind

/-- **Exact density-coordinate defect formula for `sheetLIT` (all `n ≥ 2`, `j + 1 < n`):**
with `y p q = u p q / volIT n p q`, all `(2j + 1)` and `(2j + 3)` weights cancel:
`bondCoord (coneDIT n u) j = (∑_{p = j + 1}^{n - 1} (y p j + y p (j + 1))) / (4 * n)`. -/
theorem bondCoord_coneDIT_density (n : Nat) (hn : 2 ≤ n) (u : Nat → Nat → Rat)
    (j : Nat) (hj : j + 1 < n) :
    let y := fun p q => u p q / volIT n p q
    bondCoord (coneDIT n u) j =
      (sumRange (j + 1) (n - (j + 1)) (fun p => y p j + y p (j + 1))) / ((4 * n : Nat) : Rat) := by
  intro y
  have hn1 : 1 ≤ n := by omega
  unfold coneDIT
  rw [bondCoord_coneD n (sheetIT_Vec u) j hj,
      margI_sheetIT_eq n u j (by omega),
      margI_sheetIT_eq n u (j + 1) hj]
  have hE1 : sheetIT_Vec u Side.E j j = 0 := rfl
  have hI1 : sheetIT_Vec u Side.I j j = u j j := rfl
  have hE2 : sheetIT_Vec u Side.E (j + 1) (j + 1) = 0 := rfl
  have hI2 : sheetIT_Vec u Side.I (j + 1) (j + 1) = u (j + 1) (j + 1) := rfl
  rw [hE1, hI1, hE2, hI2]
  have hu_eq : ∀ p q, u p q = y p q * volIT n p q := fun p q => by
    have hv : volIT n p q ≠ 0 := by have := volIT_pos n p q hn1; grind
    exact (Rat.div_mul_cancel hv).symm
  have hs1 : sumRange j (n - j) (fun a => u a j) - u j j =
      coneR n j * sumRange (j + 1) (n - (j + 1)) (fun p => y p j) := by
    have hsplit : n - j = (n - (j + 1)) + 1 := by omega
    rw [hsplit]
    unfold sumRange
    rw [sumTo_shift (n - (j + 1)) (fun k => u (j + k) j)]
    have htail : sumTo (n - (j + 1)) (fun k => u (j + (k + 1)) j) =
        coneR n j * sumTo (n - (j + 1)) (fun k => y (j + 1 + k) j) := by
      rw [← sumTo_mul]
      apply sumTo_congr; intro k _
      have hidx : j + (k + 1) = j + 1 + k := by omega
      rw [hidx, hu_eq (j + 1 + k) j]
      have hne : j + 1 + k ≠ j := by omega
      simp [volIT, hne]; grind
    simp only [Nat.add_zero]
    rw [htail]; grind
  have hs2 : sumRange (j + 1) (n - (j + 1)) (fun a => u a (j + 1)) + u (j + 1) (j + 1) =
      coneR n (j + 1) * sumRange (j + 1) (n - (j + 1)) (fun p => y p (j + 1)) := by
    have hlen : n - (j + 1) = (n - (j + 2)) + 1 := by omega
    rw [hlen]
    unfold sumRange
    rw [sumTo_shift (n - (j + 2)) (fun k => u (j + 1 + k) (j + 1)),
        sumTo_shift (n - (j + 2)) (fun k => y (j + 1 + k) (j + 1))]
    have htail : sumTo (n - (j + 2)) (fun k => u (j + 1 + (k + 1)) (j + 1)) =
        coneR n (j + 1) * sumTo (n - (j + 2)) (fun k => y (j + 1 + (k + 1)) (j + 1)) := by
      rw [← sumTo_mul]
      apply sumTo_congr; intro k _
      rw [hu_eq (j + 1 + (k + 1)) (j + 1)]
      have hne : j + 1 + (k + 1) ≠ j + 1 := by omega
      simp [volIT]; grind
    simp only [Nat.add_zero]
    rw [htail, hu_eq (j + 1) (j + 1)]
    simp [volIT]; grind
  have hr1 : coneR n j / ((2 * (2 * j + 1) : Nat) : Rat) = 1 / ((4 * n : Nat) : Rat) :=
    coneR_div_two_odd n j hn1
  have hr2 : coneR n (j + 1) / ((2 * (2 * j + 3) : Nat) : Rat) = 1 / ((4 * n : Nat) : Rat) := by
    have heq : 2 * (j + 1) + 1 = 2 * j + 3 := by omega
    rw [← heq]
    exact coneR_div_two_odd n (j + 1) hn1
  have hs1' : sumRange j (n - j) (fun a => u a j) + 0 - u j j =
      coneR n j * sumRange (j + 1) (n - (j + 1)) (fun p => y p j) := by
    rw [← hs1]; grind
  have hs2' : sumRange (j + 1) (n - (j + 1)) (fun a => u a (j + 1)) - 0 + u (j + 1) (j + 1) =
      coneR n (j + 1) * sumRange (j + 1) (n - (j + 1)) (fun p => y p (j + 1)) := by
    rw [← hs2]; grind
  rw [hs1', hs2']
  have hmul1 : (coneR n j * sumRange (j + 1) (n - (j + 1)) (fun p => y p j)) /
      ((2 * (2 * j + 1) : Nat) : Rat) =
      (coneR n j / ((2 * (2 * j + 1) : Nat) : Rat)) *
        sumRange (j + 1) (n - (j + 1)) (fun p => y p j) := by grind
  have hmul2 : (coneR n (j + 1) * sumRange (j + 1) (n - (j + 1)) (fun p => y p (j + 1))) /
      ((2 * (2 * j + 3) : Nat) : Rat) =
      (coneR n (j + 1) / ((2 * (2 * j + 3) : Nat) : Rat)) *
        sumRange (j + 1) (n - (j + 1)) (fun p => y p (j + 1)) := by grind
  rw [hmul1, hmul2, hr1, hr2]
  unfold sumRange
  rw [sumTo_add_eq]; grind

/-! ## 3. Polymorphic `RatHom` lifting & density-coordinate equations over `[CommRing α]` -/

/-- Ring homomorphism `φ : Rat → α` into an arbitrary `[Lean.Grind.CommRing α]`.
Instantiated with `RatHom.id` on `Rat`, or inclusion `Rat → ℝ / ℂ / ℚ̄`, so spectral
theorems apply to algebraic and complex eigenvalues, not only rational ones. -/
structure RatHom (α : Type) [Lean.Grind.CommRing α] where
  toFun : Rat → α
  map_zero : toFun 0 = 0
  map_one : toFun 1 = 1
  map_add : ∀ a b : Rat, toFun (a + b) = toFun a + toFun b
  map_mul : ∀ a b : Rat, toFun (a * b) = toFun a * toFun b

def RatHom.id : RatHom Rat where
  toFun := fun x => x
  map_zero := rfl
  map_one := rfl
  map_add := fun _ _ => rfl
  map_mul := fun _ _ => rfl

section RatHomLemmas
variable {α : Type} [Lean.Grind.CommRing α] (φ : RatHom α)

theorem RatHom.map_neg (a : Rat) : φ.toFun (-a) = - φ.toFun a := by
  have h : φ.toFun a + φ.toFun (-a) = 0 := by
    rw [← φ.map_add, show a + -a = 0 by grind, φ.map_zero]
  grind

theorem RatHom.map_sub (a b : Rat) : φ.toFun (a - b) = φ.toFun a - φ.toFun b := by
  have h : a - b = a + -b := by grind
  rw [h, φ.map_add, φ.map_neg]; grind

theorem RatHom.map_half : φ.toFun (2 : Rat) * φ.toFun (1 / 2 : Rat) = 1 := by
  rw [← φ.map_mul, show (2 : Rat) * (1 / 2 : Rat) = 1 by grind, φ.map_one]

theorem RatHom.mul_inv_cancel (r : Rat) (hr : r ≠ 0) :
    φ.toFun r * φ.toFun (1 / r) = 1 := by
  rw [← φ.map_mul, show r * (1 / r) = 1 by
    have := Rat.div_mul_cancel hr (a := (1 : Rat)); grind, φ.map_one]

theorem RatHom.reg_of_ne_zero (r : Rat) (hr : r ≠ 0) (x : α) (hx : φ.toFun r * x = 0) :
    x = 0 := by
  have h1 : φ.toFun (1 / r) * (φ.toFun r * x) = 0 := by rw [hx]; grind
  have h2 : φ.toFun (1 / r) * φ.toFun r = 1 := by
    have := φ.mul_inv_cancel r hr; grind
  have h3 : (φ.toFun (1 / r) * φ.toFun r) * x = 0 := by grind
  rw [h2] at h3; grind

theorem RatHom.map_sumTo (m : Nat) (f : Nat → Rat) :
    φ.toFun (sumTo m f) = sumToG m (fun i => φ.toFun (f i)) := by
  induction m with
  | zero => simp [sumTo, sumToG, φ.map_zero]
  | succ m ih => simp only [sumTo, sumToG, φ.map_add, ih]

theorem RatHom.map_sumRange (a len : Nat) (f : Nat → Rat) :
    φ.toFun (sumRange a len f) = sumToG len (fun i => φ.toFun (f (a + i))) := by
  unfold sumRange
  exact φ.map_sumTo len (fun i => f (a + i))

theorem RatHom.map_sumTri (n : Nat) (f : Nat → Nat → Rat) :
    φ.toFun (sumTri n f) = sumTri n (fun p q => φ.toFun (f p q)) := by
  have h1 : sumTri n f = sumTo n (fun p => sumTo (p + 1) (fun q => f p q)) := by
    unfold sumTri
    rw [sumToG_eq_sumTo]
    apply sumTo_congr; intro p _
    exact sumToG_eq_sumTo (p + 1) (fun q => f p q)
  rw [h1, φ.map_sumTo]
  unfold sumTri
  apply sumToG_congr; intro p _
  exact φ.map_sumTo (p + 1) (fun q => f p q)

end RatHomLemmas

section DensityEquations
variable {α : Type} [Lean.Grind.CommRing α] (φ : RatHom α)

/-- `sumRangeG a len f = ∑_{i < len} f (a + i)` in `[CommRing α]`. -/
def sumRangeG (a len : Nat) (f : Nat → α) : α :=
  sumToG len (fun i => f (a + i))

theorem sumRangeG_zero (a len : Nat) (f : Nat → α)
    (h : ∀ i, a ≤ i → i < a + len → f i = 0) :
    sumRangeG a len f = 0 := by
  unfold sumRangeG
  apply sumToG_zero; intro i hi
  exact h (a + i) (by omega) (by omega)

theorem sumRangeG_congr (a len : Nat) (f g : Nat → α)
    (h : ∀ i, a ≤ i → i < a + len → f i = g i) :
    sumRangeG a len f = sumRangeG a len g := by
  unfold sumRangeG
  apply sumToG_congr; intro i hi
  exact h (a + i) (by omega) (by omega)

theorem sumRangeG_single (a len k : Nat) (f : Nat → α) (hlo : a ≤ k) (hhi : k < a + len)
    (hz : ∀ i, a ≤ i → i < a + len → i ≠ k → f i = 0) :
    sumRangeG a len f = f k := by
  unfold sumRangeG
  rw [sumToG_single len (k - a) _ (by omega) (fun i hi hne =>
    hz (a + i) (by omega) (by omega) (by omega))]
  rw [show a + (k - a) = k by omega]

theorem sumToG_split_add (a b : Nat) (f : Nat → α) :
    sumToG (a + b) f = sumToG a f + sumRangeG a b f := by
  induction b with
  | zero => simp [sumRangeG, sumToG]; grind
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega, sumToG_succ, ih]
    unfold sumRangeG
    rw [sumToG_succ]
    grind

theorem sumToG_split_at (m k : Nat) (hk : k ≤ m) (f : Nat → α) :
    sumToG m f = sumToG k f + sumRangeG k (m - k) f := by
  have h : m = k + (m - k) := by omega
  rw [show sumToG m f = sumToG (k + (m - k)) f from congrArg (fun n => sumToG n f) h]
  exact sumToG_split_add k (m - k) f

/-- Basis indicator vector `δ_{a, b}` on `Nat × Nat`. -/
def triBasis (a b p q : Nat) : Rat :=
  if p = a ∧ q = b then 1 else 0

private theorem sumTri_basis_expand (n : Nat) (v : Nat → Nat → α) (p q : Nat) (hpq : inTri n p q) :
    v p q = sumTri n (fun a b => v a b * φ.toFun (triBasis a b p q)) := by
  symm
  rw [sumTri_single n p q _ hpq.2 hpq.1 (fun a b _ hne => by
    have hne' : ¬ (p = a ∧ q = b) := fun h => hne ⟨h.1.symm, h.2.symm⟩
    simp [triBasis, hne', φ.map_zero]; grind)]
  simp [triBasis, φ.map_one]; grind

private theorem triOp_sheetLE_eq_density (n : Nat) (hn : 1 ≤ n) (v : Nat → Nat → α)
    (p q : Nat) (hpq : inTri n p q) :
    let x := fun a b => v a b * φ.toFun (1 / volE n a b)
    triOp n (liftKernel φ.toFun (sheetLEKernel n)) v p q =
      (if p + 1 < n then φ.toFun (coneRH n p) * (x (p + 1) q - x p q) else 0) +
      (if q < p then φ.toFun (coneRH n (p - 1)) * (x (p - 1) q - x p q) else 0) +
      (if q + 1 ≤ p then φ.toFun (coneR n p) * (x p (q + 1) - x p q) else 0) +
      (if 0 < q then φ.toFun (coneR n p) * (x p (q - 1) - x p q) else 0) := by
  intro x
  have hv_eq : ∀ a b, v a b = φ.toFun (volE n a b) * x a b := fun a b => by
    have hne : volE n a b ≠ 0 := by have := volE_pos n a b hn; grind
    have h1 := φ.mul_inv_cancel (volE n a b) hne
    change v a b = φ.toFun (volE n a b) * (v a b * φ.toFun (1 / volE n a b))
    have h2 : φ.toFun (volE n a b) * (v a b * φ.toFun (1 / volE n a b)) =
        (φ.toFun (volE n a b) * φ.toFun (1 / volE n a b)) * v a b := by grind
    rw [h2, h1]; grind
  unfold triOp liftKernel
  have hcongr : sumTri n (fun a b => φ.toFun (sheetLEKernel n p q a b) * v a b) =
      sumTri n (fun a b => φ.toFun (sheetLEKernel n p q a b * volE n a b) * x a b) := by
    apply sumTri_congr; intro a b _
    rw [hv_eq a b, φ.map_mul]; grind
  rw [hcongr]
  -- Evaluate sheetLEKernel n p q a b * volE n a b using the explicit 5-neighbor formula over Rat
  have hker : ∀ a b, inTri n a b →
      sheetLEKernel n p q a b * volE n a b =
        (if a = p + 1 ∧ b = q ∧ p + 1 < n then coneRH n p else 0) +
        (if a = p - 1 ∧ b = q ∧ q < p then coneRH n (p - 1) else 0) +
        (if a = p ∧ b = q + 1 ∧ q + 1 ≤ p then coneR n p else 0) +
        (if a = p ∧ b = q - 1 ∧ 0 < q then coneR n p else 0) -
        (if a = p ∧ b = q then
          (if p + 1 < n then coneRH n p else 0) +
          (if q < p then coneRH n (p - 1) else 0) +
          (if q + 1 ≤ p then coneR n p else 0) +
          (if 0 < q then coneR n p else 0)
         else 0) := by
    intro a b _
    unfold sheetLEKernel sheetLE
    simp only [hpq.1, hpq.2, and_self, ↓reduceIte]
    have hv_ne : ∀ r c, volE n r c ≠ 0 := fun r c => by have := volE_pos n r c hn; grind
    by_cases e0 : a = p ∧ b = q <;>
      by_cases e1 : a = p + 1 ∧ b = q <;>
      by_cases e2 : a = p - 1 ∧ b = q <;>
      by_cases e3 : a = p ∧ b = q + 1 <;>
      by_cases e4 : a = p ∧ b = q - 1 <;>
      by_cases c1 : p + 1 < n <;>
      by_cases c2 : q < p <;>
      by_cases c3 : q + 1 ≤ p <;>
      by_cases c4 : 0 < q <;>
      (try omega) <;>
      (simp only [e0, e1, e2, e3, e4, c1, c2, c3, c4, ↓reduceIte];
       (try simp only [show p = a ∧ q = b by omega, ↓reduceIte]);
       (try simp only [show ¬ (p = a ∧ q = b) by omega, ↓reduceIte]);
       (try simp only [show p + 1 = a ∧ q = b by omega, ↓reduceIte]);
       (try simp only [show ¬ (p + 1 = a ∧ q = b) by omega, ↓reduceIte]);
       (try simp only [show p - 1 = a ∧ q = b by omega, ↓reduceIte]);
       (try simp only [show ¬ (p - 1 = a ∧ q = b) by omega, ↓reduceIte]);
       (try simp only [show p = a ∧ q + 1 = b by omega, ↓reduceIte]);
       (try simp only [show ¬ (p = a ∧ q + 1 = b) by omega, ↓reduceIte]);
       (try simp only [show p = a ∧ q - 1 = b by omega, ↓reduceIte]);
       (try simp only [show ¬ (p = a ∧ q - 1 = b) by omega, ↓reduceIte]);
       have d0 := Rat.div_mul_cancel (hv_ne p q) (a := (1 : Rat));
       have d1 := Rat.div_mul_cancel (hv_ne (p + 1) q) (a := (1 : Rat));
       have d2 := Rat.div_mul_cancel (hv_ne (p - 1) q) (a := (1 : Rat));
       have d3 := Rat.div_mul_cancel (hv_ne p (q + 1)) (a := (1 : Rat));
       have d4 := Rat.div_mul_cancel (hv_ne p (q - 1)) (a := (1 : Rat));
       grind)
  have hsum : sumTri n (fun a b => φ.toFun (sheetLEKernel n p q a b * volE n a b) * x a b) =
      sumTri n (fun a b => if a = p + 1 ∧ b = q ∧ p + 1 < n then φ.toFun (coneRH n p) * x a b else 0) +
      sumTri n (fun a b => if a = p - 1 ∧ b = q ∧ q < p then φ.toFun (coneRH n (p - 1)) * x a b else 0) +
      sumTri n (fun a b => if a = p ∧ b = q + 1 ∧ q + 1 ≤ p then φ.toFun (coneR n p) * x a b else 0) +
      sumTri n (fun a b => if a = p ∧ b = q - 1 ∧ 0 < q then φ.toFun (coneR n p) * x a b else 0) -
      sumTri n (fun a b => if a = p ∧ b = q then
        ((if p + 1 < n then φ.toFun (coneRH n p) else 0) +
         (if q < p then φ.toFun (coneRH n (p - 1)) else 0) +
         (if q + 1 ≤ p then φ.toFun (coneR n p) else 0) +
         (if 0 < q then φ.toFun (coneR n p) else 0)) * x a b else 0) := by
    rw [← sumTri_add, ← sumTri_add, ← sumTri_add, ← sumTri_sub]
    apply sumTri_congr; intro a b hab
    by_cases e0 : a = p ∧ b = q
    · obtain ⟨ha, hb⟩ := e0
      rw [ha, hb] at hab ⊢
      have hval : sheetLEKernel n p q p q * volE n p q =
          -((if p + 1 < n then coneRH n p else 0) + (if q < p then coneRH n (p - 1) else 0) +
            (if q + 1 ≤ p then coneR n p else 0) + (if 0 < q then coneR n p else 0)) := by
        rw [hker p q hab]; grind
      rw [hval, φ.map_neg]
      have hz1 : (if p = p + 1 ∧ q = q ∧ p + 1 < n then φ.toFun (coneRH n p) * x p q else 0) = 0 := by
        rw [if_neg (by omega)]
      have hz2 : (if p = p - 1 ∧ q = q ∧ q < p then φ.toFun (coneRH n (p - 1)) * x p q else 0) = 0 := by
        rw [if_neg (by omega)]
      have hz3 : (if p = p ∧ q = q + 1 ∧ q + 1 ≤ p then φ.toFun (coneR n p) * x p q else 0) = 0 := by
        rw [if_neg (by omega)]
      have hz4 : (if p = p ∧ q = q - 1 ∧ 0 < q then φ.toFun (coneR n p) * x p q else 0) = 0 := by
        rw [if_neg (by omega)]
      have hz0 : (p = p ∧ q = q) := ⟨rfl, rfl⟩
      have map_ite0 : ∀ (P : Prop) [Decidable P] (r : Rat),
          φ.toFun (if P then r else 0) = if P then φ.toFun r else 0 := fun P _ r => by
        by_cases hP : P <;> simp [hP, φ.map_zero]
      rw [hz1, hz2, hz3, hz4, if_pos hz0]
      simp only [φ.map_add, map_ite0]
      grind
    · by_cases e1 : a = p + 1 ∧ b = q ∧ p + 1 < n
      · obtain ⟨ha, hb, c1⟩ := e1
        rw [ha, hb] at hab ⊢
        rw [hker (p + 1) q hab]
        have ne0 : ¬ (p + 1 = p ∧ q = q) := by omega
        have ne2 : ¬ (p + 1 = p - 1 ∧ q = q ∧ q < p) := by omega
        have ne3 : ¬ (p + 1 = p ∧ q = q + 1 ∧ q + 1 ≤ p) := by omega
        have ne4 : ¬ (p + 1 = p ∧ q = q - 1 ∧ 0 < q) := by omega
        simp only [ne0, ne2, ne3, ne4, ↓reduceIte, c1, and_self, true_and]
        grind
      · by_cases e2 : a = p - 1 ∧ b = q ∧ q < p
        · obtain ⟨ha, hb, c2⟩ := e2
          rw [ha, hb] at hab ⊢
          rw [hker (p - 1) q hab]
          have ne0 : ¬ (p - 1 = p ∧ q = q) := by omega
          have ne1 : ¬ (p - 1 = p + 1 ∧ q = q) := by omega
          have ne3 : ¬ (p - 1 = p ∧ q = q + 1) := by omega
          have ne4 : ¬ (p - 1 = p ∧ q = q - 1) := by omega
          simp only [ne0, ne1, ne3, ne4, ↓reduceIte, c2, and_self, true_and]
          grind
        · by_cases e3 : a = p ∧ b = q + 1 ∧ q + 1 ≤ p
          · obtain ⟨ha, hb, c3⟩ := e3
            rw [ha, hb] at hab ⊢
            rw [hker p (q + 1) hab]
            have ne0 : ¬ (p = p ∧ q + 1 = q) := by omega
            have ne1 : ¬ (p = p + 1 ∧ q + 1 = q) := by omega
            have ne2 : ¬ (p = p - 1 ∧ q + 1 = q) := by omega
            have ne4 : ¬ (p = p ∧ q + 1 = q - 1) := by omega
            simp only [ne0, ne1, ne2, ne4, ↓reduceIte, c3, and_self, true_and]
            grind
          · by_cases e4 : a = p ∧ b = q - 1 ∧ 0 < q
            · obtain ⟨ha, hb, c4⟩ := e4
              rw [ha, hb] at hab ⊢
              rw [hker p (q - 1) hab]
              have ne0 : ¬ (p = p ∧ q - 1 = q) := by omega
              have ne1 : ¬ (p = p + 1 ∧ q - 1 = q) := by omega
              have ne2 : ¬ (p = p - 1 ∧ q - 1 = q) := by omega
              have ne3 : ¬ (p = p ∧ q - 1 = q + 1) := by omega
              simp only [ne0, ne1, ne2, ne3, ↓reduceIte, c4, and_self, true_and]
              grind
            · have hval : sheetLEKernel n p q a b * volE n a b = 0 := by
                rw [hker a b hab]
                rw [if_neg e0, if_neg e1, if_neg e2, if_neg e3, if_neg e4]
                grind
              rw [hval, φ.map_zero, if_neg e0, if_neg e1, if_neg e2, if_neg e3, if_neg e4]
              grind
  rw [hsum]
  have t1 : sumTri n (fun a b => if a = p + 1 ∧ b = q ∧ p + 1 < n then φ.toFun (coneRH n p) * x a b else 0) =
      if p + 1 < n then φ.toFun (coneRH n p) * x (p + 1) q else 0 := by
    by_cases c1 : p + 1 < n
    · rw [sumTri_single n (p + 1) q _ c1 (by have := hpq.1; omega)
        (fun a b _ hne => by simp [show ¬ (a = p + 1 ∧ b = q ∧ p + 1 < n) from fun e => hne ⟨e.1, e.2.1⟩])]
      simp [c1]
    · rw [sumTri_zero n _ (fun a b _ => by simp [c1])]; simp [c1]
  have t2 : sumTri n (fun a b => if a = p - 1 ∧ b = q ∧ q < p then φ.toFun (coneRH n (p - 1)) * x a b else 0) =
      if q < p then φ.toFun (coneRH n (p - 1)) * x (p - 1) q else 0 := by
    by_cases c2 : q < p
    · rw [sumTri_single n (p - 1) q _ (by have := hpq.2; omega) (by omega)
        (fun a b _ hne => by simp [show ¬ (a = p - 1 ∧ b = q ∧ q < p) from fun e => hne ⟨e.1, e.2.1⟩])]
      simp [c2]
    · rw [sumTri_zero n _ (fun a b _ => by simp [c2])]; simp [c2]
  have t3 : sumTri n (fun a b => if a = p ∧ b = q + 1 ∧ q + 1 ≤ p then φ.toFun (coneR n p) * x a b else 0) =
      if q + 1 ≤ p then φ.toFun (coneR n p) * x p (q + 1) else 0 := by
    by_cases c3 : q + 1 ≤ p
    · rw [sumTri_single n p (q + 1) _ hpq.2 c3
        (fun a b _ hne => by simp [show ¬ (a = p ∧ b = q + 1 ∧ q + 1 ≤ p) from fun e => hne ⟨e.1, e.2.1⟩])]
      simp [c3]
    · rw [sumTri_zero n _ (fun a b _ => by simp [c3])]; simp [c3]
  have t4 : sumTri n (fun a b => if a = p ∧ b = q - 1 ∧ 0 < q then φ.toFun (coneR n p) * x a b else 0) =
      if 0 < q then φ.toFun (coneR n p) * x p (q - 1) else 0 := by
    by_cases c4 : 0 < q
    · rw [sumTri_single n p (q - 1) _ hpq.2 (by have := hpq.1; omega)
        (fun a b _ hne => by simp [show ¬ (a = p ∧ b = q - 1 ∧ 0 < q) from fun e => hne ⟨e.1, e.2.1⟩])]
      simp [c4]
    · rw [sumTri_zero n _ (fun a b _ => by simp [c4])]; simp [c4]
  have t0 : sumTri n (fun a b => if a = p ∧ b = q then
        ((if p + 1 < n then φ.toFun (coneRH n p) else 0) +
         (if q < p then φ.toFun (coneRH n (p - 1)) else 0) +
         (if q + 1 ≤ p then φ.toFun (coneR n p) else 0) +
         (if 0 < q then φ.toFun (coneR n p) else 0)) * x a b else 0) =
      ((if p + 1 < n then φ.toFun (coneRH n p) else 0) +
       (if q < p then φ.toFun (coneRH n (p - 1)) else 0) +
       (if q + 1 ≤ p then φ.toFun (coneR n p) else 0) +
       (if 0 < q then φ.toFun (coneR n p) else 0)) * x p q := by
    rw [sumTri_single n p q _ hpq.2 hpq.1 (fun a b _ hne => by simp [hne])]; simp
  rw [t1, t2, t3, t4, t0]
  by_cases c1 : p + 1 < n <;> by_cases c2 : q < p <;> by_cases c3 : q + 1 ≤ p <;> by_cases c4 : 0 < q <;>
    simp [c1, c2, c3, c4] <;> grind

private theorem triOp_sheetLIT_eq_density (n : Nat) (hn : 1 ≤ n) (v : Nat → Nat → α)
    (p q : Nat) (hpq : inTri n p q) :
    let y := fun a b => v a b * φ.toFun (1 / volIT n a b)
    triOp n (liftKernel φ.toFun (sheetLITKernel n)) v p q =
      (if p + 1 < n then φ.toFun (coneR n q) * (y (p + 1) q - y p q) else 0) +
      (if q < p then φ.toFun (coneR n q) * (y (p - 1) q - y p q) else 0) +
      (if q + 1 ≤ p then φ.toFun (coneRH n q) * (y p (q + 1) - y p q) else 0) +
      (if 0 < q then φ.toFun (coneRH n (q - 1)) * (y p (q - 1) - y p q) else 0) := by
  intro y
  have hv_eq : ∀ a b, v a b = φ.toFun (volIT n a b) * y a b := fun a b => by
    have hne : volIT n a b ≠ 0 := by have := volIT_pos n a b hn; grind
    have h1 := φ.mul_inv_cancel (volIT n a b) hne
    change v a b = φ.toFun (volIT n a b) * (v a b * φ.toFun (1 / volIT n a b))
    have h2 : φ.toFun (volIT n a b) * (v a b * φ.toFun (1 / volIT n a b)) =
        (φ.toFun (volIT n a b) * φ.toFun (1 / volIT n a b)) * v a b := by grind
    rw [h2, h1]; grind
  unfold triOp liftKernel
  have hcongr : sumTri n (fun a b => φ.toFun (sheetLITKernel n p q a b) * v a b) =
      sumTri n (fun a b => φ.toFun (sheetLITKernel n p q a b * volIT n a b) * y a b) := by
    apply sumTri_congr; intro a b _
    rw [hv_eq a b, φ.map_mul]; grind
  rw [hcongr]
  have hker : ∀ a b, inTri n a b →
      sheetLITKernel n p q a b * volIT n a b =
        (if a = p + 1 ∧ b = q ∧ p + 1 < n then coneR n q else 0) +
        (if a = p - 1 ∧ b = q ∧ q < p then coneR n q else 0) +
        (if a = p ∧ b = q + 1 ∧ q + 1 ≤ p then coneRH n q else 0) +
        (if a = p ∧ b = q - 1 ∧ 0 < q then coneRH n (q - 1) else 0) -
        (if a = p ∧ b = q then
          (if p + 1 < n then coneR n q else 0) +
          (if q < p then coneR n q else 0) +
          (if q + 1 ≤ p then coneRH n q else 0) +
          (if 0 < q then coneRH n (q - 1) else 0)
         else 0) := by
    intro a b _
    unfold sheetLITKernel sheetLIT
    simp only [hpq.1, hpq.2, and_self, ↓reduceIte]
    have hv_ne : ∀ r c, volIT n r c ≠ 0 := fun r c => by have := volIT_pos n r c hn; grind
    by_cases e0 : a = p ∧ b = q <;>
      by_cases e1 : a = p + 1 ∧ b = q <;>
      by_cases e2 : a = p - 1 ∧ b = q <;>
      by_cases e3 : a = p ∧ b = q + 1 <;>
      by_cases e4 : a = p ∧ b = q - 1 <;>
      by_cases c1 : p + 1 < n <;>
      by_cases c2 : q < p <;>
      by_cases c3 : q + 1 ≤ p <;>
      by_cases c4 : 0 < q <;>
      (try omega) <;>
      (simp only [e0, e1, e2, e3, e4, c1, c2, c3, c4, ↓reduceIte];
       (try simp only [show p = a ∧ q = b by omega, ↓reduceIte]);
       (try simp only [show ¬ (p = a ∧ q = b) by omega, ↓reduceIte]);
       (try simp only [show p + 1 = a ∧ q = b by omega, ↓reduceIte]);
       (try simp only [show ¬ (p + 1 = a ∧ q = b) by omega, ↓reduceIte]);
       (try simp only [show p - 1 = a ∧ q = b by omega, ↓reduceIte]);
       (try simp only [show ¬ (p - 1 = a ∧ q = b) by omega, ↓reduceIte]);
       (try simp only [show p = a ∧ q + 1 = b by omega, ↓reduceIte]);
       (try simp only [show ¬ (p = a ∧ q + 1 = b) by omega, ↓reduceIte]);
       (try simp only [show p = a ∧ q - 1 = b by omega, ↓reduceIte]);
       (try simp only [show ¬ (p = a ∧ q - 1 = b) by omega, ↓reduceIte]);
       have d0 := Rat.div_mul_cancel (hv_ne p q) (a := (1 : Rat));
       have d1 := Rat.div_mul_cancel (hv_ne (p + 1) q) (a := (1 : Rat));
       have d2 := Rat.div_mul_cancel (hv_ne (p - 1) q) (a := (1 : Rat));
       have d3 := Rat.div_mul_cancel (hv_ne p (q + 1)) (a := (1 : Rat));
       have d4 := Rat.div_mul_cancel (hv_ne p (q - 1)) (a := (1 : Rat));
       grind)
  have hsum : sumTri n (fun a b => φ.toFun (sheetLITKernel n p q a b * volIT n a b) * y a b) =
      sumTri n (fun a b => if a = p + 1 ∧ b = q ∧ p + 1 < n then φ.toFun (coneR n q) * y a b else 0) +
      sumTri n (fun a b => if a = p - 1 ∧ b = q ∧ q < p then φ.toFun (coneR n q) * y a b else 0) +
      sumTri n (fun a b => if a = p ∧ b = q + 1 ∧ q + 1 ≤ p then φ.toFun (coneRH n q) * y a b else 0) +
      sumTri n (fun a b => if a = p ∧ b = q - 1 ∧ 0 < q then φ.toFun (coneRH n (q - 1)) * y a b else 0) -
      sumTri n (fun a b => if a = p ∧ b = q then
        ((if p + 1 < n then φ.toFun (coneR n q) else 0) +
         (if q < p then φ.toFun (coneR n q) else 0) +
         (if q + 1 ≤ p then φ.toFun (coneRH n q) else 0) +
         (if 0 < q then φ.toFun (coneRH n (q - 1)) else 0)) * y a b else 0) := by
    rw [← sumTri_add, ← sumTri_add, ← sumTri_add, ← sumTri_sub]
    apply sumTri_congr; intro a b hab
    by_cases e0 : a = p ∧ b = q
    · obtain ⟨ha, hb⟩ := e0
      rw [ha, hb] at hab ⊢
      have hval : sheetLITKernel n p q p q * volIT n p q =
          -((if p + 1 < n then coneR n q else 0) + (if q < p then coneR n q else 0) +
            (if q + 1 ≤ p then coneRH n q else 0) + (if 0 < q then coneRH n (q - 1) else 0)) := by
        rw [hker p q hab]; grind
      rw [hval, φ.map_neg]
      have hz1 : (if p = p + 1 ∧ q = q ∧ p + 1 < n then φ.toFun (coneR n q) * y p q else 0) = 0 := by
        rw [if_neg (by omega)]
      have hz2 : (if p = p - 1 ∧ q = q ∧ q < p then φ.toFun (coneR n q) * y p q else 0) = 0 := by
        rw [if_neg (by omega)]
      have hz3 : (if p = p ∧ q = q + 1 ∧ q + 1 ≤ p then φ.toFun (coneRH n q) * y p q else 0) = 0 := by
        rw [if_neg (by omega)]
      have hz4 : (if p = p ∧ q = q - 1 ∧ 0 < q then φ.toFun (coneRH n (q - 1)) * y p q else 0) = 0 := by
        rw [if_neg (by omega)]
      have hz0 : (p = p ∧ q = q) := ⟨rfl, rfl⟩
      have map_ite0 : ∀ (P : Prop) [Decidable P] (r : Rat),
          φ.toFun (if P then r else 0) = if P then φ.toFun r else 0 := fun P _ r => by
        by_cases hP : P <;> simp [hP, φ.map_zero]
      rw [hz1, hz2, hz3, hz4, if_pos hz0]
      simp only [φ.map_add, map_ite0]
      grind
    · by_cases e1 : a = p + 1 ∧ b = q ∧ p + 1 < n
      · obtain ⟨ha, hb, c1⟩ := e1
        rw [ha, hb] at hab ⊢
        rw [hker (p + 1) q hab]
        have ne0 : ¬ (p + 1 = p ∧ q = q) := by omega
        have ne2 : ¬ (p + 1 = p - 1 ∧ q = q ∧ q < p) := by omega
        have ne3 : ¬ (p + 1 = p ∧ q = q + 1 ∧ q + 1 ≤ p) := by omega
        have ne4 : ¬ (p + 1 = p ∧ q = q - 1 ∧ 0 < q) := by omega
        simp only [ne0, ne2, ne3, ne4, ↓reduceIte, c1, and_self, true_and]
        grind
      · by_cases e2 : a = p - 1 ∧ b = q ∧ q < p
        · obtain ⟨ha, hb, c2⟩ := e2
          rw [ha, hb] at hab ⊢
          rw [hker (p - 1) q hab]
          have ne0 : ¬ (p - 1 = p ∧ q = q) := by omega
          have ne1 : ¬ (p - 1 = p + 1 ∧ q = q) := by omega
          have ne3 : ¬ (p - 1 = p ∧ q = q + 1) := by omega
          have ne4 : ¬ (p - 1 = p ∧ q = q - 1) := by omega
          simp only [ne0, ne1, ne3, ne4, ↓reduceIte, c2, and_self, true_and]
          grind
        · by_cases e3 : a = p ∧ b = q + 1 ∧ q + 1 ≤ p
          · obtain ⟨ha, hb, c3⟩ := e3
            rw [ha, hb] at hab ⊢
            rw [hker p (q + 1) hab]
            have ne0 : ¬ (p = p ∧ q + 1 = q) := by omega
            have ne1 : ¬ (p = p + 1 ∧ q + 1 = q) := by omega
            have ne2 : ¬ (p = p - 1 ∧ q + 1 = q) := by omega
            have ne4 : ¬ (p = p ∧ q + 1 = q - 1) := by omega
            simp only [ne0, ne1, ne2, ne4, ↓reduceIte, c3, and_self, true_and]
            grind
          · by_cases e4 : a = p ∧ b = q - 1 ∧ 0 < q
            · obtain ⟨ha, hb, c4⟩ := e4
              rw [ha, hb] at hab ⊢
              rw [hker p (q - 1) hab]
              have ne0 : ¬ (p = p ∧ q - 1 = q) := by omega
              have ne1 : ¬ (p = p + 1 ∧ q - 1 = q) := by omega
              have ne2 : ¬ (p = p - 1 ∧ q - 1 = q) := by omega
              have ne3 : ¬ (p = p ∧ q - 1 = q + 1) := by omega
              simp only [ne0, ne1, ne2, ne3, ↓reduceIte, c4, and_self, true_and]
              grind
            · have hval : sheetLITKernel n p q a b * volIT n a b = 0 := by
                rw [hker a b hab]
                rw [if_neg e0, if_neg e1, if_neg e2, if_neg e3, if_neg e4]
                grind
              rw [hval, φ.map_zero, if_neg e0, if_neg e1, if_neg e2, if_neg e3, if_neg e4]
              grind
  rw [hsum]
  have t1 : sumTri n (fun a b => if a = p + 1 ∧ b = q ∧ p + 1 < n then φ.toFun (coneR n q) * y a b else 0) =
      if p + 1 < n then φ.toFun (coneR n q) * y (p + 1) q else 0 := by
    by_cases c1 : p + 1 < n
    · rw [sumTri_single n (p + 1) q _ c1 (by have := hpq.1; omega)
        (fun a b _ hne => by simp [show ¬ (a = p + 1 ∧ b = q ∧ p + 1 < n) from fun e => hne ⟨e.1, e.2.1⟩])]
      simp [c1]
    · rw [sumTri_zero n _ (fun a b _ => by simp [c1])]; simp [c1]
  have t2 : sumTri n (fun a b => if a = p - 1 ∧ b = q ∧ q < p then φ.toFun (coneR n q) * y a b else 0) =
      if q < p then φ.toFun (coneR n q) * y (p - 1) q else 0 := by
    by_cases c2 : q < p
    · rw [sumTri_single n (p - 1) q _ (by have := hpq.2; omega) (by omega)
        (fun a b _ hne => by simp [show ¬ (a = p - 1 ∧ b = q ∧ q < p) from fun e => hne ⟨e.1, e.2.1⟩])]
      simp [c2]
    · rw [sumTri_zero n _ (fun a b _ => by simp [c2])]; simp [c2]
  have t3 : sumTri n (fun a b => if a = p ∧ b = q + 1 ∧ q + 1 ≤ p then φ.toFun (coneRH n q) * y a b else 0) =
      if q + 1 ≤ p then φ.toFun (coneRH n q) * y p (q + 1) else 0 := by
    by_cases c3 : q + 1 ≤ p
    · rw [sumTri_single n p (q + 1) _ hpq.2 c3
        (fun a b _ hne => by simp [show ¬ (a = p ∧ b = q + 1 ∧ q + 1 ≤ p) from fun e => hne ⟨e.1, e.2.1⟩])]
      simp [c3]
    · rw [sumTri_zero n _ (fun a b _ => by simp [c3])]; simp [c3]
  have t4 : sumTri n (fun a b => if a = p ∧ b = q - 1 ∧ 0 < q then φ.toFun (coneRH n (q - 1)) * y a b else 0) =
      if 0 < q then φ.toFun (coneRH n (q - 1)) * y p (q - 1) else 0 := by
    by_cases c4 : 0 < q
    · rw [sumTri_single n p (q - 1) _ hpq.2 (by have := hpq.1; omega)
        (fun a b _ hne => by simp [show ¬ (a = p ∧ b = q - 1 ∧ 0 < q) from fun e => hne ⟨e.1, e.2.1⟩])]
      simp [c4]
    · rw [sumTri_zero n _ (fun a b _ => by simp [c4])]; simp [c4]
  have t0 : sumTri n (fun a b => if a = p ∧ b = q then
        ((if p + 1 < n then φ.toFun (coneR n q) else 0) +
         (if q < p then φ.toFun (coneR n q) else 0) +
         (if q + 1 ≤ p then φ.toFun (coneRH n q) else 0) +
         (if 0 < q then φ.toFun (coneRH n (q - 1)) else 0)) * y a b else 0) =
      ((if p + 1 < n then φ.toFun (coneR n q) else 0) +
       (if q < p then φ.toFun (coneR n q) else 0) +
       (if q + 1 ≤ p then φ.toFun (coneRH n q) else 0) +
       (if 0 < q then φ.toFun (coneRH n (q - 1)) else 0)) * y p q := by
    rw [sumTri_single n p q _ hpq.2 hpq.1 (fun a b _ hne => by simp [hne])]; simp
  rw [t1, t2, t3, t4, t0]
  by_cases c1 : p + 1 < n <;> by_cases c2 : q < p <;> by_cases c3 : q + 1 ≤ p <;> by_cases c4 : 0 < q <;>
    simp [c1, c2, c3, c4] <;> grind

/-- Rescaled eigenvalue equation for `sheetLE` in density coordinates `x p q = v p q * φ(1 / volE n p q)`. -/
theorem sheetLE_eigen_density_eq (n : Nat) (hn : 1 ≤ n) (lam : α) (v : Nat → Nat → α)
    (heig : ∀ p q, inTri n p q → triOp n (liftKernel φ.toFun (sheetLEKernel n)) v p q = lam * v p q)
    (p q : Nat) (hpq : inTri n p q) :
    let x := fun a b => v a b * φ.toFun (1 / volE n a b)
    (if p = q then φ.toFun (1 / 2 : Rat) else 1) * φ.toFun ((2 * p + 1 : Nat) : Rat) * lam * x p q =
      (if p + 1 < n then φ.toFun ((2 * (p + 1) : Nat) : Rat) * (x (p + 1) q - x p q) else 0) +
      (if q < p then φ.toFun ((2 * p : Nat) : Rat) * (x (p - 1) q - x p q) else 0) +
      (if q + 1 ≤ p then φ.toFun ((2 * p + 1 : Nat) : Rat) * (x p (q + 1) - x p q) else 0) +
      (if 0 < q then φ.toFun ((2 * p + 1 : Nat) : Rat) * (x p (q - 1) - x p q) else 0) := by
  intro x
  have h1 := heig p q hpq
  rw [triOp_sheetLE_eq_density φ n hn v p q hpq] at h1
  have hv_eq : v p q = φ.toFun (volE n p q) * x p q := by
    have hne : volE n p q ≠ 0 := by have := volE_pos n p q hn; grind
    have hc := φ.mul_inv_cancel (volE n p q) hne
    change v p q = φ.toFun (volE n p q) * (v p q * φ.toFun (1 / volE n p q))
    have h2 : φ.toFun (volE n p q) * (v p q * φ.toFun (1 / volE n p q)) =
        (φ.toFun (volE n p q) * φ.toFun (1 / volE n p q)) * v p q := by grind
    rw [h2, hc]; grind
  -- Multiply by φ(2 * n)
  have hmul : φ.toFun ((2 * n : Nat) : Rat) * (
      (if p + 1 < n then φ.toFun (coneRH n p) * (x (p + 1) q - x p q) else 0) +
      (if q < p then φ.toFun (coneRH n (p - 1)) * (x (p - 1) q - x p q) else 0) +
      (if q + 1 ≤ p then φ.toFun (coneR n p) * (x p (q + 1) - x p q) else 0) +
      (if 0 < q then φ.toFun (coneR n p) * (x p (q - 1) - x p q) else 0)) =
      φ.toFun ((2 * n : Nat) : Rat) * (lam * v p q) := by
    rw [h1]
  have h2n0 : ((2 * n : Nat) : Rat) ≠ 0 := by exact_mod_cast (by omega : 2 * n ≠ 0)
  have hn0 : (n : Rat) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have h2n_coneR : ∀ k, ((2 * n : Nat) : Rat) * coneR n k = ((2 * k + 1 : Nat) : Rat) := by
    intro k; unfold coneR; rw [Rat.mul_comm, Rat.div_mul_cancel h2n0]
  have h2n_coneRH : ∀ k, ((2 * n : Nat) : Rat) * coneRH n k = ((2 * (k + 1) : Nat) : Rat) := by
    intro k; unfold coneRH
    have hnum : ((2 * n : Nat) : Rat) = 2 * (n : Rat) := by push_cast; grind
    rw [hnum, show (2 * (n : Rat)) * (((k + 1 : Nat) : Rat) / (n : Rat)) =
        2 * ((((k + 1 : Nat) : Rat) / (n : Rat)) * (n : Rat)) by grind,
        Rat.div_mul_cancel hn0]
    push_cast; grind
  have h2n_volE : ((2 * n : Nat) : Rat) * volE n p q =
      (if p = q then (1 / 2 : Rat) else 1) * ((2 * p + 1 : Nat) : Rat) := by
    unfold volE
    by_cases hpq' : p = q
    · simp only [hpq', ↓reduceIte]
      have h := h2n_coneR q
      have hmul2 : ((2 * n : Nat) : Rat) * (coneR n q / 2) = (((2 * n : Nat) : Rat) * coneR n q) / 2 := by grind
      rw [hmul2, h]; grind
    · simp only [hpq', ↓reduceIte, h2n_coneR p]; grind
  have hLHS : φ.toFun ((2 * n : Nat) : Rat) * (lam * v p q) =
      (if p = q then φ.toFun (1 / 2 : Rat) else 1) * φ.toFun ((2 * p + 1 : Nat) : Rat) * lam * x p q := by
    rw [hv_eq]
    have hasso : φ.toFun ((2 * n : Nat) : Rat) * (lam * (φ.toFun (volE n p q) * x p q)) =
        φ.toFun (((2 * n : Nat) : Rat) * volE n p q) * lam * x p q := by
      rw [φ.map_mul]; grind
    rw [hasso, h2n_volE, φ.map_mul]
    by_cases hpq' : p = q <;> simp [hpq', φ.map_one] <;> grind
  rw [hLHS] at hmul
  rw [← hmul]
  have hr1 : φ.toFun ((2 * n : Nat) : Rat) * (if p + 1 < n then φ.toFun (coneRH n p) * (x (p + 1) q - x p q) else 0) =
      if p + 1 < n then φ.toFun ((2 * (p + 1) : Nat) : Rat) * (x (p + 1) q - x p q) else 0 := by
    by_cases c1 : p + 1 < n
    · simp only [c1, ↓reduceIte]
      have ha : φ.toFun ((2 * n : Nat) : Rat) * (φ.toFun (coneRH n p) * (x (p + 1) q - x p q)) =
          φ.toFun (((2 * n : Nat) : Rat) * coneRH n p) * (x (p + 1) q - x p q) := by
        rw [φ.map_mul]; grind
      rw [ha, h2n_coneRH p]
    · simp [c1]; grind
  have hr2 : φ.toFun ((2 * n : Nat) : Rat) * (if q < p then φ.toFun (coneRH n (p - 1)) * (x (p - 1) q - x p q) else 0) =
      if q < p then φ.toFun ((2 * p : Nat) : Rat) * (x (p - 1) q - x p q) else 0 := by
    by_cases c2 : q < p
    · simp only [c2, ↓reduceIte]
      have hm1 : p - 1 + 1 = p := by omega
      have ha : φ.toFun ((2 * n : Nat) : Rat) * (φ.toFun (coneRH n (p - 1)) * (x (p - 1) q - x p q)) =
          φ.toFun (((2 * n : Nat) : Rat) * coneRH n (p - 1)) * (x (p - 1) q - x p q) := by
        rw [φ.map_mul]; grind
      rw [ha, h2n_coneRH (p - 1), hm1]
    · simp [c2]; grind
  have hr3 : φ.toFun ((2 * n : Nat) : Rat) * (if q + 1 ≤ p then φ.toFun (coneR n p) * (x p (q + 1) - x p q) else 0) =
      if q + 1 ≤ p then φ.toFun ((2 * p + 1 : Nat) : Rat) * (x p (q + 1) - x p q) else 0 := by
    by_cases c3 : q + 1 ≤ p
    · simp only [c3, ↓reduceIte]
      have ha : φ.toFun ((2 * n : Nat) : Rat) * (φ.toFun (coneR n p) * (x p (q + 1) - x p q)) =
          φ.toFun (((2 * n : Nat) : Rat) * coneR n p) * (x p (q + 1) - x p q) := by
        rw [φ.map_mul]; grind
      rw [ha, h2n_coneR p]
    · simp [c3]; grind
  have hr4 : φ.toFun ((2 * n : Nat) : Rat) * (if 0 < q then φ.toFun (coneR n p) * (x p (q - 1) - x p q) else 0) =
      if 0 < q then φ.toFun ((2 * p + 1 : Nat) : Rat) * (x p (q - 1) - x p q) else 0 := by
    by_cases c4 : 0 < q
    · simp only [c4, ↓reduceIte]
      have ha : φ.toFun ((2 * n : Nat) : Rat) * (φ.toFun (coneR n p) * (x p (q - 1) - x p q)) =
          φ.toFun (((2 * n : Nat) : Rat) * coneR n p) * (x p (q - 1) - x p q) := by
        rw [φ.map_mul]; grind
      rw [ha, h2n_coneR p]
    · simp [c4]; grind
  have hdist : ∀ a b c d e : α, a * (b + c + d + e) = a * b + a * c + a * d + a * e := fun a b c d e => by grind
  rw [hdist, hr1, hr2, hr3, hr4]

/-- Rescaled eigenvalue equation for `sheetLIT` in density coordinates `y p q = v p q * φ(1 / volIT n p q)`. -/
theorem sheetLIT_eigen_density_eq (n : Nat) (hn : 1 ≤ n) (lam : α) (v : Nat → Nat → α)
    (heig : ∀ p q, inTri n p q → triOp n (liftKernel φ.toFun (sheetLITKernel n)) v p q = lam * v p q)
    (p q : Nat) (hpq : inTri n p q) :
    let y := fun a b => v a b * φ.toFun (1 / volIT n a b)
    (if p = q then φ.toFun (1 / 2 : Rat) else 1) * φ.toFun ((2 * q + 1 : Nat) : Rat) * lam * y p q =
      (if p + 1 < n then φ.toFun ((2 * q + 1 : Nat) : Rat) * (y (p + 1) q - y p q) else 0) +
      (if q < p then φ.toFun ((2 * q + 1 : Nat) : Rat) * (y (p - 1) q - y p q) else 0) +
      (if q + 1 ≤ p then φ.toFun ((2 * (q + 1) : Nat) : Rat) * (y p (q + 1) - y p q) else 0) +
      (if 0 < q then φ.toFun ((2 * q : Nat) : Rat) * (y p (q - 1) - y p q) else 0) := by
  intro y
  have h1 := heig p q hpq
  rw [triOp_sheetLIT_eq_density φ n hn v p q hpq] at h1
  have hv_eq : v p q = φ.toFun (volIT n p q) * y p q := by
    have hne : volIT n p q ≠ 0 := by have := volIT_pos n p q hn; grind
    have hc := φ.mul_inv_cancel (volIT n p q) hne
    change v p q = φ.toFun (volIT n p q) * (v p q * φ.toFun (1 / volIT n p q))
    have h2 : φ.toFun (volIT n p q) * (v p q * φ.toFun (1 / volIT n p q)) =
        (φ.toFun (volIT n p q) * φ.toFun (1 / volIT n p q)) * v p q := by grind
    rw [h2, hc]; grind
  have hmul : φ.toFun ((2 * n : Nat) : Rat) * (
      (if p + 1 < n then φ.toFun (coneR n q) * (y (p + 1) q - y p q) else 0) +
      (if q < p then φ.toFun (coneR n q) * (y (p - 1) q - y p q) else 0) +
      (if q + 1 ≤ p then φ.toFun (coneRH n q) * (y p (q + 1) - y p q) else 0) +
      (if 0 < q then φ.toFun (coneRH n (q - 1)) * (y p (q - 1) - y p q) else 0)) =
      φ.toFun ((2 * n : Nat) : Rat) * (lam * v p q) := by
    rw [h1]
  have h2n0 : ((2 * n : Nat) : Rat) ≠ 0 := by exact_mod_cast (by omega : 2 * n ≠ 0)
  have hn0 : (n : Rat) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have h2n_coneR : ∀ k, ((2 * n : Nat) : Rat) * coneR n k = ((2 * k + 1 : Nat) : Rat) := by
    intro k; unfold coneR; rw [Rat.mul_comm, Rat.div_mul_cancel h2n0]
  have h2n_coneRH : ∀ k, ((2 * n : Nat) : Rat) * coneRH n k = ((2 * (k + 1) : Nat) : Rat) := by
    intro k; unfold coneRH
    have hnum : ((2 * n : Nat) : Rat) = 2 * (n : Rat) := by push_cast; grind
    rw [hnum, show (2 * (n : Rat)) * (((k + 1 : Nat) : Rat) / (n : Rat)) =
        2 * ((((k + 1 : Nat) : Rat) / (n : Rat)) * (n : Rat)) by grind,
        Rat.div_mul_cancel hn0]
    push_cast; grind
  have h2n_volIT : ((2 * n : Nat) : Rat) * volIT n p q =
      (if p = q then (1 / 2 : Rat) else 1) * ((2 * q + 1 : Nat) : Rat) := by
    unfold volIT
    by_cases hpq' : p = q
    · simp only [hpq', ↓reduceIte]
      have h := h2n_coneR q
      have hmul2 : ((2 * n : Nat) : Rat) * (coneR n q / 2) = (((2 * n : Nat) : Rat) * coneR n q) / 2 := by grind
      rw [hmul2, h]; grind
    · simp only [hpq', ↓reduceIte, h2n_coneR q]; grind
  have hLHS : φ.toFun ((2 * n : Nat) : Rat) * (lam * v p q) =
      (if p = q then φ.toFun (1 / 2 : Rat) else 1) * φ.toFun ((2 * q + 1 : Nat) : Rat) * lam * y p q := by
    rw [hv_eq]
    have hasso : φ.toFun ((2 * n : Nat) : Rat) * (lam * (φ.toFun (volIT n p q) * y p q)) =
        φ.toFun (((2 * n : Nat) : Rat) * volIT n p q) * lam * y p q := by
      rw [φ.map_mul]; grind
    rw [hasso, h2n_volIT, φ.map_mul]
    by_cases hpq' : p = q <;> simp [hpq', φ.map_one] <;> grind
  rw [hLHS] at hmul
  rw [← hmul]
  have hr1 : φ.toFun ((2 * n : Nat) : Rat) * (if p + 1 < n then φ.toFun (coneR n q) * (y (p + 1) q - y p q) else 0) =
      if p + 1 < n then φ.toFun ((2 * q + 1 : Nat) : Rat) * (y (p + 1) q - y p q) else 0 := by
    by_cases c1 : p + 1 < n
    · simp only [c1, ↓reduceIte]
      have ha : φ.toFun ((2 * n : Nat) : Rat) * (φ.toFun (coneR n q) * (y (p + 1) q - y p q)) =
          φ.toFun (((2 * n : Nat) : Rat) * coneR n q) * (y (p + 1) q - y p q) := by
        rw [φ.map_mul]; grind
      rw [ha, h2n_coneR q]
    · simp [c1]; grind
  have hr2 : φ.toFun ((2 * n : Nat) : Rat) * (if q < p then φ.toFun (coneR n q) * (y (p - 1) q - y p q) else 0) =
      if q < p then φ.toFun ((2 * q + 1 : Nat) : Rat) * (y (p - 1) q - y p q) else 0 := by
    by_cases c2 : q < p
    · simp only [c2, ↓reduceIte]
      have ha : φ.toFun ((2 * n : Nat) : Rat) * (φ.toFun (coneR n q) * (y (p - 1) q - y p q)) =
          φ.toFun (((2 * n : Nat) : Rat) * coneR n q) * (y (p - 1) q - y p q) := by
        rw [φ.map_mul]; grind
      rw [ha, h2n_coneR q]
    · simp [c2]; grind
  have hr3 : φ.toFun ((2 * n : Nat) : Rat) * (if q + 1 ≤ p then φ.toFun (coneRH n q) * (y p (q + 1) - y p q) else 0) =
      if q + 1 ≤ p then φ.toFun ((2 * (q + 1) : Nat) : Rat) * (y p (q + 1) - y p q) else 0 := by
    by_cases c3 : q + 1 ≤ p
    · simp only [c3, ↓reduceIte]
      have ha : φ.toFun ((2 * n : Nat) : Rat) * (φ.toFun (coneRH n q) * (y p (q + 1) - y p q)) =
          φ.toFun (((2 * n : Nat) : Rat) * coneRH n q) * (y p (q + 1) - y p q) := by
        rw [φ.map_mul]; grind
      rw [ha, h2n_coneRH q]
    · simp [c3]; grind
  have hr4 : φ.toFun ((2 * n : Nat) : Rat) * (if 0 < q then φ.toFun (coneRH n (q - 1)) * (y p (q - 1) - y p q) else 0) =
      if 0 < q then φ.toFun ((2 * q : Nat) : Rat) * (y p (q - 1) - y p q) else 0 := by
    by_cases c4 : 0 < q
    · simp only [c4, ↓reduceIte]
      have hq1 : q - 1 + 1 = q := by omega
      have ha : φ.toFun ((2 * n : Nat) : Rat) * (φ.toFun (coneRH n (q - 1)) * (y p (q - 1) - y p q)) =
          φ.toFun (((2 * n : Nat) : Rat) * coneRH n (q - 1)) * (y p (q - 1) - y p q) := by
        rw [φ.map_mul]; grind
      rw [ha, h2n_coneRH (q - 1), hq1]
    · simp [c4]; grind
  have hdist : ∀ a b c d e : α, a * (b + c + d + e) = a * b + a * c + a * d + a * e := fun a b c d e => by grind
  rw [hdist, hr1, hr2, hr3, hr4]

private theorem sumTri_swap {β : Type} [Lean.Grind.CommRing β] (n : Nat)
    (F : Nat → Nat → Nat → Nat → β) :
    sumTri n (fun r s => sumTri n (fun a b => F r s a b)) =
      sumTri n (fun a b => sumTri n (fun r s => F r s a b)) := by
  unfold sumTri
  dsimp only
  have s1 : sumToG n (fun r => sumToG (r + 1) (fun s => sumToG n (fun a => sumToG (a + 1) (fun b => F r s a b)))) =
      sumToG n (fun r => sumToG n (fun a => sumToG (r + 1) (fun s => sumToG (a + 1) (fun b => F r s a b)))) := by
    apply sumToG_congr; intro r _; exact sumToG_comm (r + 1) n _
  rw [s1, sumToG_comm]
  apply sumToG_congr; intro a _
  have s2 : sumToG n (fun r => sumToG (r + 1) (fun s => sumToG (a + 1) (fun b => F r s a b))) =
      sumToG n (fun r => sumToG (a + 1) (fun b => sumToG (r + 1) (fun s => F r s a b))) := by
    apply sumToG_congr; intro r _; exact sumToG_comm (r + 1) (a + 1) _
  rw [s2, sumToG_comm]

private theorem triP_sumTri (half : α) (n : Nat) (F : Nat → Nat → Nat → Nat → α) (k : Nat) :
    triP half n (fun p q => sumTri n (fun a b => F a b p q)) k =
      sumTri n (fun a b => triP half n (F a b) k) := by
  unfold triP
  split
  · rw [← sumTri_mul_left]
    dsimp only
    have hcon : sumTri n (fun p q => half * (((if p = k then (1 : α) else 0) + (if q = k then 1 else 0)) *
        sumTri n (fun a b => F a b p q))) =
        sumTri n (fun p q => sumTri n (fun a b =>
          half * (((if p = k then (1 : α) else 0) + (if q = k then 1 else 0)) * F a b p q))) := by
      apply sumTri_congr; intro p q _
      rw [show half * (((if p = k then (1 : α) else 0) + (if q = k then 1 else 0)) *
              sumTri n (fun a b => F a b p q)) =
            (half * ((if p = k then (1 : α) else 0) + (if q = k then 1 else 0))) *
              sumTri n (fun a b => F a b p q) by grind,
          ← sumTri_mul_left]
      apply sumTri_congr; intro a b _; grind
    rw [hcon, sumTri_swap]
    apply sumTri_congr; intro a b _
    rw [← sumTri_mul_left]
  · symm; exact sumTri_zero n _ (fun _ _ _ => rfl)

private theorem triOp_sumTri (n : Nat) (C : Nat → Nat → Nat → Nat → α)
    (F : Nat → Nat → Nat → Nat → α) (p q : Nat) :
    triOp n C (fun r s => sumTri n (fun a b => F a b r s)) p q =
      sumTri n (fun a b => triOp n C (F a b) p q) := by
  unfold triOp
  dsimp only
  have hcon : sumTri n (fun r s => C p q r s * sumTri n (fun a b => F a b r s)) =
      sumTri n (fun r s => sumTri n (fun a b => C p q r s * F a b r s)) := by
    apply sumTri_congr; intro r s _; rw [← sumTri_mul_left]
  rw [hcon, sumTri_swap]

private theorem sumToG_sumTri (m n : Nat) (F : Nat → Nat → Nat → α) :
    sumToG m (fun k => sumTri n (fun a b => F a b k)) =
      sumTri n (fun a b => sumToG m (fun k => F a b k)) := by
  unfold sumTri
  rw [sumToG_comm]
  apply sumToG_congr; intro a _
  exact sumToG_comm m (a + 1) _

private theorem sumTri_basis_linear (n : Nat) (L : (Nat → Nat → α) → α)
    (hL_congr : ∀ u v, (∀ p q, inTri n p q → u p q = v p q) → L u = L v)
    (hL_sumTri : ∀ F : Nat → Nat → Nat → Nat → α,
      L (fun p q => sumTri n (fun a b => F a b p q)) = sumTri n (fun a b => L (F a b)))
    (hL_scale : ∀ c : α, ∀ u, L (fun p q => c * u p q) = c * L u)
    (v : Nat → Nat → α) :
    L v = sumTri n (fun a b => v a b * L (fun p q => φ.toFun (triBasis a b p q))) := by
  rw [hL_congr v (fun p q => sumTri n (fun a b => v a b * φ.toFun (triBasis a b p q)))
        (fun p q hpq => sumTri_basis_expand φ n v p q hpq)]
  rw [hL_sumTri]
  apply sumTri_congr; intro a b _
  exact hL_scale (v a b) (fun p q => φ.toFun (triBasis a b p q))

/-- Polymorphic density-coordinate defect vanishing for `sheetLE` (`∀ j + 1 < n`). -/
theorem sheetLE_blind_defect_density_zero (n : Nat) (hn : 2 ≤ n) (lam : α) (v : Nat → Nat → α)
    (heig : ∀ p q, inTri n p q → triOp n (liftKernel φ.toFun (sheetLEKernel n)) v p q = lam * v p q)
    (hblind : ∀ k, k < n → triP (φ.toFun (1 / 2 : Rat)) n v k = 0)
    (j : Nat) (hj : j + 1 < n) :
    let x := fun a b => v a b * φ.toFun (1 / volE n a b)
    sumToG (j + 1) (fun q => x j q + x (j + 1) q) = 0 := by
  intro x
  have hn1 : 1 ≤ n := by omega
  let Dsum : (Nat → Nat → α) → α := fun u =>
    - sumToG (j + 1) (fun k =>
        triP (φ.toFun (1 / 2 : Rat)) n (triOp n (liftKernel φ.toFun (sheetLEKernel n)) u) k -
        sumToG n (fun c => φ.toFun (colK1D false n c k) * triP (φ.toFun (1 / 2 : Rat)) n u c))
  have hD_zero : Dsum v = 0 := by
    dsimp only [Dsum]
    rw [sumToG_zero (j + 1) _ (fun k hk => by
      have htri1 : triP (φ.toFun (1 / 2 : Rat)) n
          (triOp n (liftKernel φ.toFun (sheetLEKernel n)) v) k =
          lam * triP (φ.toFun (1 / 2 : Rat)) n v k := by
        rw [triP_congr (φ.toFun (1 / 2 : Rat)) n _ (fun p q => lam * v p q) heig k]
        unfold triP
        simp only [show k < n by omega, ↓reduceIte]
        have hmul : sumTri n (fun p q =>
            ((if p = k then (1 : α) else 0) + (if q = k then 1 else 0)) * (lam * v p q)) =
            lam * sumTri n (fun p q =>
            ((if p = k then (1 : α) else 0) + (if q = k then 1 else 0)) * v p q) := by
          rw [← sumTri_mul_left]; apply sumTri_congr; intro p q _; grind
        rw [hmul]; grind
      have hK0 : sumToG n (fun c => φ.toFun (colK1D false n c k) * triP (φ.toFun (1 / 2 : Rat)) n v c) = 0 := by
        apply sumToG_zero; intro c hc; rw [hblind c hc]; grind
      rw [htri1, hblind k (by omega), hK0]; grind)]
    grind
  let RHS : (Nat → Nat → α) → α := fun u =>
    φ.toFun (1 / ((4 * n : Nat) : Rat)) *
      sumToG (j + 1) (fun q => u j q * φ.toFun (1 / volE n j q) +
                                u (j + 1) q * φ.toFun (1 / volE n (j + 1) q))
  have hbasis : ∀ a b, inTri n a b →
      Dsum (fun p q => φ.toFun (triBasis a b p q)) = RHS (fun p q => φ.toFun (triBasis a b p q)) := by
    intro a b hab
    have hRat := bondCoord_coneDE_density n hn (triBasis a b) j hj
    unfold coneDE bondCoord coneD at hRat
    have hLHS : Dsum (fun p q => φ.toFun (triBasis a b p q)) =
        φ.toFun (- sumTo (j + 1) (fun k =>
          finePooled n (L0 true n (sheetE_Vec (triBasis a b))) k -
          K1D false n (finePooled n (sheetE_Vec (triBasis a b))) k)) := by
      dsimp only [Dsum]
      rw [φ.map_neg, φ.map_sumTo]
      congr 1
      apply sumToG_congr; intro k hk
      have hk_lt : k < n := by omega
      rw [φ.map_sub, K1D_congr false n _ _ (fun c _ => finePooled_sheetE_Vec n (triBasis a b) c) k]
      have hK : φ.toFun (K1D false n (triP (1 / 2 : Rat) n (triBasis a b)) k) =
          sumToG n (fun c => φ.toFun (colK1D false n c k) *
            triP (φ.toFun (1 / 2 : Rat)) n (fun p q => φ.toFun (triBasis a b p q)) c) := by
        rw [K1D_eq_sum_col false n _ k hk_lt, φ.map_sumTo]
        apply sumToG_congr; intro c hc
        rw [φ.map_mul]
        have htri : φ.toFun (triP (1 / 2 : Rat) n (triBasis a b) c) =
            triP (φ.toFun (1 / 2 : Rat)) n (fun p q => φ.toFun (triBasis a b p q)) c := by
          unfold triP
          simp only [hc, ↓reduceIte]
          rw [φ.map_mul, φ.map_sumTri]
          congr 1
          apply sumTri_congr; intro p q _
          rw [φ.map_mul, φ.map_add]
          by_cases h1 : p = c <;> by_cases h2 : q = c <;>
            simp [h1, h2, φ.map_one, φ.map_zero]
        rw [htri]; grind
      have hT : φ.toFun (finePooled n (L0 true n (sheetE_Vec (triBasis a b))) k) =
          triP (φ.toFun (1 / 2 : Rat)) n
            (triOp n (liftKernel φ.toFun (sheetLEKernel n)) (fun p q => φ.toFun (triBasis a b p q))) k := by
        have hf : finePooled n (L0 true n (sheetE_Vec (triBasis a b))) k =
            triP (1 / 2 : Rat) n (sheetLE n (triBasis a b)) k := by
          rw [finePooled_L0_cone_decomp,
              K1D_congr false n _ _ (fun c _ => finePooled_sheetE_Vec n (triBasis a b) c) k]
          have hc : coneD n (sheetE_Vec (triBasis a b)) k = coneDE n (triBasis a b) k := rfl
          rw [hc, ← triP_sheetLE_decomp n hn1 (triBasis a b) k]
        rw [hf]
        unfold triP
        simp only [hk_lt, ↓reduceIte]
        rw [φ.map_mul, φ.map_sumTri]
        congr 1
        apply sumTri_congr; intro p q hpq
        rw [φ.map_mul, φ.map_add]
        have hstep : φ.toFun (sheetLE n (triBasis a b) p q) =
            triOp n (liftKernel φ.toFun (sheetLEKernel n)) (fun r s => φ.toFun (triBasis a b r s)) p q := by
          rw [sheetLE_eq_triOp n hn1 (triBasis a b) p q hpq]
          unfold triOp liftKernel
          rw [φ.map_sumTri]
          apply sumTri_congr; intro r s _
          rw [φ.map_mul]
        rw [hstep]
        by_cases e1 : p = k <;> by_cases e2 : q = k <;> simp [e1, e2, φ.map_one, φ.map_zero]
      rw [hT, hK]
    have hRHS : RHS (fun p q => φ.toFun (triBasis a b p q)) =
        φ.toFun (sumTo (j + 1) (fun q => triBasis a b j q / volE n j q +
          triBasis a b (j + 1) q / volE n (j + 1) q) / ((4 * n : Nat) : Rat)) := by
      dsimp only [RHS]
      have hdiv : ∀ r s : Rat, φ.toFun (r / s) = φ.toFun r * φ.toFun (1 / s) := fun r s => by
        rw [show r / s = r * (1 / s) by grind, φ.map_mul]
      have hr : φ.toFun (sumTo (j + 1) (fun q => triBasis a b j q / volE n j q +
            triBasis a b (j + 1) q / volE n (j + 1) q) / ((4 * n : Nat) : Rat)) =
          φ.toFun (sumTo (j + 1) (fun q => triBasis a b j q / volE n j q +
            triBasis a b (j + 1) q / volE n (j + 1) q)) *
          φ.toFun (1 / ((4 * n : Nat) : Rat)) := hdiv _ _
      rw [hr, φ.map_sumTo]
      have hs : sumToG (j + 1) (fun q => φ.toFun (triBasis a b j q) * φ.toFun (1 / volE n j q) +
            φ.toFun (triBasis a b (j + 1) q) * φ.toFun (1 / volE n (j + 1) q)) =
          sumToG (j + 1) (fun q => φ.toFun (triBasis a b j q / volE n j q +
            triBasis a b (j + 1) q / volE n (j + 1) q)) := by
        apply sumToG_congr; intro q _
        rw [φ.map_add, hdiv (triBasis a b j q) (volE n j q), hdiv (triBasis a b (j + 1) q) (volE n (j + 1) q)]
      rw [hs]; grind
    rw [hLHS, hRHS, hRat]
  have hD_lin : Dsum v = sumTri n (fun a b => v a b * Dsum (fun p q => φ.toFun (triBasis a b p q))) := by
    apply sumTri_basis_linear φ n Dsum
    · intro u₁ u₂ hu
      dsimp only [Dsum]
      congr 1; apply sumToG_congr; intro k _
      have h1 : triP (φ.toFun (1 / 2 : Rat)) n
          (triOp n (liftKernel φ.toFun (sheetLEKernel n)) u₁) k =
          triP (φ.toFun (1 / 2 : Rat)) n
          (triOp n (liftKernel φ.toFun (sheetLEKernel n)) u₂) k :=
        triP_congr _ n _ _ (fun p q _ => triOp_congr n _ u₁ u₂ hu p q) k
      have h2 : sumToG n (fun c => φ.toFun (colK1D false n c k) * triP (φ.toFun (1 / 2 : Rat)) n u₁ c) =
          sumToG n (fun c => φ.toFun (colK1D false n c k) * triP (φ.toFun (1 / 2 : Rat)) n u₂ c) := by
        apply sumToG_congr; intro c _; rw [triP_congr _ n u₁ u₂ hu c]
      rw [h1, h2]
    · intro F
      dsimp only [Dsum]
      have hF : ∀ k,
          triP (φ.toFun (1 / 2 : Rat)) n
            (triOp n (liftKernel φ.toFun (sheetLEKernel n)) (fun p q => sumTri n (fun a b => F a b p q))) k -
          sumToG n (fun c => φ.toFun (colK1D false n c k) *
            triP (φ.toFun (1 / 2 : Rat)) n (fun p q => sumTri n (fun a b => F a b p q)) c) =
          sumTri n (fun a b =>
            triP (φ.toFun (1 / 2 : Rat)) n (triOp n (liftKernel φ.toFun (sheetLEKernel n)) (F a b)) k -
            sumToG n (fun c => φ.toFun (colK1D false n c k) * triP (φ.toFun (1 / 2 : Rat)) n (F a b) c)) := by
        intro k
        have h1 : triP (φ.toFun (1 / 2 : Rat)) n
            (triOp n (liftKernel φ.toFun (sheetLEKernel n)) (fun p q => sumTri n (fun a b => F a b p q))) k =
            sumTri n (fun a b => triP (φ.toFun (1 / 2 : Rat)) n
              (triOp n (liftKernel φ.toFun (sheetLEKernel n)) (F a b)) k) := by
          rw [triP_congr _ n _ (fun p q => sumTri n (fun a b => triOp n _ (F a b) p q))
            (fun p q _ => triOp_sumTri n _ F p q) k, triP_sumTri]
        have h2 : sumToG n (fun c => φ.toFun (colK1D false n c k) *
            triP (φ.toFun (1 / 2 : Rat)) n (fun p q => sumTri n (fun a b => F a b p q)) c) =
            sumTri n (fun a b => sumToG n (fun c => φ.toFun (colK1D false n c k) *
              triP (φ.toFun (1 / 2 : Rat)) n (F a b) c)) := by
          have hs : sumToG n (fun c => φ.toFun (colK1D false n c k) *
              triP (φ.toFun (1 / 2 : Rat)) n (fun p q => sumTri n (fun a b => F a b p q)) c) =
              sumToG n (fun c => sumTri n (fun a b => φ.toFun (colK1D false n c k) *
                triP (φ.toFun (1 / 2 : Rat)) n (F a b) c)) := by
            apply sumToG_congr; intro c _
            rw [triP_sumTri, sumTri_mul_left]
          rw [hs, sumToG_sumTri]
        rw [h1, h2, sumTri_sub]
      rw [sumToG_congr (j + 1) _ _ (fun k _ => hF k), sumToG_sumTri]
      have hneg : ∀ z : α, -z = (-1 : α) * z := fun z => by grind
      rw [hneg, ← sumTri_mul_left]
      apply sumTri_congr; intro a b _; grind
    · intro c u
      dsimp only [Dsum]
      have hsub : sumToG (j + 1) (fun k =>
          triP (φ.toFun (1 / 2 : Rat)) n (triOp n (liftKernel φ.toFun (sheetLEKernel n)) (fun p q => c * u p q)) k -
          sumToG n (fun d => φ.toFun (colK1D false n d k) * triP (φ.toFun (1 / 2 : Rat)) n (fun p q => c * u p q) d)) =
          c * sumToG (j + 1) (fun k =>
            triP (φ.toFun (1 / 2 : Rat)) n (triOp n (liftKernel φ.toFun (sheetLEKernel n)) u) k -
            sumToG n (fun d => φ.toFun (colK1D false n d k) * triP (φ.toFun (1 / 2 : Rat)) n u d)) := by
        rw [← sumToG_mul_left]
        apply sumToG_congr; intro k _
        rw [triP_congr _ n _ (fun p q => c * triOp n _ u p q)
          (fun p q _ => triOp_scale n _ c u p q) k, triP_scale]
        have hK : sumToG n (fun d => φ.toFun (colK1D false n d k) *
            triP (φ.toFun (1 / 2 : Rat)) n (fun p q => c * u p q) d) =
            c * sumToG n (fun d => φ.toFun (colK1D false n d k) * triP (φ.toFun (1 / 2 : Rat)) n u d) := by
          rw [← sumToG_mul_left]; apply sumToG_congr; intro d _
          rw [triP_scale]; grind
        rw [hK]; grind
      rw [hsub]; grind
  have hRHS_lin : RHS v = sumTri n (fun a b => v a b * RHS (fun p q => φ.toFun (triBasis a b p q))) := by
    apply sumTri_basis_linear φ n RHS
    · intro u₁ u₂ hu
      dsimp only [RHS]; congr 1
      apply sumToG_congr; intro q hq
      rw [hu j q ⟨by omega, by omega⟩, hu (j + 1) q ⟨by omega, hj⟩]
    · intro F
      dsimp only [RHS]
      have h1 : sumToG (j + 1) (fun q => sumTri n (fun a b => F a b j q) * φ.toFun (1 / volE n j q) +
          sumTri n (fun a b => F a b (j + 1) q) * φ.toFun (1 / volE n (j + 1) q)) =
          sumTri n (fun a b => sumToG (j + 1) (fun q =>
            F a b j q * φ.toFun (1 / volE n j q) + F a b (j + 1) q * φ.toFun (1 / volE n (j + 1) q))) := by
        have hs : sumToG (j + 1) (fun q => sumTri n (fun a b => F a b j q) * φ.toFun (1 / volE n j q) +
            sumTri n (fun a b => F a b (j + 1) q) * φ.toFun (1 / volE n (j + 1) q)) =
            sumToG (j + 1) (fun q => sumTri n (fun a b =>
              F a b j q * φ.toFun (1 / volE n j q) + F a b (j + 1) q * φ.toFun (1 / volE n (j + 1) q))) := by
          apply sumToG_congr; intro q _
          have m1 : sumTri n (fun a b => F a b j q) * φ.toFun (1 / volE n j q) =
              sumTri n (fun a b => F a b j q * φ.toFun (1 / volE n j q)) := by
            have : ∀ z : α, z * φ.toFun (1 / volE n j q) = φ.toFun (1 / volE n j q) * z := fun z => by grind
            rw [this, ← sumTri_mul_left]; apply sumTri_congr; intro a b _; grind
          have m2 : sumTri n (fun a b => F a b (j + 1) q) * φ.toFun (1 / volE n (j + 1) q) =
              sumTri n (fun a b => F a b (j + 1) q * φ.toFun (1 / volE n (j + 1) q)) := by
            have : ∀ z : α, z * φ.toFun (1 / volE n (j + 1) q) = φ.toFun (1 / volE n (j + 1) q) * z := fun z => by grind
            rw [this, ← sumTri_mul_left]; apply sumTri_congr; intro a b _; grind
          rw [m1, m2, ← sumTri_add]
        rw [hs, sumToG_sumTri]
      rw [h1, sumTri_mul_left]
    · intro c u
      dsimp only [RHS]
      have hs : sumToG (j + 1) (fun q => (c * u j q) * φ.toFun (1 / volE n j q) +
          (c * u (j + 1) q) * φ.toFun (1 / volE n (j + 1) q)) =
          c * sumToG (j + 1) (fun q => u j q * φ.toFun (1 / volE n j q) +
            u (j + 1) q * φ.toFun (1 / volE n (j + 1) q)) := by
        rw [← sumToG_mul_left]; apply sumToG_congr; intro q _; grind
      rw [hs]; grind
  have hEq : RHS v = 0 := by
    rw [hRHS_lin, show (sumTri n fun a b => v a b * RHS fun p q => φ.toFun (triBasis a b p q)) =
        sumTri n (fun a b => v a b * Dsum fun p q => φ.toFun (triBasis a b p q)) from
      sumTri_congr n _ _ (fun a b hab => by rw [hbasis a b hab]), ← hD_lin, hD_zero]
  have h4n_ne : (1 / ((4 * n : Nat) : Rat)) ≠ 0 := by
    have h4n : ((4 * n : Nat) : Rat) ≠ 0 := by exact_mod_cast (by omega : 4 * n ≠ 0)
    intro h
    have hc := Rat.div_mul_cancel h4n (a := (1 : Rat))
    rw [h] at hc; grind
  exact φ.reg_of_ne_zero (1 / ((4 * n : Nat) : Rat)) h4n_ne _ hEq

/-- Polymorphic density-coordinate defect vanishing for `sheetLIT` (`∀ j + 1 < n`). -/
theorem sheetLIT_blind_defect_density_zero (n : Nat) (hn : 2 ≤ n) (lam : α) (v : Nat → Nat → α)
    (heig : ∀ p q, inTri n p q → triOp n (liftKernel φ.toFun (sheetLITKernel n)) v p q = lam * v p q)
    (hblind : ∀ k, k < n → triP (φ.toFun (1 / 2 : Rat)) n v k = 0)
    (j : Nat) (hj : j + 1 < n) :
    let y := fun a b => v a b * φ.toFun (1 / volIT n a b)
    sumRangeG (j + 1) (n - (j + 1)) (fun p => y p j + y p (j + 1)) = 0 := by
  intro y
  have hn1 : 1 ≤ n := by omega
  let Dsum : (Nat → Nat → α) → α := fun u =>
    - sumToG (j + 1) (fun k =>
        triP (φ.toFun (1 / 2 : Rat)) n (triOp n (liftKernel φ.toFun (sheetLITKernel n)) u) k -
        sumToG n (fun c => φ.toFun (colK1D false n c k) * triP (φ.toFun (1 / 2 : Rat)) n u c))
  have hD_zero : Dsum v = 0 := by
    dsimp only [Dsum]
    rw [sumToG_zero (j + 1) _ (fun k hk => by
      have htri1 : triP (φ.toFun (1 / 2 : Rat)) n
          (triOp n (liftKernel φ.toFun (sheetLITKernel n)) v) k =
          lam * triP (φ.toFun (1 / 2 : Rat)) n v k := by
        rw [triP_congr (φ.toFun (1 / 2 : Rat)) n _ (fun p q => lam * v p q) heig k]
        unfold triP
        simp only [show k < n by omega, ↓reduceIte]
        have hmul : sumTri n (fun p q =>
            ((if p = k then (1 : α) else 0) + (if q = k then 1 else 0)) * (lam * v p q)) =
            lam * sumTri n (fun p q =>
            ((if p = k then (1 : α) else 0) + (if q = k then 1 else 0)) * v p q) := by
          rw [← sumTri_mul_left]; apply sumTri_congr; intro p q _; grind
        rw [hmul]; grind
      have hK0 : sumToG n (fun c => φ.toFun (colK1D false n c k) * triP (φ.toFun (1 / 2 : Rat)) n v c) = 0 := by
        apply sumToG_zero; intro c hc; rw [hblind c hc]; grind
      rw [htri1, hblind k (by omega), hK0]; grind)]
    grind
  let RHS : (Nat → Nat → α) → α := fun u =>
    φ.toFun (1 / ((4 * n : Nat) : Rat)) *
      sumRangeG (j + 1) (n - (j + 1)) (fun p =>
        u p j * φ.toFun (1 / volIT n p j) + u p (j + 1) * φ.toFun (1 / volIT n p (j + 1)))
  have hbasis : ∀ a b, inTri n a b →
      Dsum (fun p q => φ.toFun (triBasis a b p q)) = RHS (fun p q => φ.toFun (triBasis a b p q)) := by
    intro a b hab
    have hRat := bondCoord_coneDIT_density n hn (triBasis a b) j hj
    unfold coneDIT bondCoord coneD at hRat
    have hLHS : Dsum (fun p q => φ.toFun (triBasis a b p q)) =
        φ.toFun (- sumTo (j + 1) (fun k =>
          finePooled n (L0 true n (sheetIT_Vec (triBasis a b))) k -
          K1D false n (finePooled n (sheetIT_Vec (triBasis a b))) k)) := by
      dsimp only [Dsum]
      rw [φ.map_neg, φ.map_sumTo]
      congr 1
      apply sumToG_congr; intro k hk
      have hk_lt : k < n := by omega
      rw [φ.map_sub, K1D_congr false n _ _ (fun c _ => finePooled_sheetIT_Vec n (triBasis a b) c) k]
      have hK : φ.toFun (K1D false n (triP (1 / 2 : Rat) n (triBasis a b)) k) =
          sumToG n (fun c => φ.toFun (colK1D false n c k) *
            triP (φ.toFun (1 / 2 : Rat)) n (fun p q => φ.toFun (triBasis a b p q)) c) := by
        rw [K1D_eq_sum_col false n _ k hk_lt, φ.map_sumTo]
        apply sumToG_congr; intro c hc
        rw [φ.map_mul]
        have htri : φ.toFun (triP (1 / 2 : Rat) n (triBasis a b) c) =
            triP (φ.toFun (1 / 2 : Rat)) n (fun p q => φ.toFun (triBasis a b p q)) c := by
          unfold triP
          simp only [hc, ↓reduceIte]
          rw [φ.map_mul, φ.map_sumTri]
          congr 1
          apply sumTri_congr; intro p q _
          rw [φ.map_mul, φ.map_add]
          by_cases h1 : p = c <;> by_cases h2 : q = c <;>
            simp [h1, h2, φ.map_one, φ.map_zero]
        rw [htri]; grind
      have hT : φ.toFun (finePooled n (L0 true n (sheetIT_Vec (triBasis a b))) k) =
          triP (φ.toFun (1 / 2 : Rat)) n
            (triOp n (liftKernel φ.toFun (sheetLITKernel n)) (fun p q => φ.toFun (triBasis a b p q))) k := by
        have hf : finePooled n (L0 true n (sheetIT_Vec (triBasis a b))) k =
            triP (1 / 2 : Rat) n (sheetLIT n (triBasis a b)) k := by
          rw [finePooled_L0_cone_decomp,
              K1D_congr false n _ _ (fun c _ => finePooled_sheetIT_Vec n (triBasis a b) c) k]
          have hc : coneD n (sheetIT_Vec (triBasis a b)) k = coneDIT n (triBasis a b) k := rfl
          rw [hc, ← triP_sheetLIT_decomp n hn1 (triBasis a b) k]
        rw [hf]
        unfold triP
        simp only [hk_lt, ↓reduceIte]
        rw [φ.map_mul, φ.map_sumTri]
        congr 1
        apply sumTri_congr; intro p q hpq
        rw [φ.map_mul, φ.map_add]
        have hstep : φ.toFun (sheetLIT n (triBasis a b) p q) =
            triOp n (liftKernel φ.toFun (sheetLITKernel n)) (fun r s => φ.toFun (triBasis a b r s)) p q := by
          rw [sheetLIT_eq_triOp n hn1 (triBasis a b) p q hpq]
          unfold triOp liftKernel
          rw [φ.map_sumTri]
          apply sumTri_congr; intro r s _
          rw [φ.map_mul]
        rw [hstep]
        by_cases e1 : p = k <;> by_cases e2 : q = k <;> simp [e1, e2, φ.map_one, φ.map_zero]
      rw [hT, hK]
    have hRHS : RHS (fun p q => φ.toFun (triBasis a b p q)) =
        φ.toFun (sumRange (j + 1) (n - (j + 1)) (fun p => triBasis a b p j / volIT n p j +
          triBasis a b p (j + 1) / volIT n p (j + 1)) / ((4 * n : Nat) : Rat)) := by
      dsimp only [RHS, sumRangeG]
      have hdiv : ∀ r s : Rat, φ.toFun (r / s) = φ.toFun r * φ.toFun (1 / s) := fun r s => by
        rw [show r / s = r * (1 / s) by grind, φ.map_mul]
      have hr : φ.toFun (sumRange (j + 1) (n - (j + 1)) (fun p => triBasis a b p j / volIT n p j +
            triBasis a b p (j + 1) / volIT n p (j + 1)) / ((4 * n : Nat) : Rat)) =
          φ.toFun (sumRange (j + 1) (n - (j + 1)) (fun p => triBasis a b p j / volIT n p j +
            triBasis a b p (j + 1) / volIT n p (j + 1))) *
          φ.toFun (1 / ((4 * n : Nat) : Rat)) := hdiv _ _
      rw [hr, φ.map_sumRange]
      have hs : sumToG (n - (j + 1)) (fun i =>
            φ.toFun (triBasis a b (j + 1 + i) j) * φ.toFun (1 / volIT n (j + 1 + i) j) +
            φ.toFun (triBasis a b (j + 1 + i) (j + 1)) * φ.toFun (1 / volIT n (j + 1 + i) (j + 1))) =
          sumToG (n - (j + 1)) (fun i =>
            φ.toFun (triBasis a b (j + 1 + i) j / volIT n (j + 1 + i) j +
              triBasis a b (j + 1 + i) (j + 1) / volIT n (j + 1 + i) (j + 1))) := by
        apply sumToG_congr; intro i _
        rw [φ.map_add, hdiv (triBasis a b (j + 1 + i) j) (volIT n (j + 1 + i) j),
            hdiv (triBasis a b (j + 1 + i) (j + 1)) (volIT n (j + 1 + i) (j + 1))]
      rw [hs]; grind
    rw [hLHS, hRHS, hRat]
  have hD_lin : Dsum v = sumTri n (fun a b => v a b * Dsum (fun p q => φ.toFun (triBasis a b p q))) := by
    apply sumTri_basis_linear φ n Dsum
    · intro u₁ u₂ hu
      dsimp only [Dsum]
      congr 1; apply sumToG_congr; intro k _
      have h1 : triP (φ.toFun (1 / 2 : Rat)) n
          (triOp n (liftKernel φ.toFun (sheetLITKernel n)) u₁) k =
          triP (φ.toFun (1 / 2 : Rat)) n
          (triOp n (liftKernel φ.toFun (sheetLITKernel n)) u₂) k :=
        triP_congr _ n _ _ (fun p q _ => triOp_congr n _ u₁ u₂ hu p q) k
      have h2 : sumToG n (fun c => φ.toFun (colK1D false n c k) * triP (φ.toFun (1 / 2 : Rat)) n u₁ c) =
          sumToG n (fun c => φ.toFun (colK1D false n c k) * triP (φ.toFun (1 / 2 : Rat)) n u₂ c) := by
        apply sumToG_congr; intro c _; rw [triP_congr _ n u₁ u₂ hu c]
      rw [h1, h2]
    · intro F
      dsimp only [Dsum]
      have hF : ∀ k,
          triP (φ.toFun (1 / 2 : Rat)) n
            (triOp n (liftKernel φ.toFun (sheetLITKernel n)) (fun p q => sumTri n (fun a b => F a b p q))) k -
          sumToG n (fun c => φ.toFun (colK1D false n c k) *
            triP (φ.toFun (1 / 2 : Rat)) n (fun p q => sumTri n (fun a b => F a b p q)) c) =
          sumTri n (fun a b =>
            triP (φ.toFun (1 / 2 : Rat)) n (triOp n (liftKernel φ.toFun (sheetLITKernel n)) (F a b)) k -
            sumToG n (fun c => φ.toFun (colK1D false n c k) * triP (φ.toFun (1 / 2 : Rat)) n (F a b) c)) := by
        intro k
        have h1 : triP (φ.toFun (1 / 2 : Rat)) n
            (triOp n (liftKernel φ.toFun (sheetLITKernel n)) (fun p q => sumTri n (fun a b => F a b p q))) k =
            sumTri n (fun a b => triP (φ.toFun (1 / 2 : Rat)) n
              (triOp n (liftKernel φ.toFun (sheetLITKernel n)) (F a b)) k) := by
          rw [triP_congr _ n _ (fun p q => sumTri n (fun a b => triOp n _ (F a b) p q))
            (fun p q _ => triOp_sumTri n _ F p q) k, triP_sumTri]
        have h2 : sumToG n (fun c => φ.toFun (colK1D false n c k) *
            triP (φ.toFun (1 / 2 : Rat)) n (fun p q => sumTri n (fun a b => F a b p q)) c) =
            sumTri n (fun a b => sumToG n (fun c => φ.toFun (colK1D false n c k) *
              triP (φ.toFun (1 / 2 : Rat)) n (F a b) c)) := by
          have hs : sumToG n (fun c => φ.toFun (colK1D false n c k) *
              triP (φ.toFun (1 / 2 : Rat)) n (fun p q => sumTri n (fun a b => F a b p q)) c) =
              sumToG n (fun c => sumTri n (fun a b => φ.toFun (colK1D false n c k) *
                triP (φ.toFun (1 / 2 : Rat)) n (F a b) c)) := by
            apply sumToG_congr; intro c _
            rw [triP_sumTri, sumTri_mul_left]
          rw [hs, sumToG_sumTri]
        rw [h1, h2, sumTri_sub]
      rw [sumToG_congr (j + 1) _ _ (fun k _ => hF k), sumToG_sumTri]
      have hneg : ∀ z : α, -z = (-1 : α) * z := fun z => by grind
      rw [hneg, ← sumTri_mul_left]
      apply sumTri_congr; intro a b _; grind
    · intro c u
      dsimp only [Dsum]
      have hsub : sumToG (j + 1) (fun k =>
          triP (φ.toFun (1 / 2 : Rat)) n (triOp n (liftKernel φ.toFun (sheetLITKernel n)) (fun p q => c * u p q)) k -
          sumToG n (fun d => φ.toFun (colK1D false n d k) * triP (φ.toFun (1 / 2 : Rat)) n (fun p q => c * u p q) d)) =
          c * sumToG (j + 1) (fun k =>
            triP (φ.toFun (1 / 2 : Rat)) n (triOp n (liftKernel φ.toFun (sheetLITKernel n)) u) k -
            sumToG n (fun d => φ.toFun (colK1D false n d k) * triP (φ.toFun (1 / 2 : Rat)) n u d)) := by
        rw [← sumToG_mul_left]
        apply sumToG_congr; intro k _
        rw [triP_congr _ n _ (fun p q => c * triOp n _ u p q)
          (fun p q _ => triOp_scale n _ c u p q) k, triP_scale]
        have hK : sumToG n (fun d => φ.toFun (colK1D false n d k) *
            triP (φ.toFun (1 / 2 : Rat)) n (fun p q => c * u p q) d) =
            c * sumToG n (fun d => φ.toFun (colK1D false n d k) * triP (φ.toFun (1 / 2 : Rat)) n u d) := by
          rw [← sumToG_mul_left]; apply sumToG_congr; intro d _
          rw [triP_scale]; grind
        rw [hK]; grind
      rw [hsub]; grind
  have hRHS_lin : RHS v = sumTri n (fun a b => v a b * RHS (fun p q => φ.toFun (triBasis a b p q))) := by
    apply sumTri_basis_linear φ n RHS
    · intro u₁ u₂ hu
      dsimp only [RHS]; congr 1
      apply sumRangeG_congr; intro p hlo hhi
      rw [hu p j ⟨by omega, by omega⟩, hu p (j + 1) ⟨by omega, by omega⟩]
    · intro F
      dsimp only [RHS, sumRangeG]
      have h1 : sumToG (n - (j + 1)) (fun i =>
          sumTri n (fun a b => F a b (j + 1 + i) j) * φ.toFun (1 / volIT n (j + 1 + i) j) +
          sumTri n (fun a b => F a b (j + 1 + i) (j + 1)) * φ.toFun (1 / volIT n (j + 1 + i) (j + 1))) =
          sumTri n (fun a b => sumToG (n - (j + 1)) (fun i =>
            F a b (j + 1 + i) j * φ.toFun (1 / volIT n (j + 1 + i) j) +
            F a b (j + 1 + i) (j + 1) * φ.toFun (1 / volIT n (j + 1 + i) (j + 1)))) := by
        have hs : sumToG (n - (j + 1)) (fun i =>
            sumTri n (fun a b => F a b (j + 1 + i) j) * φ.toFun (1 / volIT n (j + 1 + i) j) +
            sumTri n (fun a b => F a b (j + 1 + i) (j + 1)) * φ.toFun (1 / volIT n (j + 1 + i) (j + 1))) =
            sumToG (n - (j + 1)) (fun i => sumTri n (fun a b =>
              F a b (j + 1 + i) j * φ.toFun (1 / volIT n (j + 1 + i) j) +
              F a b (j + 1 + i) (j + 1) * φ.toFun (1 / volIT n (j + 1 + i) (j + 1)))) := by
          apply sumToG_congr; intro i _
          have m1 : sumTri n (fun a b => F a b (j + 1 + i) j) * φ.toFun (1 / volIT n (j + 1 + i) j) =
              sumTri n (fun a b => F a b (j + 1 + i) j * φ.toFun (1 / volIT n (j + 1 + i) j)) := by
            have : ∀ z : α, z * φ.toFun (1 / volIT n (j + 1 + i) j) =
                φ.toFun (1 / volIT n (j + 1 + i) j) * z := fun z => by grind
            rw [this, ← sumTri_mul_left]; apply sumTri_congr; intro a b _; grind
          have m2 : sumTri n (fun a b => F a b (j + 1 + i) (j + 1)) * φ.toFun (1 / volIT n (j + 1 + i) (j + 1)) =
              sumTri n (fun a b => F a b (j + 1 + i) (j + 1) * φ.toFun (1 / volIT n (j + 1 + i) (j + 1))) := by
            have : ∀ z : α, z * φ.toFun (1 / volIT n (j + 1 + i) (j + 1)) =
                φ.toFun (1 / volIT n (j + 1 + i) (j + 1)) * z := fun z => by grind
            rw [this, ← sumTri_mul_left]; apply sumTri_congr; intro a b _; grind
          rw [m1, m2, ← sumTri_add]
        rw [hs, sumToG_sumTri]
      rw [h1, sumTri_mul_left]
    · intro c u
      dsimp only [RHS, sumRangeG]
      have hs : sumToG (n - (j + 1)) (fun i =>
          (c * u (j + 1 + i) j) * φ.toFun (1 / volIT n (j + 1 + i) j) +
          (c * u (j + 1 + i) (j + 1)) * φ.toFun (1 / volIT n (j + 1 + i) (j + 1))) =
          c * sumToG (n - (j + 1)) (fun i =>
            u (j + 1 + i) j * φ.toFun (1 / volIT n (j + 1 + i) j) +
            u (j + 1 + i) (j + 1) * φ.toFun (1 / volIT n (j + 1 + i) (j + 1))) := by
        rw [← sumToG_mul_left]; apply sumToG_congr; intro i _; grind
      rw [hs]; grind
  have hEq : RHS v = 0 := by
    rw [hRHS_lin, show (sumTri n fun a b => v a b * RHS fun p q => φ.toFun (triBasis a b p q)) =
        sumTri n (fun a b => v a b * Dsum fun p q => φ.toFun (triBasis a b p q)) from
      sumTri_congr n _ _ (fun a b hab => by rw [hbasis a b hab]), ← hD_lin, hD_zero]
  have h4n_ne : (1 / ((4 * n : Nat) : Rat)) ≠ 0 := by
    have h4n : ((4 * n : Nat) : Rat) ≠ 0 := by exact_mod_cast (by omega : 4 * n ≠ 0)
    intro h
    have hc := Rat.div_mul_cancel h4n (a := (1 : Rat))
    rw [h] at hc; grind
  exact φ.reg_of_ne_zero (1 / ((4 * n : Nat) : Rat)) h4n_ne _ hEq

end DensityEquations

/-! ## 4. `sheetLE` Triangular Spectral Restriction and Partial PBH Closure -/

section SheetLEPBH

variable {α : Type} [Lean.Grind.CommRing α] (φ : RatHom α)

/-- Prefix vanishing on the triangle through row `j - 1` and `q < j` on row `j`. -/
def PrefixZero (x : Nat → Nat → α) (j : Nat) : Prop :=
  (∀ a b, a < j → b ≤ a → x a b = 0) ∧ (∀ q, q < j → x j q = 0)

private theorem rat_div_cancel_nat (φ : RatHom α) (m : Nat) (hm : m ≠ 0) (z : α)
    (h : φ.toFun (m : Rat) * z = 0) : z = 0 := by
  have hm0 : ((m : Nat) : Rat) ≠ 0 := by exact_mod_cast hm
  exact φ.reg_of_ne_zero (m : Rat) hm0 z h

/-- One forward-in-`p` elimination step from `PrefixZero x j` (`j + 1 < n`). -/
theorem sheetLE_step_of_prefix_zero (n : Nat) (hn : 2 ≤ n) (lam : α) (v : Nat → Nat → α)
    (heig : ∀ p q, inTri n p q → triOp n (liftKernel φ.toFun (sheetLEKernel n)) v p q = lam * v p q)
    (hblind : ∀ k, k < n → triP (φ.toFun (1 / 2 : Rat)) n v k = 0)
    (j : Nat) (hj : j + 1 < n)
    (hpref : PrefixZero (fun a b => v a b * φ.toFun (1 / volE n a b)) j) :
    let x := fun a b => v a b * φ.toFun (1 / volE n a b)
    (∀ q, q + 1 < j → x (j + 1) q = 0) ∧
    (0 < j → φ.toFun ((2 * (j + 1) : Nat) : Rat) * x (j + 1) (j - 1) =
      - φ.toFun ((2 * j + 1 : Nat) : Rat) * x j j) ∧
    (φ.toFun ((2 * (j + 1) : Nat) : Rat) * x (j + 1) j =
      (φ.toFun (1 / 2 : Rat) * φ.toFun ((2 * j + 1 : Nat) : Rat) * lam +
        φ.toFun ((2 * (j + 1) : Nat) : Rat) +
        (if 0 < j then φ.toFun ((2 * j + 1 : Nat) : Rat) else 0)) * x j j) ∧
    ((φ.toFun ((8 * (j + 1) : Nat) : Rat) + φ.toFun ((2 * j + 1 : Nat) : Rat) * lam) * x j j = 0) := by
  intro x
  have hn1 : 1 ≤ n := by omega
  have hbelow : ∀ q, q + 1 < j → x (j + 1) q = 0 := by
    intro q hq
    have hpq : inTri n j q := ⟨by omega, by omega⟩
    have h := sheetLE_eigen_density_eq φ n hn1 lam v heig j q hpq
    dsimp only at h
    have h0 : x j q = 0 := hpref.2 q (by omega)
    have hp1 : j + 1 < n := hj
    have hne_pq : j ≠ q := by omega
    have hqp1 : q + 1 ≤ j := by omega
    have hx_p1 : x (j - 1) q = 0 := hpref.1 (j - 1) q (by omega) (by omega)
    have hx_qp1 : x j (q + 1) = 0 := hpref.2 (q + 1) (by omega)
    have hx_qm1 : 0 < q → x j (q - 1) = 0 := fun hq0 => hpref.2 (q - 1) (by omega)
    have hsimp : φ.toFun ((2 * (j + 1) : Nat) : Rat) * x (j + 1) q = 0 := by
      by_cases hq0 : 0 < q
      · simp only [hp1, hqp1, hne_pq, hq0, ↓reduceIte, h0, hx_p1, hx_qp1, hx_qm1 hq0] at h
        grind
      · simp only [hp1, hqp1, hne_pq, hq0, ↓reduceIte, h0, hx_p1, hx_qp1] at h
        grind
    exact rat_div_cancel_nat φ (2 * (j + 1)) (by omega) _ hsimp
  have hjm1 : 0 < j → φ.toFun ((2 * (j + 1) : Nat) : Rat) * x (j + 1) (j - 1) =
      - φ.toFun ((2 * j + 1 : Nat) : Rat) * x j j := by
    intro hj0
    have hpq : inTri n j (j - 1) := ⟨by omega, by omega⟩
    have h := sheetLE_eigen_density_eq φ n hn1 lam v heig j (j - 1) hpq
    dsimp only at h
    have h0 : x j (j - 1) = 0 := hpref.2 (j - 1) (by omega)
    have hx_m : x (j - 1) (j - 1) = 0 := hpref.1 (j - 1) (j - 1) (by omega) (Nat.le_refl _)
    have hx_qm : 0 < j - 1 → x j (j - 1 - 1) = 0 := fun h1 => hpref.2 (j - 1 - 1) (by omega)
    have hj_eq : j - 1 + 1 = j := by omega
    have hne_pq : j ≠ j - 1 := by omega
    have hql : j - 1 < j := by omega
    have hqle : j - 1 + 1 ≤ j := by omega
    by_cases h1 : 0 < j - 1
    · simp only [hj, hne_pq, hql, hqle, h1, hj_eq, ↓reduceIte, h0, hx_m, hx_qm h1] at h
      grind
    · simp only [hj, hne_pq, hql, hqle, h1, hj_eq, ↓reduceIte, h0, hx_m] at h
      grind
  have hjj : φ.toFun ((2 * (j + 1) : Nat) : Rat) * x (j + 1) j =
      (φ.toFun (1 / 2 : Rat) * φ.toFun ((2 * j + 1 : Nat) : Rat) * lam +
        φ.toFun ((2 * (j + 1) : Nat) : Rat) +
        (if 0 < j then φ.toFun ((2 * j + 1 : Nat) : Rat) else 0)) * x j j := by
    have hpq : inTri n j j := ⟨Nat.le_refl j, by omega⟩
    have h := sheetLE_eigen_density_eq φ n hn1 lam v heig j j hpq
    dsimp only at h
    have hnlt : ¬ (j < j) := by omega
    have hnle : ¬ (j + 1 ≤ j) := by omega
    by_cases hj0 : 0 < j
    · have hxm : x j (j - 1) = 0 := hpref.2 (j - 1) (by omega)
      simp only [hj, hj0, hnlt, hnle, ↓reduceIte, hxm] at h
      grind
    · simp only [hj, hj0, hnlt, hnle, ↓reduceIte] at h
      grind
  have hlam : (φ.toFun ((8 * (j + 1) : Nat) : Rat) + φ.toFun ((2 * j + 1 : Nat) : Rat) * lam) * x j j = 0 := by
    have hd := sheetLE_blind_defect_density_zero φ n hn lam v heig hblind j hj
    dsimp only at hd
    have hmul : φ.toFun ((2 * (j + 1) : Nat) : Rat) *
        sumToG (j + 1) (fun q => x j q + x (j + 1) q) = 0 := by
      rw [hd]; grind
    have h8eq : φ.toFun ((2 * (j + 1) : Nat) : Rat) + φ.toFun ((2 * (j + 1) : Nat) : Rat) =
        φ.toFun (1 / 2 : Rat) * φ.toFun ((8 * (j + 1) : Nat) : Rat) := by
      rw [← φ.map_add, ← φ.map_mul]; congr 1
      have : ((8 * (j + 1) : Nat) : Rat) = 4 * ((2 * (j + 1) : Nat) : Rat) := by push_cast; grind
      rw [this]; grind
    have hhalf_eq : φ.toFun (1 / 2 : Rat) *
        ((φ.toFun ((8 * (j + 1) : Nat) : Rat) + φ.toFun ((2 * j + 1 : Nat) : Rat) * lam) * x j j) = 0 := by
      by_cases hj0 : 0 < j
      · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        have hj2 : j' + 1 + 1 = j' + 2 := by omega
        rw [hj2] at hmul
        rw [sumToG_split_last (j' + 2) (by omega)] at hmul
        rw [show j' + 2 - 1 = j' + 1 by omega] at hmul
        rw [sumToG_split_last (j' + 1) (by omega)] at hmul
        rw [show j' + 1 - 1 = j' by omega] at hmul
        have hprefix_zero : sumToG j' (fun q => x (j' + 1) q + x (j' + 1 + 1) q) = 0 := by
          apply sumToG_zero; intro q hq
          have hx1 : x (j' + 1) q = 0 := hpref.2 q (by omega)
          have hx2 : x (j' + 1 + 1) q = 0 := hbelow q (by omega)
          rw [hx1, hx2]; grind
        rw [hprefix_zero] at hmul
        have hxp : x (j' + 1) j' = 0 := hpref.2 j' (by omega)
        have hm1 : φ.toFun ((2 * (j' + 1 + 1) : Nat) : Rat) * x (j' + 1 + 1) j' =
            - φ.toFun ((2 * (j' + 1) + 1 : Nat) : Rat) * x (j' + 1) (j' + 1) := by
          simpa using hjm1 hj0
        have hm2 := hjj
        simp only [hj0, ↓reduceIte] at hm2
        have hcomb : φ.toFun (1 / 2 : Rat) * φ.toFun ((8 * (j' + 1 + 1) : Nat) : Rat) +
            φ.toFun (1 / 2 : Rat) * (φ.toFun ((2 * (j' + 1) + 1 : Nat) : Rat) * lam) =
            2 * φ.toFun ((2 * (j' + 1 + 1) : Nat) : Rat) +
              φ.toFun (1 / 2 : Rat) * φ.toFun ((2 * (j' + 1) + 1 : Nat) : Rat) * lam := by
          rw [← h8eq]; grind
        have hcalc : φ.toFun (1 / 2 : Rat) *
            ((φ.toFun ((8 * (j' + 1 + 1) : Nat) : Rat) + φ.toFun ((2 * (j' + 1) + 1 : Nat) : Rat) * lam) *
              x (j' + 1) (j' + 1)) =
            φ.toFun ((2 * (j' + 1 + 1) : Nat) : Rat) *
              (0 + (x (j' + 1) j' + x (j' + 1 + 1) j') + (x (j' + 1) (j' + 1) + x (j' + 1 + 1) (j' + 1))) := by
          have hexp : φ.toFun ((2 * (j' + 1 + 1) : Nat) : Rat) *
              (0 + (x (j' + 1) j' + x (j' + 1 + 1) j') + (x (j' + 1) (j' + 1) + x (j' + 1 + 1) (j' + 1))) =
              φ.toFun ((2 * (j' + 1 + 1) : Nat) : Rat) * x (j' + 1) j' +
              φ.toFun ((2 * (j' + 1 + 1) : Nat) : Rat) * x (j' + 1 + 1) j' +
              φ.toFun ((2 * (j' + 1 + 1) : Nat) : Rat) * x (j' + 1) (j' + 1) +
              φ.toFun ((2 * (j' + 1 + 1) : Nat) : Rat) * x (j' + 1 + 1) (j' + 1) := by grind
          rw [hexp, hxp, hm1, hm2]
          have : φ.toFun (1 / 2 : Rat) *
              ((φ.toFun ((8 * (j' + 1 + 1) : Nat) : Rat) + φ.toFun ((2 * (j' + 1) + 1 : Nat) : Rat) * lam) *
                x (j' + 1) (j' + 1)) =
              (φ.toFun (1 / 2 : Rat) * φ.toFun ((8 * (j' + 1 + 1) : Nat) : Rat) +
                φ.toFun (1 / 2 : Rat) * (φ.toFun ((2 * (j' + 1) + 1 : Nat) : Rat) * lam)) *
                x (j' + 1) (j' + 1) := by grind
          rw [this, hcomb]; grind
        rw [hcalc, hmul]
      · obtain rfl : j = 0 := by omega
        have hs1 : sumToG 1 (fun q => x 0 q + x 1 q) = x 0 0 + x 1 0 := by
          rw [sumToG_split_last 1 (by omega), show sumToG 0 (fun q => x 0 q + x 1 q) = 0 from
            sumToG_zero 0 _ (fun _ h => by omega)]
          simp; grind
        rw [hs1] at hmul
        have hm2 := hjj
        simp only [show ¬ (0 < (0 : Nat)) by omega, ↓reduceIte] at hm2
        have hcalc : φ.toFun (1 / 2 : Rat) *
            ((φ.toFun ((8 * 1 : Nat) : Rat) + φ.toFun ((2 * 0 + 1 : Nat) : Rat) * lam) * x 0 0) =
            φ.toFun ((2 * 1 : Nat) : Rat) * (x 0 0 + x 1 0) := by
          have hexp : φ.toFun ((2 * 1 : Nat) : Rat) * (x 0 0 + x 1 0) =
              φ.toFun ((2 * 1 : Nat) : Rat) * x 0 0 + φ.toFun ((2 * 1 : Nat) : Rat) * x 1 0 := by grind
          rw [hexp, hm2]
          have h80 : φ.toFun (1 / 2 : Rat) * φ.toFun ((8 * 1 : Nat) : Rat) =
              φ.toFun ((2 * 1 : Nat) : Rat) + φ.toFun ((2 * 1 : Nat) : Rat) := by
            simpa using h8eq.symm
          have : φ.toFun (1 / 2 : Rat) *
              ((φ.toFun ((8 * 1 : Nat) : Rat) + φ.toFun ((2 * 0 + 1 : Nat) : Rat) * lam) * x 0 0) =
              (φ.toFun (1 / 2 : Rat) * φ.toFun ((8 * 1 : Nat) : Rat) +
                φ.toFun (1 / 2 : Rat) * φ.toFun ((2 * 0 + 1 : Nat) : Rat) * lam) * x 0 0 := by grind
          rw [this, h80]; grind
        rw [hcalc, hmul]
    have hhalf_ne : (1 / 2 : Rat) ≠ 0 := by
      intro h; have : (2 : Rat) * (1 / 2 : Rat) = 0 := by rw [h]; grind
      grind
    exact φ.reg_of_ne_zero (1 / 2 : Rat) hhalf_ne _ hhalf_eq
  exact ⟨hbelow, hjm1, hjj, hlam⟩

/-- Advancing `PrefixZero` from `j` to `j + 1` once `x j j = 0` is known. -/
theorem sheetLE_prefix_zero_succ (n : Nat) (hn : 2 ≤ n) (lam : α) (v : Nat → Nat → α)
    (heig : ∀ p q, inTri n p q → triOp n (liftKernel φ.toFun (sheetLEKernel n)) v p q = lam * v p q)
    (hblind : ∀ k, k < n → triP (φ.toFun (1 / 2 : Rat)) n v k = 0)
    (j : Nat) (hj : j + 1 < n)
    (hpref : PrefixZero (fun a b => v a b * φ.toFun (1 / volE n a b)) j)
    (hxjj : v j j * φ.toFun (1 / volE n j j) = 0) :
    PrefixZero (fun a b => v a b * φ.toFun (1 / volE n a b)) (j + 1) := by
  have hstep := sheetLE_step_of_prefix_zero φ n hn lam v heig hblind j hj hpref
  dsimp only at hstep
  have hx_row : ∀ q, q < j + 1 → v (j + 1) q * φ.toFun (1 / volE n (j + 1) q) = 0 := by
    intro q hq
    by_cases hlt : q + 1 < j
    · exact hstep.1 q hlt
    · by_cases heq1 : q + 1 = j
      · have hj0 : 0 < j := by omega
        have hqeq : q = j - 1 := by omega
        rw [hqeq]
        have heq := hstep.2.1 hj0
        rw [hxjj] at heq
        exact rat_div_cancel_nat φ (2 * (j + 1)) (by omega) _ (by rw [heq]; grind)
      · have hqeq : q = j := by omega
        rw [hqeq]
        have heq := hstep.2.2.1
        rw [hxjj] at heq
        exact rat_div_cancel_nat φ (2 * (j + 1)) (by omega) _ (by rw [heq]; grind)
  refine ⟨?_, hx_row⟩
  intro a b ha hba
  by_cases haj : a < j
  · exact hpref.1 a b haj hba
  · have haeq : a = j := by omega
    rw [haeq] at hba ⊢
    by_cases hbj : b < j
    · exact hpref.2 b hbj
    · have hbeq : b = j := by omega
      rw [hbeq]; exact hxjj

/-- Last-entry extinction from `PrefixZero x (n - 1)` and `triP (n - 1) = 0`. -/
theorem sheetLE_zero_of_prefix_zero_last (n : Nat) (hn : 1 ≤ n) (v : Nat → Nat → α)
    (hblind : ∀ k, k < n → triP (φ.toFun (1 / 2 : Rat)) n v k = 0)
    (hpref : PrefixZero (fun a b => v a b * φ.toFun (1 / volE n a b)) (n - 1)) :
    ∀ p q, inTri n p q → v p q = 0 := by
  have hveq : ∀ a b, inTri n a b → a < n - 1 ∨ b < n - 1 → v a b = 0 := by
    intro a b hab hlt
    have hx0 : v a b * φ.toFun (1 / volE n a b) = 0 := by
      rcases hlt with ha | hb
      · exact hpref.1 a b ha hab.1
      · by_cases ha2 : a < n - 1
        · exact hpref.1 a b ha2 hab.1
        · have haeq : a = n - 1 := by have := hab.2; omega
          rw [haeq]; exact hpref.2 b hb
    have hne : volE n a b ≠ 0 := by have := volE_pos n a b hn; grind
    have hc := φ.mul_inv_cancel (volE n a b) hne
    have h1 : v a b = φ.toFun (volE n a b) * (v a b * φ.toFun (1 / volE n a b)) := by
      have : φ.toFun (volE n a b) * (v a b * φ.toFun (1 / volE n a b)) =
          (φ.toFun (volE n a b) * φ.toFun (1 / volE n a b)) * v a b := by grind
      rw [this, hc]; grind
    rw [h1, hx0]; grind
  have hlast : v (n - 1) (n - 1) = 0 := by
    have hb := hblind (n - 1) (by omega)
    unfold triP at hb
    simp only [show n - 1 < n by omega, ↓reduceIte] at hb
    have hs : sumTri n (fun p q => ((if p = n - 1 then (1 : α) else 0) + (if q = n - 1 then 1 else 0)) * v p q) =
        2 * v (n - 1) (n - 1) := by
      rw [sumTri_single n (n - 1) (n - 1) _ (by omega) (Nat.le_refl _)]
      · simp; grind
      · intro p q hpq hne
        by_cases h1 : p = n - 1 <;> by_cases h2 : q = n - 1
        · exfalso; exact hne ⟨h1, h2⟩
        · have hlt : p < n - 1 ∨ q < n - 1 := by right; have := hpq.1; have := hpq.2; omega
          rw [hveq p q hpq hlt]; grind
        · have hlt : p < n - 1 ∨ q < n - 1 := by left; have := hpq.2; omega
          rw [hveq p q hpq hlt]; grind
        · simp [h1, h2]; grind
    rw [hs] at hb
    have htwo : φ.toFun (1 / 2 : Rat) * (2 * v (n - 1) (n - 1)) = v (n - 1) (n - 1) := by
      have hhalf2 : φ.toFun (1 / 2 : Rat) * 2 = 1 := by
        have h2a : (2 : α) = φ.toFun (2 : Rat) := by
          rw [show (2 : Rat) = 1 + 1 by grind, φ.map_add, φ.map_one]; grind
        rw [h2a, ← φ.map_mul, show (1 / 2 : Rat) * 2 = 1 by grind, φ.map_one]
      have hmul : φ.toFun (1 / 2 : Rat) * (2 * v (n - 1) (n - 1)) =
          (φ.toFun (1 / 2 : Rat) * 2) * v (n - 1) (n - 1) := by grind
      rw [hmul, hhalf2]; grind
    rw [← htwo, hb]
  intro p q hpq
  by_cases hp : p < n - 1
  · exact hveq p q hpq (Or.inl hp)
  · by_cases hq : q < n - 1
    · exact hveq p q hpq (Or.inr hq)
    · have hp1 : p = n - 1 := by have := hpq.2; omega
      have hq1 : q = n - 1 := by have := hpq.1; omega
      rw [hp1, hq1]; exact hlast

/-- Any blind eigenvector of `sheetLE` off the candidate eigenvalues `8(j+1) + (2j+1) λ = 0` vanishes identically. -/
theorem sheetLE_blind_no_other_eigenvalue (n : Nat) (hn : 2 ≤ n) (lam : α) (v : Nat → Nat → α)
    (heig : ∀ p q, inTri n p q → triOp n (liftKernel φ.toFun (sheetLEKernel n)) v p q = lam * v p q)
    (hblind : ∀ k, k < n → triP (φ.toFun (1 / 2 : Rat)) n v k = 0)
    (hreg : ∀ j, j + 1 < n → ∀ z : α,
      (φ.toFun ((8 * (j + 1) : Nat) : Rat) + φ.toFun ((2 * j + 1 : Nat) : Rat) * lam) * z = 0 → z = 0) :
    ∀ p q, inTri n p q → v p q = 0 := by
  have hpref : ∀ j, j < n → PrefixZero (fun a b => v a b * φ.toFun (1 / volE n a b)) j := by
    intro j hj
    induction j with
    | zero => exact ⟨fun _ _ ha => by omega, fun _ hq => by omega⟩
    | succ j ih =>
      have hj_lt : j < n := by omega
      have hpj := ih hj_lt
      have hstep := sheetLE_step_of_prefix_zero φ n hn lam v heig hblind j hj hpj
      have hxjj := hreg j hj _ hstep.2.2.2
      exact sheetLE_prefix_zero_succ φ n hn lam v heig hblind j hj hpj hxjj
  exact sheetLE_zero_of_prefix_zero_last φ n (by omega) v hblind (hpref (n - 1) (by omega))

private theorem sheetLE_neg8_diag_step (r : Nat) (hr : 1 ≤ r)
    (x00 xrm1 xrr xrp1m1 xrp1r : α)
    (htail : (xrm1 + xrp1m1) + (xrr + xrp1r) = 0)
    (hxrm1 : xrm1 = - φ.toFun ((2 * r - 1 : Nat) : Rat) * x00)
    (he1 : - φ.toFun ((8 * (2 * r + 1) : Nat) : Rat) * xrm1 =
      φ.toFun ((2 * (r + 1) : Nat) : Rat) * (xrp1m1 - xrm1) +
      φ.toFun ((2 * r : Nat) : Rat) * (φ.toFun ((2 * r - 1 : Nat) : Rat) * x00 - xrm1) +
      φ.toFun ((2 * r + 1 : Nat) : Rat) * (xrr - xrm1) +
      φ.toFun ((2 * r + 1 : Nat) : Rat) * φ.toFun ((4 * (r - 1) : Nat) : Rat) * x00)
    (he2 : (- φ.toFun (4 : Rat) * φ.toFun ((2 * r + 1 : Nat) : Rat)) * xrr =
      φ.toFun ((2 * (r + 1) : Nat) : Rat) * (xrp1r - xrr) + 0 + 0 +
      φ.toFun ((2 * r + 1 : Nat) : Rat) * (xrm1 - xrr)) :
    xrr = φ.toFun ((2 * r + 1 : Nat) : Rat) * x00 := by
  have h2a : (2 : α) = φ.toFun 2 := by rw [show (2 : Rat) = 1 + 1 by grind, φ.map_add, φ.map_one]; grind
  have h4a : (4 : α) = φ.toFun 4 := by
    rw [show (4 : Rat) = 1 + 1 + 1 + 1 by grind, φ.map_add, φ.map_add, φ.map_add, φ.map_one]; grind
  have hr_cast : ((2 * r - 1 : Nat) : Rat) = 2 * (r : Rat) - 1 := by
    have : ((2 * r : Nat) : Rat) = ((2 * r - 1 : Nat) : Rat) + 1 := by exact_mod_cast (by omega : 2 * r = (2 * r - 1) + 1)
    push_cast at this; grind
  have hid : φ.toFun ((8 * (2 * r + 1) : Nat) : Rat) * φ.toFun ((2 * r - 1 : Nat) : Rat) -
      2 * φ.toFun ((2 * (r + 1) : Nat) : Rat) * φ.toFun ((2 * r - 1 : Nat) : Rat) -
      2 * φ.toFun ((2 * r : Nat) : Rat) * φ.toFun ((2 * r - 1 : Nat) : Rat) -
      φ.toFun ((2 * r + 1 : Nat) : Rat) * φ.toFun ((2 * r - 1 : Nat) : Rat) -
      φ.toFun ((2 * r + 1 : Nat) : Rat) * φ.toFun ((4 * (r - 1) : Nat) : Rat) =
      φ.toFun (((2 * r + 1 : Nat) : Rat) * ((2 * r + 1 : Nat) : Rat)) := by
    have hrat : ((8 * (2 * r + 1) : Nat) : Rat) * ((2 * r - 1 : Nat) : Rat) -
        2 * ((2 * (r + 1) : Nat) : Rat) * ((2 * r - 1 : Nat) : Rat) -
        2 * ((2 * r : Nat) : Rat) * ((2 * r - 1 : Nat) : Rat) -
        ((2 * r + 1 : Nat) : Rat) * ((2 * r - 1 : Nat) : Rat) -
        ((2 * r + 1 : Nat) : Rat) * ((4 * (r - 1) : Nat) : Rat) =
        ((2 * r + 1 : Nat) : Rat) * ((2 * r + 1 : Nat) : Rat) := by
      have h4m1 : ((4 * (r - 1) : Nat) : Rat) = 4 * (r : Rat) - 4 := by
        have : ((4 * r : Nat) : Rat) = ((4 * (r - 1) : Nat) : Rat) + 4 := by exact_mod_cast (by omega : 4 * r = (4 * (r - 1)) + 4)
        push_cast at this; grind
      rw [hr_cast, h4m1]; push_cast; grind
    have hphi := congrArg φ.toFun hrat
    simp only [φ.map_sub, φ.map_mul] at hphi
    rw [← h2a] at hphi
    rw [φ.map_mul]
    exact hphi
  have hc1 : φ.toFun ((2 * (r + 1) : Nat) : Rat) * (xrm1 + xrp1m1) =
      φ.toFun (((2 * r + 1 : Nat) : Rat) * ((2 * r + 1 : Nat) : Rat)) * x00 -
      φ.toFun ((2 * r + 1 : Nat) : Rat) * xrr := by
    rw [hxrm1] at he1
    rw [← hid]; grind
  have hc2 : φ.toFun ((2 * (r + 1) : Nat) : Rat) * (xrr + xrp1r) =
      (2 * φ.toFun ((2 * (r + 1) : Nat) : Rat) - φ.toFun 4 * φ.toFun ((2 * r + 1 : Nat) : Rat) +
        φ.toFun ((2 * r + 1 : Nat) : Rat)) * xrr +
      φ.toFun ((2 * r + 1 : Nat) : Rat) * φ.toFun ((2 * r - 1 : Nat) : Rat) * x00 := by
    rw [hxrm1] at he2; grind
  have hsum_id1 : φ.toFun (((2 * r + 1 : Nat) : Rat) * ((2 * r + 1 : Nat) : Rat)) +
      φ.toFun ((2 * r + 1 : Nat) : Rat) * φ.toFun ((2 * r - 1 : Nat) : Rat) =
      φ.toFun ((4 * r : Nat) : Rat) * φ.toFun ((2 * r + 1 : Nat) : Rat) := by
    rw [← φ.map_mul, ← φ.map_mul, ← φ.map_add]; congr 1; rw [hr_cast]; push_cast; grind
  have hsum_id2 : - φ.toFun ((2 * r + 1 : Nat) : Rat) +
      (2 * φ.toFun ((2 * (r + 1) : Nat) : Rat) - φ.toFun 4 * φ.toFun ((2 * r + 1 : Nat) : Rat) +
        φ.toFun ((2 * r + 1 : Nat) : Rat)) =
      - φ.toFun ((4 * r : Nat) : Rat) := by
    have hrat : - ((2 * r + 1 : Nat) : Rat) +
        (2 * ((2 * (r + 1) : Nat) : Rat) - (4 : Rat) * ((2 * r + 1 : Nat) : Rat) + ((2 * r + 1 : Nat) : Rat)) =
        - ((4 * r : Nat) : Rat) := by
      push_cast; grind
    have hphi := congrArg φ.toFun hrat
    simp only [φ.map_add, φ.map_sub, φ.map_neg, φ.map_mul] at hphi
    rw [← h2a, ← h4a] at hphi; grind
  have hmul_tail : φ.toFun ((2 * (r + 1) : Nat) : Rat) * ((xrm1 + xrp1m1) + (xrr + xrp1r)) = 0 := by
    rw [htail]; grind
  have hcomb : φ.toFun ((4 * r : Nat) : Rat) * (xrr - φ.toFun ((2 * r + 1 : Nat) : Rat) * x00) = 0 := by
    have hdist : φ.toFun ((2 * (r + 1) : Nat) : Rat) * ((xrm1 + xrp1m1) + (xrr + xrp1r)) =
        φ.toFun ((2 * (r + 1) : Nat) : Rat) * (xrm1 + xrp1m1) +
        φ.toFun ((2 * (r + 1) : Nat) : Rat) * (xrr + xrp1r) := by grind
    rw [hdist, hc1, hc2] at hmul_tail
    have hrearr (A B C D : α) : (A * x00 - B * xrr) + (C * xrr + D * x00) =
        (-B + C) * xrr + (A + D) * x00 := by grind
    rw [hrearr, hsum_id1, hsum_id2] at hmul_tail
    have hfac (A B : α) : A * (xrr - B * x00) = -((-A * xrr) + A * B * x00) := by grind
    rw [hfac, hmul_tail]; grind
  have hz := rat_div_cancel_nat φ (4 * r) (by omega) _ hcomb
  grind

private theorem sheetLE_neg8_row_step_lt (n : Nat) (hn : 2 ≤ n) (v : Nat → Nat → α)
    (heig : ∀ p q, inTri n p q →
      triOp n (liftKernel φ.toFun (sheetLEKernel n)) v p q = φ.toFun (-8 : Rat) * v p q)
    (p q : Nat) (hp : p + 1 < n) (hq : q < p) (sgn_pq : α) (x00 : α)
    (hxpq : v p q * φ.toFun (1 / volE n p q) = sgn_pq * φ.toFun ((2 * q + 1 : Nat) : Rat) * x00)
    (hxm1 : v (p - 1) q * φ.toFun (1 / volE n (p - 1) q) = - (v p q * φ.toFun (1 / volE n p q)))
    (hqp1 : v p (q + 1) * φ.toFun (1 / volE n p (q + 1)) = - sgn_pq * φ.toFun ((2 * q + 3 : Nat) : Rat) * x00)
    (hqm1 : 0 < q → v p (q - 1) * φ.toFun (1 / volE n p (q - 1)) = - sgn_pq * φ.toFun ((2 * q - 1 : Nat) : Rat) * x00) :
    v (p + 1) q * φ.toFun (1 / volE n (p + 1) q) = - (v p q * φ.toFun (1 / volE n p q)) := by
  let x := fun a b => v a b * φ.toFun (1 / volE n a b)
  change x (p + 1) q = - x p q
  have hn1 : 1 ≤ n := by omega
  have h := sheetLE_eigen_density_eq φ n hn1 (φ.toFun (-8 : Rat)) v heig p q ⟨by omega, by omega⟩
  change (if p = q then φ.toFun (1 / 2 : Rat) else 1) * φ.toFun ((2 * p + 1 : Nat) : Rat) *
        φ.toFun (-8 : Rat) * x p q =
      (if p + 1 < n then φ.toFun ((2 * (p + 1) : Nat) : Rat) * (x (p + 1) q - x p q) else 0) +
      (if q < p then φ.toFun ((2 * p : Nat) : Rat) * (x (p - 1) q - x p q) else 0) +
      (if q + 1 ≤ p then φ.toFun ((2 * p + 1 : Nat) : Rat) * (x p (q + 1) - x p q) else 0) +
      (if 0 < q then φ.toFun ((2 * p + 1 : Nat) : Rat) * (x p (q - 1) - x p q) else 0) at h
  have hdiff_v : (if 0 < q then φ.toFun ((2 * p + 1 : Nat) : Rat) * (x p (q - 1) - x p q) else 0) +
      φ.toFun ((2 * p + 1 : Nat) : Rat) * (x p (q + 1) - x p q) =
      - φ.toFun ((4 * (2 * p + 1) : Nat) : Rat) * x p q := by
    have h4a : (4 : α) = φ.toFun 4 := by
      rw [show (4 : Rat) = 1 + 1 + 1 + 1 by grind, φ.map_add, φ.map_add, φ.map_add, φ.map_one]; grind
    have hnat4 : ((4 * (2 * p + 1) : Nat) : Rat) = 4 * ((2 * p + 1 : Nat) : Rat) := by push_cast; grind
    by_cases hq0 : 0 < q
    · have hsum_q : x p (q + 1) + x p (q - 1) - 2 * x p q = - (4 : α) * x p q := by
        have h1 : x p (q + 1) = - sgn_pq * φ.toFun ((2 * q + 3 : Nat) : Rat) * x00 := hqp1
        have h2 : x p (q - 1) = - sgn_pq * φ.toFun ((2 * q - 1 : Nat) : Rat) * x00 := hqm1 hq0
        have h0 : x p q = sgn_pq * φ.toFun ((2 * q + 1 : Nat) : Rat) * x00 := hxpq
        rw [h1, h2, h0]
        have hsub : ((2 * q - 1 : Nat) : Rat) + 1 = ((2 * q : Nat) : Rat) := by
          exact_mod_cast (by omega : 2 * q - 1 + 1 = 2 * q)
        have hnat : ((2 * q + 3 : Nat) : Rat) + ((2 * q - 1 : Nat) : Rat) + 2 * ((2 * q + 1 : Nat) : Rat) =
            4 * ((2 * q + 1 : Nat) : Rat) := by push_cast at hsub ⊢; grind
        have h2a : (2 : α) = φ.toFun 2 := by rw [show (2 : Rat) = 1 + 1 by grind, φ.map_add, φ.map_one]; grind
        have hphi := congrArg φ.toFun hnat
        rw [φ.map_add, φ.map_add, φ.map_mul, φ.map_mul, ← h2a, ← h4a] at hphi
        grind
      rw [if_pos hq0]
      have : φ.toFun ((2 * p + 1 : Nat) : Rat) * (x p (q - 1) - x p q) +
          φ.toFun ((2 * p + 1 : Nat) : Rat) * (x p (q + 1) - x p q) =
          φ.toFun ((2 * p + 1 : Nat) : Rat) * (x p (q + 1) + x p (q - 1) - 2 * x p q) := by grind
      rw [this, hsum_q, hnat4, φ.map_mul, ← h4a]; grind
    · obtain rfl : q = 0 := by omega
      have hsum_q : x p 1 - x p 0 = - (4 : α) * x p 0 := by
        have h1 : x p 1 = - sgn_pq * φ.toFun ((2 * 0 + 3 : Nat) : Rat) * x00 := hqp1
        have h0 : x p 0 = sgn_pq * φ.toFun ((2 * 0 + 1 : Nat) : Rat) * x00 := hxpq
        rw [h1, h0]
        have h31 : φ.toFun ((2 * 0 + 3 : Nat) : Rat) = 3 := by
          rw [show ((2 * 0 + 3 : Nat) : Rat) = 1 + 1 + 1 by push_cast; grind, φ.map_add, φ.map_add, φ.map_one]; grind
        have h11 : φ.toFun ((2 * 0 + 1 : Nat) : Rat) = 1 := by
          rw [show ((2 * 0 + 1 : Nat) : Rat) = 1 by push_cast; grind, φ.map_one]
        rw [h31, h11]; grind
      rw [if_neg hq0, hsum_q, hnat4, φ.map_mul, ← h4a]; grind
  have hne_pq : p ≠ q := by omega
  have hqle : q + 1 ≤ p := by omega
  simp only [hp, hq, hqle, hne_pq, ↓reduceIte] at h
  have h2p1_8' : (1 : α) * φ.toFun ((2 * p + 1 : Nat) : Rat) * φ.toFun (-8 : Rat) =
      - φ.toFun ((8 * (2 * p + 1) : Nat) : Rat) := by
    have : φ.toFun ((2 * p + 1 : Nat) : Rat) * φ.toFun (-8 : Rat) = - φ.toFun ((8 * (2 * p + 1) : Nat) : Rat) := by
      rw [← φ.map_mul, show ((2 * p + 1 : Nat) : Rat) * (-8 : Rat) = -((8 * (2 * p + 1) : Nat) : Rat) by
        push_cast; grind, φ.map_neg]
    rw [← this]; grind
  have hxm1' : x (p - 1) q = - x p q := hxm1
  rw [h2p1_8', hxm1'] at h
  have hlin_id : 2 * φ.toFun ((2 * (p + 1) : Nat) : Rat) + 2 * φ.toFun ((2 * p : Nat) : Rat) +
      φ.toFun ((4 * (2 * p + 1) : Nat) : Rat) = φ.toFun ((8 * (2 * p + 1) : Nat) : Rat) := by
    have h2a : (2 : α) = φ.toFun 2 := by rw [show (2 : Rat) = 1 + 1 by grind, φ.map_add, φ.map_one]; grind
    rw [h2a, ← φ.map_mul, ← φ.map_mul, ← φ.map_add, ← φ.map_add]; congr 1; push_cast; grind
  have hstep_eq : φ.toFun ((2 * (p + 1) : Nat) : Rat) * (x (p + 1) q + x p q) = 0 := by
    have : φ.toFun ((2 * p + 1 : Nat) : Rat) * (x p (q + 1) - x p q) +
        (if 0 < q then φ.toFun ((2 * p + 1 : Nat) : Rat) * (x p (q - 1) - x p q) else 0) =
        - φ.toFun ((4 * (2 * p + 1) : Nat) : Rat) * x p q := by rw [← hdiff_v]; grind
    grind
  have hz := rat_div_cancel_nat φ (2 * (p + 1)) (by omega) _ hstep_eq
  grind

private theorem sheetLE_neg8_row_step_eq (n : Nat) (hn : 2 ≤ n) (v : Nat → Nat → α)
    (heig : ∀ p q, inTri n p q →
      triOp n (liftKernel φ.toFun (sheetLEKernel n)) v p q = φ.toFun (-8 : Rat) * v p q)
    (p : Nat) (hp : p + 1 < n) (x00 : α)
    (hxpp : v p p * φ.toFun (1 / volE n p p) = φ.toFun ((2 * p + 1 : Nat) : Rat) * x00)
    (hxm : 0 < p → v p (p - 1) * φ.toFun (1 / volE n p (p - 1)) = - φ.toFun ((2 * p - 1 : Nat) : Rat) * x00) :
    v (p + 1) p * φ.toFun (1 / volE n (p + 1) p) = - (v p p * φ.toFun (1 / volE n p p)) := by
  let x := fun a b => v a b * φ.toFun (1 / volE n a b)
  change x (p + 1) p = - x p p
  have hn1 : 1 ≤ n := by omega
  have h := sheetLE_eigen_density_eq φ n hn1 (φ.toFun (-8 : Rat)) v heig p p ⟨Nat.le_refl p, by omega⟩
  change (if p = p then φ.toFun (1 / 2 : Rat) else 1) * φ.toFun ((2 * p + 1 : Nat) : Rat) *
        φ.toFun (-8 : Rat) * x p p =
      (if p + 1 < n then φ.toFun ((2 * (p + 1) : Nat) : Rat) * (x (p + 1) p - x p p) else 0) +
      (if p < p then φ.toFun ((2 * p : Nat) : Rat) * (x (p - 1) p - x p p) else 0) +
      (if p + 1 ≤ p then φ.toFun ((2 * p + 1 : Nat) : Rat) * (x p (p + 1) - x p p) else 0) +
      (if 0 < p then φ.toFun ((2 * p + 1 : Nat) : Rat) * (x p (p - 1) - x p p) else 0) at h
  have hhalf8 : φ.toFun (1 / 2 : Rat) * φ.toFun (-8 : Rat) = - φ.toFun (4 : Rat) := by
    rw [← φ.map_mul, show (1 / 2 : Rat) * (-8 : Rat) = -(4 : Rat) by grind, φ.map_neg]
  have hnlt : ¬ (p < p) := by omega
  have hnle : ¬ (p + 1 ≤ p) := by omega
  simp only [hp, hnlt, hnle, ↓reduceIte] at h
  by_cases hp0 : 0 < p
  · have hxm_diff : x p (p - 1) - x p p = - φ.toFun ((4 * p : Nat) : Rat) * x00 := by
      have h1 : x p (p - 1) = - φ.toFun ((2 * p - 1 : Nat) : Rat) * x00 := hxm hp0
      have h2 : x p p = φ.toFun ((2 * p + 1 : Nat) : Rat) * x00 := hxpp
      rw [h1, h2]
      have hnat : ((2 * p - 1 : Nat) : Rat) + ((2 * p + 1 : Nat) : Rat) = ((4 * p : Nat) : Rat) := by
        have hsub : ((2 * p - 1 : Nat) : Rat) + 1 = ((2 * p : Nat) : Rat) := by
          exact_mod_cast (by omega : 2 * p - 1 + 1 = 2 * p)
        push_cast at hsub ⊢; grind
      have hneg_add : - φ.toFun ((2 * p - 1 : Nat) : Rat) * x00 - φ.toFun ((2 * p + 1 : Nat) : Rat) * x00 =
          - (φ.toFun ((2 * p - 1 : Nat) : Rat) + φ.toFun ((2 * p + 1 : Nat) : Rat)) * x00 := by grind
      rw [hneg_add, ← φ.map_add, hnat]
    have h12_8 : φ.toFun (1 / 2 : Rat) * φ.toFun ((2 * p + 1 : Nat) : Rat) * φ.toFun (-8 : Rat) =
        - φ.toFun (4 : Rat) * φ.toFun ((2 * p + 1 : Nat) : Rat) := by
      rw [show φ.toFun (1 / 2 : Rat) * φ.toFun ((2 * p + 1 : Nat) : Rat) * φ.toFun (-8 : Rat) =
          (φ.toFun (1 / 2 : Rat) * φ.toFun (-8 : Rat)) * φ.toFun ((2 * p + 1 : Nat) : Rat) by grind, hhalf8]
    have hxpp' : x p p = φ.toFun ((2 * p + 1 : Nat) : Rat) * x00 := hxpp
    simp only [hp0, ↓reduceIte] at h
    rw [hxm_diff, h12_8, hxpp'] at h
    have hid : - (φ.toFun (4 : Rat) * φ.toFun ((2 * p + 1 : Nat) : Rat) * φ.toFun ((2 * p + 1 : Nat) : Rat)) +
        (2 * φ.toFun ((2 * (p + 1) : Nat) : Rat) * φ.toFun ((2 * p + 1 : Nat) : Rat) +
         φ.toFun ((2 * p + 1 : Nat) : Rat) * φ.toFun ((4 * p : Nat) : Rat)) = 0 := by
      have h2a : (2 : α) = φ.toFun 2 := by rw [show (2 : Rat) = 1 + 1 by grind, φ.map_add, φ.map_one]; grind
      rw [h2a, ← φ.map_mul, ← φ.map_mul, ← φ.map_mul, ← φ.map_mul, ← φ.map_mul, ← φ.map_add, ← φ.map_neg, ← φ.map_add]
      have h0 : -(4 * ((2 * p + 1 : Nat) : Rat) * ((2 * p + 1 : Nat) : Rat)) +
          (2 * ((2 * (p + 1) : Nat) : Rat) * ((2 * p + 1 : Nat) : Rat) +
           ((2 * p + 1 : Nat) : Rat) * ((4 * p : Nat) : Rat)) = 0 := by push_cast; grind
      rw [h0, φ.map_zero]
    have hstep_eq : φ.toFun ((2 * (p + 1) : Nat) : Rat) * (x (p + 1) p + x p p) = 0 := by
      have hsub : φ.toFun ((2 * (p + 1) : Nat) : Rat) * (x (p + 1) p - φ.toFun ((2 * p + 1 : Nat) : Rat) * x00) +
          φ.toFun ((2 * p + 1 : Nat) : Rat) * (-φ.toFun ((4 * p : Nat) : Rat) * x00) =
          - φ.toFun (4 : Rat) * φ.toFun ((2 * p + 1 : Nat) : Rat) * (φ.toFun ((2 * p + 1 : Nat) : Rat) * x00) := by
        grind
      have hsum : φ.toFun ((2 * (p + 1) : Nat) : Rat) * (x (p + 1) p + x p p) =
          (φ.toFun ((2 * (p + 1) : Nat) : Rat) * (x (p + 1) p - φ.toFun ((2 * p + 1 : Nat) : Rat) * x00) +
            φ.toFun ((2 * p + 1 : Nat) : Rat) * (-φ.toFun ((4 * p : Nat) : Rat) * x00)) -
          (-φ.toFun (4 : Rat) * φ.toFun ((2 * p + 1 : Nat) : Rat) * (φ.toFun ((2 * p + 1 : Nat) : Rat) * x00)) +
          (- (φ.toFun (4 : Rat) * φ.toFun ((2 * p + 1 : Nat) : Rat) * φ.toFun ((2 * p + 1 : Nat) : Rat)) +
           (2 * φ.toFun ((2 * (p + 1) : Nat) : Rat) * φ.toFun ((2 * p + 1 : Nat) : Rat) +
            φ.toFun ((2 * p + 1 : Nat) : Rat) * φ.toFun ((4 * p : Nat) : Rat))) * x00 := by
        rw [hxpp']; grind
      rw [hid, hsub] at hsum; grind
    have hz := rat_div_cancel_nat φ (2 * (p + 1)) (by omega) _ hstep_eq
    grind
  · obtain rfl : p = 0 := by omega
    simp only [hp0, ↓reduceIte, hhalf8] at h
    have hstep_eq : φ.toFun (2 : Rat) * (x 1 0 + x 0 0) = 0 := by
      have h1 : φ.toFun ((2 * (0 + 1) : Nat) : Rat) = φ.toFun (2 : Rat) := by rfl
      have h2 : φ.toFun ((2 * 0 + 1 : Nat) : Rat) = 1 := by
        rw [show ((2 * 0 + 1 : Nat) : Rat) = 1 by push_cast; grind, φ.map_one]
      have h42 : φ.toFun (4 : Rat) = φ.toFun (2 : Rat) + φ.toFun (2 : Rat) := by
        rw [← φ.map_add, show (2 : Rat) + 2 = 4 by grind]
      rw [h1, h2] at h; grind
    have hz := rat_div_cancel_nat φ 2 (by omega) _ hstep_eq
    grind

/-- Exclusion of `λ = -8` (`j = 0`) for all `n ≥ 2` via `Observability.sumTo_alt_odd`. -/
theorem sheetLE_blind_neg8_eq_zero (n : Nat) (hn : 2 ≤ n) (v : Nat → Nat → α)
    (heig : ∀ p q, inTri n p q →
      triOp n (liftKernel φ.toFun (sheetLEKernel n)) v p q = φ.toFun (-8 : Rat) * v p q)
    (hblind : ∀ k, k < n → triP (φ.toFun (1 / 2 : Rat)) n v k = 0) :
    ∀ p q, inTri n p q → v p q = 0 := by
  let x := fun a b => v a b * φ.toFun (1 / volE n a b)
  let sgn : Nat → α := fun k => if k % 2 = 0 then 1 else -1
  have hsgn_succ : ∀ k, sgn (k + 1) = - sgn k := by
    intro k; dsimp only [sgn]
    by_cases h : k % 2 = 0
    · have h1 : (k + 1) % 2 ≠ 0 := by omega
      simp [h, h1]
    · have h1 : (k + 1) % 2 = 0 := by omega
      simp [h, h1]; grind
  have hsgn0 : sgn 0 = 1 := by simp [sgn]
  have hn1 : 1 ≤ n := by omega
  have hhalf8 : φ.toFun (1 / 2 : Rat) * φ.toFun (-8 : Rat) = - φ.toFun (4 : Rat) := by
    rw [← φ.map_mul, show (1 / 2 : Rat) * (-8 : Rat) = -(4 : Rat) by grind, φ.map_neg]
  have hrow_step : ∀ p, p + 1 < n →
      (∀ a b, a ≤ p → b ≤ a → (a < p ∨ b ≤ p) → x a b = sgn (a - b) * φ.toFun ((2 * b + 1 : Nat) : Rat) * x 0 0) →
      ∀ q, q ≤ p → x (p + 1) q = - x p q := by
    intro p hp IH q hqp
    by_cases hlt : q < p
    · apply sheetLE_neg8_row_step_lt φ n hn v heig p q hp hlt (sgn (p - q)) (x 0 0)
      · exact IH p q (Nat.le_refl p) hqp (Or.inr hqp)
      · have h1 := IH (p - 1) q (by omega) (by omega) (Or.inl (by omega))
        have hxpq := IH p q (Nat.le_refl p) hqp (Or.inr hqp)
        have hpar : p - q = (p - 1 - q) + 1 := by omega
        dsimp only [x] at h1 hxpq
        rw [h1, hxpq, hpar, hsgn_succ]; grind
      · have h1 := IH p (q + 1) (Nat.le_refl p) (by omega) (Or.inr (by omega))
        have hpar : p - q = (p - (q + 1)) + 1 := by omega
        have hs' : sgn (p - (q + 1)) = - sgn (p - q) := by
          have := hsgn_succ (p - (q + 1))
          have hs'' : sgn (p - q) = - sgn (p - (q + 1)) := by rw [hpar]; exact this
          grind
        dsimp only [x] at h1
        rw [h1, hs', show 2 * (q + 1) + 1 = 2 * q + 3 by omega]
      · intro hq0
        have h1 := IH p (q - 1) (Nat.le_refl p) (by omega) (Or.inr (by omega))
        have hpar : p - (q - 1) = (p - q) + 1 := by omega
        dsimp only [x] at h1
        rw [h1, hpar, hsgn_succ, show 2 * (q - 1) + 1 = 2 * q - 1 by omega]
    · obtain rfl : q = p := by omega
      apply sheetLE_neg8_row_step_eq φ n hn v heig q hp (x 0 0)
      · have h1 := IH q q (Nat.le_refl q) hqp (Or.inr hqp)
        dsimp only [x] at h1
        rw [h1, Nat.sub_self, hsgn0]; grind
      · intro hq0
        have h1 := IH q (q - 1) (Nat.le_refl q) (by omega) (Or.inr (by omega))
        have hs1 : sgn (q - (q - 1)) = -1 := by rw [show q - (q - 1) = 1 by omega]; simp [sgn]
        dsimp only [x] at h1
        rw [h1, hs1, show 2 * (q - 1) + 1 = 2 * q - 1 by omega]; grind
  -- Main induction on `m < n`: formula holds for all `(a, b)` with `a < m` (and `a = m` when `m < n - 1` or `b < m`).
  have hformula : ∀ m, m < n →
      (∀ a b, a ≤ m → b ≤ a → (a < n - 1 ∨ b < a) →
        x a b = sgn (a - b) * φ.toFun ((2 * b + 1 : Nat) : Rat) * x 0 0) := by
    intro m hm
    induction m with
    | zero =>
      intro a b ha hba _
      obtain rfl : a = 0 := by omega
      obtain rfl : b = 0 := by omega
      rw [Nat.sub_self, hsgn0, show ((2 * 0 + 1 : Nat) : Rat) = 1 by push_cast; grind, φ.map_one]; grind
    | succ m ih =>
      have hm_lt : m < n := by omega
      have ih' := ih hm_lt
      have hprop_prev : ∀ a b, a ≤ m → b ≤ a → (a < m ∨ b ≤ m) →
          x a b = sgn (a - b) * φ.toFun ((2 * b + 1 : Nat) : Rat) * x 0 0 := by
        intro a b ha hba _
        exact ih' a b ha hba (Or.inl (by omega))
      have hq_le := hrow_step m hm hprop_prev
      have hrow_new : ∀ q, q ≤ m → x (m + 1) q = sgn (m + 1 - q) * φ.toFun ((2 * q + 1 : Nat) : Rat) * x 0 0 := by
        intro q hqm
        rw [hq_le q hqm, hprop_prev m q (Nat.le_refl m) hqm (Or.inr hqm)]
        have hpar : m + 1 - q = (m - q) + 1 := by omega
        rw [hpar, hsgn_succ]; grind
      intro a b ha hba hcond
      by_cases ham : a ≤ m
      · exact ih' a b ham hba (Or.inl (by omega))
      · have haeq : a = m + 1 := by omega
        rw [haeq] at hba hcond ⊢
        by_cases hqm : b ≤ m
        · exact hrow_new b hqm
        · have hbeq : b = m + 1 := by omega
          have hm1 : m + 1 < n - 1 := by rcases hcond with h1 | h2 <;> omega
          rw [hbeq, Nat.sub_self, hsgn0]
          -- Compute `x (m + 1) (m + 1)` using `sheetLE_blind_defect_density_zero (m + 1)` and `(m + 1, m)` + `(m + 1, m + 1)` equations
          let r := m + 1
          have hr_eq : r = m + 1 := rfl
          have hr_lt : r + 1 < n := by omega
          have hr_pos : 0 < r := by omega
          have hnext_q : ∀ q, q + 1 < r → x (r + 1) q = - x r q := by
            intro q hqr
            apply sheetLE_neg8_row_step_lt φ n hn v heig r q hr_lt (by omega) (sgn (r - q)) (x 0 0)
            · exact hrow_new q (by omega)
            · have h1 := hprop_prev (r - 1) q (by rw [hr_eq]; omega) (by rw [hr_eq]; omega) (Or.inr (by omega))
              have hxrq := hrow_new q (by omega)
              have hxrq' : x r q = sgn (r - q) * φ.toFun ((2 * q + 1 : Nat) : Rat) * x 0 0 := hxrq
              have hpar : r - q = (r - 1 - q) + 1 := by omega
              dsimp only [x] at h1 hxrq'
              rw [h1, hxrq', hpar, hsgn_succ]; grind
            · have h1 := hrow_new (q + 1) (by omega)
              have hpar : r - q = (r - (q + 1)) + 1 := by omega
              have hs' : sgn (r - (q + 1)) = - sgn (r - q) := by
                have := hsgn_succ (r - (q + 1))
                have hs'' : sgn (r - q) = - sgn (r - (q + 1)) := by rw [hpar]; exact this
                grind
              dsimp only [x] at h1
              rw [h1, hs', show 2 * (q + 1) + 1 = 2 * q + 3 by omega]
            · intro hq0
              have h1 := hrow_new (q - 1) (by omega)
              have hpar : r - (q - 1) = (r - q) + 1 := by omega
              dsimp only [x] at h1
              rw [h1, hpar, hsgn_succ, show 2 * (q - 1) + 1 = 2 * q - 1 by omega]
          -- Combine `D_E(r) = 0`, `(r, r - 1)`, and `(r, r)` equations to solve for `x r r`!
          have hd : sumToG (r + 1) (fun q => x r q + x (r + 1) q) = 0 :=
            sheetLE_blind_defect_density_zero φ n hn (φ.toFun (-8 : Rat)) v heig hblind r hr_lt
          rw [sumToG_split_last (r + 1) (by omega)] at hd
          rw [show r + 1 - 1 = r by omega] at hd
          rw [sumToG_split_last r (by omega)] at hd
          have hpref_sum : sumToG (r - 1) (fun q => x r q + x (r + 1) q) = 0 := by
            apply sumToG_zero; intro q hq
            rw [hnext_q q (by omega)]; grind
          have hr_sub : r - 1 + 1 = r := by omega
          have htail : (x r (r - 1) + x (r + 1) (r - 1)) + (x r r + x (r + 1) r) = 0 := by
            rw [hpref_sum] at hd
            grind
          -- Eq at `(r, r - 1)`:
          have he1 : (if r = r - 1 then φ.toFun (1 / 2 : Rat) else 1) * φ.toFun ((2 * r + 1 : Nat) : Rat) *
                φ.toFun (-8 : Rat) * x r (r - 1) =
              (if r + 1 < n then φ.toFun ((2 * (r + 1) : Nat) : Rat) * (x (r + 1) (r - 1) - x r (r - 1)) else 0) +
              (if r - 1 < r then φ.toFun ((2 * r : Nat) : Rat) * (x (r - 1) (r - 1) - x r (r - 1)) else 0) +
              (if r - 1 + 1 ≤ r then φ.toFun ((2 * r + 1 : Nat) : Rat) * (x r (r - 1 + 1) - x r (r - 1)) else 0) +
              (if 0 < r - 1 then φ.toFun ((2 * r + 1 : Nat) : Rat) * (x r (r - 1 - 1) - x r (r - 1)) else 0) :=
            sheetLE_eigen_density_eq φ n hn1 (φ.toFun (-8 : Rat)) v heig r (r - 1) ⟨by omega, by omega⟩
          -- Eq at `(r, r)`:
          have he2 : (if r = r then φ.toFun (1 / 2 : Rat) else 1) * φ.toFun ((2 * r + 1 : Nat) : Rat) *
                φ.toFun (-8 : Rat) * x r r =
              (if r + 1 < n then φ.toFun ((2 * (r + 1) : Nat) : Rat) * (x (r + 1) r - x r r) else 0) +
              (if r < r then φ.toFun ((2 * r : Nat) : Rat) * (x (r - 1) r - x r r) else 0) +
              (if r + 1 ≤ r then φ.toFun ((2 * r + 1 : Nat) : Rat) * (x r (r + 1) - x r r) else 0) +
              (if 0 < r then φ.toFun ((2 * r + 1 : Nat) : Rat) * (x r (r - 1) - x r r) else 0) :=
            sheetLE_eigen_density_eq φ n hn1 (φ.toFun (-8 : Rat)) v heig r r ⟨Nat.le_refl r, by omega⟩
          have hx_r_m1 : x r (r - 1) = - φ.toFun ((2 * r - 1 : Nat) : Rat) * x 0 0 := by
            have h1 := hrow_new (r - 1) (by rw [hr_eq]; omega)
            have hs1 : sgn (r - (r - 1)) = -1 := by
              rw [show r - (r - 1) = 1 by omega]; simp [sgn]
            have hr1 : r = m + 1 := hr_eq
            have hxrm : x r (r - 1) = sgn (r - (r - 1)) * φ.toFun ((2 * (r - 1) + 1 : Nat) : Rat) * x 0 0 := by
              simpa [hr1] using h1
            rw [hxrm, hs1, show 2 * (r - 1) + 1 = 2 * r - 1 by omega]; grind
          have hx_rm1_m1 : x (r - 1) (r - 1) = φ.toFun ((2 * r - 1 : Nat) : Rat) * x 0 0 := by
            have h1 := hprop_prev (r - 1) (r - 1) (by rw [hr_eq]; omega) (Nat.le_refl _) (Or.inr (by rw [hr_eq]; omega))
            rw [h1, Nat.sub_self, hsgn0, show 2 * (r - 1) + 1 = 2 * r - 1 by omega]; grind
          have hqm2 : (if 0 < r - 1 then φ.toFun ((2 * r + 1 : Nat) : Rat) * (x r (r - 1 - 1) - x r (r - 1)) else 0) =
              φ.toFun ((2 * r + 1 : Nat) : Rat) * φ.toFun ((4 * (r - 1) : Nat) : Rat) * x 0 0 := by
            by_cases h1 : 0 < r - 1
            · simp only [h1, ↓reduceIte]
              have hxm2 : x r (r - 1 - 1) = φ.toFun ((2 * r - 3 : Nat) : Rat) * x 0 0 := by
                have h2 := hrow_new (r - 1 - 1) (by rw [hr_eq]; omega)
                have hs2 : sgn (r - (r - 1 - 1)) = 1 := by
                  rw [show r - (r - 1 - 1) = 2 by omega]; simp [sgn]
                have h2' : x r (r - 1 - 1) = sgn (r - (r - 1 - 1)) * φ.toFun ((2 * (r - 1 - 1) + 1 : Nat) : Rat) * x 0 0 := by
                  simpa [hr_eq] using h2
                rw [h2', hs2, show 2 * (r - 1 - 1) + 1 = 2 * r - 3 by omega]; grind
              have hnat : ((2 * r - 3 : Nat) : Rat) + ((2 * r - 1 : Nat) : Rat) = ((4 * (r - 1) : Nat) : Rat) := by
                have ha : ((2 * r : Nat) : Rat) = ((2 * r - 3 : Nat) : Rat) + 3 := by
                  exact_mod_cast (by omega : 2 * r = (2 * r - 3) + 3)
                have hb : ((2 * r : Nat) : Rat) = ((2 * r - 1 : Nat) : Rat) + 1 := by
                  exact_mod_cast (by omega : 2 * r = (2 * r - 1) + 1)
                have hc : ((4 * r : Nat) : Rat) = ((4 * (r - 1) : Nat) : Rat) + 4 := by
                  exact_mod_cast (by omega : 4 * r = (4 * (r - 1)) + 4)
                push_cast at ha hb hc; grind
              have hadd : x r (r - 1 - 1) - x r (r - 1) = φ.toFun ((4 * (r - 1) : Nat) : Rat) * x 0 0 := by
                rw [hxm2, hx_r_m1]
                have hfac : φ.toFun ((2 * r - 3 : Nat) : Rat) * x 0 0 - (-φ.toFun ((2 * r - 1 : Nat) : Rat) * x 0 0) =
                    (φ.toFun ((2 * r - 3 : Nat) : Rat) + φ.toFun ((2 * r - 1 : Nat) : Rat)) * x 0 0 := by grind
                rw [hfac, ← φ.map_add, hnat]
              rw [hadd]; grind
            · obtain hreq1 : r = 1 := by omega
              have h0z : 4 * (1 - 1) = 0 := by omega
              simp [h1, hreq1, h0z, φ.map_zero]
              have hz3 : ∀ z : α, φ.toFun 3 * 0 * z = 0 := fun z => by grind
              exact (hz3 (x 0 0)).symm
          have hne_rr : r ≠ r - 1 := by omega
          have hlt_rr : r - 1 < r := by omega
          have hle_rr : r - 1 + 1 ≤ r := by omega
          simp only [hr_lt, hne_rr, hlt_rr, hle_rr, hr_sub, ↓reduceIte] at he1
          rw [hqm2] at he1
          have hnlt_r : ¬ (r < r) := by omega
          have hnle_r : ¬ (r + 1 ≤ r) := by omega
          simp only [hr_lt, hr_pos, hnlt_r, hnle_r, ↓reduceIte] at he2
          clear heig hblind ih ih' hprop_prev hq_le hrow_new hrow_step hnext_q
          have h1_neg : (1 : α) * φ.toFun ((2 * r + 1 : Nat) : Rat) * φ.toFun (-8 : Rat) =
              - φ.toFun ((8 * (2 * r + 1) : Nat) : Rat) := by
            have h11 : φ.toFun ((2 * r + 1 : Nat) : Rat) * φ.toFun (-8 : Rat) =
                - φ.toFun ((8 * (2 * r + 1) : Nat) : Rat) := by
              rw [← φ.map_mul, show ((2 * r + 1 : Nat) : Rat) * (-8 : Rat) = -((8 * (2 * r + 1) : Nat) : Rat) by
                push_cast; grind, φ.map_neg]
            rw [← h11]; grind
          have h12_8r : φ.toFun (1 / 2 : Rat) * φ.toFun ((2 * r + 1 : Nat) : Rat) * φ.toFun (-8 : Rat) =
              - φ.toFun (4 : Rat) * φ.toFun ((2 * r + 1 : Nat) : Rat) := by
            rw [show φ.toFun (1 / 2 : Rat) * φ.toFun ((2 * r + 1 : Nat) : Rat) * φ.toFun (-8 : Rat) =
                (φ.toFun (1 / 2 : Rat) * φ.toFun (-8 : Rat)) * φ.toFun ((2 * r + 1 : Nat) : Rat) by grind, hhalf8]
          rw [h1_neg, hx_rm1_m1, if_pos (Nat.le_refl r)] at he1
          rw [h12_8r] at he2
          have hstep_rr := sheetLE_neg8_diag_step φ r hr_pos (x 0 0) (x r (r - 1)) (x r r)
            (x (r + 1) (r - 1)) (x (r + 1) r) htail hx_r_m1 he1 he2
          have hstep_m : x (m + 1) (m + 1) = φ.toFun ((2 * (m + 1) + 1 : Nat) : Rat) * x 0 0 := hstep_rr
          have hone : ∀ z : α, (1 : α) * z = z := fun z => by grind
          rw [hstep_m, hone]
  -- Now evaluate `triP (φ(1/2)) n v 0 = 0` using `hformula (n - 1)` and `Observability.sumTo_alt_odd n`!
  have hb0 := hblind 0 (by omega)
  unfold triP at hb0
  simp only [show 0 < n by omega, ↓reduceIte] at hb0
  have hsum_tri : sumTri n (fun p q => ((if p = 0 then (1 : α) else 0) + (if q = 0 then 1 else 0)) * v p q) =
      sumToG n (fun p => (if p = 0 then (2 : α) else 1) * v p 0) := by
    unfold sumTri
    apply sumToG_congr; intro p hp
    by_cases hp0 : p = 0
    · subst hp0
      rw [sumToG_split_last 1 (by omega), show 1 - 1 = 0 by omega,
          sumToG_zero 0 _ (fun _ h => by omega)]
      simp; grind
    · rw [sumToG_split_at (p + 1) 1 (by omega)]
      have h1 : sumToG 1 (fun q => ((if p = 0 then (1 : α) else 0) + (if q = 0 then 1 else 0)) * v p q) =
          v p 0 := by
        rw [sumToG_split_last 1 (by omega), show 1 - 1 = 0 by omega,
            sumToG_zero 0 _ (fun _ h => by omega)]
        simp [hp0]; grind
      have hz : sumRangeG 1 (p + 1 - 1)
          (fun q => ((if p = 0 then (1 : α) else 0) + (if q = 0 then 1 else 0)) * v p q) = 0 := by
        unfold sumRangeG
        apply sumToG_zero; intro i hi
        have hq0 : ¬ (1 + i = 0) := by omega
        simp [hq0, hp0]; grind
      rw [h1, hz]; simp [hp0]; grind
  rw [hsum_tri] at hb0
  have hterm : ∀ p, p < n → φ.toFun (1 / 2 : Rat) * ((if p = 0 then (2 : α) else 1) * v p 0) =
      φ.toFun (1 / ((4 * n : Nat) : Rat)) * (sgn p * φ.toFun ((2 * p + 1 : Nat) : Rat)) * x 0 0 := by
    intro p hp
    have hv_eq : v p 0 = φ.toFun (volE n p 0) * x p 0 := by
      have hne : volE n p 0 ≠ 0 := by have := volE_pos n p 0 hn1; grind
      have hc := φ.mul_inv_cancel (volE n p 0) hne
      change v p 0 = φ.toFun (volE n p 0) * (v p 0 * φ.toFun (1 / volE n p 0))
      have : φ.toFun (volE n p 0) * (v p 0 * φ.toFun (1 / volE n p 0)) =
          (φ.toFun (volE n p 0) * φ.toFun (1 / volE n p 0)) * v p 0 := by grind
      rw [this, hc]; grind
    have hxp0 : x p 0 = sgn p * x 0 0 := by
      have hc : p < n - 1 ∨ 0 < p := by omega
      have h1 := hformula (n - 1) (by omega) p 0 (by omega) (by omega) hc
      have h1_one : ((2 * 0 + 1 : Nat) : Rat) = 1 := by push_cast; grind
      rw [Nat.sub_zero, h1_one, φ.map_one] at h1
      rw [h1]; grind
    have hvol : φ.toFun (1 / 2 : Rat) * ((if p = 0 then (2 : α) else 1) * φ.toFun (volE n p 0)) =
        φ.toFun (1 / ((4 * n : Nat) : Rat)) * φ.toFun ((2 * p + 1 : Nat) : Rat) := by
      have h2a : (2 : α) = φ.toFun 2 := by rw [show (2 : Rat) = 1 + 1 by grind, φ.map_add, φ.map_one]; grind
      have hn0 : (n : Rat) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      have h2n0 : ((2 * n : Nat) : Rat) ≠ 0 := by exact_mod_cast (by omega : 2 * n ≠ 0)
      have h4n0 : ((4 * n : Nat) : Rat) ≠ 0 := by exact_mod_cast (by omega : 4 * n ≠ 0)
      have hinv : (1 / 2 : Rat) * (1 / ((2 * n : Nat) : Rat)) = 1 / ((4 * n : Nat) : Rat) := by
        have d2 := Rat.div_mul_cancel h2n0 (a := (1 : Rat))
        have d4 := Rat.div_mul_cancel h4n0 (a := (1 : Rat))
        have h2 : (2 : Rat) * (1 / 2 : Rat) = 1 := by grind
        have h42 : ((4 * n : Nat) : Rat) = 2 * ((2 * n : Nat) : Rat) := by push_cast; grind
        have hprod : ((1 / 2 : Rat) * (1 / ((2 * n : Nat) : Rat))) * ((4 * n : Nat) : Rat) = 1 := by
          rw [h42]; grind
        have hd : (((1 / 2 : Rat) * (1 / ((2 * n : Nat) : Rat))) - (1 / ((4 * n : Nat) : Rat))) *
            ((4 * n : Nat) : Rat) = 0 := by grind
        rcases Rat.mul_eq_zero.mp hd with hz | hz
        · grind
        · exact False.elim (h4n0 hz)
      by_cases hp0 : p = 0
      · subst hp0
        simp only [↓reduceIte, h2a, ← φ.map_mul]
        congr 1; unfold volE coneR
        have hr0 : ((2 * 0 + 1 : Nat) : Rat) = 1 := by push_cast; grind
        rw [hr0]
        have hvol0 : (if (0 : Nat) = 0 then (1 / ((2 * n : Nat) : Rat)) / 2 else 1 / ((2 * n : Nat) : Rat)) =
            (1 / ((2 * n : Nat) : Rat)) / 2 := if_pos rfl
        rw [hvol0, show (1 / 2 : Rat) * (2 * ((1 / ((2 * n : Nat) : Rat)) / 2)) =
            (1 / 2 : Rat) * (1 / ((2 * n : Nat) : Rat)) by grind, hinv]; grind
      · have hone : ∀ z : α, (1 : α) * z = z := fun z => by grind
        simp only [hp0, ↓reduceIte, hone, ← φ.map_mul]
        congr 1; unfold volE coneR
        rw [if_neg hp0, show (1 / 2 : Rat) * (((2 * p + 1 : Nat) : Rat) / ((2 * n : Nat) : Rat)) =
            ((1 / 2 : Rat) * (1 / ((2 * n : Nat) : Rat))) * ((2 * p + 1 : Nat) : Rat) by grind, hinv]
    rw [hv_eq, hxp0]
    have hassoc : φ.toFun (1 / 2 : Rat) * ((if p = 0 then (2 : α) else 1) * (φ.toFun (volE n p 0) * (sgn p * x 0 0))) =
        (φ.toFun (1 / 2 : Rat) * ((if p = 0 then (2 : α) else 1) * φ.toFun (volE n p 0))) * (sgn p * x 0 0) := by grind
    rw [hassoc, hvol]; grind
  rw [← sumToG_mul_left] at hb0
  have hsum_alt : φ.toFun (1 / ((4 * n : Nat) : Rat)) *
      (sumToG n (fun p => sgn p * φ.toFun ((2 * p + 1 : Nat) : Rat))) * x 0 0 = 0 := by
    have hs : sumToG n (fun p => φ.toFun (1 / 2 : Rat) * ((if p = 0 then (2 : α) else 1) * v p 0)) =
        sumToG n (fun p => φ.toFun (1 / ((4 * n : Nat) : Rat)) * (sgn p * φ.toFun ((2 * p + 1 : Nat) : Rat)) * x 0 0) :=
      sumToG_congr n _ _ (fun p hp => hterm p hp)
    rw [hs] at hb0
    have hs2 : sumToG n (fun p => φ.toFun (1 / ((4 * n : Nat) : Rat)) * (sgn p * φ.toFun ((2 * p + 1 : Nat) : Rat)) * x 0 0) =
        φ.toFun (1 / ((4 * n : Nat) : Rat)) * sumToG n (fun p => sgn p * φ.toFun ((2 * p + 1 : Nat) : Rat)) * x 0 0 := by
      have hs3 : sumToG n (fun p => φ.toFun (1 / ((4 * n : Nat) : Rat)) * (sgn p * φ.toFun ((2 * p + 1 : Nat) : Rat)) * x 0 0) =
          sumToG n (fun p => (φ.toFun (1 / ((4 * n : Nat) : Rat)) * x 0 0) * (sgn p * φ.toFun ((2 * p + 1 : Nat) : Rat))) := by
        apply sumToG_congr; intro p _; grind
      rw [hs3, sumToG_mul_left]; grind
    rw [← hs2, hb0]
  have halt : sumToG n (fun p => sgn p * φ.toFun ((2 * p + 1 : Nat) : Rat)) =
      if n % 2 = 1 then φ.toFun (n : Rat) else - φ.toFun (n : Rat) := by
    have hR := Observability.sumTo_alt_odd n
    have hmap := congrArg φ.toFun hR
    rw [φ.map_sumTo] at hmap
    have hs_eq : sumToG n (fun p => sgn p * φ.toFun ((2 * p + 1 : Nat) : Rat)) =
        sumToG n (fun i => φ.toFun ((if i % 2 = 0 then (1 : Rat) else -1) * ((2 * i + 1 : Nat) : Rat))) := by
      apply sumToG_congr; intro i _
      rw [φ.map_mul]
      dsimp only [sgn]
      by_cases hi : i % 2 = 0 <;> simp [hi, φ.map_one, φ.map_neg]
    rw [hs_eq, hmap]
    by_cases hn2 : n % 2 = 1 <;> simp [hn2, φ.map_neg]
  rw [halt] at hsum_alt
  have hx00 : x 0 0 = 0 := by
    have h4n0 : (1 / ((4 * n : Nat) : Rat)) ≠ 0 := by
      have hne : ((4 * n : Nat) : Rat) ≠ 0 := by exact_mod_cast (by omega : 4 * n ≠ 0)
      intro h; have hc := Rat.div_mul_cancel hne (a := (1 : Rat)); rw [h] at hc; grind
    have h1 : (if n % 2 = 1 then φ.toFun (n : Rat) else - φ.toFun (n : Rat)) * x 0 0 = 0 := by
      apply φ.reg_of_ne_zero (1 / ((4 * n : Nat) : Rat)) h4n0
      grind
    by_cases hn2 : n % 2 = 1
    · simp only [hn2, ↓reduceIte] at h1
      exact rat_div_cancel_nat φ n (by omega) _ h1
    · simp only [hn2, ↓reduceIte] at h1
      exact rat_div_cancel_nat φ n (by omega) _ (by grind)
  have hpref_all : ∀ j, j < n → PrefixZero x j := by
    intro j hj
    induction j with
    | zero => exact ⟨fun _ _ ha => by omega, fun _ hq => by omega⟩
    | succ j ih =>
      have hj_lt : j < n := by omega
      have hpj := ih hj_lt
      have hxjj : x j j = 0 := by
        have h1 := hformula (n - 1) (by omega) j j (by omega) (Nat.le_refl _) (Or.inl (by omega))
        rw [h1, hx00]; grind
      exact sheetLE_prefix_zero_succ φ n hn (φ.toFun (-8 : Rat)) v heig hblind j hj hpj hxjj
  exact sheetLE_zero_of_prefix_zero_last φ n hn1 v hblind (hpref_all (n - 1) (by omega))

/-- Exclusion of `n - 1 ≤ 2 * j` (`(n - 1) / 2 ≤ j`, `j + 1 < n`) via anti-diagonal propagation to `triP (2*j - (n - 1)) = 0`. -/
theorem sheetLE_blind_upper_j_eq_zero (n : Nat) (hn : 2 ≤ n) (lam : α) (v : Nat → Nat → α)
    (heig : ∀ p q, inTri n p q → triOp n (liftKernel φ.toFun (sheetLEKernel n)) v p q = lam * v p q)
    (hblind : ∀ k, k < n → triP (φ.toFun (1 / 2 : Rat)) n v k = 0)
    (j : Nat) (hj : j + 1 < n) (hj_up : n - 1 ≤ 2 * j)
    (hpref : PrefixZero (fun a b => v a b * φ.toFun (1 / volE n a b)) j) :
    v j j * φ.toFun (1 / volE n j j) = 0 := by
  let x := fun a b => v a b * φ.toFun (1 / volE n a b)
  let c : Nat → Rat := fun d => Nat.rec (1 : Rat)
    (fun k prev => - (((2 * (j + k) + 1 : Nat) : Rat) / ((2 * (j + k + 1) : Nat) : Rat)) * prev) d
  have hc_ne : ∀ d, c d ≠ 0 := by
    intro d
    induction d with
    | zero => dsimp only [c]; intro h; change (1 : Rat) = 0 at h; grind
    | succ k ih =>
      dsimp only [c]
      have hnum : ((2 * (j + k) + 1 : Nat) : Rat) ≠ 0 := by exact_mod_cast (by omega : 2 * (j + k) + 1 ≠ 0)
      have hden : ((2 * (j + k + 1) : Nat) : Rat) ≠ 0 := by exact_mod_cast (by omega : 2 * (j + k + 1) ≠ 0)
      have hdiv_ne : ((2 * (j + k) + 1 : Nat) : Rat) / ((2 * (j + k + 1) : Nat) : Rat) ≠ 0 := by
        intro h; have hc := Rat.div_mul_cancel hden (a := ((2 * (j + k) + 1 : Nat) : Rat)); rw [h] at hc; grind
      intro h
      rcases Rat.mul_eq_zero.mp h with h1 | h2
      · apply hdiv_ne; grind
      · exact ih h2
  have hn1 : 1 ≤ n := by omega
  have hanti : ∀ d, j + d < n →
      (∀ a b, a ≤ j + d → b ≤ a → a + b < 2 * j → x a b = 0) ∧
      (d ≤ j → x (j + d) (j - d) = φ.toFun (c d) * x j j) := by
    intro d hd
    induction d with
    | zero =>
      refine ⟨?_, ?_⟩
      · intro a b ha hba hsum
        by_cases haj : a < j
        · exact hpref.1 a b haj hba
        · have haeq : a = j := by omega
          rw [haeq] at hsum ⊢
          exact hpref.2 b (by omega)
      · intro _
        rw [Nat.add_zero, Nat.sub_zero]
        have hc0 : c 0 = 1 := rfl
        rw [hc0, φ.map_one]; grind
    | succ d ih =>
      have hd_lt : j + d < n := by omega
      have ⟨ih_zero, ih_diag⟩ := ih hd_lt
      have hp_lt : j + d + 1 < n := hd
      have hstep_row : ∀ q, q ≤ j + d + 1 → (j + d + 1) + q < 2 * j → x (j + d + 1) q = 0 := by
        intro q hq hsum
        have hpq_in : inTri n (j + d) q := ⟨by omega, by omega⟩
        have he := sheetLE_eigen_density_eq φ n hn1 lam v heig (j + d) q hpq_in
        dsimp only at he
        have hx0 : x (j + d) q = 0 := ih_zero (j + d) q (Nat.le_refl _) (by omega) (by omega)
        have hxm : q ≤ j + d - 1 → x (j + d - 1) q = 0 := fun hq' =>
          ih_zero (j + d - 1) q (by omega) hq' (by omega)
        have hqp : q + 1 ≤ j + d → x (j + d) (q + 1) = 0 := fun hq' =>
          ih_zero (j + d) (q + 1) (Nat.le_refl _) hq' (by omega)
        have hqm : 0 < q → x (j + d) (q - 1) = 0 := fun hq0 =>
          ih_zero (j + d) (q - 1) (Nat.le_refl _) (by omega) (by omega)
        have hne_pq : j + d ≠ q := by omega
        have hq_lt : q < j + d := by omega
        have hq_le : q + 1 ≤ j + d := by omega
        have hmul0 : φ.toFun ((2 * (j + d + 1) : Nat) : Rat) * x (j + d + 1) q = 0 := by
          by_cases hq0 : 0 < q
          · simp only [hp_lt, hne_pq, hq_lt, hq_le, hq0, ↓reduceIte, hx0, hxm (by omega), hqp hq_le, hqm hq0] at he
            grind
          · simp only [hp_lt, hne_pq, hq_lt, hq_le, hq0, ↓reduceIte, hx0, hxm (by omega), hqp hq_le] at he
            grind
        exact rat_div_cancel_nat φ (2 * (j + d + 1)) (by omega) _ hmul0
      refine ⟨?_, ?_⟩
      · intro a b ha hba hsum
        by_cases ha_old : a ≤ j + d
        · exact ih_zero a b ha_old hba hsum
        · have haeq : a = j + d + 1 := by omega
          rw [haeq] at hba hsum ⊢
          exact hstep_row b hba hsum
      · intro hd1
        have hq_eq : j - (d + 1) < j + d := by omega
        have hpq_in : inTri n (j + d) (j - (d + 1)) := ⟨by omega, by omega⟩
        have he := sheetLE_eigen_density_eq φ n hn1 lam v heig (j + d) (j - (d + 1)) hpq_in
        dsimp only at he
        have hx0 : x (j + d) (j - (d + 1)) = 0 :=
          ih_zero (j + d) (j - (d + 1)) (Nat.le_refl _) (by omega) (by omega)
        have hxm : x (j + d - 1) (j - (d + 1)) = 0 :=
          ih_zero (j + d - 1) (j - (d + 1)) (by omega) (by omega) (by omega)
        have hqp1_eq : j - (d + 1) + 1 = j - d := by omega
        have hqm : 0 < j - (d + 1) → x (j + d) (j - (d + 1) - 1) = 0 := fun hq0 =>
          ih_zero (j + d) (j - (d + 1) - 1) (Nat.le_refl _) (by omega) (by omega)
        have hne_pq : j + d ≠ j - (d + 1) := by omega
        have hq_le : j - (d + 1) + 1 ≤ j + d := by omega
        have hcoeff : φ.toFun ((2 * (j + d + 1) : Nat) : Rat) * x (j + d + 1) (j - (d + 1)) =
            - φ.toFun ((2 * (j + d) + 1 : Nat) : Rat) * x (j + d) (j - d) := by
          by_cases hq0 : 0 < j - (d + 1)
          · simp only [hp_lt, hne_pq, hq_eq, hq_le, hq0, ↓reduceIte, hx0, hxm, hqp1_eq, hqm hq0] at he
            grind
          · simp only [hp_lt, hne_pq, hq_eq, hq_le, hq0, ↓reduceIte, hx0, hxm, hqp1_eq] at he
            grind
        rw [ih_diag (by omega)] at hcoeff
        have hmul_c : φ.toFun ((2 * (j + d + 1) : Nat) : Rat) *
            (x (j + d + 1) (j - (d + 1)) - φ.toFun (c (d + 1)) * x j j) = 0 := by
          have hc_step : φ.toFun ((2 * (j + d + 1) : Nat) : Rat) * φ.toFun (c (d + 1)) =
              - φ.toFun ((2 * (j + d) + 1 : Nat) : Rat) * φ.toFun (c d) := by
            have hdef : c (d + 1) =
                - (((2 * (j + d) + 1 : Nat) : Rat) / ((2 * (j + d + 1) : Nat) : Rat)) * c d := rfl
            rw [hdef, φ.map_mul, φ.map_neg]
            have hden0 : ((2 * (j + d + 1) : Nat) : Rat) ≠ 0 := by exact_mod_cast (by omega : 2 * (j + d + 1) ≠ 0)
            have hrat : ((2 * (j + d + 1) : Nat) : Rat) *
                (((2 * (j + d) + 1 : Nat) : Rat) / ((2 * (j + d + 1) : Nat) : Rat)) =
                ((2 * (j + d) + 1 : Nat) : Rat) := by
              rw [Rat.mul_comm]; exact Rat.div_mul_cancel hden0
            have hphi := congrArg φ.toFun hrat
            rw [φ.map_mul] at hphi
            grind
          have : φ.toFun ((2 * (j + d + 1) : Nat) : Rat) *
              (x (j + d + 1) (j - (d + 1)) - φ.toFun (c (d + 1)) * x j j) =
              φ.toFun ((2 * (j + d + 1) : Nat) : Rat) * x (j + d + 1) (j - (d + 1)) -
              (φ.toFun ((2 * (j + d + 1) : Nat) : Rat) * φ.toFun (c (d + 1))) * x j j := by grind
          rw [this, hc_step, hcoeff]; grind
        have hz := rat_div_cancel_nat φ (2 * (j + d + 1)) (by omega) _ hmul_c
        rw [show j + (d + 1) = j + d + 1 by omega]; grind
  -- Apply `hanti` at `d = n - 1 - j`:
  have ⟨hzero_all, hdiag_end⟩ := hanti (n - 1 - j) (by omega)
  have hd_le_j : n - 1 - j ≤ j := by omega
  have hdiag_val := hdiag_end hd_le_j
  let q0 := j - (n - 1 - j)
  have hq0_lt : q0 < j := by omega
  have hq0_lt_n : q0 < n := by omega
  have hnp_eq : j + (n - 1 - j) = n - 1 := by omega
  rw [hnp_eq] at hdiag_val hzero_all
  have hsite_zero : ∀ p q, inTri n p q → ¬ (p = n - 1 ∧ q = q0) → (p = q0 ∨ q = q0) → v p q = 0 := by
    intro p q hpq hne hcor
    have hx_zero : x p q = 0 := by
      rcases hcor with rfl | rfl
      · have hqle : q ≤ q0 := hpq.1
        exact hzero_all q0 q (by omega) hqle (by omega)
      · have hp_le : p ≤ n - 1 := by have := hpq.2; omega
        exact hzero_all p q0 hp_le hpq.1 (by omega)
    have hne_v : volE n p q ≠ 0 := by have := volE_pos n p q hn1; grind
    have hc := φ.mul_inv_cancel (volE n p q) hne_v
    have h1 : v p q = φ.toFun (volE n p q) * x p q := by
      change v p q = φ.toFun (volE n p q) * (v p q * φ.toFun (1 / volE n p q))
      have : φ.toFun (volE n p q) * (v p q * φ.toFun (1 / volE n p q)) =
          (φ.toFun (volE n p q) * φ.toFun (1 / volE n p q)) * v p q := by grind
      rw [this, hc]; grind
    rw [h1, hx_zero]; grind
  have hbq0 := hblind q0 hq0_lt_n
  unfold triP at hbq0
  simp only [hq0_lt_n, ↓reduceIte] at hbq0
  have hsingle : sumTri n (fun p q => ((if p = q0 then (1 : α) else 0) + (if q = q0 then 1 else 0)) * v p q) =
      v (n - 1) q0 := by
    rw [sumTri_single n (n - 1) q0 _ (by omega) (by omega)]
    · have hne' : ¬ (n - 1 = q0) := by omega
      simp [hne']; grind
    · intro p q hpq hne
      by_cases h1 : p = q0
      · rw [hsite_zero p q hpq hne (Or.inl h1)]; grind
      · by_cases h2 : q = q0
        · rw [hsite_zero p q hpq hne (Or.inr h2)]; grind
        · simp [h1, h2]; grind
  rw [hsingle] at hbq0
  have hv_last : v (n - 1) q0 = φ.toFun (volE n (n - 1) q0 * c (n - 1 - j)) * x j j := by
    have hne_v : volE n (n - 1) q0 ≠ 0 := by have := volE_pos n (n - 1) q0 hn1; grind
    have hc := φ.mul_inv_cancel (volE n (n - 1) q0) hne_v
    have h1 : v (n - 1) q0 = φ.toFun (volE n (n - 1) q0) * x (n - 1) q0 := by
      change v (n - 1) q0 = φ.toFun (volE n (n - 1) q0) * (v (n - 1) q0 * φ.toFun (1 / volE n (n - 1) q0))
      have : φ.toFun (volE n (n - 1) q0) * (v (n - 1) q0 * φ.toFun (1 / volE n (n - 1) q0)) =
          (φ.toFun (volE n (n - 1) q0) * φ.toFun (1 / volE n (n - 1) q0)) * v (n - 1) q0 := by grind
      rw [this, hc]; grind
    rw [h1, hdiag_val, φ.map_mul]; grind
  rw [hv_last] at hbq0
  have hprod_ne : (1 / 2 : Rat) * (volE n (n - 1) q0 * c (n - 1 - j)) ≠ 0 := by
    have hhalf_ne : (1 / 2 : Rat) ≠ 0 := by
      intro h; have : (2 : Rat) * (1 / 2 : Rat) = 0 := by rw [h]; grind
      grind
    intro h
    rcases Rat.mul_eq_zero.mp h with h1 | h2
    · exact hhalf_ne h1
    · rcases Rat.mul_eq_zero.mp h2 with h21 | h22
      · have := volE_pos n (n - 1) q0 hn1; grind
      · exact hc_ne (n - 1 - j) h22
  have hbq0' : φ.toFun ((1 / 2 : Rat) * (volE n (n - 1) q0 * c (n - 1 - j))) * x j j = 0 := by
    rw [φ.map_mul]; grind
  exact φ.reg_of_ne_zero _ hprod_ne _ hbq0'

/-- Over any integral domain `α` receiving `RatHom α`, any nonzero blind eigenvector of `sheetLE n`
can only occur at `λ = -8(j+1)/(2j+1)` with `0 < j` and `2*j < n - 1` (`λ ∈ (-8, -4)`). -/
theorem sheetLE_blind_eigenvalue_restriction (n : Nat) (hn : 2 ≤ n) (lam : α) (v : Nat → Nat → α)
    (hdom : ∀ a b : α, a * b = 0 → a = 0 ∨ b = 0)
    (heig : ∀ p q, inTri n p q → triOp n (liftKernel φ.toFun (sheetLEKernel n)) v p q = lam * v p q)
    (hblind : ∀ k, k < n → triP (φ.toFun (1 / 2 : Rat)) n v k = 0)
    (hnonzero : ∃ p q, inTri n p q ∧ v p q ≠ 0) :
    ∃ j, 0 < j ∧ 2 * j < n - 1 ∧
      φ.toFun ((8 * (j + 1) : Nat) : Rat) + φ.toFun ((2 * j + 1 : Nat) : Rat) * lam = 0 := by
  by_cases hneg8 : φ.toFun (8 : Rat) + lam = 0
  · have hlam : lam = φ.toFun (-8 : Rat) := by
      rw [show (-8 : Rat) = -(8 : Rat) by decide, φ.map_neg]; grind
    rw [hlam] at heig
    exfalso
    obtain ⟨p, q, hpq, hne⟩ := hnonzero
    exact hne (sheetLE_blind_neg8_eq_zero φ n hn v heig hblind p q hpq)
  · by_cases hex : ∃ j, 0 < j ∧ 2 * j < n - 1 ∧
        φ.toFun ((8 * (j + 1) : Nat) : Rat) + φ.toFun ((2 * j + 1 : Nat) : Rat) * lam = 0
    · exact hex
    · exfalso
      let x := fun a b => v a b * φ.toFun (1 / volE n a b)
      have hpref : ∀ j, j < n → PrefixZero x j := by
        intro j hj
        induction j with
        | zero => exact ⟨fun _ _ ha => by omega, fun _ hq => by omega⟩
        | succ j ih =>
          have hpj := ih (by omega)
          have hstep := sheetLE_step_of_prefix_zero φ n hn lam v heig hblind j hj hpj
          have hxjj : x j j = 0 := by
            by_cases hj0 : j = 0
            · subst hj0
              have heq := hstep.2.2.2
              have heq' : (φ.toFun (8 : Rat) + lam) * x 0 0 = 0 := by
                have h8 : ((8 * (0 + 1) : Nat) : Rat) = (8 : Rat) := by push_cast; grind
                have h1 : ((2 * 0 + 1 : Nat) : Rat) = (1 : Rat) := by push_cast; grind
                rw [h8, h1, φ.map_one] at heq
                grind
              rcases hdom _ _ heq' with h0 | h0
              · exfalso; exact hneg8 h0
              · exact h0
            · by_cases hup : n - 1 ≤ 2 * j
              · exact sheetLE_blind_upper_j_eq_zero φ n hn lam v heig hblind j hj hup hpj
              · rcases hdom _ _ hstep.2.2.2 with h0 | h0
                · exfalso; exact hex ⟨j, by omega, by omega, h0⟩
                · exact h0
          exact sheetLE_prefix_zero_succ φ n hn lam v heig hblind j hj hpj hxjj
      have hzero := sheetLE_zero_of_prefix_zero_last φ n (by omega) v hblind (hpref (n - 1) (by omega))
      obtain ⟨p, q, hpq, hne⟩ := hnonzero
      exact hne (hzero p q hpq)

/-- Exact general-domain PBH closure for `sheetLE` at `n = 2`. -/
theorem sheetLE_pbh_n2 (lam : α) (v : Nat → Nat → α)
    (hdom : ∀ a b : α, a * b = 0 → a = 0 ∨ b = 0)
    (heig : ∀ p q, inTri 2 p q → triOp 2 (liftKernel φ.toFun (sheetLEKernel 2)) v p q = lam * v p q)
    (hblind : ∀ k, k < 2 → triP (φ.toFun (1 / 2 : Rat)) 2 v k = 0) :
    ∀ p q, inTri 2 p q → v p q = 0 := by
  intro p q hpq
  by_cases hz : v p q = 0
  · exact hz
  · exfalso
    obtain ⟨j, hj0, hj2, _⟩ := sheetLE_blind_eigenvalue_restriction φ 2 (by omega) lam v hdom heig hblind ⟨p, q, hpq, hz⟩
    omega

/-- Exact general-domain PBH closure for `sheetLE` at `n = 3`. -/
theorem sheetLE_pbh_n3 (lam : α) (v : Nat → Nat → α)
    (hdom : ∀ a b : α, a * b = 0 → a = 0 ∨ b = 0)
    (heig : ∀ p q, inTri 3 p q → triOp 3 (liftKernel φ.toFun (sheetLEKernel 3)) v p q = lam * v p q)
    (hblind : ∀ k, k < 3 → triP (φ.toFun (1 / 2 : Rat)) 3 v k = 0) :
    ∀ p q, inTri 3 p q → v p q = 0 := by
  intro p q hpq
  by_cases hz : v p q = 0
  · exact hz
  · exfalso
    obtain ⟨j, hj0, hj3, _⟩ := sheetLE_blind_eigenvalue_restriction φ 3 (by omega) lam v hdom heig hblind ⟨p, q, hpq, hz⟩
    omega

/-- Over `Rat`, any nonzero `triP`-blind eigenvector of `sheetLE n` satisfies `λ = -8(j+1)/(2j+1)` with `0 < j` and `2*j < n - 1`. -/
theorem sheetLE_blind_rat_eigenvalue_restriction (n : Nat) (hn : 2 ≤ n) (lam : Rat) (v : Nat → Nat → Rat)
    (heig : ∀ p q, inTri n p q → sheetLE n v p q = lam * v p q)
    (hblind : ∀ k, k < n → triP (1 / 2 : Rat) n v k = 0)
    (hnonzero : ∃ p q, inTri n p q ∧ v p q ≠ 0) :
    ∃ j, 0 < j ∧ 2 * j < n - 1 ∧ lam = - (((8 * (j + 1) : Nat) : Rat) / ((2 * j + 1 : Nat) : Rat)) := by
  have heig' : ∀ p q, inTri n p q →
      triOp n (liftKernel RatHom.id.toFun (sheetLEKernel n)) v p q = lam * v p q := by
    intro p q hpq
    rw [← heig p q hpq]
    have h := sheetLE_eq_triOp n (by omega) v p q hpq
    rw [h]
    apply triOp_congr; intro r s _; rfl
  have hdom : ∀ a b : Rat, a * b = 0 → a = 0 ∨ b = 0 := fun a b h => Rat.mul_eq_zero.mp h
  obtain ⟨j, hj0, hj2, hcand⟩ :=
    sheetLE_blind_eigenvalue_restriction RatHom.id n hn lam v hdom heig' hblind hnonzero
  refine ⟨j, hj0, hj2, ?_⟩
  have hd : ((2 * j + 1 : Nat) : Rat) ≠ 0 := by exact_mod_cast (by omega : 2 * j + 1 ≠ 0)
  dsimp [RatHom.id] at hcand
  have hdiv := Rat.div_mul_cancel hd (a := ((8 * (j + 1) : Nat) : Rat))
  grind

/-- Over `Rat`, `sheetLE 2` has full PBH observability against `triP`. -/
theorem sheetLE_pbh_rat_n2 (lam : Rat) (v : Nat → Nat → Rat)
    (heig : ∀ p q, inTri 2 p q → sheetLE 2 v p q = lam * v p q)
    (hblind : ∀ k, k < 2 → triP (1 / 2 : Rat) 2 v k = 0) :
    ∀ p q, inTri 2 p q → v p q = 0 := by
  intro p q hpq
  by_cases hz : v p q = 0
  · exact hz
  · exfalso
    obtain ⟨j, hj0, hj2, _⟩ := sheetLE_blind_rat_eigenvalue_restriction 2 (by omega) lam v heig hblind ⟨p, q, hpq, hz⟩
    omega

/-- Over `Rat`, `sheetLE 3` has full PBH observability against `triP`. -/
theorem sheetLE_pbh_rat_n3 (lam : Rat) (v : Nat → Nat → Rat)
    (heig : ∀ p q, inTri 3 p q → sheetLE 3 v p q = lam * v p q)
    (hblind : ∀ k, k < 3 → triP (1 / 2 : Rat) 3 v k = 0) :
    ∀ p q, inTri 3 p q → v p q = 0 := by
  intro p q hpq
  by_cases hz : v p q = 0
  · exact hz
  · exfalso
    obtain ⟨j, hj0, hj3, _⟩ := sheetLE_blind_rat_eigenvalue_restriction 3 (by omega) lam v heig hblind ⟨p, q, hpq, hz⟩
    omega

end SheetLEPBH

/-! ## 5. `sheetLIT` Triangular Spectral Restriction, Candidate Disjointness, and `Cone3D(2)` PBH -/

section SheetLITPBH

variable {α : Type} [Lean.Grind.CommRing α] (φ : RatHom α)

private theorem sumRangeG_split_first (a len : Nat) (hlen : 1 ≤ len) (f : Nat → α) :
    sumRangeG a len f = f a + sumRangeG (a + 1) (len - 1) f := by
  unfold sumRangeG
  rw [sumToG_split_at len 1 hlen]
  have h1 : sumToG 1 (fun i => f (a + i)) = f a := by
    rw [sumToG_split_last 1 (by omega), show 1 - 1 = 0 by omega,
        sumToG_zero 0 _ (fun _ h => by omega)]
    rw [Nat.add_zero]; grind
  have h2 : sumRangeG 1 (len - 1) (fun i => f (a + i)) =
      sumToG (len - 1) (fun i => f ((a + 1) + i)) := by
    unfold sumRangeG
    apply sumToG_congr; intro i _
    dsimp only; rw [show a + (1 + i) = a + 1 + i by omega]
  rw [h1, h2]

/-- Suffix vanishing on the triangle from column `m` rightward and `y p (m - 1)` for `m ≤ p`. -/
def SuffixZero (n : Nat) (y : Nat → Nat → α) (m : Nat) : Prop :=
  (∀ a b, m ≤ b → b ≤ a → a < n → y a b = 0) ∧
  (∀ p, m ≤ p → p < n → 0 < m → y p (m - 1) = 0)

/-- One backward-in-`q` elimination step from `SuffixZero n y (j + 2)` (`j + 1 < n`). -/
theorem sheetLIT_step_of_suffix_zero (n : Nat) (hn : 2 ≤ n) (lam : α) (v : Nat → Nat → α)
    (heig : ∀ p q, inTri n p q → triOp n (liftKernel φ.toFun (sheetLITKernel n)) v p q = lam * v p q)
    (hblind : ∀ k, k < n → triP (φ.toFun (1 / 2 : Rat)) n v k = 0)
    (j : Nat) (hj : j + 1 < n)
    (hsuf : SuffixZero n (fun a b => v a b * φ.toFun (1 / volIT n a b)) (j + 2)) :
    let y := fun a b => v a b * φ.toFun (1 / volIT n a b)
    (∀ p, j + 3 ≤ p → p < n → y p j = 0) ∧
    (j + 2 < n → φ.toFun ((2 * (j + 1) : Nat) : Rat) * y (j + 2) j =
      - φ.toFun ((2 * j + 3 : Nat) : Rat) * y (j + 1) (j + 1)) ∧
    (φ.toFun ((2 * (j + 1) : Nat) : Rat) * y (j + 1) j =
      (φ.toFun (1 / 2 : Rat) * φ.toFun ((2 * j + 3 : Nat) : Rat) * lam +
        φ.toFun ((2 * (j + 1) : Nat) : Rat) +
        (if j + 2 < n then φ.toFun ((2 * j + 3 : Nat) : Rat) else 0)) * y (j + 1) (j + 1)) ∧
    ((φ.toFun ((8 * (j + 1) : Nat) : Rat) + φ.toFun ((2 * j + 3 : Nat) : Rat) * lam) *
      y (j + 1) (j + 1) = 0) := by
  intro y
  have hn1 : 1 ≤ n := by omega
  have habove : ∀ p, j + 3 ≤ p → p < n → y p j = 0 := by
    intro p hp3 hpn
    have hpq : inTri n p (j + 1) := ⟨by omega, hpn⟩
    have h := sheetLIT_eigen_density_eq φ n hn1 lam v heig p (j + 1) hpq
    change (if p = j + 1 then φ.toFun (1 / 2 : Rat) else 1) * φ.toFun ((2 * (j + 1) + 1 : Nat) : Rat) * lam *
          y p (j + 1) =
        (if p + 1 < n then φ.toFun ((2 * (j + 1) + 1 : Nat) : Rat) * (y (p + 1) (j + 1) - y p (j + 1)) else 0) +
        (if j + 1 < p then φ.toFun ((2 * (j + 1) + 1 : Nat) : Rat) * (y (p - 1) (j + 1) - y p (j + 1)) else 0) +
        (if j + 1 + 1 ≤ p then φ.toFun ((2 * (j + 1 + 1) : Nat) : Rat) * (y p (j + 1 + 1) - y p (j + 1)) else 0) +
        (if 0 < j + 1 then φ.toFun ((2 * (j + 1) : Nat) : Rat) * (y p (j + 1 - 1) - y p (j + 1)) else 0) at h
    have hy0 : y p (j + 1) = 0 := hsuf.2 p (by omega) hpn (by omega)
    have hy_m : y (p - 1) (j + 1) = 0 := hsuf.2 (p - 1) (by omega) (by omega) (by omega)
    have hy_q : y p (j + 2) = 0 := hsuf.1 p (j + 2) (Nat.le_refl _) (by omega) hpn
    have hp_gt : j + 1 < p := by omega
    have hq_le : j + 1 + 1 ≤ p := by omega
    have hq0 : 0 < j + 1 := by omega
    have hsub : j + 1 - 1 = j := by omega
    have hadd : j + 1 + 1 = j + 2 := by omega
    have hsimp : φ.toFun ((2 * (j + 1) : Nat) : Rat) * y p j = 0 := by
      by_cases hp1 : p + 1 < n
      · have hy_p : y (p + 1) (j + 1) = 0 := hsuf.2 (p + 1) (by omega) hp1 (by omega)
        simp only [hp1, hp_gt, hq_le, hq0, hsub, hadd, ↓reduceIte, hy0, hy_p, hy_m, hy_q] at h
        grind
      · simp only [hp1, hp_gt, hq_le, hq0, hsub, hadd, ↓reduceIte, hy0, hy_m, hy_q] at h
        grind
    exact rat_div_cancel_nat φ (2 * (j + 1)) (by omega) _ hsimp
  have hp2 : j + 2 < n → φ.toFun ((2 * (j + 1) : Nat) : Rat) * y (j + 2) j =
      - φ.toFun ((2 * j + 3 : Nat) : Rat) * y (j + 1) (j + 1) := by
    intro hj2
    have hpq : inTri n (j + 2) (j + 1) := ⟨by omega, hj2⟩
    have h := sheetLIT_eigen_density_eq φ n hn1 lam v heig (j + 2) (j + 1) hpq
    change (if j + 2 = j + 1 then φ.toFun (1 / 2 : Rat) else 1) *
          φ.toFun ((2 * (j + 1) + 1 : Nat) : Rat) * lam * y (j + 2) (j + 1) =
        (if j + 2 + 1 < n then φ.toFun ((2 * (j + 1) + 1 : Nat) : Rat) *
          (y (j + 2 + 1) (j + 1) - y (j + 2) (j + 1)) else 0) +
        (if j + 1 < j + 2 then φ.toFun ((2 * (j + 1) + 1 : Nat) : Rat) *
          (y (j + 2 - 1) (j + 1) - y (j + 2) (j + 1)) else 0) +
        (if j + 1 + 1 ≤ j + 2 then φ.toFun ((2 * (j + 1 + 1) : Nat) : Rat) *
          (y (j + 2) (j + 1 + 1) - y (j + 2) (j + 1)) else 0) +
        (if 0 < j + 1 then φ.toFun ((2 * (j + 1) : Nat) : Rat) *
          (y (j + 2) (j + 1 - 1) - y (j + 2) (j + 1)) else 0) at h
    have hy0 : y (j + 2) (j + 1) = 0 := hsuf.2 (j + 2) (Nat.le_refl _) hj2 (by omega)
    have hy_q : y (j + 2) (j + 2) = 0 := hsuf.1 (j + 2) (j + 2) (Nat.le_refl _) (Nat.le_refl _) hj2
    have hm1 : j + 2 - 1 = j + 1 := by omega
    have hsub : j + 1 - 1 = j := by omega
    have hadd : j + 1 + 1 = j + 2 := by omega
    have h23 : 2 * (j + 1) + 1 = 2 * j + 3 := by omega
    have hgt : j + 1 < j + 2 := by omega
    have hle : j + 1 + 1 ≤ j + 2 := by omega
    have hq0 : 0 < j + 1 := by omega
    by_cases hp1 : j + 2 + 1 < n
    · have hy_p : y (j + 2 + 1) (j + 1) = 0 := hsuf.2 (j + 2 + 1) (by omega) hp1 (by omega)
      simp only [hp1, hgt, hle, hq0, hm1, hsub, hadd, h23, ↓reduceIte, hy0, hy_p, hy_q] at h
      grind
    · simp only [hp1, hgt, hle, hq0, hm1, hsub, hadd, h23, ↓reduceIte, hy0, hy_q] at h
      grind
  have hjj : φ.toFun ((2 * (j + 1) : Nat) : Rat) * y (j + 1) j =
      (φ.toFun (1 / 2 : Rat) * φ.toFun ((2 * j + 3 : Nat) : Rat) * lam +
        φ.toFun ((2 * (j + 1) : Nat) : Rat) +
        (if j + 2 < n then φ.toFun ((2 * j + 3 : Nat) : Rat) else 0)) * y (j + 1) (j + 1) := by
    have hpq : inTri n (j + 1) (j + 1) := ⟨Nat.le_refl _, hj⟩
    have h := sheetLIT_eigen_density_eq φ n hn1 lam v heig (j + 1) (j + 1) hpq
    change (if j + 1 = j + 1 then φ.toFun (1 / 2 : Rat) else 1) *
          φ.toFun ((2 * (j + 1) + 1 : Nat) : Rat) * lam * y (j + 1) (j + 1) =
        (if j + 1 + 1 < n then φ.toFun ((2 * (j + 1) + 1 : Nat) : Rat) *
          (y (j + 1 + 1) (j + 1) - y (j + 1) (j + 1)) else 0) +
        (if j + 1 < j + 1 then φ.toFun ((2 * (j + 1) + 1 : Nat) : Rat) *
          (y (j + 1 - 1) (j + 1) - y (j + 1) (j + 1)) else 0) +
        (if j + 1 + 1 ≤ j + 1 then φ.toFun ((2 * (j + 1 + 1) : Nat) : Rat) *
          (y (j + 1) (j + 1 + 1) - y (j + 1) (j + 1)) else 0) +
        (if 0 < j + 1 then φ.toFun ((2 * (j + 1) : Nat) : Rat) *
          (y (j + 1) (j + 1 - 1) - y (j + 1) (j + 1)) else 0) at h
    have hnlt : ¬ (j + 1 < j + 1) := by omega
    have hnle : ¬ (j + 1 + 1 ≤ j + 1) := by omega
    have hq0 : 0 < j + 1 := by omega
    have hsub : j + 1 - 1 = j := by omega
    have hadd : j + 1 + 1 = j + 2 := by omega
    have h23 : 2 * (j + 1) + 1 = 2 * j + 3 := by omega
    by_cases hj2 : j + 2 < n
    · have hy_p : y (j + 2) (j + 1) = 0 := hsuf.2 (j + 2) (Nat.le_refl _) hj2 (by omega)
      simp only [hj2, hnlt, hnle, hq0, hsub, hadd, h23, ↓reduceIte, hy_p] at h
      grind
    · simp only [hj2, hnlt, hnle, hq0, hsub, hadd, h23, ↓reduceIte] at h
      grind
  have hlam : (φ.toFun ((8 * (j + 1) : Nat) : Rat) + φ.toFun ((2 * j + 3 : Nat) : Rat) * lam) *
      y (j + 1) (j + 1) = 0 := by
    have hd := sheetLIT_blind_defect_density_zero φ n hn lam v heig hblind j hj
    change sumRangeG (j + 1) (n - (j + 1)) (fun p => y p j + y p (j + 1)) = 0 at hd
    have h8eq : φ.toFun ((2 * (j + 1) : Nat) : Rat) + φ.toFun ((2 * (j + 1) : Nat) : Rat) =
        φ.toFun (1 / 2 : Rat) * φ.toFun ((8 * (j + 1) : Nat) : Rat) := by
      rw [← φ.map_add, ← φ.map_mul]; congr 1
      have : ((8 * (j + 1) : Nat) : Rat) = 4 * ((2 * (j + 1) : Nat) : Rat) := by push_cast; grind
      rw [this]; grind
    have hhalf_eq : φ.toFun (1 / 2 : Rat) *
        ((φ.toFun ((8 * (j + 1) : Nat) : Rat) + φ.toFun ((2 * j + 3 : Nat) : Rat) * lam) *
          y (j + 1) (j + 1)) = 0 := by
      by_cases hj2 : j + 2 < n
      · rw [sumRangeG_split_first (j + 1) (n - (j + 1)) (by omega)] at hd
        rw [show j + 1 + 1 = j + 2 by omega, show n - (j + 1) - 1 = n - (j + 2) by omega] at hd
        rw [sumRangeG_split_first (j + 2) (n - (j + 2)) (by omega)] at hd
        rw [show j + 2 + 1 = j + 3 by omega] at hd
        have htail : sumRangeG (j + 3) (n - (j + 2) - 1) (fun p => y p j + y p (j + 1)) = 0 := by
          unfold sumRangeG
          apply sumToG_zero; intro i hi
          have hpn : j + 3 + i < n := by omega
          have hy1 : y (j + 3 + i) j = 0 := habove (j + 3 + i) (by omega) hpn
          have hy2 : y (j + 3 + i) (j + 1) = 0 := hsuf.2 (j + 3 + i) (by omega) hpn (by omega)
          dsimp only; rw [hy1, hy2]; grind
        have hy21 : y (j + 2) (j + 1) = 0 := hsuf.2 (j + 2) (Nat.le_refl _) hj2 (by omega)
        rw [htail, hy21] at hd
        have hmul : φ.toFun ((2 * (j + 1) : Nat) : Rat) *
            ((y (j + 1) j + y (j + 1) (j + 1)) + y (j + 2) j) = 0 := by
          have hex : y (j + 1) j + y (j + 1) (j + 1) + (y (j + 2) j + 0 + 0) =
              y (j + 1) j + y (j + 1) (j + 1) + y (j + 2) j := by grind
          rw [← hex, hd]; grind
        have hjj2 := hjj
        simp only [hj2, ↓reduceIte] at hjj2
        have hp2' := hp2 hj2
        have hexp : φ.toFun ((2 * (j + 1) : Nat) : Rat) *
            ((y (j + 1) j + y (j + 1) (j + 1)) + y (j + 2) j) =
            φ.toFun ((2 * (j + 1) : Nat) : Rat) * y (j + 1) j +
            φ.toFun ((2 * (j + 1) : Nat) : Rat) * y (j + 1) (j + 1) +
            φ.toFun ((2 * (j + 1) : Nat) : Rat) * y (j + 2) j := by grind
        rw [hexp, hjj2, hp2'] at hmul
        have hcomb : φ.toFun (1 / 2 : Rat) * φ.toFun ((8 * (j + 1) : Nat) : Rat) =
            φ.toFun ((2 * (j + 1) : Nat) : Rat) + φ.toFun ((2 * (j + 1) : Nat) : Rat) := h8eq.symm
        have : φ.toFun (1 / 2 : Rat) *
            ((φ.toFun ((8 * (j + 1) : Nat) : Rat) + φ.toFun ((2 * j + 3 : Nat) : Rat) * lam) *
              y (j + 1) (j + 1)) =
            ((φ.toFun (1 / 2 : Rat) * φ.toFun ((8 * (j + 1) : Nat) : Rat)) +
              φ.toFun (1 / 2 : Rat) * φ.toFun ((2 * j + 3 : Nat) : Rat) * lam) * y (j + 1) (j + 1) := by grind
        rw [this, hcomb]
        grind
      · have hlen1 : n - (j + 1) = 1 := by omega
        rw [hlen1] at hd
        rw [sumRangeG_split_first (j + 1) 1 (by omega)] at hd
        rw [show 1 - 1 = 0 by omega, show sumRangeG (j + 1 + 1) 0 (fun p => y p j + y p (j + 1)) = 0 from
          sumRangeG_zero _ 0 _ (fun _ hlo hhi => by omega)] at hd
        have hmul : φ.toFun ((2 * (j + 1) : Nat) : Rat) * (y (j + 1) j + y (j + 1) (j + 1)) = 0 := by
          have : y (j + 1) j + y (j + 1) (j + 1) = 0 := by grind
          rw [this]; grind
        have hjj2 := hjj
        simp only [hj2, ↓reduceIte] at hjj2
        have hexp : φ.toFun ((2 * (j + 1) : Nat) : Rat) * (y (j + 1) j + y (j + 1) (j + 1)) =
            φ.toFun ((2 * (j + 1) : Nat) : Rat) * y (j + 1) j +
            φ.toFun ((2 * (j + 1) : Nat) : Rat) * y (j + 1) (j + 1) := by grind
        rw [hexp, hjj2] at hmul
        have hcomb : φ.toFun (1 / 2 : Rat) * φ.toFun ((8 * (j + 1) : Nat) : Rat) =
            φ.toFun ((2 * (j + 1) : Nat) : Rat) + φ.toFun ((2 * (j + 1) : Nat) : Rat) := h8eq.symm
        have : φ.toFun (1 / 2 : Rat) *
            ((φ.toFun ((8 * (j + 1) : Nat) : Rat) + φ.toFun ((2 * j + 3 : Nat) : Rat) * lam) *
              y (j + 1) (j + 1)) =
            ((φ.toFun (1 / 2 : Rat) * φ.toFun ((8 * (j + 1) : Nat) : Rat)) +
              φ.toFun (1 / 2 : Rat) * φ.toFun ((2 * j + 3 : Nat) : Rat) * lam) * y (j + 1) (j + 1) := by grind
        rw [this, hcomb]
        grind
    have hhalf_ne : (1 / 2 : Rat) ≠ 0 := by
      intro h; have : (2 : Rat) * (1 / 2 : Rat) = 0 := by rw [h]; grind
      grind
    exact φ.reg_of_ne_zero (1 / 2 : Rat) hhalf_ne _ hhalf_eq
  exact ⟨habove, hp2, hjj, hlam⟩

/-- If `SuffixZero n y (j + 2)` and `y (j + 1) (j + 1) = 0`, then `SuffixZero n y (j + 1)`. -/
theorem sheetLIT_suffix_zero_pred (n : Nat) (hn : 1 ≤ n) (lam : α) (v : Nat → Nat → α)
    (heig : ∀ p q, inTri n p q → triOp n (liftKernel φ.toFun (sheetLITKernel n)) v p q = lam * v p q)
    (j : Nat) (hj : j + 1 < n)
    (hsuf : SuffixZero n (fun a b => v a b * φ.toFun (1 / volIT n a b)) (j + 2))
    (hjj : v (j + 1) (j + 1) * φ.toFun (1 / volIT n (j + 1) (j + 1)) = 0) :
    SuffixZero n (fun a b => v a b * φ.toFun (1 / volIT n a b)) (j + 1) := by
  let y := fun a b => v a b * φ.toFun (1 / volIT n a b)
  have h1 : ∀ a b, j + 1 ≤ b → b ≤ a → a < n → y a b = 0 := by
    intro a b hb hba han
    by_cases hb2 : j + 2 ≤ b
    · exact hsuf.1 a b hb2 hba han
    · have hbeq : b = j + 1 := by omega
      subst hbeq
      by_cases haeq : a = j + 1
      · subst haeq; exact hjj
      · exact hsuf.2 a (by omega) han (by omega)
  have h2 : ∀ p, j + 1 ≤ p → p < n → 0 < j + 1 → y p j = 0 := by
    intro p hp hpn _
    have hpq : inTri n p (j + 1) := ⟨hp, hpn⟩
    have h := sheetLIT_eigen_density_eq φ n hn lam v heig p (j + 1) hpq
    change (if p = j + 1 then φ.toFun (1 / 2 : Rat) else 1) *
          φ.toFun ((2 * (j + 1) + 1 : Nat) : Rat) * lam * y p (j + 1) =
        (if p + 1 < n then φ.toFun ((2 * (j + 1) + 1 : Nat) : Rat) * (y (p + 1) (j + 1) - y p (j + 1)) else 0) +
        (if j + 1 < p then φ.toFun ((2 * (j + 1) + 1 : Nat) : Rat) * (y (p - 1) (j + 1) - y p (j + 1)) else 0) +
        (if j + 1 + 1 ≤ p then φ.toFun ((2 * (j + 1 + 1) : Nat) : Rat) * (y p (j + 1 + 1) - y p (j + 1)) else 0) +
        (if 0 < j + 1 then φ.toFun ((2 * (j + 1) : Nat) : Rat) * (y p (j + 1 - 1) - y p (j + 1)) else 0) at h
    have hy0 : y p (j + 1) = 0 := h1 p (j + 1) (Nat.le_refl _) hp hpn
    have hq0 : 0 < j + 1 := by omega
    have hsub : j + 1 - 1 = j := by omega
    have hadd : j + 1 + 1 = j + 2 := by omega
    have ht1 : (if p + 1 < n then φ.toFun ((2 * (j + 1) + 1 : Nat) : Rat) *
        (y (p + 1) (j + 1) - y p (j + 1)) else 0) = 0 := by
      by_cases hp1 : p + 1 < n
      · have hy_p : y (p + 1) (j + 1) = 0 := h1 (p + 1) (j + 1) (Nat.le_refl _) (by omega) hp1
        simp only [hp1, ↓reduceIte, hy_p, hy0]; grind
      · simp only [hp1, ↓reduceIte]
    have ht2 : (if j + 1 < p then φ.toFun ((2 * (j + 1) + 1 : Nat) : Rat) *
        (y (p - 1) (j + 1) - y p (j + 1)) else 0) = 0 := by
      by_cases hgt : j + 1 < p
      · have hy_m : y (p - 1) (j + 1) = 0 := h1 (p - 1) (j + 1) (Nat.le_refl _) (by omega) (by omega)
        simp only [hgt, ↓reduceIte, hy_m, hy0]; grind
      · simp only [hgt, ↓reduceIte]
    have ht3 : (if j + 1 + 1 ≤ p then φ.toFun ((2 * (j + 1 + 1) : Nat) : Rat) *
        (y p (j + 1 + 1) - y p (j + 1)) else 0) = 0 := by
      by_cases hle : j + 1 + 1 ≤ p
      · have hy_q : y p (j + 2) = 0 := hsuf.1 p (j + 2) (Nat.le_refl _) (by omega) hpn
        simp only [hle, hadd, ↓reduceIte, hy_q, hy0]; grind
      · simp only [hle, ↓reduceIte]
    rw [ht1, ht2, ht3] at h
    simp only [hq0, hsub, ↓reduceIte, hy0] at h
    have hmul : φ.toFun ((2 * (j + 1) : Nat) : Rat) * y p j = 0 := by grind
    exact rat_div_cancel_nat φ (2 * (j + 1)) (by omega) _ hmul
  exact ⟨h1, h2⟩

/-- Terminal `SuffixZero n y 1` + `triP 0 = 0` forces `v = 0` everywhere on `T_n`. -/
theorem sheetLIT_zero_of_suffix_zero_one (n : Nat) (hn : 1 ≤ n) (v : Nat → Nat → α)
    (hblind : ∀ k, k < n → triP (φ.toFun (1 / 2 : Rat)) n v k = 0)
    (hsuf : SuffixZero n (fun a b => v a b * φ.toFun (1 / volIT n a b)) 1) :
    ∀ p q, inTri n p q → v p q = 0 := by
  let y := fun a b => v a b * φ.toFun (1 / volIT n a b)
  have hy_all : ∀ a b, inTri n a b → ¬ (a = 0 ∧ b = 0) → y a b = 0 := by
    intro a b hab hne
    by_cases hb1 : 1 ≤ b
    · exact hsuf.1 a b hb1 hab.1 hab.2
    · have hb0 : b = 0 := by omega
      subst hb0
      exact hsuf.2 a (by omega) hab.2 (by omega)
  have hv_all : ∀ a b, inTri n a b → ¬ (a = 0 ∧ b = 0) → v a b = 0 := by
    intro a b hab hne
    have hne_v : volIT n a b ≠ 0 := by have := volIT_pos n a b hn; grind
    have hc := φ.mul_inv_cancel (volIT n a b) hne_v
    have hv_eq : v a b = φ.toFun (volIT n a b) * y a b := by
      change v a b = φ.toFun (volIT n a b) * (v a b * φ.toFun (1 / volIT n a b))
      have : φ.toFun (volIT n a b) * (v a b * φ.toFun (1 / volIT n a b)) =
          (φ.toFun (volIT n a b) * φ.toFun (1 / volIT n a b)) * v a b := by grind
      rw [this, hc]; grind
    rw [hv_eq, hy_all a b hab hne]; grind
  have hb0 := hblind 0 (by omega)
  unfold triP at hb0
  simp only [show 0 < n by omega, ↓reduceIte] at hb0
  have hsingle : sumTri n (fun p q => ((if p = 0 then (1 : α) else 0) + (if q = 0 then 1 else 0)) * v p q) =
      (2 : α) * v 0 0 := by
    rw [sumTri_single n 0 0 _ (by omega) (Nat.le_refl 0)]
    · simp; grind
    · intro p q hpq hne
      rw [hv_all p q hpq hne]; grind
  rw [hsingle] at hb0
  have h2_eq : φ.toFun (1 / 2 : Rat) * (2 : α) = (1 : α) := by
    have h2a : (2 : α) = φ.toFun (2 : Rat) := by
      rw [show (2 : Rat) = 1 + 1 by grind, φ.map_add, φ.map_one]; grind
    rw [h2a, ← φ.map_mul, show (1 / 2 : Rat) * (2 : Rat) = 1 by grind, φ.map_one]
  have hv00 : v 0 0 = 0 := by
    have h1 : (φ.toFun (1 / 2 : Rat) * (2 : α)) * v 0 0 = 0 := by grind
    rw [h2_eq] at h1; grind
  intro p q hpq
  by_cases h00 : p = 0 ∧ q = 0
  · rw [h00.1, h00.2]; exact hv00
  · exact hv_all p q hpq h00

private theorem sheetLIT_lower_row_zero_step (n : Nat) (hn1 : 1 ≤ n) (lam : α) (v : Nat → Nat → α)
    (heig : ∀ p q, inTri n p q → triOp n (liftKernel φ.toFun (sheetLITKernel n)) v p q = lam * v p q)
    (j d : Nat) (hd : 2 * j + 2 < n) (hdle : d + 1 ≤ j + 1)
    (ih_zero : ∀ a b, j + 1 - d ≤ b → b ≤ a → a < n → 2 * j + 2 < a + b →
      v a b * φ.toFun (1 / volIT n a b) = 0)
    (p : Nat) (hp_lt : p < n) (hsum : 2 * j + 2 < p + (j - d)) :
    v p (j - d) * φ.toFun (1 / volIT n p (j - d)) = 0 := by
  let y := fun a b => v a b * φ.toFun (1 / volIT n a b)
  let q' := j - d
  have hqp1_lt_p : q' + 1 < p := by omega
  have hq'_eq : q' + 1 = j + 1 - d := by omega
  have hpq_in : inTri n p (q' + 1) := ⟨by omega, hp_lt⟩
  have he := sheetLIT_eigen_density_eq φ n hn1 lam v heig p (q' + 1) hpq_in
  change (if p = q' + 1 then φ.toFun (1 / 2 : Rat) else 1) *
        φ.toFun ((2 * (q' + 1) + 1 : Nat) : Rat) * lam * y p (q' + 1) =
      (if p + 1 < n then φ.toFun ((2 * (q' + 1) + 1 : Nat) : Rat) * (y (p + 1) (q' + 1) - y p (q' + 1)) else 0) +
      (if q' + 1 < p then φ.toFun ((2 * (q' + 1) + 1 : Nat) : Rat) * (y (p - 1) (q' + 1) - y p (q' + 1)) else 0) +
      (if q' + 1 + 1 ≤ p then φ.toFun ((2 * (q' + 1 + 1) : Nat) : Rat) * (y p (q' + 1 + 1) - y p (q' + 1)) else 0) +
      (if 0 < q' + 1 then φ.toFun ((2 * (q' + 1) : Nat) : Rat) * (y p (q' + 1 - 1) - y p (q' + 1)) else 0) at he
  have hy0 : y p (q' + 1) = 0 := ih_zero p (q' + 1) (by omega) (by omega) hp_lt (by omega)
  have hym : y (p - 1) (q' + 1) = 0 := ih_zero (p - 1) (q' + 1) (by omega) (by omega) (by omega) (by omega)
  have ht1 : (if p + 1 < n then φ.toFun ((2 * (q' + 1) + 1 : Nat) : Rat) *
      (y (p + 1) (q' + 1) - y p (q' + 1)) else 0) = 0 := by
    by_cases hp1 : p + 1 < n
    · have hyp : y (p + 1) (q' + 1) = 0 := ih_zero (p + 1) (q' + 1) (by omega) (by omega) hp1 (by omega)
      simp only [hp1, ↓reduceIte, hyp, hy0]; grind
    · simp only [hp1, ↓reduceIte]
  have ht3 : (if q' + 1 + 1 ≤ p then φ.toFun ((2 * (q' + 1 + 1) : Nat) : Rat) *
      (y p (q' + 1 + 1) - y p (q' + 1)) else 0) = 0 := by
    by_cases hle : q' + 1 + 1 ≤ p
    · have hyq : y p (q' + 1 + 1) = 0 := ih_zero p (q' + 1 + 1) (by omega) hle hp_lt (by omega)
      simp only [hle, ↓reduceIte, hyq, hy0]; grind
    · simp only [hle, ↓reduceIte]
  have hq0 : 0 < q' + 1 := by omega
  have hsub : q' + 1 - 1 = q' := by omega
  rw [ht1, ht3] at he
  simp only [hqp1_lt_p, hq0, hsub, ↓reduceIte, hy0, hym] at he
  have hmul : φ.toFun ((2 * (q' + 1) : Nat) : Rat) * y p q' = 0 := by grind
  exact rat_div_cancel_nat φ (2 * (q' + 1)) (by omega) _ hmul

private theorem sheetLIT_lower_diag_step (n : Nat) (hn1 : 1 ≤ n) (lam : α) (v : Nat → Nat → α)
    (heig : ∀ p q, inTri n p q → triOp n (liftKernel φ.toFun (sheetLITKernel n)) v p q = lam * v p q)
    (j d : Nat) (hd : 2 * j + 2 < n) (hdle : d + 1 ≤ j + 1)
    (ih_zero : ∀ a b, j + 1 - d ≤ b → b ≤ a → a < n → 2 * j + 2 < a + b →
      v a b * φ.toFun (1 / volIT n a b) = 0) :
    let y := fun a b => v a b * φ.toFun (1 / volIT n a b)
    φ.toFun ((2 * (j + 1 - d) : Nat) : Rat) * y (j + 2 + d) (j - d) =
      - φ.toFun ((2 * (j + 1 - d) + 1 : Nat) : Rat) * y (j + 1 + d) (j + 1 - d) := by
  intro y
  let q' := j - d
  have hqp1 : q' + 1 = j + 1 - d := by omega
  have hp_lt : j + 2 + d < n := by omega
  have hq_lt : q' + 1 < j + 2 + d := by omega
  have hpq_in : inTri n (j + 2 + d) (q' + 1) := ⟨by omega, hp_lt⟩
  have he := sheetLIT_eigen_density_eq φ n hn1 lam v heig (j + 2 + d) (q' + 1) hpq_in
  change (if j + 2 + d = q' + 1 then φ.toFun (1 / 2 : Rat) else 1) *
        φ.toFun ((2 * (q' + 1) + 1 : Nat) : Rat) * lam * y (j + 2 + d) (q' + 1) =
      (if j + 2 + d + 1 < n then φ.toFun ((2 * (q' + 1) + 1 : Nat) : Rat) *
        (y (j + 2 + d + 1) (q' + 1) - y (j + 2 + d) (q' + 1)) else 0) +
      (if q' + 1 < j + 2 + d then φ.toFun ((2 * (q' + 1) + 1 : Nat) : Rat) *
        (y (j + 2 + d - 1) (q' + 1) - y (j + 2 + d) (q' + 1)) else 0) +
      (if q' + 1 + 1 ≤ j + 2 + d then φ.toFun ((2 * (q' + 1 + 1) : Nat) : Rat) *
        (y (j + 2 + d) (q' + 1 + 1) - y (j + 2 + d) (q' + 1)) else 0) +
      (if 0 < q' + 1 then φ.toFun ((2 * (q' + 1) : Nat) : Rat) *
        (y (j + 2 + d) (q' + 1 - 1) - y (j + 2 + d) (q' + 1)) else 0) at he
  have hy0 : y (j + 2 + d) (q' + 1) = 0 := ih_zero (j + 2 + d) (q' + 1) (by omega) (by omega) hp_lt (by omega)
  have ht1 : (if j + 2 + d + 1 < n then φ.toFun ((2 * (q' + 1) + 1 : Nat) : Rat) *
      (y (j + 2 + d + 1) (q' + 1) - y (j + 2 + d) (q' + 1)) else 0) = 0 := by
    by_cases hp1 : j + 2 + d + 1 < n
    · have hyp : y (j + 2 + d + 1) (q' + 1) = 0 :=
        ih_zero (j + 2 + d + 1) (q' + 1) (by omega) (by omega) hp1 (by omega)
      simp only [hp1, ↓reduceIte, hyp, hy0]; grind
    · simp only [hp1, ↓reduceIte]
  have ht3 : (if q' + 1 + 1 ≤ j + 2 + d then φ.toFun ((2 * (q' + 1 + 1) : Nat) : Rat) *
      (y (j + 2 + d) (q' + 1 + 1) - y (j + 2 + d) (q' + 1)) else 0) = 0 := by
    by_cases hle : q' + 1 + 1 ≤ j + 2 + d
    · have hyq : y (j + 2 + d) (q' + 1 + 1) = 0 :=
        ih_zero (j + 2 + d) (q' + 1 + 1) (by omega) hle hp_lt (by omega)
      simp only [hle, ↓reduceIte, hyq, hy0]; grind
    · simp only [hle, ↓reduceIte]
  have hq0 : 0 < q' + 1 := by omega
  have hsub : q' + 1 - 1 = q' := by omega
  have hm1 : j + 2 + d - 1 = j + 1 + d := by omega
  rw [ht1, ht3] at he
  simp only [hq_lt, hq0, hsub, hm1, ↓reduceIte, hy0] at he
  rw [← hqp1]; grind

/-- Exclusion of `2 * j + 2 < n` (`j < (n - 2)/2`) via anti-diagonal propagation to `triP (2*j + 2) = 0`. -/
theorem sheetLIT_blind_lower_j_eq_zero (n : Nat) (hn : 2 ≤ n) (lam : α) (v : Nat → Nat → α)
    (heig : ∀ p q, inTri n p q → triOp n (liftKernel φ.toFun (sheetLITKernel n)) v p q = lam * v p q)
    (hblind : ∀ k, k < n → triP (φ.toFun (1 / 2 : Rat)) n v k = 0)
    (j : Nat) (hj_low : 2 * j + 2 < n)
    (hsuf : SuffixZero n (fun a b => v a b * φ.toFun (1 / volIT n a b)) (j + 2)) :
    v (j + 1) (j + 1) * φ.toFun (1 / volIT n (j + 1) (j + 1)) = 0 := by
  let y := fun a b => v a b * φ.toFun (1 / volIT n a b)
  let c : Nat → Rat := fun d => Nat.rec (1 : Rat)
    (fun k prev => - (((2 * (j + 1 - k) + 1 : Nat) : Rat) / ((2 * (j + 1 - k) : Nat) : Rat)) * prev) d
  have hc_ne : ∀ d, d ≤ j + 1 → c d ≠ 0 := by
    intro d hd
    induction d with
    | zero => dsimp only [c]; intro h; change (1 : Rat) = 0 at h; grind
    | succ k ih =>
      dsimp only [c]
      have hpos : 0 < j + 1 - k := by omega
      have hden : ((2 * (j + 1 - k) : Nat) : Rat) ≠ 0 := by exact_mod_cast (by omega : 2 * (j + 1 - k) ≠ 0)
      have hnum : ((2 * (j + 1 - k) + 1 : Nat) : Rat) ≠ 0 := by exact_mod_cast (by omega : 2 * (j + 1 - k) + 1 ≠ 0)
      have hdiv_ne : ((2 * (j + 1 - k) + 1 : Nat) : Rat) / ((2 * (j + 1 - k) : Nat) : Rat) ≠ 0 := by
        intro h; have hc := Rat.div_mul_cancel hden (a := ((2 * (j + 1 - k) + 1 : Nat) : Rat)); rw [h] at hc; grind
      intro h
      rcases Rat.mul_eq_zero.mp h with h1 | h2
      · apply hdiv_ne; grind
      · exact ih (by omega) h2
  have hn1 : 1 ≤ n := by omega
  have hanti : ∀ d, d ≤ j + 1 →
      (∀ a b, j + 1 - d ≤ b → b ≤ a → a < n → 2 * j + 2 < a + b → y a b = 0) ∧
      y (j + 1 + d) (j + 1 - d) = φ.toFun (c d) * y (j + 1) (j + 1) := by
    intro d hd
    induction d with
    | zero =>
      refine ⟨?_, ?_⟩
      · intro a b hb hba han hsum
        by_cases hb2 : j + 2 ≤ b
        · exact hsuf.1 a b hb2 hba han
        · have hbeq : b = j + 1 := by omega
          rw [hbeq] at hsum ⊢
          exact hsuf.2 a (by omega) han (by omega)
      · rw [Nat.add_zero, Nat.sub_zero]
        have hc0 : c 0 = 1 := rfl
        rw [hc0, φ.map_one]; grind
    | succ d ih =>
      obtain ⟨ih_zero, ih_diag⟩ := ih (by omega)
      refine ⟨?_, ?_⟩
      · intro a b hb hba han hsum
        by_cases hb_old : j + 1 - d ≤ b
        · exact ih_zero a b hb_old hba han hsum
        · have hbeq : b = j - d := by omega
          rw [hbeq] at hsum ⊢
          exact sheetLIT_lower_row_zero_step φ n hn1 lam v heig j d hj_low hd ih_zero a han hsum
      · have hstep := sheetLIT_lower_diag_step φ n hn1 lam v heig j d hj_low hd ih_zero
        have hc_step : φ.toFun ((2 * (j + 1 - d) : Nat) : Rat) * y (j + 2 + d) (j - d) =
            φ.toFun ((2 * (j + 1 - d) : Nat) : Rat) * (φ.toFun (c (d + 1)) * y (j + 1) (j + 1)) := by
          have hc_def : c (d + 1) =
              - (((2 * (j + 1 - d) + 1 : Nat) : Rat) / ((2 * (j + 1 - d) : Nat) : Rat)) * c d := rfl
          have hden : ((2 * (j + 1 - d) : Nat) : Rat) ≠ 0 := by exact_mod_cast (by omega : 2 * (j + 1 - d) ≠ 0)
          have hdiv := Rat.div_mul_cancel hden (a := ((2 * (j + 1 - d) + 1 : Nat) : Rat))
          have hrat : ((2 * (j + 1 - d) : Nat) : Rat) * c (d + 1) =
              - ((2 * (j + 1 - d) + 1 : Nat) : Rat) * c d := by
            rw [hc_def]; grind
          have hcoeff : φ.toFun ((2 * (j + 1 - d) : Nat) : Rat) * φ.toFun (c (d + 1)) =
              - φ.toFun ((2 * (j + 1 - d) + 1 : Nat) : Rat) * φ.toFun (c d) := by
            rw [← φ.map_mul, hrat, show (- ((2 * (j + 1 - d) + 1 : Nat) : Rat)) * c d =
                - (((2 * (j + 1 - d) + 1 : Nat) : Rat) * c d) by grind, φ.map_neg, φ.map_mul]; grind
          change φ.toFun ((2 * (j + 1 - d) : Nat) : Rat) * y (j + 2 + d) (j - d) =
              - φ.toFun ((2 * (j + 1 - d) + 1 : Nat) : Rat) * y (j + 1 + d) (j + 1 - d) at hstep
          rw [hstep, ih_diag]
          have : φ.toFun ((2 * (j + 1 - d) : Nat) : Rat) * (φ.toFun (c (d + 1)) * y (j + 1) (j + 1)) =
              (φ.toFun ((2 * (j + 1 - d) : Nat) : Rat) * φ.toFun (c (d + 1))) * y (j + 1) (j + 1) := by grind
          rw [this, hcoeff]; grind
        have hmul_c : φ.toFun ((2 * (j + 1 - d) : Nat) : Rat) *
            (y (j + 2 + d) (j - d) - φ.toFun (c (d + 1)) * y (j + 1) (j + 1)) = 0 := by grind
        have hz := rat_div_cancel_nat φ (2 * (j + 1 - d)) (by omega) _ hmul_c
        rw [show j + 1 + (d + 1) = j + 2 + d by omega, show j + 1 - (d + 1) = j - d by omega]; grind
  obtain ⟨hzero_all, hdiag_end⟩ := hanti (j + 1) (Nat.le_refl _)
  rw [Nat.sub_self] at hzero_all
  rw [Nat.sub_self, show j + 1 + (j + 1) = 2 * j + 2 by omega] at hdiag_end
  have hk_lt : 2 * j + 2 < n := hj_low
  have hv_all : ∀ p q, inTri n p q → ¬ (p = 2 * j + 2 ∧ q = 0) → (p = 2 * j + 2 ∨ q = 2 * j + 2) → v p q = 0 := by
    intro p q hpq hne hcor
    unfold inTri at hpq
    have hy_zero : y p q = 0 := hzero_all p q (Nat.zero_le q) hpq.1 hpq.2 (by rcases hcor with rfl | rfl <;> omega)
    have hne_v : volIT n p q ≠ 0 := by have := volIT_pos n p q hn1; grind
    have hc := φ.mul_inv_cancel (volIT n p q) hne_v
    have hv_eq : v p q = φ.toFun (volIT n p q) * y p q := by
      change v p q = φ.toFun (volIT n p q) * (v p q * φ.toFun (1 / volIT n p q))
      have : φ.toFun (volIT n p q) * (v p q * φ.toFun (1 / volIT n p q)) =
          (φ.toFun (volIT n p q) * φ.toFun (1 / volIT n p q)) * v p q := by grind
      rw [this, hc]; grind
    rw [hv_eq, hy_zero]; grind
  have hbk := hblind (2 * j + 2) hk_lt
  unfold triP at hbk
  simp only [hk_lt, ↓reduceIte] at hbk
  have hsingle : sumTri n (fun p q => ((if p = 2 * j + 2 then (1 : α) else 0) +
        (if q = 2 * j + 2 then 1 else 0)) * v p q) = v (2 * j + 2) 0 := by
    rw [sumTri_single n (2 * j + 2) 0 _ hk_lt (Nat.zero_le _)]
    · have hne0 : ¬ (0 = 2 * j + 2) := by omega
      simp [hne0]; grind
    · intro p q hpq hne
      by_cases h1 : p = 2 * j + 2
      · rw [hv_all p q hpq hne (Or.inl h1)]; grind
      · by_cases h2 : q = 2 * j + 2
        · rw [hv_all p q hpq hne (Or.inr h2)]; grind
        · simp [h1, h2]; grind
  rw [hsingle] at hbk
  have hv_last : v (2 * j + 2) 0 = φ.toFun (volIT n (2 * j + 2) 0 * c (j + 1)) * y (j + 1) (j + 1) := by
    have hne_v : volIT n (2 * j + 2) 0 ≠ 0 := by have := volIT_pos n (2 * j + 2) 0 hn1; grind
    have hc := φ.mul_inv_cancel (volIT n (2 * j + 2) 0) hne_v
    have hv_eq : v (2 * j + 2) 0 = φ.toFun (volIT n (2 * j + 2) 0) * y (2 * j + 2) 0 := by
      change v (2 * j + 2) 0 = φ.toFun (volIT n (2 * j + 2) 0) * (v (2 * j + 2) 0 * φ.toFun (1 / volIT n (2 * j + 2) 0))
      have : φ.toFun (volIT n (2 * j + 2) 0) * (v (2 * j + 2) 0 * φ.toFun (1 / volIT n (2 * j + 2) 0)) =
          (φ.toFun (volIT n (2 * j + 2) 0) * φ.toFun (1 / volIT n (2 * j + 2) 0)) * v (2 * j + 2) 0 := by grind
      rw [this, hc]; grind
    have hassoc : φ.toFun (volIT n (2 * j + 2) 0) * (φ.toFun (c (j + 1)) * y (j + 1) (j + 1)) =
        (φ.toFun (volIT n (2 * j + 2) 0) * φ.toFun (c (j + 1))) * y (j + 1) (j + 1) := by grind
    rw [hv_eq, hdiag_end, hassoc, ← φ.map_mul]
  rw [hv_last] at hbk
  have hprod_ne : (1 / 2 : Rat) * (volIT n (2 * j + 2) 0 * c (j + 1)) ≠ 0 := by
    have hhalf_ne : (1 / 2 : Rat) ≠ 0 := by
      intro h; have : (2 : Rat) * (1 / 2 : Rat) = 0 := by rw [h]; grind
      grind
    intro h
    rcases Rat.mul_eq_zero.mp h with h1 | h2
    · exact hhalf_ne h1
    · rcases Rat.mul_eq_zero.mp h2 with h21 | h22
      · have := volIT_pos n (2 * j + 2) 0 hn1; grind
      · exact hc_ne (j + 1) (Nat.le_refl _) h22
  have hbk' : φ.toFun ((1 / 2 : Rat) * (volIT n (2 * j + 2) 0 * c (j + 1))) * y (j + 1) (j + 1) = 0 := by
    rw [φ.map_mul]; grind
  exact φ.reg_of_ne_zero _ hprod_ne _ hbk'

/-- Over any integral domain `α` receiving `RatHom α`, any nonzero blind eigenvector of `sheetLIT n`
can only occur at `λ = -8(j+1)/(2j+3)` with `j + 1 < n` and `n ≤ 2*j + 2` (`λ ∈ (-4, -8/3]`). -/
theorem sheetLIT_blind_eigenvalue_restriction (n : Nat) (hn : 2 ≤ n) (lam : α) (v : Nat → Nat → α)
    (hdom : ∀ a b : α, a * b = 0 → a = 0 ∨ b = 0)
    (heig : ∀ p q, inTri n p q → triOp n (liftKernel φ.toFun (sheetLITKernel n)) v p q = lam * v p q)
    (hblind : ∀ k, k < n → triP (φ.toFun (1 / 2 : Rat)) n v k = 0)
    (hnonzero : ∃ p q, inTri n p q ∧ v p q ≠ 0) :
    ∃ j, j + 1 < n ∧ n ≤ 2 * j + 2 ∧
      φ.toFun ((8 * (j + 1) : Nat) : Rat) + φ.toFun ((2 * j + 3 : Nat) : Rat) * lam = 0 := by
  by_cases hex : ∃ j, j + 1 < n ∧ n ≤ 2 * j + 2 ∧
      φ.toFun ((8 * (j + 1) : Nat) : Rat) + φ.toFun ((2 * j + 3 : Nat) : Rat) * lam = 0
  · exact hex
  · exfalso
    let y := fun a b => v a b * φ.toFun (1 / volIT n a b)
    have hsuf_down : ∀ d, d ≤ n - 1 → SuffixZero n y (n - d) := by
      intro d hd
      induction d with
      | zero =>
        rw [Nat.sub_zero]
        exact ⟨fun _ _ hb hba ha => by omega, fun _ hp hpn _ => by omega⟩
      | succ d ih =>
        have ih_s := ih (by omega)
        let j := n - (d + 1) - 1
        have hj_lt : j + 1 < n := by omega
        have hj_eq : n - d = j + 2 := by omega
        have hj_eq1 : n - (d + 1) = j + 1 := by omega
        rw [hj_eq] at ih_s
        have hstep := sheetLIT_step_of_suffix_zero φ n hn lam v heig hblind j hj_lt ih_s
        have hyjj : y (j + 1) (j + 1) = 0 := by
          by_cases hlow : 2 * j + 2 < n
          · exact sheetLIT_blind_lower_j_eq_zero φ n hn lam v heig hblind j hlow ih_s
          · rcases hdom _ _ hstep.2.2.2 with h0 | h0
            · exfalso; exact hex ⟨j, hj_lt, by omega, h0⟩
            · exact h0
        rw [hj_eq1]
        exact sheetLIT_suffix_zero_pred φ n (by omega) lam v heig j hj_lt ih_s hyjj
    have hsuf1 := hsuf_down (n - 1) (Nat.le_refl _)
    rw [show n - (n - 1) = 1 by omega] at hsuf1
    have hzero := sheetLIT_zero_of_suffix_zero_one φ n (by omega) v hblind hsuf1
    obtain ⟨p, q, hpq, hne⟩ := hnonzero
    exact hne (hzero p q hpq)

/-- Exact general-domain PBH closure for `sheetLIT` at `n = 2`. -/
theorem sheetLIT_pbh_n2 (lam : α) (v : Nat → Nat → α)
    (hdom : ∀ a b : α, a * b = 0 → a = 0 ∨ b = 0)
    (heig : ∀ p q, inTri 2 p q → triOp 2 (liftKernel φ.toFun (sheetLITKernel 2)) v p q = lam * v p q)
    (hblind : ∀ k, k < 2 → triP (φ.toFun (1 / 2 : Rat)) 2 v k = 0) :
    ∀ p q, inTri 2 p q → v p q = 0 := by
  by_cases hnz : ∃ p q, inTri 2 p q ∧ v p q ≠ 0
  · exfalso
    obtain ⟨j, hj1, _, hcand⟩ := sheetLIT_blind_eigenvalue_restriction φ 2 (by omega) lam v hdom heig hblind hnz
    have hj0 : j = 0 := by omega
    subst hj0
    rw [show 8 * (0 + 1) = 8 by omega, show 2 * 0 + 3 = 3 by omega] at hcand
    let y := fun a b => v a b * φ.toFun (1 / volIT 2 a b)
    have hb0 := hblind 0 (by omega)
    unfold triP at hb0
    simp only [show 0 < 2 by omega, ↓reduceIte] at hb0
    have hsum0 : sumTri 2 (fun p q => ((if p = 0 then (1 : α) else 0) + (if q = 0 then 1 else 0)) * v p q) =
        (2 : α) * v 0 0 + v 1 0 := by
      unfold sumTri
      rw [sumToG_split_last 2 (by omega), show 2 - 1 = 1 by omega, sumToG_split_last 1 (by omega),
          show 1 - 1 = 0 by omega, sumToG_zero 0 _ (fun _ h => by omega)]
      rw [sumToG_split_last 1 (by omega), show 1 - 1 = 0 by omega,
          sumToG_zero 0 _ (fun _ h => by omega)]
      rw [sumToG_split_last 2 (by omega), show 2 - 1 = 1 by omega,
          sumToG_split_last 1 (by omega), show 1 - 1 = 0 by omega,
          sumToG_zero 0 _ (fun _ h => by omega)]
      simp; grind
    rw [hsum0] at hb0
    have hv_eq : ∀ p q, inTri 2 p q → v p q = φ.toFun (volIT 2 p q) * y p q := by
      intro p q _
      have hne : volIT 2 p q ≠ 0 := by have := volIT_pos 2 p q (by omega); grind
      have hc := φ.mul_inv_cancel (volIT 2 p q) hne
      change v p q = φ.toFun (volIT 2 p q) * (v p q * φ.toFun (1 / volIT 2 p q))
      have : φ.toFun (volIT 2 p q) * (v p q * φ.toFun (1 / volIT 2 p q)) =
          (φ.toFun (volIT 2 p q) * φ.toFun (1 / volIT 2 p q)) * v p q := by grind
      rw [this, hc]; grind
    have hv00 : v 0 0 = φ.toFun (1 / 8 : Rat) * y 0 0 := by
      have h := hv_eq 0 0 ⟨Nat.le_refl 0, by omega⟩
      have hvol : volIT 2 0 0 = 1 / 8 := by
        unfold volIT coneR
        have hnum : ((2 * 0 + 1 : Nat) : Rat) = 1 := by push_cast; grind
        have hden : ((2 * 2 : Nat) : Rat) = 4 := by push_cast; grind
        simp only [↓reduceIte, hnum, hden]
        have h2ne : (2 : Rat) ≠ 0 := by exact_mod_cast (by omega : (2 : Nat) ≠ 0)
        have h4ne : (4 : Rat) ≠ 0 := by exact_mod_cast (by omega : (4 : Nat) ≠ 0)
        have h8ne : (8 : Rat) ≠ 0 := by exact_mod_cast (by omega : (8 : Nat) ≠ 0)
        have d2 := Rat.div_mul_cancel h2ne (a := (1 : Rat) / 4)
        have d4 := Rat.div_mul_cancel h4ne (a := (1 : Rat))
        have d8 := Rat.div_mul_cancel h8ne (a := (1 : Rat))
        have hprod : ((1 / 4 / 2 : Rat) - 1 / 8) * 8 = 0 := by grind
        rcases Rat.mul_eq_zero.mp hprod with hz | hz
        · grind
        · exact False.elim (h8ne hz)
      rw [hvol] at h; exact h
    have hv10 : v 1 0 = φ.toFun (1 / 4 : Rat) * y 1 0 := by
      have h := hv_eq 1 0 ⟨by omega, by omega⟩
      have hvol : volIT 2 1 0 = 1 / 4 := by
        unfold volIT coneR
        have hnum : ((2 * 0 + 1 : Nat) : Rat) = 1 := by push_cast; grind
        have hden : ((2 * 2 : Nat) : Rat) = 4 := by push_cast; grind
        simp [hnum, hden]
      rw [hvol] at h; exact h
    rw [hv00, hv10] at hb0
    have hy10 : y 1 0 = - y 0 0 := by
      have hmul : φ.toFun (1 / 8 : Rat) * (y 0 0 + y 1 0) = 0 := by
        have h2a : (2 : α) = φ.toFun (2 : Rat) := by
          rw [show (2 : Rat) = 1 + 1 by grind, φ.map_add, φ.map_one]; grind
        have hhalf2 : (1 / 2 : Rat) * 2 = 1 := by
          exact Rat.div_mul_cancel (by exact_mod_cast (by omega : (2 : Nat) ≠ 0))
        have h218 : φ.toFun (1 / 2 : Rat) * ((2 : α) * (φ.toFun (1 / 8 : Rat) * y 0 0) +
            φ.toFun (1 / 4 : Rat) * y 1 0) = φ.toFun (1 / 8 : Rat) * (y 0 0 + y 1 0) := by
          have ha : φ.toFun (1 / 2 : Rat) * ((2 : α) * (φ.toFun (1 / 8 : Rat) * y 0 0)) =
              φ.toFun (1 / 8 : Rat) * y 0 0 := by
            rw [h2a]
            have : φ.toFun (1 / 2 : Rat) * (φ.toFun (2 : Rat) * (φ.toFun (1 / 8 : Rat) * y 0 0)) =
                φ.toFun ((1 / 2 : Rat) * 2) * (φ.toFun (1 / 8 : Rat) * y 0 0) := by
              rw [φ.map_mul]; grind
            rw [this, hhalf2, φ.map_one]; grind
          have hb : φ.toFun (1 / 2 : Rat) * (φ.toFun (1 / 4 : Rat) * y 1 0) =
              φ.toFun (1 / 8 : Rat) * y 1 0 := by
            have h18 : (1 / 2 : Rat) * (1 / 4 : Rat) = (1 / 8 : Rat) := by
              have h4 : (4 : Rat) ≠ 0 := by exact_mod_cast (by omega : (4 : Nat) ≠ 0)
              have h8 : (8 : Rat) ≠ 0 := by exact_mod_cast (by omega : (8 : Nat) ≠ 0)
              have d2 := hhalf2
              have d4 := Rat.div_mul_cancel h4 (a := (1 : Rat))
              have d8 := Rat.div_mul_cancel h8 (a := (1 : Rat))
              have hprod : ((1 / 2 : Rat) * (1 / 4 : Rat) - (1 / 8 : Rat)) * 8 = 0 := by grind
              rcases Rat.mul_eq_zero.mp hprod with hz | hz
              · grind
              · exact False.elim (h8 hz)
            have : φ.toFun (1 / 2 : Rat) * (φ.toFun (1 / 4 : Rat) * y 1 0) =
                φ.toFun ((1 / 2 : Rat) * (1 / 4 : Rat)) * y 1 0 := by
              rw [φ.map_mul]; grind
            rw [this, h18]
          grind
        rw [← h218, hb0]
      have h8ne : (1 / 8 : Rat) ≠ 0 := by
        have h8 : (8 : Rat) ≠ 0 := by exact_mod_cast (by omega : (8 : Nat) ≠ 0)
        intro h; have hc := Rat.div_mul_cancel h8 (a := (1 : Rat)); rw [h] at hc; grind
      have hadd0 := φ.reg_of_ne_zero (1 / 8 : Rat) h8ne _ hmul
      grind
    have he00 := sheetLIT_eigen_density_eq φ 2 (by omega) lam v heig 0 0 ⟨Nat.le_refl 0, by omega⟩
    change (if (0 : Nat) = 0 then φ.toFun (1 / 2 : Rat) else 1) * φ.toFun ((2 * 0 + 1 : Nat) : Rat) * lam * y 0 0 =
        (if 0 + 1 < 2 then φ.toFun ((2 * 0 + 1 : Nat) : Rat) * (y 1 0 - y 0 0) else 0) +
        (if (0 : Nat) < 0 then φ.toFun ((2 * 0 + 1 : Nat) : Rat) * (y (0 - 1) 0 - y 0 0) else 0) +
        (if 0 + 1 ≤ 0 then φ.toFun ((2 * (0 + 1) : Nat) : Rat) * (y 0 (0 + 1) - y 0 0) else 0) +
        (if (0 : Nat) < 0 then φ.toFun ((2 * 0 : Nat) : Rat) * (y 0 (0 - 1) - y 0 0) else 0) at he00
    simp only [↓reduceIte, show (2 * 0 + 1 : Nat) = 1 by omega, show (1 : Nat) < 2 by omega,
        show ¬ ((0 : Nat) < 0) by omega, show ¬ (0 + 1 ≤ 0) by omega, hy10] at he00
    have hlam4 : (lam + φ.toFun (4 : Rat)) * y 0 0 = 0 := by
      have h2a : (2 : α) = φ.toFun (2 : Rat) := by
        rw [show (2 : Rat) = 1 + 1 by grind, φ.map_add, φ.map_one]; grind
      have h4a : φ.toFun (4 : Rat) = (2 : α) * (2 : α) := by
        rw [show (4 : Rat) = 2 * 2 by push_cast; grind, φ.map_mul, h2a]
      have hhalf : φ.toFun (1 / 2 : Rat) * (lam * y 0 0) = - ((2 : α) * y 0 0) := by
        have h1eq : ((1 : Nat) : Rat) = 1 := by push_cast; grind
        rw [h1eq, φ.map_one] at he00; grind
      have h2m : (2 : α) * (φ.toFun (1 / 2 : Rat) * (lam * y 0 0)) = lam * y 0 0 := by
        have : (2 : α) * (φ.toFun (1 / 2 : Rat) * (lam * y 0 0)) =
            φ.toFun (2 * (1 / 2 : Rat)) * (lam * y 0 0) := by
          rw [h2a, φ.map_mul]; grind
        have h2half : (2 : Rat) * (1 / 2 : Rat) = 1 := by
          have h2ne : (2 : Rat) ≠ 0 := by exact_mod_cast (by omega : (2 : Nat) ≠ 0)
          have := Rat.div_mul_cancel h2ne (a := (1 : Rat)); grind
        rw [this, h2half, φ.map_one]; grind
      rw [hhalf] at h2m
      rw [h4a]; grind
    have h4y00 : φ.toFun (4 : Rat) * y 0 0 = 0 := by
      have h12 : φ.toFun ((3 : Nat) : Rat) * φ.toFun (4 : Rat) =
          φ.toFun ((8 : Nat) : Rat) + φ.toFun (4 : Rat) := by
        rw [← φ.map_mul, ← φ.map_add]; congr 1; push_cast; grind
      have : φ.toFun (4 : Rat) * y 0 0 =
          φ.toFun ((3 : Nat) : Rat) * ((lam + φ.toFun (4 : Rat)) * y 0 0) -
          (φ.toFun ((8 : Nat) : Rat) + φ.toFun ((3 : Nat) : Rat) * lam) * y 0 0 := by
        grind
      rw [this, hlam4, hcand]; grind
    have hy00 : y 0 0 = 0 := rat_div_cancel_nat φ 4 (by omega) _ h4y00
    have hy10_0 : y 1 0 = 0 := by rw [hy10, hy00]; grind
    have hsuf1 : SuffixZero 2 y 1 := by
      refine ⟨?_, ?_⟩
      · intro a b hb hba han
        have ha1 : a = 1 := by omega
        have hb1 : b = 1 := by omega
        subst ha1; subst hb1
        -- `v 1 1 = 0` from `triP 1 = 0` since `v 1 0 = 0`
        have hb1_tri := hblind 1 (by omega)
        unfold triP at hb1_tri
        simp only [show 1 < 2 by omega, ↓reduceIte] at hb1_tri
        have hsum1 : sumTri 2 (fun p q => ((if p = 1 then (1 : α) else 0) + (if q = 1 then 1 else 0)) * v p q) =
            v 1 0 + (2 : α) * v 1 1 := by
          unfold sumTri
          rw [sumToG_split_last 2 (by omega), show 2 - 1 = 1 by omega, sumToG_split_last 1 (by omega),
              show 1 - 1 = 0 by omega, sumToG_zero 0 _ (fun _ h => by omega)]
          rw [sumToG_split_last 1 (by omega), show 1 - 1 = 0 by omega,
              sumToG_zero 0 _ (fun _ h => by omega)]
          rw [sumToG_split_last 2 (by omega), show 2 - 1 = 1 by omega,
              sumToG_split_last 1 (by omega), show 1 - 1 = 0 by omega,
              sumToG_zero 0 _ (fun _ h => by omega)]
          simp; grind
        rw [hsum1, hv10, hy10_0] at hb1_tri
        have hv11_0 : v 1 1 = 0 := by
          have h2a : (2 : α) = φ.toFun (2 : Rat) := by
            rw [show (2 : Rat) = 1 + 1 by grind, φ.map_add, φ.map_one]; grind
          have hmul : φ.toFun (1 / 2 : Rat) * ((2 : α) * v 1 1) = v 1 1 := by
            rw [h2a]
            have : φ.toFun (1 / 2 : Rat) * (φ.toFun (2 : Rat) * v 1 1) =
                φ.toFun ((1 / 2 : Rat) * 2) * v 1 1 := by rw [φ.map_mul]; grind
            have hhalf2 : (1 / 2 : Rat) * 2 = 1 :=
              Rat.div_mul_cancel (by exact_mod_cast (by omega : (2 : Nat) ≠ 0))
            rw [this, hhalf2, φ.map_one]; grind
          have : φ.toFun (1 / 2 : Rat) * (φ.toFun (1 / 4 : Rat) * (0 : α) + (2 : α) * v 1 1) =
              φ.toFun (1 / 2 : Rat) * ((2 : α) * v 1 1) := by grind
          rw [← hmul, ← this, hb1_tri]
        change v 1 1 * φ.toFun (1 / volIT 2 1 1) = 0
        rw [hv11_0]; grind
      · intro p hp hpn _
        have hp1 : p = 1 := by omega
        subst hp1; exact hy10_0
    have hzero := sheetLIT_zero_of_suffix_zero_one φ 2 (by omega) v hblind hsuf1
    obtain ⟨p, q, hpq, hne⟩ := hnz
    exact hne (hzero p q hpq)
  · intro p q hpq
    by_cases hz : v p q = 0
    · exact hz
    · exfalso; exact hnz ⟨p, q, hpq, hz⟩

/-- Over `Rat`, any nonzero `triP`-blind eigenvector of `sheetLIT n` satisfies `λ = -8(j+1)/(2j+3)`
with `j + 1 < n` and `n ≤ 2*j + 2`. -/
theorem sheetLIT_blind_rat_eigenvalue_restriction (n : Nat) (hn : 2 ≤ n) (lam : Rat) (v : Nat → Nat → Rat)
    (heig : ∀ p q, inTri n p q → sheetLIT n v p q = lam * v p q)
    (hblind : ∀ k, k < n → triP (1 / 2 : Rat) n v k = 0)
    (hnonzero : ∃ p q, inTri n p q ∧ v p q ≠ 0) :
    ∃ j, j + 1 < n ∧ n ≤ 2 * j + 2 ∧ lam = - (((8 * (j + 1) : Nat) : Rat) / ((2 * j + 3 : Nat) : Rat)) := by
  have heig' : ∀ p q, inTri n p q →
      triOp n (liftKernel RatHom.id.toFun (sheetLITKernel n)) v p q = lam * v p q := by
    intro p q hpq
    rw [← heig p q hpq]
    have h := sheetLIT_eq_triOp n (by omega) v p q hpq
    rw [h]
    apply triOp_congr; intro r s _; rfl
  have hdom : ∀ a b : Rat, a * b = 0 → a = 0 ∨ b = 0 := fun a b h => Rat.mul_eq_zero.mp h
  obtain ⟨j, hj1, hj2, hcand⟩ :=
    sheetLIT_blind_eigenvalue_restriction RatHom.id n hn lam v hdom heig' hblind hnonzero
  refine ⟨j, hj1, hj2, ?_⟩
  have hd : ((2 * j + 3 : Nat) : Rat) ≠ 0 := by exact_mod_cast (by omega : 2 * j + 3 ≠ 0)
  dsimp [RatHom.id] at hcand
  have hdiv := Rat.div_mul_cancel hd (a := ((8 * (j + 1) : Nat) : Rat))
  grind

/-- Over `Rat`, `sheetLIT 2` has full PBH observability against `triP`. -/
theorem sheetLIT_pbh_rat_n2 (lam : Rat) (v : Nat → Nat → Rat)
    (heig : ∀ p q, inTri 2 p q → sheetLIT 2 v p q = lam * v p q)
    (hblind : ∀ k, k < 2 → triP (1 / 2 : Rat) 2 v k = 0) :
    ∀ p q, inTri 2 p q → v p q = 0 := by
  have heig' : ∀ p q, inTri 2 p q →
      triOp 2 (liftKernel RatHom.id.toFun (sheetLITKernel 2)) v p q = lam * v p q := by
    intro p q hpq
    rw [← heig p q hpq]
    have h := sheetLIT_eq_triOp 2 (by omega) v p q hpq
    rw [h]
    apply triOp_congr; intro r s _; rfl
  have hdom : ∀ a b : Rat, a * b = 0 → a = 0 ∨ b = 0 := fun a b h => Rat.mul_eq_zero.mp h
  exact sheetLIT_pbh_n2 RatHom.id lam v hdom heig' hblind

end SheetLITPBH

/-! ## 6. Exact Candidate Disjointness and Two-Sheet `Cone3D(2)` PBH -/

section CandidateSeparationAndN2

/-- Over any `RatHom α` ring, no `λ : α` can satisfy both a `sheetLE` candidate equation
`8(j1 + 1) + (2j1 + 1)λ = 0` and a `sheetLIT` candidate equation `8(j2 + 1) + (2j2 + 3)λ = 0`,
because eliminating `λ` leaves `8(j1 + j2 + 2) ≠ 0`. -/
theorem sheetLE_sheetLIT_candidates_disjoint {α : Type} [Lean.Grind.CommRing α] (φ : RatHom α)
    (h01 : (1 : α) ≠ 0) (j1 j2 : Nat) (lam : α)
    (hE : φ.toFun ((8 * (j1 + 1) : Nat) : Rat) + φ.toFun ((2 * j1 + 1 : Nat) : Rat) * lam = 0)
    (hI : φ.toFun ((8 * (j2 + 1) : Nat) : Rat) + φ.toFun ((2 * j2 + 3 : Nat) : Rat) * lam = 0) :
    False := by
  have helim : φ.toFun ((8 * (j1 + j2 + 2) : Nat) : Rat) = 0 := by
    have hnat : ((2 * j2 + 3 : Nat) : Rat) * ((8 * (j1 + 1) : Nat) : Rat) -
        ((2 * j1 + 1 : Nat) : Rat) * ((8 * (j2 + 1) : Nat) : Rat) =
        ((8 * (j1 + j2 + 2) : Nat) : Rat) := by
      push_cast; grind
    have hcomb : φ.toFun ((8 * (j1 + j2 + 2) : Nat) : Rat) =
        φ.toFun ((2 * j2 + 3 : Nat) : Rat) *
          (φ.toFun ((8 * (j1 + 1) : Nat) : Rat) + φ.toFun ((2 * j1 + 1 : Nat) : Rat) * lam) -
        φ.toFun ((2 * j1 + 1 : Nat) : Rat) *
          (φ.toFun ((8 * (j2 + 1) : Nat) : Rat) + φ.toFun ((2 * j2 + 3 : Nat) : Rat) * lam) := by
      rw [← hnat, φ.map_sub, φ.map_mul, φ.map_mul]; grind
    rw [hcomb, hE, hI]; grind
  have hne : ((8 * (j1 + j2 + 2) : Nat) : Rat) ≠ 0 := by exact_mod_cast (by omega : 8 * (j1 + j2 + 2) ≠ 0)
  have h1 : φ.toFun ((8 * (j1 + j2 + 2) : Nat) : Rat) * (1 : α) = 0 := by rw [helim]; grind
  exact h01 (φ.reg_of_ne_zero _ hne (1 : α) h1)

/-- Over `Rat`, any `sheetLE` candidate `-8(j1 + 1)/(2j1 + 1)` is strictly less than `-4`,
while any `sheetLIT` candidate `-8(j2 + 1)/(2j2 + 3)` is strictly greater than `-4`. -/
theorem sheetLE_sheetLIT_rat_candidates_separated (j1 j2 : Nat) :
    - (((8 * (j1 + 1) : Nat) : Rat) / ((2 * j1 + 1 : Nat) : Rat)) < (-4 : Rat) ∧
    (-4 : Rat) < - (((8 * (j2 + 1) : Nat) : Rat) / ((2 * j2 + 3 : Nat) : Rat)) := by
  have hd1 : (0 : Rat) < ((2 * j1 + 1 : Nat) : Rat) := by exact_mod_cast (by omega : 0 < 2 * j1 + 1)
  have hd2 : (0 : Rat) < ((2 * j2 + 3 : Nat) : Rat) := by exact_mod_cast (by omega : 0 < 2 * j2 + 3)
  have hn1 : ((2 * j1 + 1 : Nat) : Rat) ≠ 0 := by grind
  have hn2 : ((2 * j2 + 3 : Nat) : Rat) ≠ 0 := by grind
  have hinv1 : ((2 * j1 + 1 : Nat) : Rat) * ((2 * j1 + 1 : Nat) : Rat)⁻¹ = 1 := by
    have h := Rat.div_mul_cancel hn1 (a := (1 : Rat))
    rw [Rat.div_def] at h; grind
  have hinv2 : ((2 * j2 + 3 : Nat) : Rat) * ((2 * j2 + 3 : Nat) : Rat)⁻¹ = 1 := by
    have h := Rat.div_mul_cancel hn2 (a := (1 : Rat))
    rw [Rat.div_def] at h; grind
  have hdiff1 : (-4 : Rat) - (- (((8 * (j1 + 1) : Nat) : Rat) / ((2 * j1 + 1 : Nat) : Rat))) =
      (4 : Rat) * ((2 * j1 + 1 : Nat) : Rat)⁻¹ := by
    rw [Rat.div_def]
    have hsplit : ((8 * (j1 + 1) : Nat) : Rat) = 4 * ((2 * j1 + 1 : Nat) : Rat) + 4 := by
      push_cast; grind
    rw [hsplit]
    calc (-4 : Rat) - -((4 * ((2 * j1 + 1 : Nat) : Rat) + 4) * ((2 * j1 + 1 : Nat) : Rat)⁻¹)
        = 4 * (((2 * j1 + 1 : Nat) : Rat) * ((2 * j1 + 1 : Nat) : Rat)⁻¹) +
          4 * ((2 * j1 + 1 : Nat) : Rat)⁻¹ - 4 := by grind
      _ = (4 : Rat) * ((2 * j1 + 1 : Nat) : Rat)⁻¹ := by rw [hinv1]; grind
  have hdiff2 : - (((8 * (j2 + 1) : Nat) : Rat) / ((2 * j2 + 3 : Nat) : Rat)) - (-4 : Rat) =
      (4 : Rat) * ((2 * j2 + 3 : Nat) : Rat)⁻¹ := by
    rw [Rat.div_def]
    have hsplit : ((8 * (j2 + 1) : Nat) : Rat) = 4 * ((2 * j2 + 3 : Nat) : Rat) - 4 := by
      push_cast; grind
    rw [hsplit]
    calc -((4 * ((2 * j2 + 3 : Nat) : Rat) - 4) * ((2 * j2 + 3 : Nat) : Rat)⁻¹) - (-4 : Rat)
        = 4 - 4 * (((2 * j2 + 3 : Nat) : Rat) * ((2 * j2 + 3 : Nat) : Rat)⁻¹) +
          4 * ((2 * j2 + 3 : Nat) : Rat)⁻¹ := by grind
      _ = (4 : Rat) * ((2 * j2 + 3 : Nat) : Rat)⁻¹ := by rw [hinv2]; grind
  have hpos4 : (0 : Rat) < (4 : Rat) := by exact_mod_cast (by omega : 0 < 4)
  refine ⟨(Rat.lt_iff_sub_pos _ _).mpr ?_, (Rat.lt_iff_sub_pos _ _).mpr ?_⟩
  · rw [hdiff1]; exact Rat.mul_pos hpos4 (Rat.inv_pos.mpr hd1)
  · rw [hdiff2]; exact Rat.mul_pos hpos4 (Rat.inv_pos.mpr hd2)

/-- At `n = 2`, any eigenvector of `sheetLE 2` with `λ ≠ 0` and `3λ² + 23λ + 40 ≠ 0` vanishes identically. -/
theorem sheetLE_n2_nonzero_eig_zero (lam : Rat) (u : Nat → Nat → Rat)
    (heig : ∀ p q, inTri 2 p q → sheetLE 2 u p q = lam * u p q)
    (hne0 : lam ≠ 0)
    (hpoly : 3 * lam * lam + 23 * lam + 40 ≠ 0) :
    ∀ p q, inTri 2 p q → u p q = 0 := by
  let x := fun a b => u a b * (1 / volE 2 a b)
  have heig' : ∀ p q, inTri 2 p q →
      triOp 2 (liftKernel RatHom.id.toFun (sheetLEKernel 2)) u p q = lam * u p q := by
    intro p q hpq
    rw [← heig p q hpq]
    have h := sheetLE_eq_triOp 2 (by omega) u p q hpq
    rw [h]
    apply triOp_congr; intro r s _; rfl
  have e00 := sheetLE_eigen_density_eq RatHom.id 2 (by omega) lam u heig' 0 0 ⟨Nat.le_refl 0, by omega⟩
  have e10 := sheetLE_eigen_density_eq RatHom.id 2 (by omega) lam u heig' 1 0 ⟨by omega, by omega⟩
  have e11 := sheetLE_eigen_density_eq RatHom.id 2 (by omega) lam u heig' 1 1 ⟨Nat.le_refl 1, by omega⟩
  dsimp only [RatHom.id] at e00 e10 e11
  simp only [↓reduceIte, show ¬ (0 < (0 : Nat)) by omega, show ¬ (0 + 1 ≤ (0 : Nat)) by omega,
      show (0 + 1 < (2 : Nat)) by omega, show (1 + 1 < (2 : Nat)) = False by decide,
      show (0 < (1 : Nat)) by omega, show ¬ ((1 : Nat) = 0) by omega,
      show (1 + 1 ≤ (1 : Nat)) = False by decide, show ¬ ((1 : Nat) < 1) by omega] at e00 e10 e11
  change (1 / 2 : Rat) * ((2 * 0 + 1 : Nat) : Rat) * lam * x 0 0 =
      ((2 * (0 + 1) : Nat) : Rat) * (x 1 0 - x 0 0) + 0 + 0 + 0 at e00
  change 1 * ((2 * 1 + 1 : Nat) : Rat) * lam * x 1 0 =
      0 + ((2 * 1 : Nat) : Rat) * (x 0 0 - x 1 0) + ((2 * 1 + 1 : Nat) : Rat) * (x 1 1 - x 1 0) + 0 at e10
  change (1 / 2 : Rat) * ((2 * 1 + 1 : Nat) : Rat) * lam * x 1 1 =
      0 + 0 + 0 + ((2 * 1 + 1 : Nat) : Rat) * (x 1 0 - x 1 1) at e11
  have h00_rel : 4 * x 1 0 = (lam + 4) * x 0 0 := by
    have : ((2 * 0 + 1 : Nat) : Rat) = 1 := by push_cast; grind
    have : ((2 * (0 + 1) : Nat) : Rat) = 2 := by push_cast; grind
    grind
  have h10_rel : 3 * x 1 1 = (3 * lam + 5) * x 1 0 - 2 * x 0 0 := by
    have : ((2 * 1 + 1 : Nat) : Rat) = 3 := by push_cast; grind
    have : ((2 * 1 : Nat) : Rat) = 2 := by push_cast; grind
    grind
  have h11_rel : (lam + 2) * x 1 1 = 2 * x 1 0 := by
    have : ((2 * 1 + 1 : Nat) : Rat) = 3 := by push_cast; grind
    grind
  have hchar : lam * (3 * lam * lam + 23 * lam + 40) * x 0 0 = 0 := by
    have hmul : 4 * (lam + 2) * (3 * x 1 1) = 4 * (lam + 2) * ((3 * lam + 5) * x 1 0 - 2 * x 0 0) :=
      congrArg (4 * (lam + 2) * ·) h10_rel
    have hL : 4 * (lam + 2) * (3 * x 1 1) = 6 * (lam + 4) * x 0 0 := by
      have : 4 * (lam + 2) * (3 * x 1 1) = 12 * ((lam + 2) * x 1 1) := by grind
      rw [this, h11_rel]; grind
    have hR : 4 * (lam + 2) * ((3 * lam + 5) * x 1 0 - 2 * x 0 0) =
        ((lam + 2) * (3 * lam + 5) * (lam + 4) - 8 * (lam + 2)) * x 0 0 := by
      have : 4 * (lam + 2) * ((3 * lam + 5) * x 1 0 - 2 * x 0 0) =
          (lam + 2) * (3 * lam + 5) * (4 * x 1 0) - 8 * (lam + 2) * x 0 0 := by grind
      rw [this, h00_rel]; grind
    grind
  have hprod_ne : lam * (3 * lam * lam + 23 * lam + 40) ≠ 0 := by
    intro h; rcases Rat.mul_eq_zero.mp h with h1 | h2 <;> contradiction
  have hx00 : x 0 0 = 0 := by
    rcases Rat.mul_eq_zero.mp hchar with h1 | h2
    · exact False.elim (hprod_ne h1)
    · exact h2
  have hx10 : x 1 0 = 0 := by rw [hx00] at h00_rel; grind
  have hx11 : x 1 1 = 0 := by rw [hx00, hx10] at h10_rel; grind
  intro p q hpq
  have hx_eq : x p q = 0 := by
    unfold inTri at hpq
    have : (p = 0 ∧ q = 0) ∨ (p = 1 ∧ q = 0) ∨ (p = 1 ∧ q = 1) := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hne_v : volE 2 p q ≠ 0 := by have := volE_pos 2 p q (by omega); grind
  have hc := Rat.div_mul_cancel hne_v (a := (1 : Rat))
  have hu : u p q = volE 2 p q * x p q := by
    change u p q = volE 2 p q * (u p q * (1 / volE 2 p q))
    have : volE 2 p q * (u p q * (1 / volE 2 p q)) = (1 / volE 2 p q * volE 2 p q) * u p q := by grind
    rw [this, hc]; grind
  rw [hu, hx_eq]; grind

/-- At `n = 2`, any eigenvector of `sheetLIT 2` with `λ ≠ 0` and `3λ² + 19λ + 24 ≠ 0` vanishes identically. -/
theorem sheetLIT_n2_nonzero_eig_zero (lam : Rat) (u : Nat → Nat → Rat)
    (heig : ∀ p q, inTri 2 p q → sheetLIT 2 u p q = lam * u p q)
    (hne0 : lam ≠ 0)
    (hpoly : 3 * lam * lam + 19 * lam + 24 ≠ 0) :
    ∀ p q, inTri 2 p q → u p q = 0 := by
  let y := fun a b => u a b * (1 / volIT 2 a b)
  have heig' : ∀ p q, inTri 2 p q →
      triOp 2 (liftKernel RatHom.id.toFun (sheetLITKernel 2)) u p q = lam * u p q := by
    intro p q hpq
    rw [← heig p q hpq]
    have h := sheetLIT_eq_triOp 2 (by omega) u p q hpq
    rw [h]
    apply triOp_congr; intro r s _; rfl
  have e00 := sheetLIT_eigen_density_eq RatHom.id 2 (by omega) lam u heig' 0 0 ⟨Nat.le_refl 0, by omega⟩
  have e10 := sheetLIT_eigen_density_eq RatHom.id 2 (by omega) lam u heig' 1 0 ⟨by omega, by omega⟩
  have e11 := sheetLIT_eigen_density_eq RatHom.id 2 (by omega) lam u heig' 1 1 ⟨Nat.le_refl 1, by omega⟩
  dsimp only [RatHom.id] at e00 e10 e11
  simp only [↓reduceIte, show ¬ (0 < (0 : Nat)) by omega, show ¬ (0 + 1 ≤ (0 : Nat)) by omega,
      show (0 + 1 < (2 : Nat)) by omega, show (1 + 1 < (2 : Nat)) = False by decide,
      show (0 < (1 : Nat)) by omega, show ¬ ((1 : Nat) = 0) by omega,
      show (1 + 1 ≤ (1 : Nat)) = False by decide, show ¬ ((1 : Nat) < 1) by omega] at e00 e10 e11
  change (1 / 2 : Rat) * ((2 * 0 + 1 : Nat) : Rat) * lam * y 0 0 =
      ((2 * 0 + 1 : Nat) : Rat) * (y 1 0 - y 0 0) + 0 + 0 + 0 at e00
  change 1 * ((2 * 0 + 1 : Nat) : Rat) * lam * y 1 0 =
      0 + ((2 * 0 + 1 : Nat) : Rat) * (y 0 0 - y 1 0) + ((2 * (0 + 1) : Nat) : Rat) * (y 1 1 - y 1 0) + 0 at e10
  change (1 / 2 : Rat) * ((2 * 1 + 1 : Nat) : Rat) * lam * y 1 1 =
      0 + 0 + 0 + ((2 * 1 : Nat) : Rat) * (y 1 0 - y 1 1) at e11
  have h00_rel : 2 * y 1 0 = (lam + 2) * y 0 0 := by
    have : ((2 * 0 + 1 : Nat) : Rat) = 1 := by push_cast; grind
    grind
  have h10_rel : 2 * y 1 1 = (lam + 3) * y 1 0 - y 0 0 := by
    have : ((2 * 0 + 1 : Nat) : Rat) = 1 := by push_cast; grind
    have : ((2 * (0 + 1) : Nat) : Rat) = 2 := by push_cast; grind
    grind
  have h11_rel : (3 * lam + 4) * y 1 1 = 4 * y 1 0 := by
    have : ((2 * 1 + 1 : Nat) : Rat) = 3 := by push_cast; grind
    have : ((2 * 1 : Nat) : Rat) = 2 := by push_cast; grind
    grind
  have hchar : lam * (3 * lam * lam + 19 * lam + 24) * y 0 0 = 0 := by
    have hmul : 2 * (3 * lam + 4) * (2 * y 1 1) =
        2 * (3 * lam + 4) * ((lam + 3) * y 1 0 - y 0 0) :=
      congrArg (2 * (3 * lam + 4) * ·) h10_rel
    have hL : 2 * (3 * lam + 4) * (2 * y 1 1) = 8 * (lam + 2) * y 0 0 := by
      have : 2 * (3 * lam + 4) * (2 * y 1 1) = 4 * ((3 * lam + 4) * y 1 1) := by grind
      rw [this, h11_rel]; grind
    have hR : 2 * (3 * lam + 4) * ((lam + 3) * y 1 0 - y 0 0) =
        ((3 * lam + 4) * (lam + 3) * (lam + 2) - 2 * (3 * lam + 4)) * y 0 0 := by
      have : 2 * (3 * lam + 4) * ((lam + 3) * y 1 0 - y 0 0) =
          (3 * lam + 4) * (lam + 3) * (2 * y 1 0) - 2 * (3 * lam + 4) * y 0 0 := by grind
      rw [this, h00_rel]; grind
    grind
  have hprod_ne : lam * (3 * lam * lam + 19 * lam + 24) ≠ 0 := by
    intro h; rcases Rat.mul_eq_zero.mp h with h1 | h2 <;> contradiction
  have hy00 : y 0 0 = 0 := by
    rcases Rat.mul_eq_zero.mp hchar with h1 | h2
    · exact False.elim (hprod_ne h1)
    · exact h2
  have hy10 : y 1 0 = 0 := by rw [hy00] at h00_rel; grind
  have hy11 : y 1 1 = 0 := by rw [hy00, hy10] at h10_rel; grind
  intro p q hpq
  have hy_eq : y p q = 0 := by
    unfold inTri at hpq
    have : (p = 0 ∧ q = 0) ∨ (p = 1 ∧ q = 0) ∨ (p = 1 ∧ q = 1) := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hne_v : volIT 2 p q ≠ 0 := by have := volIT_pos 2 p q (by omega); grind
  have hc := Rat.div_mul_cancel hne_v (a := (1 : Rat))
  have hu : u p q = volIT 2 p q * y p q := by
    change u p q = volIT 2 p q * (u p q * (1 / volIT 2 p q))
    have : volIT 2 p q * (u p q * (1 / volIT 2 p q)) = (1 / volIT 2 p q * volIT 2 p q) * u p q := by grind
    rw [this, hc]; grind
  rw [hu, hy_eq]; grind

/-- **Exact two-sheet `Cone3D(2)` PBH observability over `Rat`:**
any two-sheet state `v : Vec` satisfying `L0 true 2 v = lam * v` and `finePooled 2 v = 0`
vanishes identically on all valid sites of `Cone3D(2)`. -/
theorem cone_pbh_n2 (lam : Rat) (v : Vec)
    (heig : ∀ s i j, validSite 2 s i j → L0 true 2 v s i j = lam * v s i j)
    (hblind : ∀ k, k < 2 → finePooled 2 v k = 0) :
    ∀ s i j, validSite 2 s i j → v s i j = 0 := by
  by_cases hlam0 : lam = 0
  · subst hlam0
    have hker : ∀ s i j, validSite 2 s i j → L0 true 2 v s i j = 0 := by
      intro s i j hs; rw [heig s i j hs]; grind
    exact cone_L0_ker_cap_finePooled_eq_zero 2 (by omega) v hker hblind
  · let uE : Nat → Nat → Rat := fun p q => v Side.E p q
    let uI : Nat → Nat → Rat := fun p q => v Side.I q p
    have heigE : ∀ p q, inTri 2 p q → sheetLE 2 uE p q = lam * uE p q := by
      intro p q hpq
      rw [← L0_E_eq_sheetLE 2 (by omega) v p q hpq]
      exact heig Side.E p q ⟨hpq.1, hpq.2⟩
    have heigI : ∀ p q, inTri 2 p q → sheetLIT 2 uI p q = lam * uI p q := by
      intro p q hpq
      rw [← L0_I_eq_sheetLIT 2 (by omega) v p q hpq]
      exact heig Side.I q p ⟨hpq.1, hpq.2⟩
    have hbezout : (3 * lam + 7) * (3 * lam * lam + 23 * lam + 40) -
        (3 * lam + 11) * (3 * lam * lam + 19 * lam + 24) = (16 : Rat) := by grind
    have hdisj : 3 * lam * lam + 23 * lam + 40 ≠ 0 ∨ 3 * lam * lam + 19 * lam + 24 ≠ 0 := by
      by_cases hE : 3 * lam * lam + 23 * lam + 40 = 0
      · right; intro hI; rw [hE, hI] at hbezout; grind
      · left; exact hE
    have htri_sum : ∀ k, k < 2 → triP (1 / 2 : Rat) 2 uE k + triP (1 / 2 : Rat) 2 uI k = 0 := by
      intro k hk
      have hb := hblind k hk
      rw [finePooled_eq_triP] at hb
      exact hb
    rcases hdisj with hpolyE | hpolyI
    · have huE : ∀ p q, inTri 2 p q → uE p q = 0 :=
        sheetLE_n2_nonzero_eig_zero lam uE heigE hlam0 hpolyE
      have hblindI : ∀ k, k < 2 → triP (1 / 2 : Rat) 2 uI k = 0 := by
        intro k hk
        have htriE0 : triP (1 / 2 : Rat) 2 uE k = 0 := by
          unfold triP; simp only [hk, ↓reduceIte]
          have hs0 : sumTri 2 (fun p q => ((if p = k then (1 : Rat) else 0) + (if q = k then 1 else 0)) * uE p q) = 0 := by
            apply sumTri_zero; intro p q hpq; rw [huE p q hpq]; grind
          rw [hs0]; grind
        have hsum := htri_sum k hk
        rw [htriE0] at hsum; grind
      have huI := sheetLIT_pbh_rat_n2 lam uI heigI hblindI
      intro s i j hs
      cases s
      · exact huE i j ⟨hs.1, hs.2⟩
      · exact huI j i ⟨hs.1, hs.2⟩
    · have huI : ∀ p q, inTri 2 p q → uI p q = 0 :=
        sheetLIT_n2_nonzero_eig_zero lam uI heigI hlam0 hpolyI
      have hblindE : ∀ k, k < 2 → triP (1 / 2 : Rat) 2 uE k = 0 := by
        intro k hk
        have htriI0 : triP (1 / 2 : Rat) 2 uI k = 0 := by
          unfold triP; simp only [hk, ↓reduceIte]
          have hs0 : sumTri 2 (fun p q => ((if p = k then (1 : Rat) else 0) + (if q = k then 1 else 0)) * uI p q) = 0 := by
            apply sumTri_zero; intro p q hpq; rw [huI p q hpq]; grind
          rw [hs0]; grind
        have hsum := htri_sum k hk
        rw [htriI0] at hsum; grind
      have huE := sheetLE_pbh_rat_n2 lam uE heigE hblindE
      intro s i j hs
      cases s
      · exact huE i j ⟨hs.1, hs.2⟩
      · exact huI j i ⟨hs.1, hs.2⟩

end CandidateSeparationAndN2

end Obelisk.Readings.ConeSpectralPBH

