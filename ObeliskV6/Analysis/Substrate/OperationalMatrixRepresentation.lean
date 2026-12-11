import ObeliskV6.Analysis.Substrate.OperationalAffineModel
import ObeliskV6.Analysis.Substrate.CliffordOperationalAdapter

/-!
# Operational matrix representation: the affine capstone

Mathlib + `ObeliskV6.Analysis.Substrate.OperationalAffineModel` + `CliffordOperationalAdapter`.

Composes the affine operational reconstruction, spectral-body tangent chart, balanced signed-cube
Clifford carrier (`Cube.balancedCube`), positivity and valid-effect characterization, and finite
adaptive sharp-protocol representation (`Forms.AdaptiveProtocol.Representation`). No external
metric, matrix-existence assumption, or tomographic quotient is added.

For every finite-dimensional `M : AffineReciprocalModel V`, `exists_operationalMatrixRepresentation`
constructs `d > 0` (`d = finrank ℝ (ker mass)`) and `OperationalMatrixData M d`: real-linear
maps `encode : (ℝ × V) →ₗ[ℝ] Mat (Cube.Index d)` and `decode : Mat (Cube.Index d) →ₗ[ℝ] (ℝ × V)`
with `decode ∘ encode = id`, `(encode z).PosSemidef ↔ z ∈ M.preparationCone`,
`A.PosSemidef → decode A ∈ M.preparationCone`, exact affine state and pure-effect reproduction,
positivity preservation across Lüders branches, and full finite adaptive sharp-test record
equivalence on the original homogeneous affine space `ℝ × V`.
-/

namespace Obelisk.Substrate.CliffordCarrier

open Matrix
open scoped BigOperators ComplexOrder

noncomputable section

namespace BalancedData

variable {d : Nat} {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (D : BalancedData d ι)

/-- Bundle the already-defined canonical embedding as a real-linear map. -/
def phiLinear : Boundary d →ₗ[ℝ] Mat ι where
  toFun := D.Phi
  map_add' z w := by
    simp only [Phi, Prod.fst_add, Prod.snd_add, map_add, add_smul, smul_add]
    abel
  map_smul' r z := by
    simp only [Phi, Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply]
    module

/-- Bundle the full-carrier real trace and moment reduction as a linear map. -/
def qLinear : Mat ι →ₗ[ℝ] Boundary d where
  toFun := D.q
  map_add' A B := by
    apply Prod.ext
    · exact tr_add A B
    · funext i
      change tr ((A + B) * D.gamma (axis i)) =
        tr (A * D.gamma (axis i)) + tr (B * D.gamma (axis i))
      rw [add_mul, tr_add]
  map_smul' r A := by
    apply Prod.ext
    · exact tr_smul r A
    · funext i
      change tr ((r • A) * D.gamma (axis i)) =
        r * tr (A * D.gamma (axis i))
      rw [smul_mul_assoc, tr_smul]

@[simp] theorem phiLinear_apply (z : Boundary d) :
    D.phiLinear z = D.Phi z := rfl

@[simp] theorem qLinear_apply (A : Mat ι) :
    D.qLinear A = D.q A := rfl

end BalancedData

end
end Obelisk.Substrate.CliffordCarrier

namespace Obelisk.Substrate.Operational

open Obelisk.Substrate.CliffordCarrier
open ObeliskV6.Forms.AdaptiveProtocol
open scoped BigOperators ComplexOrder

noncomputable section

namespace SpectralBody

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable {B : LinearMap.BilinForm ℝ E}
variable (D : SpectralBody B)
variable {d : Nat} (C : D.Coordinates d) (c : E) (hc : D.mass c = 1)

/-- Bundle the existing response-derived chart and its inverse. Neither its center
nor its tangent coordinates are extra inputs to the final affine theorem. -/
def chartLinearEquiv : E ≃ₗ[ℝ] Boundary d where
  toFun := D.L C c hc
  invFun := D.LInv C c
  left_inv := D.LInv_L C c hc
  right_inv := D.L_LInv C c hc
  map_add' x y := by
    have h : D.centered c hc (x + y) =
        D.centered c hc x + D.centered c hc y := by
      apply Subtype.ext
      change x + y - D.mass (x + y) • c =
        (x - D.mass x • c) + (y - D.mass y • c)
      rw [map_add, add_smul]
      abel
    apply Prod.ext
    · exact D.mass.map_add x y
    · change C.U (D.centered c hc (x + y)) =
        C.U (D.centered c hc x) + C.U (D.centered c hc y)
      rw [h, map_add]
  map_smul' r x := by
    have h : D.centered c hc (r • x) = r • D.centered c hc x := by
      apply Subtype.ext
      change r • x - D.mass (r • x) • c = r • (x - D.mass x • c)
      rw [map_smul]
      module
    apply Prod.ext
    · exact D.mass.map_smul r x
    · change C.U (D.centered c hc (r • x)) = r • C.U (D.centered c hc x)
      rw [h, map_smul]

@[simp] theorem chartLinearEquiv_apply (z : E) :
    D.chartLinearEquiv C c hc z = D.L C c hc z := rfl

@[simp] theorem chartLinearEquiv_symm_apply (z : Boundary d) :
    (D.chartLinearEquiv C c hc).symm z = D.LInv C c z := rfl

end SpectralBody

section Transport

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {d : Nat}

/-- Pull the concrete cube representation back along the derived chart.
The carrier operations are unchanged; only boundary coordinates are removed. -/
def pullbackCubeRepresentation (L : E ≃ₗ[ℝ] Boundary d) :
    Representation E (Mat (Cube.Index d)) (UnitAxis d) Bool (Boundary d) ℝ :=
  let R := (Cube.balancedCube d).representation
  { boundaryStep := fun v a z => L.symm (R.boundaryStep v a (L z))
    carrierStep := R.carrierStep
    boundaryObserve := fun e z => R.boundaryObserve e (L z)
    carrierObserve := R.carrierObserve
    embed := fun z => R.embed (L z)
    retract := fun A => L.symm (R.retract A)
    retract_embed := by
      intro z
      rw [R.retract_embed, L.symm_apply_apply]
    embed_step := by
      intro v a z
      rw [L.apply_symm_apply]
      exact R.embed_step v a (L z)
    retract_step := by
      intro v a A
      rw [L.apply_symm_apply, R.retract_step]
    observe_retract := by
      intro e A
      rw [L.apply_symm_apply]
      exact R.observe_retract e A }

end Transport

namespace AffineReciprocalModel

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A mass-one point lies in the preparation cone exactly when it was an
original admissible affine preparation. This also fixes the zero-weight convention. -/
theorem capstone_prepare_mem_cone (M : AffineReciprocalModel V) (x : V) :
    prepare x ∈ M.preparationCone ↔ x ∈ M.state := by
  constructor
  · rintro ⟨a, ha, y, hy, heq⟩
    have ha1 : a = 1 := by
      simpa [prepare_apply] using (congrArg Prod.fst heq).symm
    subst a
    have hxy : x = y := prepare_injective (by simpa only [one_smul] using heq)
    rw [hxy]
    exact hy
  · intro hx
    exact ⟨1, by norm_num, x, hx, by simp⟩

/-- All witnesses and all claims in the end-to-end representation. In particular
the two maps are real-linear, the carrier is the actual explicit signed cube, and
the representation on the original state space has exactly these maps as its
embedding and retraction. The coordinate law is included explicitly to expose
the original-model decoder followed by its chart, not an unrelated reduction. -/
structure OperationalMatrixData (M : AffineReciprocalModel V) (d : Nat) where
  coord : (ℝ × V) ≃ₗ[ℝ] Boundary d
  encode : (ℝ × V) →ₗ[ℝ] Mat (Cube.Index d)
  decode : Mat (Cube.Index d) →ₗ[ℝ] (ℝ × V)
  pureAxis : M.state.extremePoints ℝ → UnitAxis d
  representation :
    Representation (ℝ × V) (Mat (Cube.Index d)) (UnitAxis d) Bool (Boundary d) ℝ
  dimension_pos : 0 < d
  coord_mass : ∀ z, (coord z).1 = z.1
  encode_coord : ∀ z, encode z = (Cube.balancedCube d).Phi (coord z)
  decode_coord : ∀ A, coord (decode A) = (Cube.balancedCube d).q A
  decode_encode : decode.comp encode = LinearMap.id
  encode_positive : ∀ z, (encode z).PosSemidef ↔ z ∈ M.preparationCone
  decode_positive : ∀ A, A.PosSemidef → decode A ∈ M.preparationCone
  encode_mass : ∀ z, tr (encode z) = z.1
  decode_mass : ∀ A, (decode A).1 = tr A
  normalized_state : ∀ x : V, x ∈ M.state ↔
    (encode (prepare x)).PosSemidef ∧ tr (encode (prepare x)) = 1
  pure_axis_coord : ∀ p, (pureAxis p).val = (coord (prepare (p : V))).2
  pure_effect : ∀ (p : M.state.extremePoints ℝ) (z : ℝ × V),
    tr (encode z * (Cube.balancedCube d).proj (pureAxis p).val) =
      homogenizeEffect (M.effect p) z
  affine_effect : ∀ (p : M.state.extremePoints ℝ) (x : V),
    tr (encode (prepare x) * (Cube.balancedCube d).proj (pureAxis p).val) =
      M.effect p x
  representation_eq : representation = pullbackCubeRepresentation coord
  representation_embed : ∀ z, representation.embed z = encode z
  representation_retract : ∀ A, representation.retract A = decode A
  positive_branch : ∀ v a A, A.PosSemidef →
    (representation.carrierStep v a A).PosSemidef
  boundary_branch_positive : ∀ v a z, z ∈ M.preparationCone →
    representation.boundaryStep v a z ∈ M.preparationCone
  pure_yes_update : ∀ (p : M.state.extremePoints ℝ) (z : ℝ × V),
    representation.boundaryStep (pureAxis p) true z =
      homogenizeEffect (M.effect p) z • prepare (p : V)
  coordinate_record_law : ∀ (k : Nat)
    (p : Protocol (UnitAxis d) Bool (Boundary d) k) (record : List Bool) A,
    (Cube.balancedCube d).representation.carrierLaw p record A =
      (Cube.balancedCube d).representation.boundaryLaw p record (coord (decode A))
  record_law : ∀ (k : Nat)
    (p : Protocol (UnitAxis d) Bool (Boundary d) k) (record : List Bool) A,
    representation.carrierLaw p record A = representation.boundaryLaw p record (decode A)
  embedded_record_law : ∀ (k : Nat)
    (p : Protocol (UnitAxis d) Bool (Boundary d) k) (record : List Bool) z,
    representation.carrierLaw p record (encode z) = representation.boundaryLaw p record z

variable [FiniteDimensional ℝ V]

/-- **Affine operational matrix representation.** The raw affine preparation and
reciprocal-response assumptions suffice for an explicit finite complex matrix
realization of all normalized and unnormalized preparations, assigned pure effects,
and every finite adaptive protocol of the declared sharp binary instruments.

The existential witnesses include the real-linear encode/decode maps and an actual
AdaptiveProtocol.Representation on the original homogeneous preparation space.
No new metric or matrix-existence hypothesis enters the statement. -/
theorem exists_operationalMatrixRepresentation (M : AffineReciprocalModel V) :
    ∃ d : Nat, Nonempty (OperationalMatrixData M d) := by
  classical
  let H := M.homogeneous
  obtain ⟨c, hc, hm, hcenter, ⟨C⟩⟩ := H.exists_carrier_chart
  let S := H.spectralBody
  let d := Module.finrank ℝ H.mass.ker
  let L : (ℝ × V) ≃ₗ[ℝ] Boundary d := S.chartLinearEquiv C c hm
  let G := Cube.balancedCube d
  let enc : (ℝ × V) →ₗ[ℝ] Mat (Cube.Index d) := G.phiLinear.comp L.toLinearMap
  let dec : Mat (Cube.Index d) →ₗ[ℝ] (ℝ × V) := L.symm.toLinearMap.comp G.qLinear
  let pa : M.state.extremePoints ℝ → UnitAxis d := fun p =>
    ⟨(L (prepare (p : V))).2, by
      change dot (S.L C c hm (prepare (p : V))).2
        (S.L C c hm (prepare (p : V))).2 = 1
      exact S.pure_unit_axis C c hm hcenter _ (M.preparedPure p).property⟩
  let R := pullbackCubeRepresentation L
  have hLmass (z : ℝ × V) : (L z).1 = z.1 := rfl
  have hEnc (z : ℝ × V) : enc z = G.Phi (L z) := rfl
  have hDec (A : Mat (Cube.Index d)) : L (dec A) = G.q A := by
    change L (L.symm (G.q A)) = G.q A
    exact L.apply_symm_apply _
  have hSplit : dec.comp enc = LinearMap.id := by
    apply LinearMap.ext
    intro z
    change L.symm (G.q (G.Phi (L z))) = z
    rw [G.q_Phi, L.symm_apply_apply]
  have hPos (z : ℝ × V) : (enc z).PosSemidef ↔ z ∈ M.preparationCone := by
    change (S.encode C c hm z).PosSemidef ↔ z ∈ M.preparationCone
    rw [M.preparationCone_eq_homogeneous]
    exact H.carrier_preparation_iff C c hm hcenter z
  have hDecPos (A : Mat (Cube.Index d)) (hA : A.PosSemidef) :
      dec A ∈ M.preparationCone := by
    apply (hPos (dec A)).mp
    rw [hEnc, hDec]
    exact (G.Phi_psd_iff _).mpr (G.q_cone hA)
  have hTrace (z : ℝ × V) : tr (enc z) = z.1 := by
    rw [hEnc, G.tr_Phi, hLmass]
  have hWeight (p : M.state.extremePoints ℝ) (z : ℝ × V) :
      weight (pa p).val (L z) = homogenizeEffect (M.effect p) z := by
    have h := H.carrier_assigned_effect C c hm hcenter (M.preparedPure p) z
    change homogenizeEffect (M.effect (M.originalPure (M.preparedPure p))) z =
      weight (pa p).val (L z) at h
    simpa only [M.original_prepared] using h.symm
  have hEffect (p : M.state.extremePoints ℝ) (z : ℝ × V) :
      tr (enc z * G.proj (pa p).val) = homogenizeEffect (M.effect p) z := by
    rw [hEnc, G.tr_A_proj, G.q_Phi, hWeight]
  have hEmb (z : ℝ × V) : R.embed z = enc z := rfl
  have hRet (A : Mat (Cube.Index d)) : R.retract A = dec A := rfl
  have hBranch (v : UnitAxis d) (a : Bool) (A : Mat (Cube.Index d))
      (hA : A.PosSemidef) : (R.carrierStep v a A).PosSemidef := by
    change (G.luders (signedAxis v a).val A).PosSemidef
    exact G.luders_psd _ hA
  refine ⟨d, ⟨{
    coord := L
    encode := enc
    decode := dec
    pureAxis := pa
    representation := R
    dimension_pos := S.coordinate_dim_pos C c hm hcenter H.nonempty
    coord_mass := hLmass
    encode_coord := hEnc
    decode_coord := hDec
    decode_encode := hSplit
    encode_positive := hPos
    decode_positive := hDecPos
    encode_mass := hTrace
    decode_mass := ?_
    normalized_state := ?_
    pure_axis_coord := fun _ => rfl
    pure_effect := hEffect
    affine_effect := ?_
    representation_eq := rfl
    representation_embed := hEmb
    representation_retract := hRet
    positive_branch := hBranch
    boundary_branch_positive := ?_
    pure_yes_update := ?_
    coordinate_record_law := ?_
    record_law := ?_
    embedded_record_law := ?_ }⟩⟩
  · intro A
    have hh := congrArg Prod.fst (hDec A)
    rw [hLmass] at hh
    exact hh
  · intro x
    rw [hPos, hTrace, M.capstone_prepare_mem_cone]
    simp [prepare_apply]
  · intro p x
    rw [hEffect, homogenizeEffect_prepare]
  · intro v a z hz
    have h := hBranch v a (enc z) ((hPos z).mpr hz)
    apply (hPos (R.boundaryStep v a z)).mp
    rw [← hEmb, ← R.embed_step, hEmb]
    exact h
  · intro p z
    change L.symm (T (pa p).val (L z)) =
      homogenizeEffect (M.effect p) z • prepare (p : V)
    have he : T (pa p).val (L z) =
        weight (pa p).val (L z) • L (prepare (p : V)) := by
      apply Prod.ext
      · change weight (pa p).val (L z) =
          weight (pa p).val (L z) * (L (prepare (p : V))).1
        rw [hLmass]
        simp [prepare_apply]
      · rfl
    rw [he, map_smul, L.symm_apply_apply, hWeight]
  · intro k p record A
    rw [hDec]
    exact G.adaptive_record_law p record A
  · intro k p record A
    rw [← hRet A]
    exact R.retract_law p record A
  · intro k p record z
    rw [← hEmb z]
    exact R.embed_law p record z

end AffineReciprocalModel

end
end Obelisk.Substrate.Operational
