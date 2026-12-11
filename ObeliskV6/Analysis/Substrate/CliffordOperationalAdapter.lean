import ObeliskV6.Analysis.Substrate.OperationalReconstruction
import ObeliskV6.Analysis.Substrate.OperationalModel
import ObeliskV6.Analysis.Substrate.OperationalAffineModel
import ObeliskV6.Analysis.Substrate.CliffordCubeMatrix
import ObeliskV6.Analysis.Substrate.CliffordCarrierPositive

/-!
# Adapter from the reconstructed operational model to the explicit Clifford carrier

Mathlib + `ObeliskV6.Analysis.Substrate.OperationalReconstruction`.

**The stated choice.** Given a finite-dimensional `ReciprocalModel E` (or `SpectralBody B`),
equips the derived tangent hyperplane `Tangent = ker mass` with an orthonormal basis `U` for the
response-derived positive form `tangentForm = 2 B` (`exists_coordinates`, `exists_carrier_chart`)
and maps `z ↦ L z = (mass z, U (z - mass z • c))` around the derived neutral state `c`.

Proves `dot (L x).2 (L y).2 = 2 * B x y - mass x * mass y` (`coordinate_pair`), identifies the
reconstructed `preparationCone`, normalized `state` body, `pure` unit axes, and assigned pure
effects with `Cone`, `dot ≤ 1`, `dot = 1`, and `weight` (`coordinate_cone`, `coordinate_state`,
`pure_unit_axis`, `assigned_response`), and realizes the concrete matrix encoding and decoding
`encode` / `decode` via `Cube.balancedCube` (`decode_encode`, `encode_positive`,
`carrier_preparation_iff`, `carrier_assigned_effect`).
-/

namespace Obelisk.Substrate.Operational

open Obelisk.Substrate.CliffordCarrier
open scoped BigOperators InnerProductSpace ComplexOrder

noncomputable section

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable {B : LinearMap.BilinForm ℝ E}

namespace SpectralBody

variable (D : SpectralBody B)

abbrev Tangent := D.mass.ker

def centered (c : E) (hc : D.mass c = 1) (x : E) : D.Tangent :=
  ⟨x - D.mass x • c, by
    change D.mass (x - D.mass x • c) = 0
    simp [hc]⟩

/-- An orthonormal chart for the response-derived pairing; d is its true dimension. -/
structure Coordinates (d : Nat) where
  U : D.Tangent ≃ₗ[ℝ] Contrast d
  isometric : ∀ v w, dot (U v) (U w) = 2 * B v w

variable [FiniteDimensional ℝ E]

/-- Install the derived positive bilinear form locally and choose its orthonormal basis.
The original vector-space structure is used without modification. -/
theorem exists_coordinates :
    Nonempty (D.Coordinates (Module.finrank ℝ D.Tangent)) := by
  let C : InnerProductSpace.Core ℝ D.Tangent :=
    { inner := fun v w => D.tangentForm v w
      conj_inner_symm := by
        intro v w
        simpa using D.tangentForm_symm w v
      re_inner_nonneg := by
        intro v
        by_cases h : v = 0
        · subst v; simp
        · exact (D.tangentForm_pos v h).le
      add_left := by
        intro x y z
        simp [map_add, LinearMap.add_apply]
      smul_left := by
        intro x y r
        simp [map_smul, LinearMap.smul_apply, smul_eq_mul]
      definite := by
        intro x hx
        by_contra h
        exact (ne_of_gt (D.tangentForm_pos x h)) hx }
  letI : NormedAddCommGroup D.Tangent := C.toNormedAddCommGroup
  letI : InnerProductSpace ℝ D.Tangent := InnerProductSpace.ofCore { C with }
  let b := stdOrthonormalBasis ℝ D.Tangent
  refine ⟨⟨b.toBasis.equivFun, ?_⟩⟩
  intro v w
  have h := b.sum_inner_mul_inner v w
  calc
    dot (b.toBasis.equivFun v) (b.toBasis.equivFun w) =
        ∑ i, ⟪v, b i⟫_ℝ * ⟪b i, w⟫_ℝ := by
      unfold dot
      apply Finset.sum_congr rfl
      intro i _
      rw [Module.Basis.equivFun_apply, Module.Basis.equivFun_apply,
        b.coe_toBasis_repr_apply, b.coe_toBasis_repr_apply,
        b.repr_apply_apply, b.repr_apply_apply, real_inner_comm (b i) v]
    _ = D.tangentForm v w := h
    _ = 2 * B v w := D.tangentForm_apply v w

variable {d : Nat} (C : D.Coordinates d)
variable (c : E) (hc : D.mass c = 1)
variable (hcenter : ∀ z, B c z = D.mass z / 2)

def L (z : E) : Boundary d :=
  (D.mass z, C.U (D.centered c hc z))

def LInv (z : Boundary d) : E := z.1 • c + (C.U.symm z.2 : E)

omit [FiniteDimensional ℝ E] in
theorem LInv_L (z : E) : D.LInv C c (D.L C c hc z) = z := by
  unfold LInv L
  rw [C.U.symm_apply_apply]
  change D.mass z • c + (z - D.mass z • c) = z
  abel

omit [FiniteDimensional ℝ E] in
theorem L_LInv (z : Boundary d) : D.L C c hc (D.LInv C c z) = z := by
  have hm : D.mass (D.LInv C c z) = z.1 := by
    have hk : D.mass (C.U.symm z.2 : E) = 0 := (C.U.symm z.2).property
    simp [LInv, hc, hk]
  apply Prod.ext hm
  change C.U (D.centered c hc (D.LInv C c z)) = z.2
  have he : D.centered c hc (D.LInv C c z) = C.U.symm z.2 := by
    apply Subtype.ext
    change D.LInv C c z - D.mass (D.LInv C c z) • c = (C.U.symm z.2 : E)
    rw [hm]
    unfold LInv
    abel
  rw [he, C.U.apply_symm_apply]

include hcenter in
/-- The mass direction and contrast direction are derived from the same pairing. -/
theorem coordinate_pair (x y : E) :
    dot (D.L C c hc x).2 (D.L C c hc y).2 =
      2 * B x y - D.mass x * D.mass y := by
  change dot (C.U (D.centered c hc x)) (C.U (D.centered c hc y)) = _
  rw [C.isometric]
  change 2 * B (x - D.mass x • c) (y - D.mass y • c) = _
  have hcc := hcenter c
  rw [hc] at hcc
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [D.symmetric x c, hcenter x, hcenter y, hcc]
  ring

include hcenter in
theorem coordinate_cone (z : E) :
    Cone (D.L C c hc z) ↔ 0 ≤ D.mass z ∧ B z z ≤ (D.mass z)^2 := by
  unfold Cone
  rw [D.coordinate_pair C c hc hcenter z z]
  change (0 ≤ D.mass z ∧ 2 * B z z - D.mass z * D.mass z ≤ (D.mass z)^2) ↔ _
  constructor <;> rintro ⟨h₁,h₂⟩ <;> refine ⟨h₁,?_⟩ <;> nlinarith

include hcenter in
theorem coordinate_state (z : E) :
    z ∈ D.state ↔ (D.L C c hc z).1 = 1 ∧ dot (D.L C c hc z).2 (D.L C c hc z).2 ≤ 1 := by
  rw [D.state_iff, D.coordinate_pair C c hc hcenter z z]
  change (D.mass z = 1 ∧ B z z ≤ 1) ↔
    (D.mass z = 1 ∧ 2*B z z-D.mass z*D.mass z ≤ 1)
  constructor <;> rintro ⟨hm,hq⟩ <;> refine ⟨hm,?_⟩ <;> rw [hm] at * <;> linarith

include hcenter in
theorem pure_unit_axis (p : E) (hp : p ∈ D.pure) :
    dot (D.L C c hc p).2 (D.L C c hc p).2 = 1 := by
  have h := (D.pure_iff p).mp hp
  rw [D.coordinate_pair C c hc hcenter p p, h.1, h.2]
  norm_num

include hcenter in
theorem assigned_response (p z : E) (hp : p ∈ D.pure) :
    B p z = weight (D.L C c hc p).2 (D.L C c hc z) := by
  unfold weight
  rw [dot_comm, D.coordinate_pair C c hc hcenter p z]
  have hm := D.normalized p (D.pure_state hp)
  change B p z = (D.mass z + (2 * B p z - D.mass p * D.mass z))/2
  rw [hm]
  ring

include C c hc hcenter in
theorem coordinate_dim_pos (h : D.state.Nonempty) : 0 < d := by
  obtain ⟨z,hz⟩ := h
  obtain ⟨p,hp,q,hq,a,ha,ha1,hpq,heq⟩ := D.spectral z hz
  have hu := D.pure_unit_axis C c hc hcenter p hp
  by_contra hd
  have hd0 : d = 0 := by omega
  subst d
  simp [dot] at hu

/-- The original unnormalized state has a positive matrix representative exactly
when it belongs to the derived preparation cone. -/
def encode (z : E) : Mat (Cube.Index d) :=
  (Cube.balancedCube d).Phi (D.L C c hc z)

def decode (A : Mat (Cube.Index d)) : E :=
  D.LInv C c ((Cube.balancedCube d).q A)

theorem decode_encode (z : E) :
    D.decode C c (D.encode C c hc z) = z := by
  unfold decode encode
  rw [BalancedData.q_Phi, D.LInv_L]

include hcenter in
theorem encode_positive (z : E) :
    (D.encode C c hc z).PosSemidef ↔
      0 ≤ D.mass z ∧ B z z ≤ (D.mass z)^2 := by
  unfold encode
  rw [BalancedData.Phi_psd_iff, D.coordinate_cone C c hc hcenter]

end SpectralBody

namespace ReciprocalModel

variable (M : ReciprocalModel E) [FiniteDimensional ℝ E]

/-- The existence of coordinates and of the center follow from the actual
reciprocal model. No metric or tomography assumption is added here. -/
theorem exists_carrier_chart :
    ∃ c : E, c ∈ M.state ∧ M.mass c = 1 ∧
      (∀ z, M.pairing c z = M.mass z / 2) ∧
      Nonempty (M.spectralBody.Coordinates (Module.finrank ℝ M.mass.ker)) := by
  obtain ⟨c,hc,hm,hcenter,_,_⟩ := M.spectralBody.exists_center_positive
  exact ⟨c,hc,hm,hcenter,M.spectralBody.exists_coordinates⟩

/-- Pull the encoded cone back to the existing preparationCone definition. -/
theorem carrier_preparation_iff {d : Nat}
    (C : M.spectralBody.Coordinates d) (c : E) (hc : M.mass c = 1)
    (hcenter : ∀ z, M.pairing c z = M.mass z / 2) (z : E) :
    (M.spectralBody.encode C c hc z).PosSemidef ↔ z ∈ M.preparationCone := by
  rw [M.spectralBody.encode_positive C c hc hcenter, M.preparationCone_iff]
  rfl

theorem carrier_assigned_effect {d : Nat}
    (C : M.spectralBody.Coordinates d) (c : E) (hc : M.mass c = 1)
    (hcenter : ∀ z, M.pairing c z = M.mass z / 2)
    (p : M.pure) (z : E) :
    M.effect p z =
      weight (M.spectralBody.L C c hc (p : E)).2 (M.spectralBody.L C c hc z) := by
  rw [← M.pairing_generator]
  exact M.spectralBody.assigned_response C c hc hcenter p z p.property

end ReciprocalModel

end
end Obelisk.Substrate.Operational
