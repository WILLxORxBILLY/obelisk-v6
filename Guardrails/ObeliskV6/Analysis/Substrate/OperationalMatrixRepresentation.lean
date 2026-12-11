import ObeliskV6.Analysis.Substrate.OperationalMatrixRepresentation

/-! # Guard entries for `ObeliskV6.Analysis.Substrate.OperationalMatrixRepresentation`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Substrate.OperationalMatrixRepresentation — `ObeliskV6/Analysis/Substrate/OperationalMatrixRepresentation.lean` -/

/--
info: def Obelisk.Substrate.CliffordCarrier.BalancedData.phiLinear.{u_1} : {d : ℕ} →
  {ι : Type u_1} →
    [inst : Fintype ι] →
      [inst_1 : DecidableEq ι] →
        Obelisk.Substrate.CliffordCarrier.BalancedData d ι →
          Obelisk.Substrate.CliffordCarrier.Boundary d →ₗ[ℝ] Obelisk.Substrate.CliffordCarrier.Mat ι :=
fun {d : ℕ} {ι : Type u_1} [Fintype ι] [DecidableEq ι] (D : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) =>
  { toFun := D.Phi, map_add' := ⋯, map_smul' := ⋯ }
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordCarrier.BalancedData.phiLinear

/--
info: def Obelisk.Substrate.CliffordCarrier.BalancedData.qLinear.{u_1} : {d : ℕ} →
  {ι : Type u_1} →
    [inst : Fintype ι] →
      [inst_1 : DecidableEq ι] →
        Obelisk.Substrate.CliffordCarrier.BalancedData d ι →
          Obelisk.Substrate.CliffordCarrier.Mat ι →ₗ[ℝ] Obelisk.Substrate.CliffordCarrier.Boundary d :=
fun {d : ℕ} {ι : Type u_1} [Fintype ι] [DecidableEq ι] (D : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) =>
  { toFun := D.q, map_add' := ⋯, map_smul' := ⋯ }
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordCarrier.BalancedData.qLinear

/--
info: 'Obelisk.Substrate.CliffordCarrier.BalancedData.phiLinear_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.BalancedData.phiLinear_apply

/--
info: Obelisk.Substrate.CliffordCarrier.BalancedData.phiLinear_apply.{u_1} {d : ℕ} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  (D : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) (z : Obelisk.Substrate.CliffordCarrier.Boundary d) :
  (D.phiLinear : Obelisk.Substrate.CliffordCarrier.Boundary d → Obelisk.Substrate.CliffordCarrier.Mat ι) z = D.Phi z
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.BalancedData.phiLinear_apply

/--
info: 'Obelisk.Substrate.CliffordCarrier.BalancedData.qLinear_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordCarrier.BalancedData.qLinear_apply

/--
info: Obelisk.Substrate.CliffordCarrier.BalancedData.qLinear_apply.{u_1} {d : ℕ} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  (D : Obelisk.Substrate.CliffordCarrier.BalancedData d ι) (A : Obelisk.Substrate.CliffordCarrier.Mat ι) :
  (D.qLinear : Obelisk.Substrate.CliffordCarrier.Mat ι → Obelisk.Substrate.CliffordCarrier.Boundary d) A = D.q A
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordCarrier.BalancedData.qLinear_apply

/--
info: def Obelisk.Substrate.Operational.SpectralBody.chartLinearEquiv.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] →
    [inst_1 : Module ℝ E] →
      {B : LinearMap.BilinForm ℝ E} →
        (D : Obelisk.Substrate.Operational.SpectralBody B) →
          {d : ℕ} →
            D.Coordinates d → (c : E) → (D.mass : E → ℝ) c = 1 → E ≃ₗ[ℝ] Obelisk.Substrate.CliffordCarrier.Boundary d :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] {B : LinearMap.BilinForm ℝ E}
    (D : Obelisk.Substrate.Operational.SpectralBody B) {d : ℕ} (C : D.Coordinates d) (c : E)
    (hc : (D.mass : E → ℝ) c = 1) =>
  { toFun := D.L C c hc, map_add' := ⋯, map_smul' := ⋯, invFun := D.LInv C c, left_inv := ⋯, right_inv := ⋯ }
-/
#guard_msgs in
#print Obelisk.Substrate.Operational.SpectralBody.chartLinearEquiv

/--
info: 'Obelisk.Substrate.Operational.SpectralBody.chartLinearEquiv_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.SpectralBody.chartLinearEquiv_apply

/--
info: Obelisk.Substrate.Operational.SpectralBody.chartLinearEquiv_apply.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  {B : LinearMap.BilinForm ℝ E} (D : Obelisk.Substrate.Operational.SpectralBody B) {d : ℕ} (C : D.Coordinates d) (c : E)
  (hc : (D.mass : E → ℝ) c = 1) (z : E) :
  (D.chartLinearEquiv C c hc : E → Obelisk.Substrate.CliffordCarrier.Boundary d) z = D.L C c hc z
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.SpectralBody.chartLinearEquiv_apply

/--
info: 'Obelisk.Substrate.Operational.SpectralBody.chartLinearEquiv_symm_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.SpectralBody.chartLinearEquiv_symm_apply

/--
info: Obelisk.Substrate.Operational.SpectralBody.chartLinearEquiv_symm_apply.{u_1} {E : Type u_1} [AddCommGroup E]
  [Module ℝ E] {B : LinearMap.BilinForm ℝ E} (D : Obelisk.Substrate.Operational.SpectralBody B) {d : ℕ}
  (C : D.Coordinates d) (c : E) (hc : (D.mass : E → ℝ) c = 1) (z : Obelisk.Substrate.CliffordCarrier.Boundary d) :
  ((D.chartLinearEquiv C c hc).symm : Obelisk.Substrate.CliffordCarrier.Boundary d → E) z = D.LInv C c z
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.SpectralBody.chartLinearEquiv_symm_apply

/--
info: def Obelisk.Substrate.Operational.pullbackCubeRepresentation.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] →
    [inst_1 : Module ℝ E] →
      {d : ℕ} →
        (E ≃ₗ[ℝ] Obelisk.Substrate.CliffordCarrier.Boundary d) →
          ObeliskV6.Forms.AdaptiveProtocol.Representation E
            (Obelisk.Substrate.CliffordCarrier.Mat (Obelisk.Substrate.CliffordCarrier.Cube.Index d))
            (Obelisk.Substrate.CliffordCarrier.UnitAxis d) Bool (Obelisk.Substrate.CliffordCarrier.Boundary d) ℝ :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] {d : ℕ} (L : E ≃ₗ[ℝ] Obelisk.Substrate.CliffordCarrier.Boundary d) =>
  let R := (Obelisk.Substrate.CliffordCarrier.Cube.balancedCube d).representation;
  {
    boundaryStep := fun (v : Obelisk.Substrate.CliffordCarrier.UnitAxis d) (a : Bool) (z : E) =>
      (L.symm : Obelisk.Substrate.CliffordCarrier.Boundary d → E)
        (R.boundaryStep v a ((L : E → Obelisk.Substrate.CliffordCarrier.Boundary d) z)),
    carrierStep := R.carrierStep,
    boundaryObserve := fun (e : Obelisk.Substrate.CliffordCarrier.Boundary d) (z : E) =>
      R.boundaryObserve e ((L : E → Obelisk.Substrate.CliffordCarrier.Boundary d) z),
    carrierObserve := R.carrierObserve,
    embed := fun (z : E) => R.embed ((L : E → Obelisk.Substrate.CliffordCarrier.Boundary d) z),
    retract := fun (A : Obelisk.Substrate.CliffordCarrier.Mat (Obelisk.Substrate.CliffordCarrier.Cube.Index d)) =>
      (L.symm : Obelisk.Substrate.CliffordCarrier.Boundary d → E) (R.retract A),
    retract_embed := ⋯, embed_step := ⋯, retract_step := ⋯, observe_retract := ⋯ }
-/
#guard_msgs in
#print Obelisk.Substrate.Operational.pullbackCubeRepresentation

/--
info: 'Obelisk.Substrate.Operational.AffineReciprocalModel.capstone_prepare_mem_cone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.AffineReciprocalModel.capstone_prepare_mem_cone

/--
info: Obelisk.Substrate.Operational.AffineReciprocalModel.capstone_prepare_mem_cone.{u_1} {V : Type u_1} [AddCommGroup V]
  [Module ℝ V] (M : Obelisk.Substrate.Operational.AffineReciprocalModel V) (x : V) :
  (Obelisk.Substrate.Operational.prepare : V → ℝ × V) x ∈ M.preparationCone ↔ x ∈ M.state
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.AffineReciprocalModel.capstone_prepare_mem_cone

/--
info: structure Obelisk.Substrate.Operational.AffineReciprocalModel.OperationalMatrixData.{u_1} {V : Type u_1}
  [AddCommGroup V] [Module ℝ V] (M : Obelisk.Substrate.Operational.AffineReciprocalModel V) (d : ℕ) : Type u_1
number of parameters: 5
fields:
  Obelisk.Substrate.Operational.AffineReciprocalModel.OperationalMatrixData.coord : (ℝ × V) ≃ₗ[ℝ]
      Obelisk.Substrate.CliffordCarrier.Boundary d
  Obelisk.Substrate.Operational.AffineReciprocalModel.OperationalMatrixData.encode : ℝ × V →ₗ[ℝ]
      Obelisk.Substrate.CliffordCarrier.Mat (Obelisk.Substrate.CliffordCarrier.Cube.Index d)
  Obelisk.Substrate.Operational.AffineReciprocalModel.OperationalMatrixData.decode : Obelisk.Substrate.CliffordCarrier.Mat
        (Obelisk.Substrate.CliffordCarrier.Cube.Index d) →ₗ[ℝ]
      ℝ × V
  Obelisk.Substrate.Operational.AffineReciprocalModel.OperationalMatrixData.pureAxis : (↑(Set.extremePoints ℝ M.state) :
        Type u_1) →
      Obelisk.Substrate.CliffordCarrier.UnitAxis d
  Obelisk.Substrate.Operational.AffineReciprocalModel.OperationalMatrixData.representation : ObeliskV6.Forms.AdaptiveProtocol.Representation
      (ℝ × V) (Obelisk.Substrate.CliffordCarrier.Mat (Obelisk.Substrate.CliffordCarrier.Cube.Index d))
      (Obelisk.Substrate.CliffordCarrier.UnitAxis d) Bool (Obelisk.Substrate.CliffordCarrier.Boundary d) ℝ
  Obelisk.Substrate.Operational.AffineReciprocalModel.OperationalMatrixData.dimension_pos : 0 < d
  Obelisk.Substrate.Operational.AffineReciprocalModel.OperationalMatrixData.coord_mass : ∀ (z : ℝ × V),
      ((self.coord : ℝ × V → Obelisk.Substrate.CliffordCarrier.Boundary d) z).1 = z.1
  Obelisk.Substrate.Operational.AffineReciprocalModel.OperationalMatrixData.encode_coord : ∀ (z : ℝ × V),
      (self.encode : ℝ × V → Obelisk.Substrate.CliffordCarrier.Mat (Obelisk.Substrate.CliffordCarrier.Cube.Index d)) z =
        (Obelisk.Substrate.CliffordCarrier.Cube.balancedCube d).Phi
          ((self.coord : ℝ × V → Obelisk.Substrate.CliffordCarrier.Boundary d) z)
  Obelisk.Substrate.Operational.AffineReciprocalModel.OperationalMatrixData.decode_coord : ∀
      (A : Obelisk.Substrate.CliffordCarrier.Mat (Obelisk.Substrate.CliffordCarrier.Cube.Index d)),
      (self.coord : ℝ × V → Obelisk.Substrate.CliffordCarrier.Boundary d)
          ((self.decode :
              Obelisk.Substrate.CliffordCarrier.Mat (Obelisk.Substrate.CliffordCarrier.Cube.Index d) → ℝ × V)
            A) =
        (Obelisk.Substrate.CliffordCarrier.Cube.balancedCube d).q A
  Obelisk.Substrate.Operational.AffineReciprocalModel.OperationalMatrixData.decode_encode : self.decode ∘ₗ self.encode =
      LinearMap.id
  Obelisk.Substrate.Operational.AffineReciprocalModel.OperationalMatrixData.encode_positive : ∀ (z : ℝ × V),
      Matrix.PosSemidef
          ((self.encode :
              ℝ × V → Obelisk.Substrate.CliffordCarrier.Mat (Obelisk.Substrate.CliffordCarrier.Cube.Index d))
            z) ↔
        z ∈ M.preparationCone
  Obelisk.Substrate.Operational.AffineReciprocalModel.OperationalMatrixData.decode_positive : ∀
      (A : Obelisk.Substrate.CliffordCarrier.Mat (Obelisk.Substrate.CliffordCarrier.Cube.Index d)),
      Matrix.PosSemidef A →
        (self.decode : Obelisk.Substrate.CliffordCarrier.Mat (Obelisk.Substrate.CliffordCarrier.Cube.Index d) → ℝ × V)
            A ∈
          M.preparationCone
  Obelisk.Substrate.Operational.AffineReciprocalModel.OperationalMatrixData.encode_mass : ∀ (z : ℝ × V),
      Obelisk.Substrate.CliffordCarrier.tr
          ((self.encode :
              ℝ × V → Obelisk.Substrate.CliffordCarrier.Mat (Obelisk.Substrate.CliffordCarrier.Cube.Index d))
            z) =
        z.1
  Obelisk.Substrate.Operational.AffineReciprocalModel.OperationalMatrixData.decode_mass : ∀
      (A : Obelisk.Substrate.CliffordCarrier.Mat (Obelisk.Substrate.CliffordCarrier.Cube.Index d)),
      ((self.decode : Obelisk.Substrate.CliffordCarrier.Mat (Obelisk.Substrate.CliffordCarrier.Cube.Index d) → ℝ × V)
            A).1 =
        Obelisk.Substrate.CliffordCarrier.tr A
  Obelisk.Substrate.Operational.AffineReciprocalModel.OperationalMatrixData.normalized_state : ∀ (x : V),
      x ∈ M.state ↔
        Matrix.PosSemidef
            ((self.encode :
                ℝ × V → Obelisk.Substrate.CliffordCarrier.Mat (Obelisk.Substrate.CliffordCarrier.Cube.Index d))
              ((Obelisk.Substrate.Operational.prepare : V → ℝ × V) x)) ∧
          Obelisk.Substrate.CliffordCarrier.tr
              ((self.encode :
                  ℝ × V → Obelisk.Substrate.CliffordCarrier.Mat (Obelisk.Substrate.CliffordCarrier.Cube.Index d))
                ((Obelisk.Substrate.Operational.prepare : V → ℝ × V) x)) =
            1
  Obelisk.Substrate.Operational.AffineReciprocalModel.OperationalMatrixData.pure_axis_coord : ∀
      (p : (↑(Set.extremePoints ℝ M.state) : Type u_1)),
      (↑(self.pureAxis p) : Obelisk.Substrate.CliffordCarrier.Contrast d) =
        ((self.coord : ℝ × V → Obelisk.Substrate.CliffordCarrier.Boundary d)
            ((Obelisk.Substrate.Operational.prepare : V → ℝ × V) (↑p : V))).2
  Obelisk.Substrate.Operational.AffineReciprocalModel.OperationalMatrixData.pure_effect : ∀
      (p : (↑(Set.extremePoints ℝ M.state) : Type u_1)) (z : ℝ × V),
      Obelisk.Substrate.CliffordCarrier.tr
          ((self.encode :
                ℝ × V → Obelisk.Substrate.CliffordCarrier.Mat (Obelisk.Substrate.CliffordCarrier.Cube.Index d))
              z *
            (Obelisk.Substrate.CliffordCarrier.Cube.balancedCube d).proj
              (↑(self.pureAxis p) : Obelisk.Substrate.CliffordCarrier.Contrast d)) =
        (Obelisk.Substrate.Operational.homogenizeEffect (M.effect p) : ℝ × V → ℝ) z
  Obelisk.Substrate.Operational.AffineReciprocalModel.OperationalMatrixData.affine_effect : ∀
      (p : (↑(Set.extremePoints ℝ M.state) : Type u_1)) (x : V),
      Obelisk.Substrate.CliffordCarrier.tr
          ((self.encode :
                ℝ × V → Obelisk.Substrate.CliffordCarrier.Mat (Obelisk.Substrate.CliffordCarrier.Cube.Index d))
              ((Obelisk.Substrate.Operational.prepare : V → ℝ × V) x) *
            (Obelisk.Substrate.CliffordCarrier.Cube.balancedCube d).proj
              (↑(self.pureAxis p) : Obelisk.Substrate.CliffordCarrier.Contrast d)) =
        (M.effect p : V → ℝ) x
  Obelisk.Substrate.Operational.AffineReciprocalModel.OperationalMatrixData.representation_eq : self.representation =
      Obelisk.Substrate.Operational.pullbackCubeRepresentation self.coord
  Obelisk.Substrate.Operational.AffineReciprocalModel.OperationalMatrixData.representation_embed : ∀ (z : ℝ × V),
      self.representation.embed z =
        (self.encode : ℝ × V → Obelisk.Substrate.CliffordCarrier.Mat (Obelisk.Substrate.CliffordCarrier.Cube.Index d)) z
  Obelisk.Substrate.Operational.AffineReciprocalModel.OperationalMatrixData.representation_retract : ∀
      (A : Obelisk.Substrate.CliffordCarrier.Mat (Obelisk.Substrate.CliffordCarrier.Cube.Index d)),
      self.representation.retract A =
        (self.decode : Obelisk.Substrate.CliffordCarrier.Mat (Obelisk.Substrate.CliffordCarrier.Cube.Index d) → ℝ × V) A
  Obelisk.Substrate.Operational.AffineReciprocalModel.OperationalMatrixData.positive_branch : ∀
      (v : Obelisk.Substrate.CliffordCarrier.UnitAxis d) (a : Bool)
      (A : Obelisk.Substrate.CliffordCarrier.Mat (Obelisk.Substrate.CliffordCarrier.Cube.Index d)),
      Matrix.PosSemidef A → Matrix.PosSemidef (self.representation.carrierStep v a A)
  Obelisk.Substrate.Operational.AffineReciprocalModel.OperationalMatrixData.boundary_branch_positive : ∀
      (v : Obelisk.Substrate.CliffordCarrier.UnitAxis d) (a : Bool),
      ∀ z ∈ M.preparationCone, self.representation.boundaryStep v a z ∈ M.preparationCone
  Obelisk.Substrate.Operational.AffineReciprocalModel.OperationalMatrixData.pure_yes_update : ∀
      (p : (↑(Set.extremePoints ℝ M.state) : Type u_1)) (z : ℝ × V),
      self.representation.boundaryStep (self.pureAxis p) true z =
        (Obelisk.Substrate.Operational.homogenizeEffect (M.effect p) : ℝ × V → ℝ) z •
          (Obelisk.Substrate.Operational.prepare : V → ℝ × V) (↑p : V)
  Obelisk.Substrate.Operational.AffineReciprocalModel.OperationalMatrixData.coordinate_record_law : ∀ (k : ℕ)
      (p :
        ObeliskV6.Forms.AdaptiveProtocol.Protocol (Obelisk.Substrate.CliffordCarrier.UnitAxis d) Bool
          (Obelisk.Substrate.CliffordCarrier.Boundary d) k)
      (record : List Bool) (A : Obelisk.Substrate.CliffordCarrier.Mat (Obelisk.Substrate.CliffordCarrier.Cube.Index d)),
      (Obelisk.Substrate.CliffordCarrier.Cube.balancedCube d).representation.carrierLaw p record A =
        (Obelisk.Substrate.CliffordCarrier.Cube.balancedCube d).representation.boundaryLaw p record
          ((self.coord : ℝ × V → Obelisk.Substrate.CliffordCarrier.Boundary d)
            ((self.decode :
                Obelisk.Substrate.CliffordCarrier.Mat (Obelisk.Substrate.CliffordCarrier.Cube.Index d) → ℝ × V)
              A))
  Obelisk.Substrate.Operational.AffineReciprocalModel.OperationalMatrixData.record_law : ∀ (k : ℕ)
      (p :
        ObeliskV6.Forms.AdaptiveProtocol.Protocol (Obelisk.Substrate.CliffordCarrier.UnitAxis d) Bool
          (Obelisk.Substrate.CliffordCarrier.Boundary d) k)
      (record : List Bool) (A : Obelisk.Substrate.CliffordCarrier.Mat (Obelisk.Substrate.CliffordCarrier.Cube.Index d)),
      self.representation.carrierLaw p record A =
        self.representation.boundaryLaw p record
          ((self.decode :
              Obelisk.Substrate.CliffordCarrier.Mat (Obelisk.Substrate.CliffordCarrier.Cube.Index d) → ℝ × V)
            A)
  Obelisk.Substrate.Operational.AffineReciprocalModel.OperationalMatrixData.embedded_record_law : ∀ (k : ℕ)
      (p :
        ObeliskV6.Forms.AdaptiveProtocol.Protocol (Obelisk.Substrate.CliffordCarrier.UnitAxis d) Bool
          (Obelisk.Substrate.CliffordCarrier.Boundary d) k)
      (record : List Bool) (z : ℝ × V),
      self.representation.carrierLaw p record
          ((self.encode :
              ℝ × V → Obelisk.Substrate.CliffordCarrier.Mat (Obelisk.Substrate.CliffordCarrier.Cube.Index d))
            z) =
        self.representation.boundaryLaw p record z
constructor:
  Obelisk.Substrate.Operational.AffineReciprocalModel.OperationalMatrixData.mk.{u_1} {V : Type u_1} [AddCommGroup V]
    [Module ℝ V] {M : Obelisk.Substrate.Operational.AffineReciprocalModel V} {d : ℕ}
    (coord : (ℝ × V) ≃ₗ[ℝ] Obelisk.Substrate.CliffordCarrier.Boundary d)
    (encode : ℝ × V →ₗ[ℝ] Obelisk.Substrate.CliffordCarrier.Mat (Obelisk.Substrate.CliffordCarrier.Cube.Index d))
    (decode : Obelisk.Substrate.CliffordCarrier.Mat (Obelisk.Substrate.CliffordCarrier.Cube.Index d) →ₗ[ℝ] ℝ × V)
    (pureAxis : (↑(Set.extremePoints ℝ M.state) : Type u_1) → Obelisk.Substrate.CliffordCarrier.UnitAxis d)
    (representation :
      ObeliskV6.Forms.AdaptiveProtocol.Representation (ℝ × V)
        (Obelisk.Substrate.CliffordCarrier.Mat (Obelisk.Substrate.CliffordCarrier.Cube.Index d))
        (Obelisk.Substrate.CliffordCarrier.UnitAxis d) Bool (Obelisk.Substrate.CliffordCarrier.Boundary d) ℝ)
    (dimension_pos : 0 < d)
    (coord_mass : ∀ (z : ℝ × V), ((coord : ℝ × V → Obelisk.Substrate.CliffordCarrier.Boundary d) z).1 = z.1)
    (encode_coord :
      ∀ (z : ℝ × V),
        (encode : ℝ × V → Obelisk.Substrate.CliffordCarrier.Mat (Obelisk.Substrate.CliffordCarrier.Cube.Index d)) z =
          (Obelisk.Substrate.CliffordCarrier.Cube.balancedCube d).Phi
            ((coord : ℝ × V → Obelisk.Substrate.CliffordCarrier.Boundary d) z))
    (decode_coord :
      ∀ (A : Obelisk.Substrate.CliffordCarrier.Mat (Obelisk.Substrate.CliffordCarrier.Cube.Index d)),
        (coord : ℝ × V → Obelisk.Substrate.CliffordCarrier.Boundary d)
            ((decode : Obelisk.Substrate.CliffordCarrier.Mat (Obelisk.Substrate.CliffordCarrier.Cube.Index d) → ℝ × V)
              A) =
          (Obelisk.Substrate.CliffordCarrier.Cube.balancedCube d).q A)
    (decode_encode : decode ∘ₗ encode = LinearMap.id)
    (encode_positive :
      ∀ (z : ℝ × V),
        Matrix.PosSemidef
            ((encode : ℝ × V → Obelisk.Substrate.CliffordCarrier.Mat (Obelisk.Substrate.CliffordCarrier.Cube.Index d))
              z) ↔
          z ∈ M.preparationCone)
    (decode_positive :
      ∀ (A : Obelisk.Substrate.CliffordCarrier.Mat (Obelisk.Substrate.CliffordCarrier.Cube.Index d)),
        Matrix.PosSemidef A →
          (decode : Obelisk.Substrate.CliffordCarrier.Mat (Obelisk.Substrate.CliffordCarrier.Cube.Index d) → ℝ × V) A ∈
            M.preparationCone)
    (encode_mass :
      ∀ (z : ℝ × V),
        Obelisk.Substrate.CliffordCarrier.tr
            ((encode : ℝ × V → Obelisk.Substrate.CliffordCarrier.Mat (Obelisk.Substrate.CliffordCarrier.Cube.Index d))
              z) =
          z.1)
    (decode_mass :
      ∀ (A : Obelisk.Substrate.CliffordCarrier.Mat (Obelisk.Substrate.CliffordCarrier.Cube.Index d)),
        ((decode : Obelisk.Substrate.CliffordCarrier.Mat (Obelisk.Substrate.CliffordCarrier.Cube.Index d) → ℝ × V)
              A).1 =
          Obelisk.Substrate.CliffordCarrier.tr A)
    (normalized_state :
      ∀ (x : V),
        x ∈ M.state ↔
          Matrix.PosSemidef
              ((encode : ℝ × V → Obelisk.Substrate.CliffordCarrier.Mat (Obelisk.Substrate.CliffordCarrier.Cube.Index d))
                ((Obelisk.Substrate.Operational.prepare : V → ℝ × V) x)) ∧
            Obelisk.Substrate.CliffordCarrier.tr
                ((encode :
                    ℝ × V → Obelisk.Substrate.CliffordCarrier.Mat (Obelisk.Substrate.CliffordCarrier.Cube.Index d))
                  ((Obelisk.Substrate.Operational.prepare : V → ℝ × V) x)) =
              1)
    (pure_axis_coord :
      ∀ (p : (↑(Set.extremePoints ℝ M.state) : Type u_1)),
        (↑(pureAxis p) : Obelisk.Substrate.CliffordCarrier.Contrast d) =
          ((coord : ℝ × V → Obelisk.Substrate.CliffordCarrier.Boundary d)
              ((Obelisk.Substrate.Operational.prepare : V → ℝ × V) (↑p : V))).2)
    (pure_effect :
      ∀ (p : (↑(Set.extremePoints ℝ M.state) : Type u_1)) (z : ℝ × V),
        Obelisk.Substrate.CliffordCarrier.tr
            ((encode : ℝ × V → Obelisk.Substrate.CliffordCarrier.Mat (Obelisk.Substrate.CliffordCarrier.Cube.Index d))
                z *
              (Obelisk.Substrate.CliffordCarrier.Cube.balancedCube d).proj
                (↑(pureAxis p) : Obelisk.Substrate.CliffordCarrier.Contrast d)) =
          (Obelisk.Substrate.Operational.homogenizeEffect (M.effect p) : ℝ × V → ℝ) z)
    (affine_effect :
      ∀ (p : (↑(Set.extremePoints ℝ M.state) : Type u_1)) (x : V),
        Obelisk.Substrate.CliffordCarrier.tr
            ((encode : ℝ × V → Obelisk.Substrate.CliffordCarrier.Mat (Obelisk.Substrate.CliffordCarrier.Cube.Index d))
                ((Obelisk.Substrate.Operational.prepare : V → ℝ × V) x) *
              (Obelisk.Substrate.CliffordCarrier.Cube.balancedCube d).proj
                (↑(pureAxis p) : Obelisk.Substrate.CliffordCarrier.Contrast d)) =
          (M.effect p : V → ℝ) x)
    (representation_eq : representation = Obelisk.Substrate.Operational.pullbackCubeRepresentation coord)
    (representation_embed :
      ∀ (z : ℝ × V),
        representation.embed z =
          (encode : ℝ × V → Obelisk.Substrate.CliffordCarrier.Mat (Obelisk.Substrate.CliffordCarrier.Cube.Index d)) z)
    (representation_retract :
      ∀ (A : Obelisk.Substrate.CliffordCarrier.Mat (Obelisk.Substrate.CliffordCarrier.Cube.Index d)),
        representation.retract A =
          (decode : Obelisk.Substrate.CliffordCarrier.Mat (Obelisk.Substrate.CliffordCarrier.Cube.Index d) → ℝ × V) A)
    (positive_branch :
      ∀ (v : Obelisk.Substrate.CliffordCarrier.UnitAxis d) (a : Bool)
        (A : Obelisk.Substrate.CliffordCarrier.Mat (Obelisk.Substrate.CliffordCarrier.Cube.Index d)),
        Matrix.PosSemidef A → Matrix.PosSemidef (representation.carrierStep v a A))
    (boundary_branch_positive :
      ∀ (v : Obelisk.Substrate.CliffordCarrier.UnitAxis d) (a : Bool),
        ∀ z ∈ M.preparationCone, representation.boundaryStep v a z ∈ M.preparationCone)
    (pure_yes_update :
      ∀ (p : (↑(Set.extremePoints ℝ M.state) : Type u_1)) (z : ℝ × V),
        representation.boundaryStep (pureAxis p) true z =
          (Obelisk.Substrate.Operational.homogenizeEffect (M.effect p) : ℝ × V → ℝ) z •
            (Obelisk.Substrate.Operational.prepare : V → ℝ × V) (↑p : V))
    (coordinate_record_law :
      ∀ (k : ℕ)
        (p :
          ObeliskV6.Forms.AdaptiveProtocol.Protocol (Obelisk.Substrate.CliffordCarrier.UnitAxis d) Bool
            (Obelisk.Substrate.CliffordCarrier.Boundary d) k)
        (record : List Bool)
        (A : Obelisk.Substrate.CliffordCarrier.Mat (Obelisk.Substrate.CliffordCarrier.Cube.Index d)),
        (Obelisk.Substrate.CliffordCarrier.Cube.balancedCube d).representation.carrierLaw p record A =
          (Obelisk.Substrate.CliffordCarrier.Cube.balancedCube d).representation.boundaryLaw p record
            ((coord : ℝ × V → Obelisk.Substrate.CliffordCarrier.Boundary d)
              ((decode : Obelisk.Substrate.CliffordCarrier.Mat (Obelisk.Substrate.CliffordCarrier.Cube.Index d) → ℝ × V)
                A)))
    (record_law :
      ∀ (k : ℕ)
        (p :
          ObeliskV6.Forms.AdaptiveProtocol.Protocol (Obelisk.Substrate.CliffordCarrier.UnitAxis d) Bool
            (Obelisk.Substrate.CliffordCarrier.Boundary d) k)
        (record : List Bool)
        (A : Obelisk.Substrate.CliffordCarrier.Mat (Obelisk.Substrate.CliffordCarrier.Cube.Index d)),
        representation.carrierLaw p record A =
          representation.boundaryLaw p record
            ((decode : Obelisk.Substrate.CliffordCarrier.Mat (Obelisk.Substrate.CliffordCarrier.Cube.Index d) → ℝ × V)
              A))
    (embedded_record_law :
      ∀ (k : ℕ)
        (p :
          ObeliskV6.Forms.AdaptiveProtocol.Protocol (Obelisk.Substrate.CliffordCarrier.UnitAxis d) Bool
            (Obelisk.Substrate.CliffordCarrier.Boundary d) k)
        (record : List Bool) (z : ℝ × V),
        representation.carrierLaw p record
            ((encode : ℝ × V → Obelisk.Substrate.CliffordCarrier.Mat (Obelisk.Substrate.CliffordCarrier.Cube.Index d))
              z) =
          representation.boundaryLaw p record z) :
    M.OperationalMatrixData d
-/
#guard_msgs in
#print Obelisk.Substrate.Operational.AffineReciprocalModel.OperationalMatrixData

/--
info: 'Obelisk.Substrate.Operational.AffineReciprocalModel.exists_operationalMatrixRepresentation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.AffineReciprocalModel.exists_operationalMatrixRepresentation

/--
info: Obelisk.Substrate.Operational.AffineReciprocalModel.exists_operationalMatrixRepresentation.{u_1} {V : Type u_1}
  [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (M : Obelisk.Substrate.Operational.AffineReciprocalModel V) :
  ∃ (d : ℕ), Nonempty (M.OperationalMatrixData d)
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.AffineReciprocalModel.exists_operationalMatrixRepresentation
