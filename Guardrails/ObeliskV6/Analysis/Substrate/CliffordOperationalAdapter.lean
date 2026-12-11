import ObeliskV6.Analysis.Substrate.CliffordOperationalAdapter

/-! # Guard entries for `ObeliskV6.Analysis.Substrate.CliffordOperationalAdapter`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Substrate.CliffordOperationalAdapter — `ObeliskV6/Analysis/Substrate/CliffordOperationalAdapter.lean` -/

/--
info: @[reducible] def Obelisk.Substrate.Operational.SpectralBody.Tangent.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] →
    [inst_1 : Module ℝ E] →
      {B : LinearMap.BilinForm ℝ E} → Obelisk.Substrate.Operational.SpectralBody B → Submodule ℝ E :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] {B : LinearMap.BilinForm ℝ E}
    (D : Obelisk.Substrate.Operational.SpectralBody B) =>
  D.mass.ker
-/
#guard_msgs in
#print Obelisk.Substrate.Operational.SpectralBody.Tangent

/--
info: def Obelisk.Substrate.Operational.SpectralBody.centered.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] →
    [inst_1 : Module ℝ E] →
      {B : LinearMap.BilinForm ℝ E} →
        (D : Obelisk.Substrate.Operational.SpectralBody B) → (c : E) → (D.mass : E → ℝ) c = 1 → E → ↥D.Tangent :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] {B : LinearMap.BilinForm ℝ E}
    (D : Obelisk.Substrate.Operational.SpectralBody B) (c : E) (hc : (D.mass : E → ℝ) c = 1) (x : E) =>
  ⟨x - (D.mass : E → ℝ) x • c, ⋯⟩
-/
#guard_msgs in
#print Obelisk.Substrate.Operational.SpectralBody.centered

/--
info: structure Obelisk.Substrate.Operational.SpectralBody.Coordinates.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  {B : LinearMap.BilinForm ℝ E} (D : Obelisk.Substrate.Operational.SpectralBody B) (d : ℕ) : Type u_1
number of parameters: 6
fields:
  Obelisk.Substrate.Operational.SpectralBody.Coordinates.U : ↥D.Tangent ≃ₗ[ℝ]
      Obelisk.Substrate.CliffordCarrier.Contrast d
  Obelisk.Substrate.Operational.SpectralBody.Coordinates.isometric : ∀ (v w : ↥D.Tangent),
      Obelisk.Substrate.CliffordCarrier.dot ((self.U : ↥D.Tangent → Obelisk.Substrate.CliffordCarrier.Contrast d) v)
          ((self.U : ↥D.Tangent → Obelisk.Substrate.CliffordCarrier.Contrast d) w) =
        2 * ((B : E → E →ₗ[ℝ] ℝ) (↑v : E) : E → ℝ) (↑w : E)
constructor:
  Obelisk.Substrate.Operational.SpectralBody.Coordinates.mk.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
    {B : LinearMap.BilinForm ℝ E} {D : Obelisk.Substrate.Operational.SpectralBody B} {d : ℕ}
    (U : ↥D.Tangent ≃ₗ[ℝ] Obelisk.Substrate.CliffordCarrier.Contrast d)
    (isometric :
      ∀ (v w : ↥D.Tangent),
        Obelisk.Substrate.CliffordCarrier.dot ((U : ↥D.Tangent → Obelisk.Substrate.CliffordCarrier.Contrast d) v)
            ((U : ↥D.Tangent → Obelisk.Substrate.CliffordCarrier.Contrast d) w) =
          2 * ((B : E → E →ₗ[ℝ] ℝ) (↑v : E) : E → ℝ) (↑w : E)) :
    D.Coordinates d
-/
#guard_msgs in
#print Obelisk.Substrate.Operational.SpectralBody.Coordinates

/--
info: 'Obelisk.Substrate.Operational.SpectralBody.exists_coordinates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.SpectralBody.exists_coordinates

/--
info: Obelisk.Substrate.Operational.SpectralBody.exists_coordinates.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  {B : LinearMap.BilinForm ℝ E} (D : Obelisk.Substrate.Operational.SpectralBody B) [FiniteDimensional ℝ E] :
  Nonempty (D.Coordinates (Module.finrank ℝ ↥D.Tangent))
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.SpectralBody.exists_coordinates

/--
info: def Obelisk.Substrate.Operational.SpectralBody.L.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] →
    [inst_1 : Module ℝ E] →
      {B : LinearMap.BilinForm ℝ E} →
        (D : Obelisk.Substrate.Operational.SpectralBody B) →
          {d : ℕ} →
            D.Coordinates d → (c : E) → (D.mass : E → ℝ) c = 1 → E → Obelisk.Substrate.CliffordCarrier.Boundary d :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] {B : LinearMap.BilinForm ℝ E}
    (D : Obelisk.Substrate.Operational.SpectralBody B) {d : ℕ} (C : D.Coordinates d) (c : E)
    (hc : (D.mass : E → ℝ) c = 1) (z : E) =>
  ((D.mass : E → ℝ) z, (C.U : ↥D.Tangent → Obelisk.Substrate.CliffordCarrier.Contrast d) (D.centered c hc z))
-/
#guard_msgs in
#print Obelisk.Substrate.Operational.SpectralBody.L

/--
info: def Obelisk.Substrate.Operational.SpectralBody.LInv.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] →
    [inst_1 : Module ℝ E] →
      {B : LinearMap.BilinForm ℝ E} →
        (D : Obelisk.Substrate.Operational.SpectralBody B) →
          {d : ℕ} → D.Coordinates d → E → Obelisk.Substrate.CliffordCarrier.Boundary d → E :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] {B : LinearMap.BilinForm ℝ E}
    (D : Obelisk.Substrate.Operational.SpectralBody B) {d : ℕ} (C : D.Coordinates d) (c : E)
    (z : Obelisk.Substrate.CliffordCarrier.Boundary d) =>
  z.1 • c + (↑((C.U.symm : Obelisk.Substrate.CliffordCarrier.Contrast d → ↥D.Tangent) z.2) : E)
-/
#guard_msgs in
#print Obelisk.Substrate.Operational.SpectralBody.LInv

/--
info: 'Obelisk.Substrate.Operational.SpectralBody.LInv_L' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.SpectralBody.LInv_L

/--
info: Obelisk.Substrate.Operational.SpectralBody.LInv_L.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  {B : LinearMap.BilinForm ℝ E} (D : Obelisk.Substrate.Operational.SpectralBody B) {d : ℕ} (C : D.Coordinates d) (c : E)
  (hc : (D.mass : E → ℝ) c = 1) (z : E) : D.LInv C c (D.L C c hc z) = z
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.SpectralBody.LInv_L

/--
info: 'Obelisk.Substrate.Operational.SpectralBody.L_LInv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.SpectralBody.L_LInv

/--
info: Obelisk.Substrate.Operational.SpectralBody.L_LInv.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  {B : LinearMap.BilinForm ℝ E} (D : Obelisk.Substrate.Operational.SpectralBody B) {d : ℕ} (C : D.Coordinates d) (c : E)
  (hc : (D.mass : E → ℝ) c = 1) (z : Obelisk.Substrate.CliffordCarrier.Boundary d) : D.L C c hc (D.LInv C c z) = z
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.SpectralBody.L_LInv

/--
info: 'Obelisk.Substrate.Operational.SpectralBody.coordinate_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.SpectralBody.coordinate_pair

/--
info: Obelisk.Substrate.Operational.SpectralBody.coordinate_pair.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  {B : LinearMap.BilinForm ℝ E} (D : Obelisk.Substrate.Operational.SpectralBody B) [FiniteDimensional ℝ E] {d : ℕ}
  (C : D.Coordinates d) (c : E) (hc : (D.mass : E → ℝ) c = 1)
  (hcenter : ∀ (z : E), ((B : E → E →ₗ[ℝ] ℝ) c : E → ℝ) z = (D.mass : E → ℝ) z / 2) (x y : E) :
  Obelisk.Substrate.CliffordCarrier.dot (D.L C c hc x).2 (D.L C c hc y).2 =
    2 * ((B : E → E →ₗ[ℝ] ℝ) x : E → ℝ) y - (D.mass : E → ℝ) x * (D.mass : E → ℝ) y
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.SpectralBody.coordinate_pair

/--
info: 'Obelisk.Substrate.Operational.SpectralBody.coordinate_cone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.SpectralBody.coordinate_cone

/--
info: Obelisk.Substrate.Operational.SpectralBody.coordinate_cone.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  {B : LinearMap.BilinForm ℝ E} (D : Obelisk.Substrate.Operational.SpectralBody B) [FiniteDimensional ℝ E] {d : ℕ}
  (C : D.Coordinates d) (c : E) (hc : (D.mass : E → ℝ) c = 1)
  (hcenter : ∀ (z : E), ((B : E → E →ₗ[ℝ] ℝ) c : E → ℝ) z = (D.mass : E → ℝ) z / 2) (z : E) :
  Obelisk.Substrate.CliffordCarrier.Cone (D.L C c hc z) ↔
    0 ≤ (D.mass : E → ℝ) z ∧ ((B : E → E →ₗ[ℝ] ℝ) z : E → ℝ) z ≤ (D.mass : E → ℝ) z ^ 2
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.SpectralBody.coordinate_cone

/--
info: 'Obelisk.Substrate.Operational.SpectralBody.coordinate_state' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.SpectralBody.coordinate_state

/--
info: Obelisk.Substrate.Operational.SpectralBody.coordinate_state.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  {B : LinearMap.BilinForm ℝ E} (D : Obelisk.Substrate.Operational.SpectralBody B) [FiniteDimensional ℝ E] {d : ℕ}
  (C : D.Coordinates d) (c : E) (hc : (D.mass : E → ℝ) c = 1)
  (hcenter : ∀ (z : E), ((B : E → E →ₗ[ℝ] ℝ) c : E → ℝ) z = (D.mass : E → ℝ) z / 2) (z : E) :
  z ∈ D.state ↔ (D.L C c hc z).1 = 1 ∧ Obelisk.Substrate.CliffordCarrier.dot (D.L C c hc z).2 (D.L C c hc z).2 ≤ 1
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.SpectralBody.coordinate_state

/--
info: 'Obelisk.Substrate.Operational.SpectralBody.pure_unit_axis' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.SpectralBody.pure_unit_axis

/--
info: Obelisk.Substrate.Operational.SpectralBody.pure_unit_axis.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  {B : LinearMap.BilinForm ℝ E} (D : Obelisk.Substrate.Operational.SpectralBody B) [FiniteDimensional ℝ E] {d : ℕ}
  (C : D.Coordinates d) (c : E) (hc : (D.mass : E → ℝ) c = 1)
  (hcenter : ∀ (z : E), ((B : E → E →ₗ[ℝ] ℝ) c : E → ℝ) z = (D.mass : E → ℝ) z / 2) (p : E) (hp : p ∈ D.pure) :
  Obelisk.Substrate.CliffordCarrier.dot (D.L C c hc p).2 (D.L C c hc p).2 = 1
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.SpectralBody.pure_unit_axis

/--
info: 'Obelisk.Substrate.Operational.SpectralBody.assigned_response' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.SpectralBody.assigned_response

/--
info: Obelisk.Substrate.Operational.SpectralBody.assigned_response.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  {B : LinearMap.BilinForm ℝ E} (D : Obelisk.Substrate.Operational.SpectralBody B) [FiniteDimensional ℝ E] {d : ℕ}
  (C : D.Coordinates d) (c : E) (hc : (D.mass : E → ℝ) c = 1)
  (hcenter : ∀ (z : E), ((B : E → E →ₗ[ℝ] ℝ) c : E → ℝ) z = (D.mass : E → ℝ) z / 2) (p z : E) (hp : p ∈ D.pure) :
  ((B : E → E →ₗ[ℝ] ℝ) p : E → ℝ) z = Obelisk.Substrate.CliffordCarrier.weight (D.L C c hc p).2 (D.L C c hc z)
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.SpectralBody.assigned_response

/--
info: 'Obelisk.Substrate.Operational.SpectralBody.coordinate_dim_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.SpectralBody.coordinate_dim_pos

/--
info: Obelisk.Substrate.Operational.SpectralBody.coordinate_dim_pos.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  {B : LinearMap.BilinForm ℝ E} (D : Obelisk.Substrate.Operational.SpectralBody B) [FiniteDimensional ℝ E] {d : ℕ}
  (C : D.Coordinates d) (c : E) (hc : (D.mass : E → ℝ) c = 1)
  (hcenter : ∀ (z : E), ((B : E → E →ₗ[ℝ] ℝ) c : E → ℝ) z = (D.mass : E → ℝ) z / 2) (h : D.state.Nonempty) : 0 < d
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.SpectralBody.coordinate_dim_pos

/--
info: def Obelisk.Substrate.Operational.SpectralBody.encode.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] →
    [inst_1 : Module ℝ E] →
      {B : LinearMap.BilinForm ℝ E} →
        (D : Obelisk.Substrate.Operational.SpectralBody B) →
          {d : ℕ} →
            D.Coordinates d →
              (c : E) →
                (D.mass : E → ℝ) c = 1 →
                  E → Obelisk.Substrate.CliffordCarrier.Mat (Obelisk.Substrate.CliffordCarrier.Cube.Index d) :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] {B : LinearMap.BilinForm ℝ E}
    (D : Obelisk.Substrate.Operational.SpectralBody B) {d : ℕ} (C : D.Coordinates d) (c : E)
    (hc : (D.mass : E → ℝ) c = 1) (z : E) =>
  (Obelisk.Substrate.CliffordCarrier.Cube.balancedCube d).Phi (D.L C c hc z)
-/
#guard_msgs in
#print Obelisk.Substrate.Operational.SpectralBody.encode

/--
info: def Obelisk.Substrate.Operational.SpectralBody.decode.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] →
    [inst_1 : Module ℝ E] →
      {B : LinearMap.BilinForm ℝ E} →
        (D : Obelisk.Substrate.Operational.SpectralBody B) →
          {d : ℕ} →
            D.Coordinates d →
              E → Obelisk.Substrate.CliffordCarrier.Mat (Obelisk.Substrate.CliffordCarrier.Cube.Index d) → E :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] {B : LinearMap.BilinForm ℝ E}
    (D : Obelisk.Substrate.Operational.SpectralBody B) {d : ℕ} (C : D.Coordinates d) (c : E)
    (A : Obelisk.Substrate.CliffordCarrier.Mat (Obelisk.Substrate.CliffordCarrier.Cube.Index d)) =>
  D.LInv C c ((Obelisk.Substrate.CliffordCarrier.Cube.balancedCube d).q A)
-/
#guard_msgs in
#print Obelisk.Substrate.Operational.SpectralBody.decode

/--
info: 'Obelisk.Substrate.Operational.SpectralBody.decode_encode' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.SpectralBody.decode_encode

/--
info: Obelisk.Substrate.Operational.SpectralBody.decode_encode.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  {B : LinearMap.BilinForm ℝ E} (D : Obelisk.Substrate.Operational.SpectralBody B) [FiniteDimensional ℝ E] {d : ℕ}
  (C : D.Coordinates d) (c : E) (hc : (D.mass : E → ℝ) c = 1) (z : E) : D.decode C c (D.encode C c hc z) = z
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.SpectralBody.decode_encode

/--
info: 'Obelisk.Substrate.Operational.SpectralBody.encode_positive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.SpectralBody.encode_positive

/--
info: Obelisk.Substrate.Operational.SpectralBody.encode_positive.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  {B : LinearMap.BilinForm ℝ E} (D : Obelisk.Substrate.Operational.SpectralBody B) [FiniteDimensional ℝ E] {d : ℕ}
  (C : D.Coordinates d) (c : E) (hc : (D.mass : E → ℝ) c = 1)
  (hcenter : ∀ (z : E), ((B : E → E →ₗ[ℝ] ℝ) c : E → ℝ) z = (D.mass : E → ℝ) z / 2) (z : E) :
  Matrix.PosSemidef (D.encode C c hc z) ↔
    0 ≤ (D.mass : E → ℝ) z ∧ ((B : E → E →ₗ[ℝ] ℝ) z : E → ℝ) z ≤ (D.mass : E → ℝ) z ^ 2
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.SpectralBody.encode_positive

/--
info: 'Obelisk.Substrate.Operational.ReciprocalModel.exists_carrier_chart' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.ReciprocalModel.exists_carrier_chart

/--
info: Obelisk.Substrate.Operational.ReciprocalModel.exists_carrier_chart.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (M : Obelisk.Substrate.Operational.ReciprocalModel E) [FiniteDimensional ℝ E] :
  ∃ c ∈ M.state,
    (M.mass : E → ℝ) c = 1 ∧
      (∀ (z : E), ((M.pairing : E → E →ₗ[ℝ] ℝ) c : E → ℝ) z = (M.mass : E → ℝ) z / 2) ∧
        Nonempty (M.spectralBody.Coordinates (Module.finrank ℝ ↥M.mass.ker))
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.ReciprocalModel.exists_carrier_chart

/--
info: 'Obelisk.Substrate.Operational.ReciprocalModel.carrier_preparation_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.ReciprocalModel.carrier_preparation_iff

/--
info: Obelisk.Substrate.Operational.ReciprocalModel.carrier_preparation_iff.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (M : Obelisk.Substrate.Operational.ReciprocalModel E) [FiniteDimensional ℝ E] {d : ℕ}
  (C : M.spectralBody.Coordinates d) (c : E) (hc : (M.mass : E → ℝ) c = 1)
  (hcenter : ∀ (z : E), ((M.pairing : E → E →ₗ[ℝ] ℝ) c : E → ℝ) z = (M.mass : E → ℝ) z / 2) (z : E) :
  Matrix.PosSemidef (M.spectralBody.encode C c hc z) ↔ z ∈ M.preparationCone
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.ReciprocalModel.carrier_preparation_iff

/--
info: 'Obelisk.Substrate.Operational.ReciprocalModel.carrier_assigned_effect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.ReciprocalModel.carrier_assigned_effect

/--
info: Obelisk.Substrate.Operational.ReciprocalModel.carrier_assigned_effect.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (M : Obelisk.Substrate.Operational.ReciprocalModel E) [FiniteDimensional ℝ E] {d : ℕ}
  (C : M.spectralBody.Coordinates d) (c : E) (hc : (M.mass : E → ℝ) c = 1)
  (hcenter : ∀ (z : E), ((M.pairing : E → E →ₗ[ℝ] ℝ) c : E → ℝ) z = (M.mass : E → ℝ) z / 2) (p : (↑M.pure : Type u_1))
  (z : E) :
  (M.effect p : E → ℝ) z =
    Obelisk.Substrate.CliffordCarrier.weight (M.spectralBody.L C c hc (↑p : E)).2 (M.spectralBody.L C c hc z)
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.ReciprocalModel.carrier_assigned_effect
