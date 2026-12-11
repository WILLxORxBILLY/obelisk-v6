import ObeliskV6.Analysis.Substrate.OperationalWitness

/-! # Guard entries for `ObeliskV6.Analysis.Substrate.OperationalWitness`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Substrate.OperationalWitness — `ObeliskV6/Analysis/Substrate/OperationalWitness.lean` -/

/--
info: 'Obelisk.Substrate.Operational.segment_pure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.segment_pure

/--
info: Obelisk.Substrate.Operational.segment_pure {p : ℝ} (hp : p ∈ Set.extremePoints ℝ (Set.Icc (-1) 1)) : p = -1 ∨ p = 1
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.segment_pure

/--
info: 'Obelisk.Substrate.Operational.one_pure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.one_pure

/--
info: Obelisk.Substrate.Operational.one_pure : 1 ∈ Set.extremePoints ℝ (Set.Icc (-1) 1)
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.one_pure

/--
info: 'Obelisk.Substrate.Operational.neg_one_pure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.neg_one_pure

/--
info: Obelisk.Substrate.Operational.neg_one_pure : -1 ∈ Set.extremePoints ℝ (Set.Icc (-1) 1)
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.neg_one_pure

/--
info: def Obelisk.Substrate.Operational.segmentEffect : ℝ → ℝ →ᵃ[ℝ] ℝ :=
fun (p : ℝ) => { toFun := fun (x : ℝ) => (1 + p * x) / 2, linear := (p / 2) • LinearMap.id, map_vadd' := ⋯ }
-/
#guard_msgs in
#print Obelisk.Substrate.Operational.segmentEffect

/--
info: 'Obelisk.Substrate.Operational.segmentEffect_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.segmentEffect_apply

/--
info: Obelisk.Substrate.Operational.segmentEffect_apply (p x : ℝ) :
  (Obelisk.Substrate.Operational.segmentEffect p : ℝ → ℝ) x = (1 + p * x) / 2
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.segmentEffect_apply

/--
info: def Obelisk.Substrate.Operational.segmentModel : Obelisk.Substrate.Operational.AffineReciprocalModel ℝ :=
{ state := Set.Icc (-1) 1, nonempty := Obelisk.Substrate.Operational.segmentModel._proof_1,
  convex := Obelisk.Substrate.Operational.segmentModel._proof_2,
  spans := Obelisk.Substrate.Operational.segmentModel._proof_3,
  effect := fun (p : (↑(Set.extremePoints ℝ (Set.Icc (-1) 1)) : Type)) =>
    Obelisk.Substrate.Operational.segmentEffect (↑p : ℝ),
  calibrated := Obelisk.Substrate.Operational.segmentModel._proof_4,
  effect_range := Obelisk.Substrate.Operational.segmentModel._proof_5,
  reciprocal := Obelisk.Substrate.Operational.segmentModel._proof_6,
  spectral := Obelisk.Substrate.Operational.segmentModel._proof_7 }
-/
#guard_msgs in
#print Obelisk.Substrate.Operational.segmentModel

/--
info: 'Obelisk.Substrate.Operational.model_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.model_exists

/--
info: Obelisk.Substrate.Operational.model_exists : Nonempty (Obelisk.Substrate.Operational.AffineReciprocalModel ℝ)
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.model_exists

/--
info: 'Obelisk.Substrate.Operational.segment_reconstructs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.segment_reconstructs

/--
info: Obelisk.Substrate.Operational.segment_reconstructs :
  ∃ (c : ℝ) (J : Obelisk.Substrate.QuadraticLaw (ℝ × ℝ)),
    c ∈ Obelisk.Substrate.Operational.segmentModel.state ∧ J.e = (Obelisk.Substrate.Operational.prepare : ℝ → ℝ × ℝ) c
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.segment_reconstructs

/--
info: def Obelisk.Substrate.Operational.unitDisk : Set (ℝ × ℝ) :=
{v : ℝ × ℝ | v.1 ^ 2 + v.2 ^ 2 ≤ 1}
-/
#guard_msgs in
#print Obelisk.Substrate.Operational.unitDisk

/--
info: 'Obelisk.Substrate.Operational.disk_convex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.disk_convex

/--
info: Obelisk.Substrate.Operational.disk_convex : Convex ℝ Obelisk.Substrate.Operational.unitDisk
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.disk_convex

/--
info: 'Obelisk.Substrate.Operational.disk_extreme_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.disk_extreme_iff

/--
info: Obelisk.Substrate.Operational.disk_extreme_iff {p : ℝ × ℝ} :
  p ∈ Set.extremePoints ℝ Obelisk.Substrate.Operational.unitDisk ↔ p.1 ^ 2 + p.2 ^ 2 = 1
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.disk_extreme_iff

/--
info: def Obelisk.Substrate.Operational.diskEffect : ℝ × ℝ → ℝ × ℝ →ᵃ[ℝ] ℝ :=
fun (p : ℝ × ℝ) =>
  { toFun := fun (x : ℝ × ℝ) => (1 + p.1 * x.1 + p.2 * x.2) / 2,
    linear := { toFun := fun (v : ℝ × ℝ) => (p.1 * v.1 + p.2 * v.2) / 2, map_add' := ⋯, map_smul' := ⋯ },
    map_vadd' := ⋯ }
-/
#guard_msgs in
#print Obelisk.Substrate.Operational.diskEffect

/--
info: 'Obelisk.Substrate.Operational.diskEffect_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.diskEffect_apply

/--
info: Obelisk.Substrate.Operational.diskEffect_apply (p x : ℝ × ℝ) :
  (Obelisk.Substrate.Operational.diskEffect p : ℝ × ℝ → ℝ) x = (1 + p.1 * x.1 + p.2 * x.2) / 2
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.diskEffect_apply

/--
info: def Obelisk.Substrate.Operational.diskModel : Obelisk.Substrate.Operational.AffineReciprocalModel (ℝ × ℝ) :=
{ state := Obelisk.Substrate.Operational.unitDisk, nonempty := Obelisk.Substrate.Operational.diskModel._proof_1,
  convex := Obelisk.Substrate.Operational.disk_convex, spans := Obelisk.Substrate.Operational.diskModel._proof_2,
  effect := fun (p : (↑(Set.extremePoints ℝ Obelisk.Substrate.Operational.unitDisk) : Type)) =>
    Obelisk.Substrate.Operational.diskEffect (↑p : ℝ × ℝ),
  calibrated := Obelisk.Substrate.Operational.diskModel._proof_3,
  effect_range := Obelisk.Substrate.Operational.diskModel._proof_4,
  reciprocal := Obelisk.Substrate.Operational.diskModel._proof_5,
  spectral := Obelisk.Substrate.Operational.diskModel._proof_6 }
-/
#guard_msgs in
#print Obelisk.Substrate.Operational.diskModel

/--
info: 'Obelisk.Substrate.Operational.disk_reconstructs_with_autOne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.Operational.disk_reconstructs_with_autOne

/--
info: Obelisk.Substrate.Operational.disk_reconstructs_with_autOne :
  ∃ (c : ℝ × ℝ) (J : Obelisk.Substrate.QuadraticLaw (ℝ × ℝ × ℝ)),
    c ∈ Obelisk.Substrate.Operational.diskModel.state ∧
      J.e = (Obelisk.Substrate.Operational.prepare : ℝ × ℝ → ℝ × ℝ × ℝ) c ∧
        Obelisk.Substrate.FormallyReal J ∧
          (∃ (f : (ℝ × ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ × ℝ), Obelisk.Substrate.IsAutOne J f ∧ f ≠ 1) ∧
            (∀ (f g : (ℝ × ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ × ℝ),
                Obelisk.Substrate.IsAutOne J f → Obelisk.Substrate.IsAutOne J g → f * g = g * f) ∧
              Module.finrank ℝ (ℝ × ℝ × ℝ) = 3
-/
#guard_msgs in
#check Obelisk.Substrate.Operational.disk_reconstructs_with_autOne
