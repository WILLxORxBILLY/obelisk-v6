/-
Obelisk Stage 3, Slice 1: axiom report and axiom audit.

Two things happen when this file is compiled:

1. `#print axioms` reports the axioms behind each theorem, one line per theorem.
2. `#obelisk_v3_axiom_audit` walks every constant whose name starts with `Obelisk.` and fails
   the build if any of them depends on an axiom outside `propext`, `Classical.choice` and
   `Quot.sound`. A `sorry` shows up as `sorryAx` and fails it.

The audit does not rely on the list in part 1 being complete.
-/

import Lean
import ObeliskV6.Analysis.V3.Canon.Geometry
import ObeliskV6.Analysis.V3.Canon.Swap

/-! **Carried into v6** from obelisk-v3 `lean/Canon/Obelisk/Axioms.lean` (Lean 4.34, Mathlib v4.34.0). Namespaces `Obelisk` and `ObeliskMathlib` are renamed `ObeliskV3` and `ObeliskV3M`; imports point here. Proofs unchanged except where the newer Mathlib and Lean needed a local fix. v3 has its own geometry (`ObeliskV6.Analysis.V3.Canon`); nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels such as `R-026` are v3's. -/


open Lean Elab Command in
/-- Fail unless every constant under `Obelisk.` uses only the three standard axioms. -/
elab "#obelisk_v3_axiom_audit" : command => do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let names : Array Name := env.constants.fold (init := #[]) fun acc name _ =>
    if (`ObeliskV3).isPrefixOf name then acc.push name else acc
  if names.isEmpty then
    throwError "axiom audit: found no constants under `Obelisk`"
  let mut theorems : Nat := 0
  let mut bad : Array (Name × Array Name) := #[]
  for name in names do
    if let some (.thmInfo _) := env.find? name then
      unless name.isInternalDetail || (`ObeliskV3.Pt).isPrefixOf name do theorems := theorems + 1
    let axioms ← collectAxioms name
    let extra := axioms.filter fun a => !allowed.contains a
    unless extra.isEmpty do bad := bad.push (name, extra)
  unless bad.isEmpty do
    let lines := bad.toList.map fun (n, ax) => m!"{n}: {ax.toList}"
    throwError "axiom audit FAILED:\n{MessageData.joinSep lines "\n"}"
  logInfo m!"axiom audit passed: {names.size} constants under `Obelisk` ({theorems} stated theorems), none uses an axiom outside {allowed}"

/-! ### geometry 3 to 6.4 -/

#print axioms ObeliskV3.radialSetpoint_keeps_θ_h
#print axioms ObeliskV3.verticalSetpoint_keeps_r_θ
#print axioms ObeliskV3.radialArm_eq_departure
#print axioms ObeliskV3.verticalArm_eq_departure
#print axioms ObeliskV3.arms_equal
#print axioms ObeliskV3.arm_displacements
#print axioms ObeliskV3.arms_orthogonal
#print axioms ObeliskV3.arms_sq_length
#print axioms ObeliskV3.departure_eq_r_sub_D
#print axioms ObeliskV3.exteriorSite_off_centerline
#print axioms ObeliskV3.interior_not_exteriorSite
#print axioms ObeliskV3.radialSetpoint_valid
#print axioms ObeliskV3.verticalSetpoint_valid_iff
#print axioms ObeliskV3.verticalSetpoint_on_surface
#print axioms ObeliskV3.radial_admissibility_bound
#print axioms ObeliskV3.admissible_radius_range
#print axioms ObeliskV3.verticalSetpoint_invalid_beyond_unit_radius
#print axioms ObeliskV3.isCell_iff_inCellDomain
#print axioms ObeliskV3.no_cell_beyond_unit_radius
#print axioms ObeliskV3.no_cell_at_apex_level
#print axioms ObeliskV3.arm_nonneg
#print axioms ObeliskV3.departure_bounds
#print axioms ObeliskV3.base_closure
#print axioms ObeliskV3.edge_base
#print axioms ObeliskV3.edge_outerBound
#print axioms ObeliskV3.departure_eq_height_iff
#print axioms ObeliskV3.edge_conicalSurface
#print axioms ObeliskV3.departure_eq_zero_iff

/-! ### geometry 6.5 -/

#print axioms ObeliskV3.swap_keeps_θ
#print axioms ObeliskV3.swap_exchanges_r_D
#print axioms ObeliskV3.swap_swap
#print axioms ObeliskV3.swap_injective
#print axioms ObeliskV3.swap_preserves_sq_dist_to_apex
#print axioms ObeliskV3.swap_apex
#print axioms ObeliskV3.swap_affine
#print axioms ObeliskV3.swap_linear_part_det
#print axioms ObeliskV3.swap_linear_part_orthogonal
#print axioms ObeliskV3.swap_reflection_formula
#print axioms ObeliskV3.swap_mirror
#print axioms ObeliskV3.swap_meridional_isometry
#print axioms ObeliskV3.swap_departure
#print axioms ObeliskV3.inEo_iff
#print axioms ObeliskV3.inIo_iff
#print axioms ObeliskV3.inGamma0_iff
#print axioms ObeliskV3.inCellDomain_iff
#print axioms ObeliskV3.domains_disjoint
#print axioms ObeliskV3.domains_off_centerline
#print axioms ObeliskV3.swap_maps_Eo_to_Io
#print axioms ObeliskV3.swap_maps_Io_to_Eo
#print axioms ObeliskV3.swap_Eo_onto_Io
#print axioms ObeliskV3.swap_Io_onto_Eo
#print axioms ObeliskV3.swap_exchanges_domains
#print axioms ObeliskV3.swap_fixes_Gamma0
#print axioms ObeliskV3.swap_maps_Gamma0
#print axioms ObeliskV3.swap_centerline_leaves_domains
#print axioms ObeliskV3.centerline_in_no_domain
#print axioms ObeliskV3.swap_beyond_unit_radius
#print axioms ObeliskV3.volume_factor_bounds_on_Eo
#print axioms ObeliskV3.volume_factor_bounds_on_Io
#print axioms ObeliskV3.angular_coefficients_agree_iff

/-! ### Audit -/

#obelisk_v3_axiom_audit

/-! ### One instance: the rational numbers -/

example (p : ObeliskV3.Pt Rat Unit) (hp : ObeliskV3.InEo p) : ObeliskV3.InIo (ObeliskV3.swap p) :=
  ObeliskV3.swap_maps_Eo_to_Io p hp

example : ObeliskV3.IsCell (⟨3/4, (), 1/2⟩ : ObeliskV3.Pt Rat Unit) :=
  (ObeliskV3.isCell_iff_inCellDomain _).mpr (by simp only [ObeliskV3.InCellDomain]; grind)

example : ¬ ObeliskV3.IsCell (⟨3/2, (), 1/2⟩ : ObeliskV3.Pt Rat Unit) :=
  ObeliskV3.no_cell_beyond_unit_radius _ (by grind)
