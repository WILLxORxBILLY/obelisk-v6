/-
Obelisk Stage 3, Slice 1: axiom report and axiom audit.

Two things happen when this file is compiled:

1. `#print axioms` reports the axioms behind each theorem, one line per theorem.
2. `#obelisk_axiom_audit` walks every constant whose name starts with `Obelisk.` and fails
   the build if any of them depends on an axiom outside `propext`, `Classical.choice` and
   `Quot.sound`. A `sorry` shows up as `sorryAx` and fails it.

The audit does not rely on the list in part 1 being complete.
-/

import Lean
import Obelisk.Geometry
import Obelisk.Swap

open Lean Elab Command in
/-- Fail unless every constant under `Obelisk.` uses only the three standard axioms. -/
elab "#obelisk_axiom_audit" : command => do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let names : Array Name := env.constants.fold (init := #[]) fun acc name _ =>
    if (`Obelisk).isPrefixOf name then acc.push name else acc
  if names.isEmpty then
    throwError "axiom audit: found no constants under `Obelisk`"
  let mut theorems : Nat := 0
  let mut bad : Array (Name × Array Name) := #[]
  for name in names do
    if let some (.thmInfo _) := env.find? name then
      unless name.isInternalDetail || (`Obelisk.Pt).isPrefixOf name do theorems := theorems + 1
    let axioms ← collectAxioms name
    let extra := axioms.filter fun a => !allowed.contains a
    unless extra.isEmpty do bad := bad.push (name, extra)
  unless bad.isEmpty do
    let lines := bad.toList.map fun (n, ax) => m!"{n}: {ax.toList}"
    throwError "axiom audit FAILED:\n{MessageData.joinSep lines "\n"}"
  logInfo m!"axiom audit passed: {names.size} constants under `Obelisk` ({theorems} stated theorems), none uses an axiom outside {allowed}"

/-! ### geometry 3 to 6.4 -/

#print axioms Obelisk.radialSetpoint_keeps_θ_h
#print axioms Obelisk.verticalSetpoint_keeps_r_θ
#print axioms Obelisk.radialArm_eq_departure
#print axioms Obelisk.verticalArm_eq_departure
#print axioms Obelisk.arms_equal
#print axioms Obelisk.arm_displacements
#print axioms Obelisk.arms_orthogonal
#print axioms Obelisk.arms_sq_length
#print axioms Obelisk.departure_eq_r_sub_D
#print axioms Obelisk.exteriorSite_off_centerline
#print axioms Obelisk.interior_not_exteriorSite
#print axioms Obelisk.radialSetpoint_valid
#print axioms Obelisk.verticalSetpoint_valid_iff
#print axioms Obelisk.verticalSetpoint_on_surface
#print axioms Obelisk.radial_admissibility_bound
#print axioms Obelisk.admissible_radius_range
#print axioms Obelisk.verticalSetpoint_invalid_beyond_unit_radius
#print axioms Obelisk.isCell_iff_inCellDomain
#print axioms Obelisk.no_cell_beyond_unit_radius
#print axioms Obelisk.no_cell_at_apex_level
#print axioms Obelisk.arm_nonneg
#print axioms Obelisk.departure_bounds
#print axioms Obelisk.base_closure
#print axioms Obelisk.edge_base
#print axioms Obelisk.edge_outerBound
#print axioms Obelisk.departure_eq_height_iff
#print axioms Obelisk.edge_conicalSurface
#print axioms Obelisk.departure_eq_zero_iff

/-! ### geometry 6.5 -/

#print axioms Obelisk.swap_keeps_θ
#print axioms Obelisk.swap_exchanges_r_D
#print axioms Obelisk.swap_swap
#print axioms Obelisk.swap_injective
#print axioms Obelisk.swap_preserves_sq_dist_to_apex
#print axioms Obelisk.swap_apex
#print axioms Obelisk.swap_affine
#print axioms Obelisk.swap_linear_part_det
#print axioms Obelisk.swap_linear_part_orthogonal
#print axioms Obelisk.swap_reflection_formula
#print axioms Obelisk.swap_mirror
#print axioms Obelisk.swap_meridional_isometry
#print axioms Obelisk.swap_departure
#print axioms Obelisk.inEo_iff
#print axioms Obelisk.inIo_iff
#print axioms Obelisk.inGamma0_iff
#print axioms Obelisk.inCellDomain_iff
#print axioms Obelisk.domains_disjoint
#print axioms Obelisk.domains_off_centerline
#print axioms Obelisk.swap_maps_Eo_to_Io
#print axioms Obelisk.swap_maps_Io_to_Eo
#print axioms Obelisk.swap_Eo_onto_Io
#print axioms Obelisk.swap_Io_onto_Eo
#print axioms Obelisk.swap_exchanges_domains
#print axioms Obelisk.swap_fixes_Gamma0
#print axioms Obelisk.swap_maps_Gamma0
#print axioms Obelisk.swap_centerline_leaves_domains
#print axioms Obelisk.centerline_in_no_domain
#print axioms Obelisk.swap_beyond_unit_radius
#print axioms Obelisk.volume_factor_bounds_on_Eo
#print axioms Obelisk.volume_factor_bounds_on_Io
#print axioms Obelisk.angular_coefficients_agree_iff

/-! ### Audit -/

#obelisk_axiom_audit

/-! ### One instance: the rational numbers -/

example (p : Obelisk.Pt Rat Unit) (hp : Obelisk.InEo p) : Obelisk.InIo (Obelisk.swap p) :=
  Obelisk.swap_maps_Eo_to_Io p hp

example : Obelisk.IsCell (⟨3/4, (), 1/2⟩ : Obelisk.Pt Rat Unit) :=
  (Obelisk.isCell_iff_inCellDomain _).mpr (by simp only [Obelisk.InCellDomain]; grind)

example : ¬ Obelisk.IsCell (⟨3/2, (), 1/2⟩ : Obelisk.Pt Rat Unit) :=
  Obelisk.no_cell_beyond_unit_radius _ (by grind)
