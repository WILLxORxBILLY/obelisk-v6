import ObeliskV6.Analysis.Memory.CentredPair

/-! # Guard entries for `ObeliskV6.Analysis.Memory.CentredPair`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Memory.CentredPair — `ObeliskV6/Analysis/Memory/CentredPair.lean` -/

/--
info: 'ObeliskV6.Analysis.Memory.CentredPair.radial_factor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.CentredPair.radial_factor

/--
info: ObeliskV6.Analysis.Memory.CentredPair.radial_factor (α φ δ : ℝ) (hφ0 : 0 ≤ φ) (hφα : φ ≤ α) (hα : α ≤ Real.pi / 2)
  (hφ3 : φ ≤ Real.pi / 3) (_hδ0 : 0 ≤ δ) (hδ2 : δ ≤ 1 / 2) (hδα : δ ≤ Real.cos α) (hgap : α - φ < Real.pi / 2) :
  δ / Real.cos (α - φ) ≤ 1 / (2 * Real.cos (Real.pi / 3 - φ))
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.CentredPair.radial_factor

/--
info: 'ObeliskV6.Analysis.Memory.CentredPair.vertex_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.CentredPair.vertex_bound

/--
info: ObeliskV6.Analysis.Memory.CentredPair.vertex_bound (r θ φ ψ : ℝ) (hr : 0 ≤ r) (hφ0 : 0 ≤ φ) (hψ0 : 0 ≤ ψ)
  (hφ3 : φ ≤ Real.pi / 3) (hψ3 : ψ ≤ Real.pi / 3) (hadd : φ + ψ = θ) (_hθ2 : θ / 2 ≤ Real.pi / 3)
  (hφb : r * Real.cos (Real.pi / 3 - φ) ≤ 1 / 2) (hψb : r * Real.cos (Real.pi / 3 - ψ) ≤ 1 / 2) :
  r * Real.cos (Real.pi / 3 - θ / 2) ≤ 1 / 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.CentredPair.vertex_bound

/--
info: 'ObeliskV6.Analysis.Memory.CentredPair.chord_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.CentredPair.chord_bound

/--
info: ObeliskV6.Analysis.Memory.CentredPair.chord_bound (r θ δ : ℝ) (hδ : δ ≤ 1 / 2) (hfoot : δ = r * Real.cos (θ / 2)) :
  r * Real.cos (θ / 2) ≤ 1 / 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.CentredPair.chord_bound

/--
info: def ObeliskV6.Analysis.Memory.CentredPair.threshold : ℝ → ℝ :=
fun (θ : ℝ) => 1 / (2 * Real.cos (max (θ / 2) (Real.pi / 3 - θ / 2)))
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.CentredPair.threshold

/--
info: 'ObeliskV6.Analysis.Memory.CentredPair.threshold_edge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.CentredPair.threshold_edge

/--
info: ObeliskV6.Analysis.Memory.CentredPair.threshold_edge (θ : ℝ) (hθ : Real.pi / 3 ≤ θ) (_hθ2 : θ ≤ 2 * Real.pi / 3) :
  ObeliskV6.Analysis.Memory.CentredPair.threshold θ = 1 / (2 * Real.cos (θ / 2))
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.CentredPair.threshold_edge

/--
info: 'ObeliskV6.Analysis.Memory.CentredPair.threshold_vertex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.CentredPair.threshold_vertex

/--
info: ObeliskV6.Analysis.Memory.CentredPair.threshold_vertex (θ : ℝ) (_hθ0 : 0 ≤ θ) (hθ : θ ≤ Real.pi / 3) :
  ObeliskV6.Analysis.Memory.CentredPair.threshold θ = 1 / (2 * Real.cos (Real.pi / 3 - θ / 2))
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.CentredPair.threshold_vertex
