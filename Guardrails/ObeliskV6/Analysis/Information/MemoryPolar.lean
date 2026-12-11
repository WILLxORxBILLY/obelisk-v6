import ObeliskV6.Analysis.Information.MemoryPolar

/-! # Guard entries for `ObeliskV6.Analysis.Information.MemoryPolar`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Information.MemoryPolar — `ObeliskV6/Analysis/Information/MemoryPolar.lean` -/

/--
info: def ObeliskV6.Analysis.Information.MemoryPolar.dot : ℝ × ℝ → ℝ × ℝ → ℝ :=
fun (x y : ℝ × ℝ) => x.1 * y.1 + x.2 * y.2
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.MemoryPolar.dot

/--
info: 'ObeliskV6.Analysis.Information.MemoryPolar.refl_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.MemoryPolar.refl_symm

/--
info: ObeliskV6.Analysis.Information.MemoryPolar.refl_symm (β : ℝ) (n v : ℝ × ℝ) :
  ObeliskV6.Analysis.Information.MemoryPolar.dot n (ObeliskV6.Analysis.Information.MemoryPolygon.refl β v) =
    ObeliskV6.Analysis.Information.MemoryPolar.dot (ObeliskV6.Analysis.Information.MemoryPolygon.refl β n) v
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.MemoryPolar.refl_symm

/--
info: def ObeliskV6.Analysis.Information.MemoryPolar.InvariantPair : ℝ → ℝ → Set (ℝ × ℝ) → Set (ℝ × ℝ) → Prop :=
fun (a β : ℝ) (V N : Set (ℝ × ℝ)) =>
  ∀ v ∈ V,
    ∀ n ∈ N,
      a * ObeliskV6.Analysis.Information.MemoryPolar.dot n (ObeliskV6.Analysis.Information.MemoryPolygon.refl β v) ≤ 1
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.MemoryPolar.InvariantPair

/--
info: 'ObeliskV6.Analysis.Information.MemoryPolar.polar_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.MemoryPolar.polar_invariant

/--
info: ObeliskV6.Analysis.Information.MemoryPolar.polar_invariant (a β : ℝ) (V N : Set (ℝ × ℝ)) :
  ObeliskV6.Analysis.Information.MemoryPolar.InvariantPair a β V N ↔
    ObeliskV6.Analysis.Information.MemoryPolar.InvariantPair a β N V
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.MemoryPolar.polar_invariant
