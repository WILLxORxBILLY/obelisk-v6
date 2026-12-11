import ObeliskV6.Analysis.Memory.SpectralInheritance

/-! # Guard entries for `ObeliskV6.Analysis.Memory.SpectralInheritance`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Memory.SpectralInheritance — `ObeliskV6/Analysis/Memory/SpectralInheritance.lean` -/

/--
info: 'ObeliskV6.Analysis.Memory.SpectralInheritance.charpoly_root' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.SpectralInheritance.charpoly_root

/--
info: ObeliskV6.Analysis.Memory.SpectralInheritance.charpoly_root.{u_1} {k : Type u_1} [Fintype k] [DecidableEq k]
  (T : Matrix k k ℂ) (p w : k → ℂ) (lam z : ℂ) (hl : lam ≠ 0) (h : ∀ (n : ℕ), p ⬝ᵥ (T ^ n).mulVec w = lam * z ^ n) :
  Polynomial.eval z T.charpoly = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.SpectralInheritance.charpoly_root

/--
info: 'ObeliskV6.Analysis.Memory.SpectralInheritance.eigen' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.SpectralInheritance.eigen

/--
info: ObeliskV6.Analysis.Memory.SpectralInheritance.eigen.{u_1} {k : Type u_1} [Fintype k] [DecidableEq k] (T : Matrix k k ℂ)
  (p w : k → ℂ) (lam z : ℂ) (hl : lam ≠ 0) (h : ∀ (n : ℕ), p ⬝ᵥ (T ^ n).mulVec w = lam * z ^ n) :
  ∃ (v : k → ℂ), v ≠ 0 ∧ T.mulVec v = z • v
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.SpectralInheritance.eigen

/--
info: 'ObeliskV6.Analysis.Memory.SpectralInheritance.eigen_real' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.SpectralInheritance.eigen_real

/--
info: ObeliskV6.Analysis.Memory.SpectralInheritance.eigen_real.{u_1} {k : Type u_1} [Fintype k] [DecidableEq k]
  (T : Matrix k k ℝ) (p w : k → ℂ) (lam z : ℂ) (hl : lam ≠ 0)
  (h : ∀ (n : ℕ), p ⬝ᵥ (T.map (⇑(algebraMap ℝ ℂ) : ℝ → ℂ) ^ n).mulVec w = lam * z ^ n) :
  ∃ (v : k → ℂ), v ≠ 0 ∧ (T.map (⇑(algebraMap ℝ ℂ) : ℝ → ℂ)).mulVec v = z • v
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.SpectralInheritance.eigen_real
