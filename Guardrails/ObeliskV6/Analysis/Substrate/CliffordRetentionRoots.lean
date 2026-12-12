import ObeliskV6.Analysis.Substrate.CliffordRetentionRoots

/-! # Guard entries for `ObeliskV6.Analysis.Substrate.CliffordRetentionRoots`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Substrate.CliffordRetentionRoots — `ObeliskV6/Analysis/Substrate/CliffordRetentionRoots.lean` -/

/--
info: 'Obelisk.Substrate.CliffordSign.levelSum_recurrence' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.levelSum_recurrence

/--
info: Obelisk.Substrate.CliffordSign.levelSum_recurrence {d : ℕ} (r : ℕ) (x : Obelisk.Substrate.CliffordSign.Mask d) :
  Obelisk.Substrate.CliffordSign.signSum x * Obelisk.Substrate.CliffordSign.levelSum (r + 1) x =
    ((↑r : ℝ) + 2) * Obelisk.Substrate.CliffordSign.levelSum (r + 2) x +
      ((↑d : ℝ) - (↑r : ℝ)) * Obelisk.Substrate.CliffordSign.levelSum r x
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.levelSum_recurrence

/--
info: def Obelisk.Substrate.CliffordSign.kraw : ℕ → ℕ → Polynomial ℝ :=
fun (d x : ℕ) => Nat.brecOn x (Obelisk.Substrate.CliffordSign.kraw._f d)
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.kraw

/--
info: 'Obelisk.Substrate.CliffordSign.kraw_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.kraw_eval

/--
info: Obelisk.Substrate.CliffordSign.kraw_eval {d : ℕ} (x : Obelisk.Substrate.CliffordSign.Mask d) (r : ℕ) :
  Polynomial.eval (Obelisk.Substrate.CliffordSign.signSum x) (Obelisk.Substrate.CliffordSign.kraw d r) =
    Obelisk.Substrate.CliffordSign.levelSum r x
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.kraw_eval

/--
info: 'Obelisk.Substrate.CliffordSign.kraw_natDegree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.kraw_natDegree

/--
info: Obelisk.Substrate.CliffordSign.kraw_natDegree (d r : ℕ) : (Obelisk.Substrate.CliffordSign.kraw d r).natDegree ≤ r
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.kraw_natDegree

/--
info: 'Obelisk.Substrate.CliffordSign.degree_le_xor_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.degree_le_xor_single

/--
info: Obelisk.Substrate.CliffordSign.degree_le_xor_single {d : ℕ} (a : Obelisk.Substrate.CliffordSign.Mask d) (i : Fin d) :
  Obelisk.Substrate.CliffordSign.degree a ≤
    Obelisk.Substrate.CliffordSign.degree
        (Obelisk.Substrate.CliffordSign.xorMask a (Obelisk.Substrate.CliffordSign.singletonMask i)) +
      1
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.degree_le_xor_single

/--
info: 'Obelisk.Substrate.CliffordSign.chi_xor_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.chi_xor_single

/--
info: Obelisk.Substrate.CliffordSign.chi_xor_single {d : ℕ} (a : Obelisk.Substrate.CliffordSign.Mask d) (i : Fin d)
  (s : Obelisk.Substrate.CliffordSign.Mask d) :
  Obelisk.Substrate.CliffordSign.chi
      (Obelisk.Substrate.CliffordSign.xorMask a (Obelisk.Substrate.CliffordSign.singletonMask i)) s =
    Obelisk.Substrate.CliffordSign.chi a s * Obelisk.Substrate.CliffordSign.sign (s i)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.chi_xor_single

/--
info: 'Obelisk.Substrate.CliffordSign.sum_pow_chi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.sum_pow_chi

/--
info: Obelisk.Substrate.CliffordSign.sum_pow_chi (j : ℕ) {d : ℕ} (a : Obelisk.Substrate.CliffordSign.Mask d) :
  j < Obelisk.Substrate.CliffordSign.degree a →
    ∑ s : Obelisk.Substrate.CliffordSign.Mask d,
        Obelisk.Substrate.CliffordSign.signSum s ^ j * Obelisk.Substrate.CliffordSign.chi a s =
      0
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.sum_pow_chi

/--
info: 'Obelisk.Substrate.CliffordSign.sum_poly_chi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.sum_poly_chi

/--
info: Obelisk.Substrate.CliffordSign.sum_poly_chi {d : ℕ} (F : Polynomial ℝ) (a : Obelisk.Substrate.CliffordSign.Mask d)
  (h : F.natDegree < Obelisk.Substrate.CliffordSign.degree a) :
  ∑ s : Obelisk.Substrate.CliffordSign.Mask d,
      Polynomial.eval (Obelisk.Substrate.CliffordSign.signSum s) F * Obelisk.Substrate.CliffordSign.chi a s =
    0
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.sum_poly_chi

/--
info: 'Obelisk.Substrate.CliffordSign.signSum_perm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.signSum_perm

/--
info: Obelisk.Substrate.CliffordSign.signSum_perm {d : ℕ} (σ : Equiv.Perm (Fin d))
  (x : Obelisk.Substrate.CliffordSign.Mask d) :
  Obelisk.Substrate.CliffordSign.signSum (x ∘ (⇑σ : Fin d → Fin d)) = Obelisk.Substrate.CliffordSign.signSum x
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.signSum_perm

/--
info: structure Obelisk.Substrate.CliffordSign.GridFeasible (d k : ℕ) (F : Polynomial ℝ) : Prop
number of parameters: 3
fields:
  Obelisk.Substrate.CliffordSign.GridFeasible.deg : F.natDegree ≤ k
  Obelisk.Substrate.CliffordSign.GridFeasible.nonneg : ∀ (s : Obelisk.Substrate.CliffordSign.Mask d),
      0 ≤ Polynomial.eval (Obelisk.Substrate.CliffordSign.signSum s) F
  Obelisk.Substrate.CliffordSign.GridFeasible.norm : ∑ s : Obelisk.Substrate.CliffordSign.Mask d,
        Polynomial.eval (Obelisk.Substrate.CliffordSign.signSum s) F =
      Obelisk.Substrate.CliffordSign.scale d
constructor:
  Obelisk.Substrate.CliffordSign.GridFeasible.mk {d k : ℕ} {F : Polynomial ℝ} (deg : F.natDegree ≤ k)
    (nonneg :
      ∀ (s : Obelisk.Substrate.CliffordSign.Mask d), 0 ≤ Polynomial.eval (Obelisk.Substrate.CliffordSign.signSum s) F)
    (norm :
      ∑ s : Obelisk.Substrate.CliffordSign.Mask d, Polynomial.eval (Obelisk.Substrate.CliffordSign.signSum s) F =
        Obelisk.Substrate.CliffordSign.scale d) :
    Obelisk.Substrate.CliffordSign.GridFeasible d k F
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.GridFeasible

/--
info: def Obelisk.Substrate.CliffordSign.gridObj : ℕ → Polynomial ℝ → ℝ :=
fun (d : ℕ) (F : Polynomial ℝ) =>
  ∑ s : Obelisk.Substrate.CliffordSign.Mask d,
    Obelisk.Substrate.CliffordSign.signSum s * Polynomial.eval (Obelisk.Substrate.CliffordSign.signSum s) F
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.gridObj

/--
info: def Obelisk.Substrate.CliffordSign.polyLaw : {d k : ℕ} →
  {F : Polynomial ℝ} → Obelisk.Substrate.CliffordSign.GridFeasible d k F → Obelisk.Substrate.CliffordSign.Law d :=
fun {d k : ℕ} {F : Polynomial ℝ} (hF : Obelisk.Substrate.CliffordSign.GridFeasible d k F) =>
  {
    mass := fun (s : Obelisk.Substrate.CliffordSign.Mask d) =>
      (Obelisk.Substrate.CliffordSign.scale d)⁻¹ * Polynomial.eval (Obelisk.Substrate.CliffordSign.signSum s) F,
    nonneg := ⋯, total := ⋯ }
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.polyLaw

/--
info: 'Obelisk.Substrate.CliffordSign.moment_single_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.moment_single_swap

/--
info: Obelisk.Substrate.CliffordSign.moment_single_swap {d : ℕ} (mass : Obelisk.Substrate.CliffordSign.Mask d → ℝ)
  (hinv : ∀ (σ : Equiv.Perm (Fin d)) (s : Fin d → Bool), mass (s ∘ (⇑σ : Fin d → Fin d)) = mass s) (i j : Fin d) :
  Obelisk.Substrate.CliffordSign.moment mass (Obelisk.Substrate.CliffordSign.singletonMask i) =
    Obelisk.Substrate.CliffordSign.moment mass (Obelisk.Substrate.CliffordSign.singletonMask j)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.moment_single_swap

/--
info: 'Obelisk.Substrate.CliffordSign.polyLaw_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.polyLaw_invariant

/--
info: Obelisk.Substrate.CliffordSign.polyLaw_invariant {d k : ℕ} {F : Polynomial ℝ}
  (hF : Obelisk.Substrate.CliffordSign.GridFeasible d k F) (σ : Equiv.Perm (Fin d))
  (s : Obelisk.Substrate.CliffordSign.Mask d) :
  (Obelisk.Substrate.CliffordSign.polyLaw hF).mass (s ∘ (⇑σ : Fin d → Fin d)) =
    (Obelisk.Substrate.CliffordSign.polyLaw hF).mass s
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.polyLaw_invariant

/--
info: 'Obelisk.Substrate.CliffordSign.polyLaw_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.polyLaw_single

/--
info: Obelisk.Substrate.CliffordSign.polyLaw_single {d k : ℕ} (hd : 1 ≤ d) {F : Polynomial ℝ}
  (hF : Obelisk.Substrate.CliffordSign.GridFeasible d k F) (i : Fin d) :
  Obelisk.Substrate.CliffordSign.moment (Obelisk.Substrate.CliffordSign.polyLaw hF).mass
      (Obelisk.Substrate.CliffordSign.singletonMask i) =
    Obelisk.Substrate.CliffordSign.gridObj d F / (Obelisk.Substrate.CliffordSign.scale d * (↑d : ℝ))
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.polyLaw_single

/--
info: 'Obelisk.Substrate.CliffordSign.polyLaw_high' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.polyLaw_high

/--
info: Obelisk.Substrate.CliffordSign.polyLaw_high {d k : ℕ} {F : Polynomial ℝ}
  (hF : Obelisk.Substrate.CliffordSign.GridFeasible d k F) (a : Obelisk.Substrate.CliffordSign.Mask d)
  (ha : k < Obelisk.Substrate.CliffordSign.degree a) :
  Obelisk.Substrate.CliffordSign.moment (Obelisk.Substrate.CliffordSign.polyLaw hF).mass a = 0
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.polyLaw_high

/--
info: 'Obelisk.Substrate.CliffordSign.polyLaw_feasible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.polyLaw_feasible

/--
info: Obelisk.Substrate.CliffordSign.polyLaw_feasible {d k : ℕ} (hd : 1 ≤ d) {F : Polynomial ℝ}
  (hF : Obelisk.Substrate.CliffordSign.GridFeasible d k F) :
  Obelisk.Substrate.CliffordSign.RetentionFeasible d k
    (Obelisk.Substrate.CliffordSign.gridObj d F / (Obelisk.Substrate.CliffordSign.scale d * (↑d : ℝ)))
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.polyLaw_feasible

/--
info: def Obelisk.Substrate.CliffordSign.symmLaw : {d : ℕ} →
  Obelisk.Substrate.CliffordSign.Law d → Obelisk.Substrate.CliffordSign.Law d :=
fun {d : ℕ} (μ : Obelisk.Substrate.CliffordSign.Law d) =>
  {
    mass := fun (s : Obelisk.Substrate.CliffordSign.Mask d) =>
      (↑(Fintype.card (Equiv.Perm (Fin d))) : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin d), μ.mass (s ∘ (⇑σ : Fin d → Fin d)),
    nonneg := ⋯, total := ⋯ }
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.symmLaw

/--
info: 'Obelisk.Substrate.CliffordSign.symmLaw_moment' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.symmLaw_moment

/--
info: Obelisk.Substrate.CliffordSign.symmLaw_moment {d : ℕ} (μ : Obelisk.Substrate.CliffordSign.Law d)
  (a : Obelisk.Substrate.CliffordSign.Mask d) :
  Obelisk.Substrate.CliffordSign.moment (Obelisk.Substrate.CliffordSign.symmLaw μ).mass a =
    (↑(Fintype.card (Equiv.Perm (Fin d))) : ℝ)⁻¹ *
      ∑ σ : Equiv.Perm (Fin d), Obelisk.Substrate.CliffordSign.moment μ.mass (a ∘ (⇑σ : Fin d → Fin d))
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.symmLaw_moment

/--
info: 'Obelisk.Substrate.CliffordSign.symmLaw_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.symmLaw_invariant

/--
info: Obelisk.Substrate.CliffordSign.symmLaw_invariant {d : ℕ} (μ : Obelisk.Substrate.CliffordSign.Law d)
  (τ : Equiv.Perm (Fin d)) (s : Obelisk.Substrate.CliffordSign.Mask d) :
  (Obelisk.Substrate.CliffordSign.symmLaw μ).mass (s ∘ (⇑τ : Fin d → Fin d)) =
    (Obelisk.Substrate.CliffordSign.symmLaw μ).mass s
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.symmLaw_invariant

/--
info: 'Obelisk.Substrate.CliffordSign.moment_perm_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.moment_perm_invariant

/--
info: Obelisk.Substrate.CliffordSign.moment_perm_invariant {d : ℕ} (mass : Obelisk.Substrate.CliffordSign.Mask d → ℝ)
  (hinv : ∀ (σ : Equiv.Perm (Fin d)) (s : Fin d → Bool), mass (s ∘ (⇑σ : Fin d → Fin d)) = mass s)
  (a : Obelisk.Substrate.CliffordSign.Mask d) (τ : Equiv.Perm (Fin d)) :
  Obelisk.Substrate.CliffordSign.moment mass (a ∘ (⇑τ : Fin d → Fin d)) = Obelisk.Substrate.CliffordSign.moment mass a
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.moment_perm_invariant

/--
info: 'Obelisk.Substrate.CliffordSign.moment_degree_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.moment_degree_eq

/--
info: Obelisk.Substrate.CliffordSign.moment_degree_eq {d : ℕ} (mass : Obelisk.Substrate.CliffordSign.Mask d → ℝ)
  (hinv : ∀ (σ : Equiv.Perm (Fin d)) (s : Fin d → Bool), mass (s ∘ (⇑σ : Fin d → Fin d)) = mass s)
  (a a' : Obelisk.Substrate.CliffordSign.Mask d)
  (h : Obelisk.Substrate.CliffordSign.degree a = Obelisk.Substrate.CliffordSign.degree a') :
  Obelisk.Substrate.CliffordSign.moment mass a = Obelisk.Substrate.CliffordSign.moment mass a'
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.moment_degree_eq

/--
info: 'Obelisk.Substrate.CliffordSign.levelSum_eq_zero_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.levelSum_eq_zero_of_lt

/--
info: Obelisk.Substrate.CliffordSign.levelSum_eq_zero_of_lt {d : ℕ} (r : ℕ) (x : Obelisk.Substrate.CliffordSign.Mask d)
  (h : d < r) : Obelisk.Substrate.CliffordSign.levelSum r x = 0
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.levelSum_eq_zero_of_lt

/--
info: 'Obelisk.Substrate.CliffordSign.invariant_poly' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.invariant_poly

/--
info: Obelisk.Substrate.CliffordSign.invariant_poly {d k : ℕ} (ν : Obelisk.Substrate.CliffordSign.Law d)
  (hinv : ∀ (σ : Equiv.Perm (Fin d)) (s : Fin d → Bool), ν.mass (s ∘ (⇑σ : Fin d → Fin d)) = ν.mass s)
  (hk :
    ∀ (a : Obelisk.Substrate.CliffordSign.Mask d),
      k < Obelisk.Substrate.CliffordSign.degree a → Obelisk.Substrate.CliffordSign.moment ν.mass a = 0) :
  ∃ (F : Polynomial ℝ),
    F.natDegree ≤ k ∧
      ∀ (s : Obelisk.Substrate.CliffordSign.Mask d),
        ν.mass s =
          (Obelisk.Substrate.CliffordSign.scale d)⁻¹ * Polynomial.eval (Obelisk.Substrate.CliffordSign.signSum s) F
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.invariant_poly

/--
info: 'Obelisk.Substrate.CliffordSign.feasible_to_grid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.feasible_to_grid

/--
info: Obelisk.Substrate.CliffordSign.feasible_to_grid {d k : ℕ} {p : ℝ}
  (h : Obelisk.Substrate.CliffordSign.RetentionFeasible d k p) :
  ∃ (F : Polynomial ℝ),
    Obelisk.Substrate.CliffordSign.GridFeasible d k F ∧
      Obelisk.Substrate.CliffordSign.gridObj d F = Obelisk.Substrate.CliffordSign.scale d * (↑d : ℝ) * p
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.feasible_to_grid

/--
info: def Obelisk.Substrate.CliffordSign.lvl : (d : ℕ) → Fin (d + 1) → ℝ :=
fun (d : ℕ) (w : Fin (d + 1)) => (↑d : ℝ) - 2 * (↑(↑w : ℕ) : ℝ)
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.lvl

/--
info: 'Obelisk.Substrate.CliffordSign.lvl_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.lvl_injective

/--
info: Obelisk.Substrate.CliffordSign.lvl_injective (d : ℕ) : Function.Injective (Obelisk.Substrate.CliffordSign.lvl d)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.lvl_injective

/--
info: def Obelisk.Substrate.CliffordSign.levelOf : {d : ℕ} → Obelisk.Substrate.CliffordSign.Mask d → Fin (d + 1) :=
fun {d : ℕ} (s : Obelisk.Substrate.CliffordSign.Mask d) => ⟨Obelisk.Substrate.CliffordSign.degree s, ⋯⟩
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.levelOf

/--
info: 'Obelisk.Substrate.CliffordSign.signSum_levelOf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.signSum_levelOf

/--
info: Obelisk.Substrate.CliffordSign.signSum_levelOf {d : ℕ} (s : Obelisk.Substrate.CliffordSign.Mask d) :
  Obelisk.Substrate.CliffordSign.signSum s =
    Obelisk.Substrate.CliffordSign.lvl d (Obelisk.Substrate.CliffordSign.levelOf s)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.signSum_levelOf

/--
info: 'Obelisk.Substrate.CliffordSign.signSum_prefix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.signSum_prefix

/--
info: Obelisk.Substrate.CliffordSign.signSum_prefix {d : ℕ} (w : Fin (d + 1)) :
  Obelisk.Substrate.CliffordSign.signSum (Obelisk.Substrate.CliffordSign.prefixMask d (↑w : ℕ)) =
    Obelisk.Substrate.CliffordSign.lvl d w
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.signSum_prefix

/--
info: def Obelisk.Substrate.CliffordSign.gridZeros : (d : ℕ) → Polynomial ℝ → Finset (Fin (d + 1)) :=
fun (d : ℕ) (F : Polynomial ℝ) => {w : Fin (d + 1) | Polynomial.eval (Obelisk.Substrate.CliffordSign.lvl d w) F = 0}
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.gridZeros

/--
info: 'Obelisk.Substrate.CliffordSign.mem_gridZeros' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.mem_gridZeros

/--
info: Obelisk.Substrate.CliffordSign.mem_gridZeros {d : ℕ} {F : Polynomial ℝ} {w : Fin (d + 1)} :
  w ∈ Obelisk.Substrate.CliffordSign.gridZeros d F ↔ Polynomial.eval (Obelisk.Substrate.CliffordSign.lvl d w) F = 0
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.mem_gridZeros

/--
info: 'Obelisk.Substrate.CliffordSign.exists_grid_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.exists_grid_ne_zero

/--
info: Obelisk.Substrate.CliffordSign.exists_grid_ne_zero {d : ℕ} {G : Polynomial ℝ} (hG : G ≠ 0) (hdeg : G.natDegree ≤ d) :
  ∃ (w : Fin (d + 1)), Polynomial.eval (Obelisk.Substrate.CliffordSign.lvl d w) G ≠ 0
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.exists_grid_ne_zero

/--
info: def Obelisk.Substrate.CliffordSign.vanish : (d : ℕ) → Finset (Fin (d + 1)) → Polynomial ℝ :=
fun (d : ℕ) (Z : Finset (Fin (d + 1))) =>
  ∏ w ∈ Z, (Polynomial.X - (Polynomial.C : ℝ → Polynomial ℝ) (Obelisk.Substrate.CliffordSign.lvl d w))
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.vanish

/--
info: 'Obelisk.Substrate.CliffordSign.vanish_monic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.vanish_monic

/--
info: Obelisk.Substrate.CliffordSign.vanish_monic {d : ℕ} (Z : Finset (Fin (d + 1))) :
  (Obelisk.Substrate.CliffordSign.vanish d Z).Monic
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.vanish_monic

/--
info: 'Obelisk.Substrate.CliffordSign.vanish_natDegree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.vanish_natDegree

/--
info: Obelisk.Substrate.CliffordSign.vanish_natDegree {d : ℕ} (Z : Finset (Fin (d + 1))) :
  (Obelisk.Substrate.CliffordSign.vanish d Z).natDegree = Z.card
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.vanish_natDegree

/--
info: 'Obelisk.Substrate.CliffordSign.vanish_eval_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.vanish_eval_zero

/--
info: Obelisk.Substrate.CliffordSign.vanish_eval_zero {d : ℕ} {Z : Finset (Fin (d + 1))} {w : Fin (d + 1)} (hw : w ∈ Z) :
  Polynomial.eval (Obelisk.Substrate.CliffordSign.lvl d w) (Obelisk.Substrate.CliffordSign.vanish d Z) = 0
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.vanish_eval_zero

/--
info: 'Obelisk.Substrate.CliffordSign.gridObj_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.gridObj_add

/--
info: Obelisk.Substrate.CliffordSign.gridObj_add {d : ℕ} (F G : Polynomial ℝ) (c : ℝ) :
  Obelisk.Substrate.CliffordSign.gridObj d (F + (Polynomial.C : ℝ → Polynomial ℝ) c * G) =
    Obelisk.Substrate.CliffordSign.gridObj d F + c * Obelisk.Substrate.CliffordSign.gridObj d G
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.gridObj_add

/--
info: 'Obelisk.Substrate.CliffordSign.pivot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.pivot

/--
info: Obelisk.Substrate.CliffordSign.pivot {d k : ℕ} (hkd : k ≤ d) {F : Polynomial ℝ}
  (hF : Obelisk.Substrate.CliffordSign.GridFeasible d k F)
  (hz : (Obelisk.Substrate.CliffordSign.gridZeros d F).card < k) :
  ∃ (F' : Polynomial ℝ),
    Obelisk.Substrate.CliffordSign.GridFeasible d k F' ∧
      Obelisk.Substrate.CliffordSign.gridObj d F ≤ Obelisk.Substrate.CliffordSign.gridObj d F' ∧
        (Obelisk.Substrate.CliffordSign.gridZeros d F).card < (Obelisk.Substrate.CliffordSign.gridZeros d F').card
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.pivot

/--
info: 'Obelisk.Substrate.CliffordSign.to_vertex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.to_vertex

/--
info: Obelisk.Substrate.CliffordSign.to_vertex {d k : ℕ} (hkd : k ≤ d) (n : ℕ) (F : Polynomial ℝ) :
  Obelisk.Substrate.CliffordSign.GridFeasible d k F →
    k - (Obelisk.Substrate.CliffordSign.gridZeros d F).card ≤ n →
      ∃ (F' : Polynomial ℝ),
        Obelisk.Substrate.CliffordSign.GridFeasible d k F' ∧
          Obelisk.Substrate.CliffordSign.gridObj d F ≤ Obelisk.Substrate.CliffordSign.gridObj d F' ∧
            k ≤ (Obelisk.Substrate.CliffordSign.gridZeros d F').card
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.to_vertex

/--
info: def Obelisk.Substrate.CliffordSign.candPoly : (d : ℕ) → Finset (Fin (d + 1)) → Polynomial ℝ :=
fun (d : ℕ) (R : Finset (Fin (d + 1))) =>
  (Polynomial.C : ℝ → Polynomial ℝ)
      (Obelisk.Substrate.CliffordSign.scale d /
        ∑ s : Obelisk.Substrate.CliffordSign.Mask d,
          Polynomial.eval (Obelisk.Substrate.CliffordSign.signSum s) (Obelisk.Substrate.CliffordSign.vanish d R)) *
    Obelisk.Substrate.CliffordSign.vanish d R
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.candPoly

/--
info: 'Obelisk.Substrate.CliffordSign.vertex_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.vertex_eq

/--
info: Obelisk.Substrate.CliffordSign.vertex_eq {d k : ℕ} {F : Polynomial ℝ}
  (hF : Obelisk.Substrate.CliffordSign.GridFeasible d k F) {R : Finset (Fin (d + 1))}
  (hR : R ⊆ Obelisk.Substrate.CliffordSign.gridZeros d F) (hRk : R.card = k) :
  F = Obelisk.Substrate.CliffordSign.candPoly d R
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.vertex_eq

/--
info: 'Obelisk.Substrate.CliffordSign.retention_roots' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.retention_roots

/--
info: Obelisk.Substrate.CliffordSign.retention_roots {d k : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d) :
  ∃ (R : Finset (Fin (d + 1))) (c : ℝ) (p : ℝ),
    R.card = k ∧
      IsGreatest {p : ℝ | Obelisk.Substrate.CliffordSign.RetentionFeasible d k p} p ∧
        ((Polynomial.C : ℝ → Polynomial ℝ) c * Obelisk.Substrate.CliffordSign.vanish d R).natDegree ≤ k ∧
          (∀ (w : Fin (d + 1)),
              0 ≤
                Polynomial.eval (Obelisk.Substrate.CliffordSign.lvl d w)
                  ((Polynomial.C : ℝ → Polynomial ℝ) c * Obelisk.Substrate.CliffordSign.vanish d R)) ∧
            (∀ w ∈ R,
                Polynomial.eval (Obelisk.Substrate.CliffordSign.lvl d w)
                    ((Polynomial.C : ℝ → Polynomial ℝ) c * Obelisk.Substrate.CliffordSign.vanish d R) =
                  0) ∧
              ∃ (μ : Obelisk.Substrate.CliffordSign.Law d),
                (∀ (s : Obelisk.Substrate.CliffordSign.Mask d),
                    μ.mass s =
                      (Obelisk.Substrate.CliffordSign.scale d)⁻¹ *
                        Polynomial.eval (Obelisk.Substrate.CliffordSign.signSum s)
                          ((Polynomial.C : ℝ → Polynomial ℝ) c * Obelisk.Substrate.CliffordSign.vanish d R)) ∧
                  (∀ (i : Fin d),
                      Obelisk.Substrate.CliffordSign.moment μ.mass (Obelisk.Substrate.CliffordSign.singletonMask i) =
                        p) ∧
                    ∀ (a : Obelisk.Substrate.CliffordSign.Mask d),
                      k < Obelisk.Substrate.CliffordSign.degree a → Obelisk.Substrate.CliffordSign.moment μ.mass a = 0
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.retention_roots
