import ObeliskV6.Analysis.Substrate.CliffordMemoryBound

/-! # Guard entries for `ObeliskV6.Analysis.Substrate.CliffordMemoryBound`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Substrate.CliffordMemoryBound — `ObeliskV6/Analysis/Substrate/CliffordMemoryBound.lean` -/

/--
info: def Obelisk.Substrate.CliffordSign.entropy : {d : ℕ} → Obelisk.Substrate.CliffordSign.Law d → ℝ :=
fun {d : ℕ} (μ : Obelisk.Substrate.CliffordSign.Law d) =>
  ∑ s : Obelisk.Substrate.CliffordSign.Mask d, (μ.mass s).negMulLog
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.entropy

/--
info: def Obelisk.Substrate.CliffordSign.marg : {d : ℕ} → Obelisk.Substrate.CliffordSign.Law d → Fin d → Bool → ℝ :=
fun {d : ℕ} (μ : Obelisk.Substrate.CliffordSign.Law d) (i : Fin d) (b : Bool) =>
  ∑ s : Obelisk.Substrate.CliffordSign.Mask d, if s i = b then μ.mass s else 0
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.marg

/--
info: 'Obelisk.Substrate.CliffordSign.indicator_sign' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.indicator_sign

/--
info: Obelisk.Substrate.CliffordSign.indicator_sign (b c : Bool) :
  (if c = b then 1 else 0) = (1 + Obelisk.Substrate.CliffordSign.sign b * Obelisk.Substrate.CliffordSign.sign c) / 2
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.indicator_sign

/--
info: 'Obelisk.Substrate.CliffordSign.marginal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.marginal

/--
info: Obelisk.Substrate.CliffordSign.marginal {d : ℕ} (μ : Obelisk.Substrate.CliffordSign.Law d) (i : Fin d) (b : Bool) :
  Obelisk.Substrate.CliffordSign.marg μ i b =
    (1 +
        Obelisk.Substrate.CliffordSign.sign b *
          Obelisk.Substrate.CliffordSign.moment μ.mass (Obelisk.Substrate.CliffordSign.singletonMask i)) /
      2
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.marginal

/--
info: 'Obelisk.Substrate.CliffordSign.mass_le_marg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.mass_le_marg

/--
info: Obelisk.Substrate.CliffordSign.mass_le_marg {d : ℕ} (μ : Obelisk.Substrate.CliffordSign.Law d)
  (s : Obelisk.Substrate.CliffordSign.Mask d) (i : Fin d) : μ.mass s ≤ Obelisk.Substrate.CliffordSign.marg μ i (s i)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.mass_le_marg

/--
info: 'Obelisk.Substrate.CliffordSign.marg_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.marg_nonneg

/--
info: Obelisk.Substrate.CliffordSign.marg_nonneg {d : ℕ} (μ : Obelisk.Substrate.CliffordSign.Law d) (i : Fin d) (b : Bool) :
  0 ≤ Obelisk.Substrate.CliffordSign.marg μ i b
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.marg_nonneg

/--
info: 'Obelisk.Substrate.CliffordSign.marg_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.marg_sum

/--
info: Obelisk.Substrate.CliffordSign.marg_sum {d : ℕ} (μ : Obelisk.Substrate.CliffordSign.Law d) (i : Fin d) :
  Obelisk.Substrate.CliffordSign.marg μ i false + Obelisk.Substrate.CliffordSign.marg μ i true = 1
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.marg_sum

/--
info: def Obelisk.Substrate.CliffordSign.prodMarg : {d : ℕ} →
  Obelisk.Substrate.CliffordSign.Law d → Obelisk.Substrate.CliffordSign.Mask d → ℝ :=
fun {d : ℕ} (μ : Obelisk.Substrate.CliffordSign.Law d) (s : Obelisk.Substrate.CliffordSign.Mask d) =>
  ∏ i : Fin d, Obelisk.Substrate.CliffordSign.marg μ i (s i)
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.prodMarg

/--
info: 'Obelisk.Substrate.CliffordSign.sum_prodMarg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.sum_prodMarg

/--
info: Obelisk.Substrate.CliffordSign.sum_prodMarg {d : ℕ} (μ : Obelisk.Substrate.CliffordSign.Law d) :
  ∑ s : Obelisk.Substrate.CliffordSign.Mask d, Obelisk.Substrate.CliffordSign.prodMarg μ s = 1
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.sum_prodMarg

/--
info: 'Obelisk.Substrate.CliffordSign.sum_mul_marg_fn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.sum_mul_marg_fn

/--
info: Obelisk.Substrate.CliffordSign.sum_mul_marg_fn {d : ℕ} (μ : Obelisk.Substrate.CliffordSign.Law d) (i : Fin d)
  (f : Bool → ℝ) :
  ∑ s : Obelisk.Substrate.CliffordSign.Mask d, μ.mass s * f (s i) =
    ∑ b : Bool, Obelisk.Substrate.CliffordSign.marg μ i b * f b
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.sum_mul_marg_fn

/--
info: 'Obelisk.Substrate.CliffordSign.binEntropy_marg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.binEntropy_marg

/--
info: Obelisk.Substrate.CliffordSign.binEntropy_marg {d : ℕ} (μ : Obelisk.Substrate.CliffordSign.Law d) (i : Fin d) :
  (Obelisk.Substrate.CliffordSign.marg μ i true).negMulLog + (Obelisk.Substrate.CliffordSign.marg μ i false).negMulLog =
    Real.binEntropy
      ((1 + |Obelisk.Substrate.CliffordSign.moment μ.mass (Obelisk.Substrate.CliffordSign.singletonMask i)|) / 2)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.binEntropy_marg

/--
info: 'Obelisk.Substrate.CliffordSign.cross_entropy_product' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.cross_entropy_product

/--
info: Obelisk.Substrate.CliffordSign.cross_entropy_product {d : ℕ} (μ : Obelisk.Substrate.CliffordSign.Law d) :
  -∑ s : Obelisk.Substrate.CliffordSign.Mask d, μ.mass s * Real.log (Obelisk.Substrate.CliffordSign.prodMarg μ s) =
    ∑ i : Fin d,
      Real.binEntropy
        ((1 + |Obelisk.Substrate.CliffordSign.moment μ.mass (Obelisk.Substrate.CliffordSign.singletonMask i)|) / 2)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.cross_entropy_product

/--
info: 'Obelisk.Substrate.CliffordSign.gibbs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.gibbs

/--
info: Obelisk.Substrate.CliffordSign.gibbs {d : ℕ} (μ : Obelisk.Substrate.CliffordSign.Law d)
  (q : Obelisk.Substrate.CliffordSign.Mask d → ℝ) (hnn : ∀ (s : Obelisk.Substrate.CliffordSign.Mask d), 0 ≤ q s)
  (hq : ∀ (s : Obelisk.Substrate.CliffordSign.Mask d), 0 < μ.mass s → 0 < q s)
  (hsum : ∑ s : Obelisk.Substrate.CliffordSign.Mask d, q s ≤ 1) :
  ∑ s : Obelisk.Substrate.CliffordSign.Mask d, μ.mass s * Real.log (q s) ≤
    ∑ s : Obelisk.Substrate.CliffordSign.Mask d, μ.mass s * Real.log (μ.mass s)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.gibbs

/--
info: 'Obelisk.Substrate.CliffordSign.entropy_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.entropy_eq

/--
info: Obelisk.Substrate.CliffordSign.entropy_eq {d : ℕ} (μ : Obelisk.Substrate.CliffordSign.Law d) :
  Obelisk.Substrate.CliffordSign.entropy μ =
    -∑ s : Obelisk.Substrate.CliffordSign.Mask d, μ.mass s * Real.log (μ.mass s)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.entropy_eq

/--
info: 'Obelisk.Substrate.CliffordSign.prodMarg_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.prodMarg_nonneg

/--
info: Obelisk.Substrate.CliffordSign.prodMarg_nonneg {d : ℕ} (μ : Obelisk.Substrate.CliffordSign.Law d)
  (s : Obelisk.Substrate.CliffordSign.Mask d) : 0 ≤ Obelisk.Substrate.CliffordSign.prodMarg μ s
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.prodMarg_nonneg

/--
info: 'Obelisk.Substrate.CliffordSign.entropy_le_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.entropy_le_sum

/--
info: Obelisk.Substrate.CliffordSign.entropy_le_sum {d : ℕ} (μ : Obelisk.Substrate.CliffordSign.Law d) :
  Obelisk.Substrate.CliffordSign.entropy μ ≤
    ∑ i : Fin d,
      Real.binEntropy
        ((1 + |Obelisk.Substrate.CliffordSign.moment μ.mass (Obelisk.Substrate.CliffordSign.singletonMask i)|) / 2)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.entropy_le_sum

/--
info: def Obelisk.Substrate.CliffordSign.information : {d : ℕ} → Obelisk.Substrate.CliffordSign.Law d → ℝ :=
fun {d : ℕ} (μ : Obelisk.Substrate.CliffordSign.Law d) =>
  (↑d : ℝ) * Real.log 2 - Obelisk.Substrate.CliffordSign.entropy μ
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.information

/--
info: 'Obelisk.Substrate.CliffordSign.information_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.information_lower

/--
info: Obelisk.Substrate.CliffordSign.information_lower {d : ℕ} (μ : Obelisk.Substrate.CliffordSign.Law d) :
  ∑ i : Fin d,
      (Real.log 2 -
        Real.binEntropy
          ((1 + |Obelisk.Substrate.CliffordSign.moment μ.mass (Obelisk.Substrate.CliffordSign.singletonMask i)|) / 2)) ≤
    Obelisk.Substrate.CliffordSign.information μ
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.information_lower

/--
info: 'Obelisk.Substrate.CliffordSign.channel_information_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.channel_information_lower

/--
info: Obelisk.Substrate.CliffordSign.channel_information_lower.{u_1} {d : ℕ} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  [Nonempty ι] (D F : Obelisk.Substrate.CliffordCarrier.BalancedData d ι)
  (L : Obelisk.Substrate.CliffordSign.ChannelMap ι) (h : Obelisk.Substrate.CliffordSign.CPTP L) :
  ∑ i : Fin d,
      (Real.log 2 -
        Real.binEntropy
          ((1 + |Obelisk.Substrate.CliffordSign.transfer D F L (Obelisk.Substrate.CliffordSign.singletonMask i)|) /
            2)) ≤
    Obelisk.Substrate.CliffordSign.information (Obelisk.Substrate.CliffordSign.channelSignLaw D F L h)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.channel_information_lower

/--
info: def Obelisk.Substrate.CliffordSign.prodFactor : {d : ℕ} → (Fin d → ℝ) → Fin d → Bool → ℝ :=
fun {d : ℕ} (v : Fin d → ℝ) (i : Fin d) (b : Bool) => (1 + Obelisk.Substrate.CliffordSign.sign b * v i) / 2
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.prodFactor

/--
info: 'Obelisk.Substrate.CliffordSign.prodFactor_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.prodFactor_nonneg

/--
info: Obelisk.Substrate.CliffordSign.prodFactor_nonneg {d : ℕ} (v : Fin d → ℝ) (hv : ∀ (i : Fin d), |v i| ≤ 1) (i : Fin d)
  (b : Bool) : 0 ≤ Obelisk.Substrate.CliffordSign.prodFactor v i b
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.prodFactor_nonneg

/--
info: 'Obelisk.Substrate.CliffordSign.prodFactor_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.prodFactor_sum

/--
info: Obelisk.Substrate.CliffordSign.prodFactor_sum {d : ℕ} (v : Fin d → ℝ) (i : Fin d) :
  ∑ b : Bool, Obelisk.Substrate.CliffordSign.prodFactor v i b = 1
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.prodFactor_sum

/--
info: 'Obelisk.Substrate.CliffordSign.prodFactor_moment' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.prodFactor_moment

/--
info: Obelisk.Substrate.CliffordSign.prodFactor_moment {d : ℕ} (v : Fin d → ℝ) (i : Fin d) :
  ∑ b : Bool, Obelisk.Substrate.CliffordSign.sign b * Obelisk.Substrate.CliffordSign.prodFactor v i b = v i
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.prodFactor_moment

/--
info: def Obelisk.Substrate.CliffordSign.productLaw : {d : ℕ} →
  (v : Fin d → ℝ) → (∀ (i : Fin d), |v i| ≤ 1) → Obelisk.Substrate.CliffordSign.Law d :=
fun {d : ℕ} (v : Fin d → ℝ) (hv : ∀ (i : Fin d), |v i| ≤ 1) =>
  {
    mass := fun (s : Obelisk.Substrate.CliffordSign.Mask d) =>
      ∏ i : Fin d, Obelisk.Substrate.CliffordSign.prodFactor v i (s i),
    nonneg := ⋯, total := ⋯ }
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.productLaw

/--
info: 'Obelisk.Substrate.CliffordSign.productLaw_moment' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.productLaw_moment

/--
info: Obelisk.Substrate.CliffordSign.productLaw_moment {d : ℕ} (v : Fin d → ℝ) (hv : ∀ (i : Fin d), |v i| ≤ 1) (i : Fin d) :
  Obelisk.Substrate.CliffordSign.moment (Obelisk.Substrate.CliffordSign.productLaw v hv).mass
      (Obelisk.Substrate.CliffordSign.singletonMask i) =
    v i
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.productLaw_moment

/--
info: 'Obelisk.Substrate.CliffordSign.productLaw_marg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.productLaw_marg

/--
info: Obelisk.Substrate.CliffordSign.productLaw_marg {d : ℕ} (v : Fin d → ℝ) (hv : ∀ (i : Fin d), |v i| ≤ 1) (i : Fin d)
  (b : Bool) :
  Obelisk.Substrate.CliffordSign.marg (Obelisk.Substrate.CliffordSign.productLaw v hv) i b =
    Obelisk.Substrate.CliffordSign.prodFactor v i b
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.productLaw_marg

/--
info: 'Obelisk.Substrate.CliffordSign.productLaw_entropy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.productLaw_entropy

/--
info: Obelisk.Substrate.CliffordSign.productLaw_entropy {d : ℕ} (v : Fin d → ℝ) (hv : ∀ (i : Fin d), |v i| ≤ 1) :
  Obelisk.Substrate.CliffordSign.entropy (Obelisk.Substrate.CliffordSign.productLaw v hv) =
    ∑ i : Fin d, Real.binEntropy ((1 + |v i|) / 2)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.productLaw_entropy

/--
info: 'Obelisk.Substrate.CliffordSign.productLaw_information' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.productLaw_information

/--
info: Obelisk.Substrate.CliffordSign.productLaw_information {d : ℕ} (v : Fin d → ℝ) (hv : ∀ (i : Fin d), |v i| ≤ 1) :
  Obelisk.Substrate.CliffordSign.information (Obelisk.Substrate.CliffordSign.productLaw v hv) =
    ∑ i : Fin d, (Real.log 2 - Real.binEntropy ((1 + |v i|) / 2))
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.productLaw_information

/--
info: 'Obelisk.Substrate.CliffordSign.collision_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.collision_lower

/--
info: Obelisk.Substrate.CliffordSign.collision_lower {d : ℕ} (μ : Obelisk.Substrate.CliffordSign.Law d) :
  Real.exp (-Obelisk.Substrate.CliffordSign.entropy μ) ≤ ∑ s : Obelisk.Substrate.CliffordSign.Mask d, μ.mass s ^ 2
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.collision_lower

/--
info: def Obelisk.Substrate.CliffordSign.activeCount : ℕ → ℕ → ℝ :=
fun (d k : ℕ) => (↑{a : Obelisk.Substrate.CliffordSign.Mask d | Obelisk.Substrate.CliffordSign.degree a ≤ k}.card : ℝ)
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.activeCount

/--
info: 'Obelisk.Substrate.CliffordSign.activeCount_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.activeCount_pos

/--
info: Obelisk.Substrate.CliffordSign.activeCount_pos (d k : ℕ) : 0 < Obelisk.Substrate.CliffordSign.activeCount d k
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.activeCount_pos

/--
info: 'Obelisk.Substrate.CliffordSign.binEntropy_abs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.binEntropy_abs

/--
info: Obelisk.Substrate.CliffordSign.binEntropy_abs (p : ℝ) : Real.binEntropy ((1 + |p|) / 2) = Real.binEntropy ((1 + p) / 2)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.binEntropy_abs

/--
info: 'Obelisk.Substrate.CliffordSign.active_word_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.active_word_bound

/--
info: Obelisk.Substrate.CliffordSign.active_word_bound {d k : ℕ} {p : ℝ}
  (h : Obelisk.Substrate.CliffordSign.RetentionFeasible d k p) :
  (↑d : ℝ) * (Real.log 2 - Real.binEntropy ((1 + p) / 2)) ≤ Real.log (Obelisk.Substrate.CliffordSign.activeCount d k)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.active_word_bound

/--
info: 'Obelisk.Substrate.CliffordSign.active_word_bound_rpow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.active_word_bound_rpow

/--
info: Obelisk.Substrate.CliffordSign.active_word_bound_rpow {d k : ℕ} {p : ℝ}
  (h : Obelisk.Substrate.CliffordSign.RetentionFeasible d k p) :
  2 ^ ((↑d : ℝ) * (1 - Real.binEntropy ((1 + p) / 2) / Real.log 2)) ≤ Obelisk.Substrate.CliffordSign.activeCount d k
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.active_word_bound_rpow

/--
info: 'Obelisk.Substrate.CliffordSign.card_degree_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.card_degree_eq

/--
info: Obelisk.Substrate.CliffordSign.card_degree_eq (d j : ℕ) :
  {a : Obelisk.Substrate.CliffordSign.Mask d | Obelisk.Substrate.CliffordSign.degree a = j}.card = d.choose j
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.card_degree_eq

/--
info: 'Obelisk.Substrate.CliffordSign.activeCount_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.activeCount_eq

/--
info: Obelisk.Substrate.CliffordSign.activeCount_eq (d k : ℕ) :
  Obelisk.Substrate.CliffordSign.activeCount d k = ∑ j ∈ Finset.range (k + 1), (↑(d.choose j) : ℝ)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.activeCount_eq
