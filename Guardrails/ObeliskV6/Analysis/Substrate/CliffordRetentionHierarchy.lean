import ObeliskV6.Analysis.Substrate.CliffordRetentionHierarchy

/-! # Guard entries for `ObeliskV6.Analysis.Substrate.CliffordRetentionHierarchy`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Substrate.CliffordRetentionHierarchy — `ObeliskV6/Analysis/Substrate/CliffordRetentionHierarchy.lean` -/

/--
info: 'Obelisk.Substrate.CliffordSign.degree_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.degree_eq_sum

/--
info: Obelisk.Substrate.CliffordSign.degree_eq_sum {d : ℕ} (a : Obelisk.Substrate.CliffordSign.Mask d) :
  Obelisk.Substrate.CliffordSign.degree a = ∑ i : Fin d, if a i = true then 1 else 0
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.degree_eq_sum

/--
info: 'Obelisk.Substrate.CliffordSign.degree_cons' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.degree_cons

/--
info: Obelisk.Substrate.CliffordSign.degree_cons {d : ℕ} (c : Bool) (a : Obelisk.Substrate.CliffordSign.Mask d) :
  Obelisk.Substrate.CliffordSign.degree (Fin.cons c a) =
    (if c = true then 1 else 0) + Obelisk.Substrate.CliffordSign.degree a
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.degree_cons

/--
info: 'Obelisk.Substrate.CliffordSign.degree_zeroMask' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.degree_zeroMask

/--
info: Obelisk.Substrate.CliffordSign.degree_zeroMask (d : ℕ) :
  Obelisk.Substrate.CliffordSign.degree (Obelisk.Substrate.CliffordSign.zeroMask d) = 0
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.degree_zeroMask

/--
info: 'Obelisk.Substrate.CliffordSign.degree_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.degree_le

/--
info: Obelisk.Substrate.CliffordSign.degree_le {d : ℕ} (a : Obelisk.Substrate.CliffordSign.Mask d) :
  Obelisk.Substrate.CliffordSign.degree a ≤ d
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.degree_le

/--
info: 'Obelisk.Substrate.CliffordSign.degree_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.degree_eq_zero_iff

/--
info: Obelisk.Substrate.CliffordSign.degree_eq_zero_iff {d : ℕ} (a : Obelisk.Substrate.CliffordSign.Mask d) :
  Obelisk.Substrate.CliffordSign.degree a = 0 ↔ a = Obelisk.Substrate.CliffordSign.zeroMask d
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.degree_eq_zero_iff

/--
info: 'Obelisk.Substrate.CliffordSign.degree_singleton' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.degree_singleton

/--
info: Obelisk.Substrate.CliffordSign.degree_singleton {d : ℕ} (i : Fin d) :
  Obelisk.Substrate.CliffordSign.degree (Obelisk.Substrate.CliffordSign.singletonMask i) = 1
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.degree_singleton

/--
info: 'Obelisk.Substrate.CliffordSign.degree_eq_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.degree_eq_one_iff

/--
info: Obelisk.Substrate.CliffordSign.degree_eq_one_iff {d : ℕ} (a : Obelisk.Substrate.CliffordSign.Mask d) :
  Obelisk.Substrate.CliffordSign.degree a = 1 ↔ ∃ (i : Fin d), a = Obelisk.Substrate.CliffordSign.singletonMask i
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.degree_eq_one_iff

/--
info: 'Obelisk.Substrate.CliffordSign.higher_iff_degree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.higher_iff_degree

/--
info: Obelisk.Substrate.CliffordSign.higher_iff_degree {d : ℕ} (a : Obelisk.Substrate.CliffordSign.Mask d) :
  Obelisk.Substrate.CliffordSign.Higher a ↔ 1 < Obelisk.Substrate.CliffordSign.degree a
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.higher_iff_degree

/--
info: 'Obelisk.Substrate.CliffordSign.degree_fullMask' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.degree_fullMask

/--
info: Obelisk.Substrate.CliffordSign.degree_fullMask (d : ℕ) :
  Obelisk.Substrate.CliffordSign.degree (Obelisk.Substrate.CliffordSign.fullMask d) = d
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.degree_fullMask

/--
info: 'Obelisk.Substrate.CliffordSign.degree_eq_top_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.degree_eq_top_iff

/--
info: Obelisk.Substrate.CliffordSign.degree_eq_top_iff {d : ℕ} (a : Obelisk.Substrate.CliffordSign.Mask d) :
  Obelisk.Substrate.CliffordSign.degree a = d ↔ a = Obelisk.Substrate.CliffordSign.fullMask d
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.degree_eq_top_iff

/--
info: def Obelisk.Substrate.CliffordSign.signSum : {d : ℕ} → Obelisk.Substrate.CliffordSign.Mask d → ℝ :=
fun {d : ℕ} (x : Obelisk.Substrate.CliffordSign.Mask d) => ∑ i : Fin d, Obelisk.Substrate.CliffordSign.sign (x i)
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.signSum

/--
info: 'Obelisk.Substrate.CliffordSign.signSum_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.signSum_eq

/--
info: Obelisk.Substrate.CliffordSign.signSum_eq {d : ℕ} (x : Obelisk.Substrate.CliffordSign.Mask d) :
  Obelisk.Substrate.CliffordSign.signSum x = (↑d : ℝ) - 2 * (↑(Obelisk.Substrate.CliffordSign.degree x) : ℝ)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.signSum_eq

/--
info: 'Obelisk.Substrate.CliffordSign.signSum_cons' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.signSum_cons

/--
info: Obelisk.Substrate.CliffordSign.signSum_cons {d : ℕ} (b : Bool) (x : Obelisk.Substrate.CliffordSign.Mask d) :
  Obelisk.Substrate.CliffordSign.signSum (Fin.cons b x) =
    Obelisk.Substrate.CliffordSign.sign b + Obelisk.Substrate.CliffordSign.signSum x
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.signSum_cons

/--
info: def Obelisk.Substrate.CliffordSign.levelSum : {d : ℕ} → ℕ → Obelisk.Substrate.CliffordSign.Mask d → ℝ :=
fun {d : ℕ} (r : ℕ) (x : Obelisk.Substrate.CliffordSign.Mask d) =>
  ∑ y : Obelisk.Substrate.CliffordSign.Mask d,
    if Obelisk.Substrate.CliffordSign.degree y = r then Obelisk.Substrate.CliffordSign.chi y x else 0
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.levelSum

/--
info: 'Obelisk.Substrate.CliffordSign.chi_cons_cons' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.chi_cons_cons

/--
info: Obelisk.Substrate.CliffordSign.chi_cons_cons {d : ℕ} (c b : Bool) (y x : Obelisk.Substrate.CliffordSign.Mask d) :
  Obelisk.Substrate.CliffordSign.chi (Fin.cons c y) (Fin.cons b x) =
    (if c = true then Obelisk.Substrate.CliffordSign.sign b else 1) * Obelisk.Substrate.CliffordSign.chi y x
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.chi_cons_cons

/--
info: 'Obelisk.Substrate.CliffordSign.levelSum_cons' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.levelSum_cons

/--
info: Obelisk.Substrate.CliffordSign.levelSum_cons {d : ℕ} (r : ℕ) (b : Bool) (x : Obelisk.Substrate.CliffordSign.Mask d) :
  Obelisk.Substrate.CliffordSign.levelSum r (Fin.cons b x) =
    Obelisk.Substrate.CliffordSign.levelSum r x +
      if r = 0 then 0 else Obelisk.Substrate.CliffordSign.sign b * Obelisk.Substrate.CliffordSign.levelSum (r - 1) x
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.levelSum_cons

/--
info: 'Obelisk.Substrate.CliffordSign.levelSum_nil' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.levelSum_nil

/--
info: Obelisk.Substrate.CliffordSign.levelSum_nil (r : ℕ) (x : Obelisk.Substrate.CliffordSign.Mask 0) :
  Obelisk.Substrate.CliffordSign.levelSum r x = if r = 0 then 1 else 0
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.levelSum_nil

/--
info: 'Obelisk.Substrate.CliffordSign.levelSum_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.levelSum_zero

/--
info: Obelisk.Substrate.CliffordSign.levelSum_zero {d : ℕ} (x : Obelisk.Substrate.CliffordSign.Mask d) :
  Obelisk.Substrate.CliffordSign.levelSum 0 x = 1
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.levelSum_zero

/--
info: 'Obelisk.Substrate.CliffordSign.levelSum_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.levelSum_one

/--
info: Obelisk.Substrate.CliffordSign.levelSum_one {d : ℕ} (x : Obelisk.Substrate.CliffordSign.Mask d) :
  Obelisk.Substrate.CliffordSign.levelSum 1 x = Obelisk.Substrate.CliffordSign.signSum x
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.levelSum_one

/--
info: 'Obelisk.Substrate.CliffordSign.sign_mul_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.sign_mul_self

/--
info: Obelisk.Substrate.CliffordSign.sign_mul_self (b : Bool) :
  Obelisk.Substrate.CliffordSign.sign b * Obelisk.Substrate.CliffordSign.sign b = 1
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.sign_mul_self

/--
info: 'Obelisk.Substrate.CliffordSign.levelSum_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.levelSum_two

/--
info: Obelisk.Substrate.CliffordSign.levelSum_two {d : ℕ} (x : Obelisk.Substrate.CliffordSign.Mask d) :
  Obelisk.Substrate.CliffordSign.levelSum 2 x = (Obelisk.Substrate.CliffordSign.signSum x ^ 2 - (↑d : ℝ)) / 2
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.levelSum_two

/--
info: 'Obelisk.Substrate.CliffordSign.feasible_one_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.feasible_one_upper

/--
info: Obelisk.Substrate.CliffordSign.feasible_one_upper {d : ℕ} (hd : 1 ≤ d) {p : ℝ}
  (h : Obelisk.Substrate.CliffordSign.RetentionFeasible d 1 p) : p ≤ 1 / (↑d : ℝ)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.feasible_one_upper

/--
info: 'Obelisk.Substrate.CliffordSign.p_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.p_one

/--
info: Obelisk.Substrate.CliffordSign.p_one {d : ℕ} (hd : 1 ≤ d) :
  IsGreatest {p : ℝ | Obelisk.Substrate.CliffordSign.RetentionFeasible d 1 p} (1 / (↑d : ℝ))
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.p_one

/--
info: def Obelisk.Substrate.CliffordSign.pointLaw : (d : ℕ) → Obelisk.Substrate.CliffordSign.Law d :=
fun (d : ℕ) =>
  {
    mass := fun (s : Obelisk.Substrate.CliffordSign.Mask d) =>
      if s = Obelisk.Substrate.CliffordSign.zeroMask d then 1 else 0,
    nonneg := ⋯, total := ⋯ }
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.pointLaw

/--
info: 'Obelisk.Substrate.CliffordSign.pointLaw_moment' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.pointLaw_moment

/--
info: Obelisk.Substrate.CliffordSign.pointLaw_moment {d : ℕ} (a : Obelisk.Substrate.CliffordSign.Mask d) :
  Obelisk.Substrate.CliffordSign.moment (Obelisk.Substrate.CliffordSign.pointLaw d).mass a = 1
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.pointLaw_moment

/--
info: 'Obelisk.Substrate.CliffordSign.p_top' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.p_top

/--
info: Obelisk.Substrate.CliffordSign.p_top {d : ℕ} (hd : 1 ≤ d) :
  IsGreatest {p : ℝ | Obelisk.Substrate.CliffordSign.RetentionFeasible d d p} 1
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.p_top

/--
info: 'Obelisk.Substrate.CliffordSign.prod_sign_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.prod_sign_sq

/--
info: Obelisk.Substrate.CliffordSign.prod_sign_sq {d : ℕ} (s : Obelisk.Substrate.CliffordSign.Mask d) :
  (∏ i : Fin d, Obelisk.Substrate.CliffordSign.sign (s i)) * ∏ i : Fin d, Obelisk.Substrate.CliffordSign.sign (s i) = 1
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.prod_sign_sq

/--
info: 'Obelisk.Substrate.CliffordSign.chi_fullMask' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.chi_fullMask

/--
info: Obelisk.Substrate.CliffordSign.chi_fullMask {d : ℕ} (s : Obelisk.Substrate.CliffordSign.Mask d) :
  Obelisk.Substrate.CliffordSign.chi (Obelisk.Substrate.CliffordSign.fullMask d) s =
    ∏ i : Fin d, Obelisk.Substrate.CliffordSign.sign (s i)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.chi_fullMask

/--
info: 'Obelisk.Substrate.CliffordSign.signSum_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.signSum_le

/--
info: Obelisk.Substrate.CliffordSign.signSum_le {d : ℕ} (s : Obelisk.Substrate.CliffordSign.Mask d) :
  Obelisk.Substrate.CliffordSign.signSum s ≤ (↑d : ℝ)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.signSum_le

/--
info: 'Obelisk.Substrate.CliffordSign.parity_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.parity_bound

/--
info: Obelisk.Substrate.CliffordSign.parity_bound {d : ℕ} (s : Obelisk.Substrate.CliffordSign.Mask d) :
  Obelisk.Substrate.CliffordSign.signSum s ≤ (↑d : ℝ) - 1 + ∏ i : Fin d, Obelisk.Substrate.CliffordSign.sign (s i)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.parity_bound

/--
info: 'Obelisk.Substrate.CliffordSign.sum_first_moments' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.sum_first_moments

/--
info: Obelisk.Substrate.CliffordSign.sum_first_moments {d : ℕ} (μ : Obelisk.Substrate.CliffordSign.Law d) :
  ∑ i : Fin d, Obelisk.Substrate.CliffordSign.moment μ.mass (Obelisk.Substrate.CliffordSign.singletonMask i) =
    ∑ s : Obelisk.Substrate.CliffordSign.Mask d, Obelisk.Substrate.CliffordSign.signSum s * μ.mass s
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.sum_first_moments

/--
info: 'Obelisk.Substrate.CliffordSign.feasible_top_sub_one_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.feasible_top_sub_one_upper

/--
info: Obelisk.Substrate.CliffordSign.feasible_top_sub_one_upper {d : ℕ} (hd : 1 ≤ d) {p : ℝ}
  (h : Obelisk.Substrate.CliffordSign.RetentionFeasible d (d - 1) p) : p ≤ 1 - 1 / (↑d : ℝ)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.feasible_top_sub_one_upper

/--
info: def Obelisk.Substrate.CliffordSign.halfLaw : (d : ℕ) → 1 ≤ d → Obelisk.Substrate.CliffordSign.Law d :=
fun (d : ℕ) (hd : 1 ≤ d) =>
  {
    mass := fun (s : Obelisk.Substrate.CliffordSign.Mask d) =>
      (1 / 2 * if s = Obelisk.Substrate.CliffordSign.zeroMask d then 1 else 0) +
        1 / (2 * (↑d : ℝ)) * ∑ j : Fin d, if s = Obelisk.Substrate.CliffordSign.singletonMask j then 1 else 0,
    nonneg := ⋯, total := ⋯ }
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.halfLaw

/--
info: 'Obelisk.Substrate.CliffordSign.halfLaw_moment' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.halfLaw_moment

/--
info: Obelisk.Substrate.CliffordSign.halfLaw_moment {d : ℕ} (hd : 1 ≤ d) (a : Obelisk.Substrate.CliffordSign.Mask d) :
  Obelisk.Substrate.CliffordSign.moment (Obelisk.Substrate.CliffordSign.halfLaw d hd).mass a =
    1 / 2 +
      1 / (2 * (↑d : ℝ)) *
        ∑ j : Fin d, Obelisk.Substrate.CliffordSign.chi a (Obelisk.Substrate.CliffordSign.singletonMask j)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.halfLaw_moment

/--
info: 'Obelisk.Substrate.CliffordSign.sum_chi_single_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.sum_chi_single_single

/--
info: Obelisk.Substrate.CliffordSign.sum_chi_single_single {d : ℕ} (i : Fin d) :
  ∑ j : Fin d,
      Obelisk.Substrate.CliffordSign.chi (Obelisk.Substrate.CliffordSign.singletonMask i)
        (Obelisk.Substrate.CliffordSign.singletonMask j) =
    (↑d : ℝ) - 2
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.sum_chi_single_single

/--
info: 'Obelisk.Substrate.CliffordSign.chi_full_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.chi_full_single

/--
info: Obelisk.Substrate.CliffordSign.chi_full_single {d : ℕ} (j : Fin d) :
  Obelisk.Substrate.CliffordSign.chi (Obelisk.Substrate.CliffordSign.fullMask d)
      (Obelisk.Substrate.CliffordSign.singletonMask j) =
    -1
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.chi_full_single

/--
info: 'Obelisk.Substrate.CliffordSign.p_top_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.p_top_sub_one

/--
info: Obelisk.Substrate.CliffordSign.p_top_sub_one {d : ℕ} (hd : 1 ≤ d) :
  IsGreatest {p : ℝ | Obelisk.Substrate.CliffordSign.RetentionFeasible d (d - 1) p} (1 - 1 / (↑d : ℝ))
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.p_top_sub_one

/--
info: def Obelisk.Substrate.CliffordSign.twoTable : {d : ℕ} → ℝ → ℝ → Obelisk.Substrate.CliffordSign.Mask d → ℝ :=
fun {d : ℕ} (p q : ℝ) (y : Obelisk.Substrate.CliffordSign.Mask d) =>
  if Obelisk.Substrate.CliffordSign.degree y = 0 then 1
  else
    if Obelisk.Substrate.CliffordSign.degree y = 1 then p
    else if Obelisk.Substrate.CliffordSign.degree y = 2 then q else 0
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.twoTable

/--
info: 'Obelisk.Substrate.CliffordSign.inverse_twoTable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.inverse_twoTable

/--
info: Obelisk.Substrate.CliffordSign.inverse_twoTable {d : ℕ} (p q : ℝ) (s : Obelisk.Substrate.CliffordSign.Mask d) :
  Obelisk.Substrate.CliffordSign.inverse (Obelisk.Substrate.CliffordSign.twoTable p q) s =
    (Obelisk.Substrate.CliffordSign.scale d)⁻¹ *
      (1 + p * Obelisk.Substrate.CliffordSign.signSum s +
        q * ((Obelisk.Substrate.CliffordSign.signSum s ^ 2 - (↑d : ℝ)) / 2))
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.inverse_twoTable

/--
info: 'Obelisk.Substrate.CliffordSign.even_mul_add_two_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.even_mul_add_two_nonneg

/--
info: Obelisk.Substrate.CliffordSign.even_mul_add_two_nonneg (n : ℤ) (h : Even n) : 0 ≤ n * (n + 2)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.even_mul_add_two_nonneg

/--
info: structure Obelisk.Substrate.CliffordSign.Bracket (d a : ℕ) : Prop
number of parameters: 2
fields:
  Obelisk.Substrate.CliffordSign.Bracket.parity : a % 2 = d % 2
  Obelisk.Substrate.CliffordSign.Bracket.lower : a * a ≤ d
  Obelisk.Substrate.CliffordSign.Bracket.upper : d ≤ (a + 2) * (a + 2)
  Obelisk.Substrate.CliffordSign.Bracket.le : a + 2 ≤ d
constructor:
  Obelisk.Substrate.CliffordSign.Bracket.mk {d a : ℕ} (parity : a % 2 = d % 2) (lower : a * a ≤ d)
    (upper : d ≤ (a + 2) * (a + 2)) (le : a + 2 ≤ d) : Obelisk.Substrate.CliffordSign.Bracket d a
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.Bracket

/--
info: 'Obelisk.Substrate.CliffordSign.grid_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.grid_nonneg

/--
info: Obelisk.Substrate.CliffordSign.grid_nonneg {d a : ℕ} (hb : Obelisk.Substrate.CliffordSign.Bracket d a)
  (s : Obelisk.Substrate.CliffordSign.Mask d) :
  0 ≤
    (Obelisk.Substrate.CliffordSign.signSum s + (↑a : ℝ)) * (Obelisk.Substrate.CliffordSign.signSum s + ((↑a : ℝ) + 2))
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.grid_nonneg

/--
info: def Obelisk.Substrate.CliffordSign.pTwo : ℕ → ℕ → ℝ :=
fun (d a : ℕ) => ((↑a : ℝ) + ((↑a : ℝ) + 2)) / ((↑d : ℝ) + (↑a : ℝ) * ((↑a : ℝ) + 2))
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.pTwo

/--
info: 'Obelisk.Substrate.CliffordSign.two_attained' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.two_attained

/--
info: Obelisk.Substrate.CliffordSign.two_attained {d a : ℕ} (hb : Obelisk.Substrate.CliffordSign.Bracket d a) :
  Obelisk.Substrate.CliffordSign.RetentionFeasible d 2 (Obelisk.Substrate.CliffordSign.pTwo d a)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.two_attained

/--
info: def Obelisk.Substrate.CliffordSign.permMask : {d : ℕ} →
  Equiv.Perm (Fin d) → Obelisk.Substrate.CliffordSign.Mask d ≃ Obelisk.Substrate.CliffordSign.Mask d :=
fun {d : ℕ} (σ : Equiv.Perm (Fin d)) =>
  { toFun := fun (y : Obelisk.Substrate.CliffordSign.Mask d) => y ∘ (⇑σ : Fin d → Fin d),
    invFun := fun (y : Obelisk.Substrate.CliffordSign.Mask d) => y ∘ (⇑(Equiv.symm σ) : Fin d → Fin d), left_inv := ⋯,
    right_inv := ⋯ }
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.permMask

/--
info: 'Obelisk.Substrate.CliffordSign.chi_perm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.chi_perm

/--
info: Obelisk.Substrate.CliffordSign.chi_perm {d : ℕ} (σ : Equiv.Perm (Fin d)) (y x : Obelisk.Substrate.CliffordSign.Mask d) :
  Obelisk.Substrate.CliffordSign.chi (y ∘ (⇑σ : Fin d → Fin d)) (x ∘ (⇑σ : Fin d → Fin d)) =
    Obelisk.Substrate.CliffordSign.chi y x
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.chi_perm

/--
info: 'Obelisk.Substrate.CliffordSign.degree_perm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.degree_perm

/--
info: Obelisk.Substrate.CliffordSign.degree_perm {d : ℕ} (σ : Equiv.Perm (Fin d))
  (y : Obelisk.Substrate.CliffordSign.Mask d) :
  Obelisk.Substrate.CliffordSign.degree (y ∘ (⇑σ : Fin d → Fin d)) = Obelisk.Substrate.CliffordSign.degree y
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.degree_perm

/--
info: 'Obelisk.Substrate.CliffordSign.levelSum_perm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.levelSum_perm

/--
info: Obelisk.Substrate.CliffordSign.levelSum_perm {d : ℕ} (w : ℕ) (σ : Equiv.Perm (Fin d))
  (x : Obelisk.Substrate.CliffordSign.Mask d) :
  Obelisk.Substrate.CliffordSign.levelSum w (x ∘ (⇑σ : Fin d → Fin d)) = Obelisk.Substrate.CliffordSign.levelSum w x
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.levelSum_perm

/--
info: 'Obelisk.Substrate.CliffordSign.exists_perm_of_degree_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.exists_perm_of_degree_eq

/--
info: Obelisk.Substrate.CliffordSign.exists_perm_of_degree_eq {d : ℕ} (a a' : Obelisk.Substrate.CliffordSign.Mask d)
  (h : Obelisk.Substrate.CliffordSign.degree a = Obelisk.Substrate.CliffordSign.degree a') :
  ∃ (σ : Equiv.Perm (Fin d)), a' = a ∘ (⇑σ : Fin d → Fin d)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.exists_perm_of_degree_eq

/--
info: 'Obelisk.Substrate.CliffordSign.levelSum_degree_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.levelSum_degree_eq

/--
info: Obelisk.Substrate.CliffordSign.levelSum_degree_eq {d : ℕ} (w : ℕ) (a a' : Obelisk.Substrate.CliffordSign.Mask d)
  (h : Obelisk.Substrate.CliffordSign.degree a = Obelisk.Substrate.CliffordSign.degree a') :
  Obelisk.Substrate.CliffordSign.levelSum w a = Obelisk.Substrate.CliffordSign.levelSum w a'
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.levelSum_degree_eq

/--
info: def Obelisk.Substrate.CliffordSign.levelCount : ℕ → ℕ → ℝ :=
fun (d w : ℕ) =>
  ∑ s : Obelisk.Substrate.CliffordSign.Mask d, if Obelisk.Substrate.CliffordSign.degree s = w then 1 else 0
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.levelCount

/--
info: def Obelisk.Substrate.CliffordSign.prefixMask : (d : ℕ) → ℕ → Obelisk.Substrate.CliffordSign.Mask d :=
fun (d w : ℕ) (i : Fin d) => decide ((↑i : ℕ) < w)
-/
#guard_msgs in
#print Obelisk.Substrate.CliffordSign.prefixMask

/--
info: 'Obelisk.Substrate.CliffordSign.degree_prefixMask' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.degree_prefixMask

/--
info: Obelisk.Substrate.CliffordSign.degree_prefixMask {d w : ℕ} (h : w ≤ d) :
  Obelisk.Substrate.CliffordSign.degree (Obelisk.Substrate.CliffordSign.prefixMask d w) = w
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.degree_prefixMask

/--
info: 'Obelisk.Substrate.CliffordSign.levelCount_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.levelCount_pos

/--
info: Obelisk.Substrate.CliffordSign.levelCount_pos {d w : ℕ} (h : w ≤ d) : 0 < Obelisk.Substrate.CliffordSign.levelCount d w
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.levelCount_pos

/--
info: 'Obelisk.Substrate.CliffordSign.levelSum_zeroMask' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.levelSum_zeroMask

/--
info: Obelisk.Substrate.CliffordSign.levelSum_zeroMask {d : ℕ} (w : ℕ) :
  Obelisk.Substrate.CliffordSign.levelSum w (Obelisk.Substrate.CliffordSign.zeroMask d) =
    Obelisk.Substrate.CliffordSign.levelCount d w
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.levelSum_zeroMask

/--
info: 'Obelisk.Substrate.CliffordSign.levelSum_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.levelSum_swap

/--
info: Obelisk.Substrate.CliffordSign.levelSum_swap {d : ℕ} (r w : ℕ) :
  (∑ a : Obelisk.Substrate.CliffordSign.Mask d,
      if Obelisk.Substrate.CliffordSign.degree a = r then Obelisk.Substrate.CliffordSign.levelSum w a else 0) =
    ∑ s : Obelisk.Substrate.CliffordSign.Mask d,
      if Obelisk.Substrate.CliffordSign.degree s = w then Obelisk.Substrate.CliffordSign.levelSum r s else 0
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.levelSum_swap

/--
info: 'Obelisk.Substrate.CliffordSign.signSum_zeroMask' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.signSum_zeroMask

/--
info: Obelisk.Substrate.CliffordSign.signSum_zeroMask (d : ℕ) :
  Obelisk.Substrate.CliffordSign.signSum (Obelisk.Substrate.CliffordSign.zeroMask d) = (↑d : ℝ)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.signSum_zeroMask

/--
info: 'Obelisk.Substrate.CliffordSign.level_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.level_mass

/--
info: Obelisk.Substrate.CliffordSign.level_mass {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (μ : Obelisk.Substrate.CliffordSign.Law d)
  (h1 :
    ∀ (i : Fin d), Obelisk.Substrate.CliffordSign.moment μ.mass (Obelisk.Substrate.CliffordSign.singletonMask i) = p)
  (hh :
    ∀ (a : Obelisk.Substrate.CliffordSign.Mask d),
      2 < Obelisk.Substrate.CliffordSign.degree a → Obelisk.Substrate.CliffordSign.moment μ.mass a = 0) :
  ∃ (q : ℝ),
    ∀ (w : ℕ),
      (Obelisk.Substrate.CliffordSign.scale d *
          ∑ s : Obelisk.Substrate.CliffordSign.Mask d,
            if Obelisk.Substrate.CliffordSign.degree s = w then μ.mass s else 0) =
        Obelisk.Substrate.CliffordSign.levelCount d w *
          (1 + p * ((↑d : ℝ) - 2 * (↑w : ℝ)) + q * ((((↑d : ℝ) - 2 * (↑w : ℝ)) ^ 2 - (↑d : ℝ)) / 2))
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.level_mass

/--
info: 'Obelisk.Substrate.CliffordSign.two_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.two_upper

/--
info: Obelisk.Substrate.CliffordSign.two_upper {d a : ℕ} (hb : Obelisk.Substrate.CliffordSign.Bracket d a) {p : ℝ}
  (h : Obelisk.Substrate.CliffordSign.RetentionFeasible d 2 p) : p ≤ Obelisk.Substrate.CliffordSign.pTwo d a
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.two_upper

/--
info: 'Obelisk.Substrate.CliffordSign.p_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.CliffordSign.p_two

/--
info: Obelisk.Substrate.CliffordSign.p_two {d a : ℕ} (hb : Obelisk.Substrate.CliffordSign.Bracket d a) :
  IsGreatest {p : ℝ | Obelisk.Substrate.CliffordSign.RetentionFeasible d 2 p} (Obelisk.Substrate.CliffordSign.pTwo d a)
-/
#guard_msgs in
#check Obelisk.Substrate.CliffordSign.p_two
