import ObeliskV6.Analysis.Information.OneBitApprox

/-! # Guard entries for `ObeliskV6.Analysis.Information.OneBitApprox`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Information.OneBitApprox — `ObeliskV6/Analysis/Information/OneBitApprox.lean` -/

/--
info: def ObeliskV6.Analysis.Information.OneBitApprox.S : Finset ℚ → Finset ℚ :=
fun (A : Finset ℚ) => A ∪ Finset.image (fun (x : ℚ) => x⁻¹) A
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.OneBitApprox.S

/--
info: 'ObeliskV6.Analysis.Information.OneBitApprox.inv_mem_S' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.OneBitApprox.inv_mem_S

/--
info: ObeliskV6.Analysis.Information.OneBitApprox.inv_mem_S {A : Finset ℚ} {u : ℚ}
  (h : u ∈ ObeliskV6.Analysis.Information.OneBitApprox.S A) : u⁻¹ ∈ ObeliskV6.Analysis.Information.OneBitApprox.S A
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.OneBitApprox.inv_mem_S

/--
info: 'ObeliskV6.Analysis.Information.OneBitApprox.sum_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.OneBitApprox.sum_inv

/--
info: ObeliskV6.Analysis.Information.OneBitApprox.sum_inv {A : Finset ℚ} (f : ℚ → ℚ) :
  ∑ u ∈ ObeliskV6.Analysis.Information.OneBitApprox.S A, f u⁻¹ =
    ∑ u ∈ ObeliskV6.Analysis.Information.OneBitApprox.S A, f u
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.OneBitApprox.sum_inv

/--
info: 'ObeliskV6.Analysis.Information.OneBitApprox.sum_S_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.OneBitApprox.sum_S_eq

/--
info: ObeliskV6.Analysis.Information.OneBitApprox.sum_S_eq {A : Finset ℚ} {w : ℚ → ℚ} (hsupp : ∀ u ∉ A, w u = 0) (f : ℚ → ℚ)
  (hf : ∀ (u : ℚ), w u = 0 → f u = 0) : ∑ u ∈ ObeliskV6.Analysis.Information.OneBitApprox.S A, f u = ∑ u ∈ A, f u
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.OneBitApprox.sum_S_eq

/--
info: 'ObeliskV6.Analysis.Information.OneBitApprox.collision_sub_return' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.OneBitApprox.collision_sub_return

/--
info: ObeliskV6.Analysis.Information.OneBitApprox.collision_sub_return {A : Finset ℚ} {w : ℚ → ℚ} (hsupp : ∀ u ∉ A, w u = 0)
  (hA0 : 0 ∉ A) :
  ∑ u ∈ A, w u ^ 2 - ∑ u ∈ A, w u * w u⁻¹ ≤
    ((∑ u ∈ ObeliskV6.Analysis.Information.OneBitApprox.S A, |w u - w u⁻¹|) / 2) ^ 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.OneBitApprox.collision_sub_return

/--
info: 'ObeliskV6.Analysis.Information.OneBitApprox.one_bit_approx' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.OneBitApprox.one_bit_approx

/--
info: ObeliskV6.Analysis.Information.OneBitApprox.one_bit_approx {A : Finset ℚ} {w : ℚ → ℚ} (hnn : ∀ (u : ℚ), 0 ≤ w u)
  (hsupp : ∀ u ∉ A, w u = 0) (h0 : 0 ∉ A) (htot : ∑ u ∈ A, w u = 1) (δ : ℚ)
  (hδ : (∑ u ∈ ObeliskV6.Analysis.Information.OneBitApprox.S A, |w u - w u⁻¹|) / 2 ≤ δ)
  (hC : (1 + δ ^ 2) / 2 < ∑ u ∈ A, w u ^ 2) (hid : w 1 ≤ 1 / 2) : 1 / 2 < w (-1)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.OneBitApprox.one_bit_approx

/--
info: 'ObeliskV6.Analysis.Information.OneBitApprox.approx_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.OneBitApprox.approx_sharp

/--
info: ObeliskV6.Analysis.Information.OneBitApprox.approx_sharp (δ : ℚ) :
  ((1 + δ) / 2) ^ 2 + ((1 - δ) / 2) ^ 2 = (1 + δ ^ 2) / 2 ∧
    (|(1 + δ) / 2 - (1 - δ) / 2| + |(1 - δ) / 2 - (1 + δ) / 2|) / 2 = |δ|
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.OneBitApprox.approx_sharp
