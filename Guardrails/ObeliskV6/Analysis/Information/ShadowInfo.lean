import ObeliskV6.Analysis.Information.ShadowInfo

/-! # Guard entries for `ObeliskV6.Analysis.Information.ShadowInfo`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Information.ShadowInfo — `ObeliskV6/Analysis/Information/ShadowInfo.lean` -/

/--
info: 'ObeliskV6.Analysis.Information.ShadowInfo.sharedInfo_of_product' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.ShadowInfo.sharedInfo_of_product

/--
info: ObeliskV6.Analysis.Information.ShadowInfo.sharedInfo_of_product.{u_1, u_2} {I : Type u_1} {J : Type u_2} [Fintype I]
  [Fintype J] (P : I × J → ℝ) (a : I → ℝ) (b : J → ℝ) (h : ∀ (z : I × J), P z = a z.1 * b z.2)
  (hg : ObeliskV6.Analysis.Information.Shannon.grand P ≠ 0) : ObeliskV6.Analysis.Information.Shannon.sharedInfo P = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.ShadowInfo.sharedInfo_of_product

/--
info: def ObeliskV6.Analysis.Information.ShadowInfo.joint : ObeliskV6.Forms.HarmonicQuadruple.M2 ℚ →
  (Fin 2 → ℝ) → Fin 2 × Fin 2 → ℝ :=
fun (M : ObeliskV6.Forms.HarmonicQuadruple.M2 ℚ) (pr : Fin 2 → ℝ) (z : Fin 2 × Fin 2) =>
  pr z.1 * (↑(ObeliskV6.Bridges.FlowShadow.shadowM M (↑z.2 : ℕ) (↑z.1 : ℕ)) : ℝ)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.ShadowInfo.joint

/--
info: 'ObeliskV6.Analysis.Information.ShadowInfo.collapse_zero_info' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.ShadowInfo.collapse_zero_info

/--
info: ObeliskV6.Analysis.Information.ShadowInfo.collapse_zero_info (M : ObeliskV6.Forms.HarmonicQuadruple.M2 ℚ)
  (hM : ObeliskV6.Forms.HarmonicQuadruple.det M ≠ 0) (hp : ObeliskV6.Bridges.ReadingShadow.perm M = 0) (pr : Fin 2 → ℝ)
  (hπ : ∑ j : Fin 2, pr j = 1) :
  ObeliskV6.Analysis.Information.Shannon.sharedInfo (ObeliskV6.Analysis.Information.ShadowInfo.joint M pr) = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.ShadowInfo.collapse_zero_info

/--
info: 'ObeliskV6.Analysis.Information.ShadowInfo.rotation_perm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.ShadowInfo.rotation_perm

/--
info: ObeliskV6.Analysis.Information.ShadowInfo.rotation_perm (c s : ℚ) :
  ObeliskV6.Bridges.ReadingShadow.perm { a := c, b := -s, c := s, d := c } = c * c - s * s
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.ShadowInfo.rotation_perm

/--
info: 'ObeliskV6.Analysis.Information.ShadowInfo.rotation_collision' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.ShadowInfo.rotation_collision

/--
info: ObeliskV6.Analysis.Information.ShadowInfo.rotation_collision (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
  (c ^ 2) ^ 2 + (s ^ 2) ^ 2 = (1 + (c ^ 2 - s ^ 2) ^ 2) / 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.ShadowInfo.rotation_collision

/--
info: 'ObeliskV6.Analysis.Information.ShadowInfo.rotation_collapse_entropy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.ShadowInfo.rotation_collapse_entropy

/--
info: ObeliskV6.Analysis.Information.ShadowInfo.rotation_collapse_entropy (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1)
  (hp : c ^ 2 - s ^ 2 = 0) : (c ^ 2) ^ 2 + (s ^ 2) ^ 2 = 1 / 2 ∧ Real.binEntropy (c ^ 2) = Real.log 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.ShadowInfo.rotation_collapse_entropy
