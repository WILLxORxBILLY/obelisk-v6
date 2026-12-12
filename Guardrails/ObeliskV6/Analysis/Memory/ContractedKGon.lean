import ObeliskV6.Analysis.Memory.ContractedKGon

/-! # Guard entries for `ObeliskV6.Analysis.Memory.ContractedKGon`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Memory.ContractedKGon — `ObeliskV6/Analysis/Memory/ContractedKGon.lean` -/

/--
info: def ObeliskV6.Analysis.Memory.ContractedKGon.kgonCornerUpper : ℝ → ℝ → ℝ → ℝ → ℝ :=
fun (c s u v : ℝ) => (c ^ 2 + s * u) * (c ^ 2 + s * v) - c ^ 2 * (s - u) * (s - v)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.ContractedKGon.kgonCornerUpper

/--
info: def ObeliskV6.Analysis.Memory.ContractedKGon.InVertexCap : ℝ →
  ObeliskV6.Analysis.Memory.ContractedPolygon.V → ObeliskV6.Analysis.Memory.ContractedPolygon.V → Prop :=
fun (c : ℝ) (z p : ObeliskV6.Analysis.Memory.ContractedPolygon.V) =>
  ObeliskV6.Analysis.Memory.ContractedPolygon.normSq z ≤ 1 ∧
    ∃ (α : ℝ) (β : ℝ) (m : ObeliskV6.Analysis.Memory.ContractedPolygon.V),
      0 < α ∧
        0 ≤ β ∧
          α + β ≤ 1 ∧
            ObeliskV6.Analysis.Memory.ContractedPolygon.normSq m ≤ c ^ 2 ∧
              p =
                ObeliskV6.Analysis.Memory.ContractedPolygon.add (ObeliskV6.Analysis.Memory.ContractedPolygon.scale α z)
                  (ObeliskV6.Analysis.Memory.ContractedPolygon.scale β m)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.ContractedKGon.InVertexCap

/--
info: 'ObeliskV6.Analysis.Memory.ContractedKGon.kgon_cap_pair_disjunction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.ContractedKGon.kgon_cap_pair_disjunction

/--
info: ObeliskV6.Analysis.Memory.ContractedKGon.kgon_cap_pair_disjunction (c s a b u v : ℝ)
  (p q : ObeliskV6.Analysis.Memory.ContractedPolygon.V) (hc : 0 < c) (hs : 0 ≤ s) (hc2 : c ^ 2 + s ^ 2 = 1) (ha : 0 < a)
  (hb : 0 < b) (ha1 : a ≤ 1) (hb1 : b ≤ 1) (hu : 0 ≤ u) (hv : 0 ≤ v) (hu2 : c ^ 2 + u ^ 2 = a ^ 2)
  (hv2 : c ^ 2 + v ^ 2 = b ^ 2) (hp : ObeliskV6.Analysis.Memory.ContractedPolygon.normSq p = a ^ 2)
  (hq : ObeliskV6.Analysis.Memory.ContractedPolygon.normSq q = b ^ 2)
  (hcases :
    (∃ (t : ℝ),
        0 < t ∧
          t < 1 ∧
            ObeliskV6.Analysis.Memory.ContractedPolygon.normSq (ObeliskV6.Analysis.Memory.ContractedPolygon.mix t p q) ≤
              c ^ 2) ∨
      ∃ (z : ObeliskV6.Analysis.Memory.ContractedPolygon.V),
        ObeliskV6.Analysis.Memory.ContractedKGon.InVertexCap c z p ∧
          ObeliskV6.Analysis.Memory.ContractedKGon.InVertexCap c z q) :
  ObeliskV6.Analysis.Memory.ContractedPolygon.dot p q ≤ c ^ 2 - u * v ∨
    ObeliskV6.Analysis.Memory.ContractedKGon.kgonCornerUpper c s u v ≤
      ObeliskV6.Analysis.Memory.ContractedPolygon.dot p q
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.ContractedKGon.kgon_cap_pair_disjunction

/--
info: 'ObeliskV6.Analysis.Memory.ContractedKGon.kgon_angular_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.ContractedKGon.kgon_angular_bound

/--
info: ObeliskV6.Analysis.Memory.ContractedKGon.kgon_angular_bound (k : ℕ) (hk : 3 ≤ k) (a b u v α β φ : ℝ) (ha : 0 < a)
  (hb : 0 < b) (_hα : 0 ≤ α) (hα' : α ≤ Real.pi / (↑k : ℝ)) (_hβ : 0 ≤ β) (hβ' : β ≤ Real.pi / (↑k : ℝ)) (hφ : 0 ≤ φ)
  (hφ' : φ ≤ 2 * Real.pi / (↑k : ℝ)) (hca : a * Real.cos α = Real.cos (Real.pi / (↑k : ℝ)))
  (hcb : b * Real.cos β = Real.cos (Real.pi / (↑k : ℝ))) (hsa : a * Real.sin α = u) (hsb : b * Real.sin β = v)
  (hdisj :
    a * b * Real.cos φ ≤ Real.cos (Real.pi / (↑k : ℝ)) ^ 2 - u * v ∨
      ObeliskV6.Analysis.Memory.ContractedKGon.kgonCornerUpper (Real.cos (Real.pi / (↑k : ℝ)))
          (Real.sin (Real.pi / (↑k : ℝ))) u v ≤
        a * b * Real.cos φ) :
  α + β ≤ max φ (2 * Real.pi / (↑k : ℝ) - φ)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.ContractedKGon.kgon_angular_bound

/--
info: 'ObeliskV6.Analysis.Memory.ContractedKGon.kgon_necessity_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.ContractedKGon.kgon_necessity_bound

/--
info: ObeliskV6.Analysis.Memory.ContractedKGon.kgon_necessity_bound (k m : ℕ) (hk : 3 ≤ k) (hmk : k ≤ m) (a u α : ℝ)
  (ha : 0 < a) (hα : 0 ≤ α) (hα' : α ≤ Real.pi / (↑k : ℝ)) (hca : a * Real.cos α = Real.cos (Real.pi / (↑k : ℝ)))
  (hsa : a * Real.sin α = u)
  (hdisj :
    a * a * Real.cos (2 * Real.pi / (↑m : ℝ)) ≤ Real.cos (Real.pi / (↑k : ℝ)) ^ 2 - u * u ∨
      ObeliskV6.Analysis.Memory.ContractedKGon.kgonCornerUpper (Real.cos (Real.pi / (↑k : ℝ)))
          (Real.sin (Real.pi / (↑k : ℝ))) u u ≤
        a * a * Real.cos (2 * Real.pi / (↑m : ℝ))) :
  a * Real.cos (max (Real.pi / (↑m : ℝ)) (Real.pi / (↑k : ℝ) - Real.pi / (↑m : ℝ))) ≤ Real.cos (Real.pi / (↑k : ℝ))
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.ContractedKGon.kgon_necessity_bound

/--
info: 'ObeliskV6.Analysis.Memory.ContractedKGon.convex_kgon_contains_mgon_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.ContractedKGon.convex_kgon_contains_mgon_bound

/--
info: ObeliskV6.Analysis.Memory.ContractedKGon.convex_kgon_contains_mgon_bound (k m : ℕ) (hk : 3 ≤ k) (hm : 3 ≤ m) (θ : ℕ → ℝ)
  (hwrap : θ k = θ 0 + 2 * Real.pi) (_hmono : ∀ i < k, θ i ≤ θ (i + 1)) (hgap_le : ∀ i < k, θ (i + 1) - θ i ≤ Real.pi)
  (a φ₀ : ℝ) (ha : 0 ≤ a)
  (hsupp :
    ∀ i < k,
      ∀ j < m,
        have mid := (θ i + θ (i + 1)) / 2;
        have qj :=
          (a * Real.cos (φ₀ + 2 * Real.pi * (↑j : ℝ) / (↑m : ℝ)),
            a * Real.sin (φ₀ + 2 * Real.pi * (↑j : ℝ) / (↑m : ℝ)));
        ObeliskV6.Analysis.Memory.ContractedPolygon.dot qj (Real.cos mid, Real.sin mid) ≤
          Real.cos ((θ (i + 1) - θ i) / 2)) :
  a * Real.cos (Real.pi / (↑m : ℝ)) ≤ Real.cos (Real.pi / (↑k : ℝ)) ∧
    (k ≤ m →
      a * Real.cos (max (Real.pi / (↑m : ℝ)) (Real.pi / (↑k : ℝ) - Real.pi / (↑m : ℝ))) ≤ Real.cos (Real.pi / (↑k : ℝ)))
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.ContractedKGon.convex_kgon_contains_mgon_bound
