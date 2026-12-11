import ObeliskV6.Analysis.Memory.ContractedPolygon

/-! # Guard entries for `ObeliskV6.Analysis.Memory.ContractedPolygon`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Memory.ContractedPolygon — `ObeliskV6/Analysis/Memory/ContractedPolygon.lean` -/

/--
info: @[reducible] def ObeliskV6.Analysis.Memory.ContractedPolygon.V : Type :=
ℝ × ℝ
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.ContractedPolygon.V

/--
info: def ObeliskV6.Analysis.Memory.ContractedPolygon.add : ObeliskV6.Analysis.Memory.ContractedPolygon.V →
  ObeliskV6.Analysis.Memory.ContractedPolygon.V → ObeliskV6.Analysis.Memory.ContractedPolygon.V :=
fun (p q : ObeliskV6.Analysis.Memory.ContractedPolygon.V) => (p.1 + q.1, p.2 + q.2)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.ContractedPolygon.add

/--
info: def ObeliskV6.Analysis.Memory.ContractedPolygon.scale : ℝ →
  ObeliskV6.Analysis.Memory.ContractedPolygon.V → ObeliskV6.Analysis.Memory.ContractedPolygon.V :=
fun (t : ℝ) (p : ObeliskV6.Analysis.Memory.ContractedPolygon.V) => (t * p.1, t * p.2)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.ContractedPolygon.scale

/--
info: def ObeliskV6.Analysis.Memory.ContractedPolygon.dot : ObeliskV6.Analysis.Memory.ContractedPolygon.V →
  ObeliskV6.Analysis.Memory.ContractedPolygon.V → ℝ :=
fun (p q : ObeliskV6.Analysis.Memory.ContractedPolygon.V) => p.1 * q.1 + p.2 * q.2
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.ContractedPolygon.dot

/--
info: def ObeliskV6.Analysis.Memory.ContractedPolygon.cross : ObeliskV6.Analysis.Memory.ContractedPolygon.V →
  ObeliskV6.Analysis.Memory.ContractedPolygon.V → ℝ :=
fun (p q : ObeliskV6.Analysis.Memory.ContractedPolygon.V) => p.1 * q.2 - p.2 * q.1
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.ContractedPolygon.cross

/--
info: def ObeliskV6.Analysis.Memory.ContractedPolygon.normSq : ObeliskV6.Analysis.Memory.ContractedPolygon.V → ℝ :=
fun (p : ObeliskV6.Analysis.Memory.ContractedPolygon.V) => p.1 ^ 2 + p.2 ^ 2
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.ContractedPolygon.normSq

/--
info: def ObeliskV6.Analysis.Memory.ContractedPolygon.bary : ObeliskV6.Analysis.Memory.ContractedPolygon.V →
  ObeliskV6.Analysis.Memory.ContractedPolygon.V →
    ObeliskV6.Analysis.Memory.ContractedPolygon.V → ℝ → ℝ → ℝ → ObeliskV6.Analysis.Memory.ContractedPolygon.V :=
fun (v₀ v₁ v₂ : ObeliskV6.Analysis.Memory.ContractedPolygon.V) (a₀ a₁ a₂ : ℝ) =>
  ObeliskV6.Analysis.Memory.ContractedPolygon.add (ObeliskV6.Analysis.Memory.ContractedPolygon.scale a₀ v₀)
    (ObeliskV6.Analysis.Memory.ContractedPolygon.add (ObeliskV6.Analysis.Memory.ContractedPolygon.scale a₁ v₁)
      (ObeliskV6.Analysis.Memory.ContractedPolygon.scale a₂ v₂))
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.ContractedPolygon.bary

/--
info: def ObeliskV6.Analysis.Memory.ContractedPolygon.mix : ℝ →
  ObeliskV6.Analysis.Memory.ContractedPolygon.V →
    ObeliskV6.Analysis.Memory.ContractedPolygon.V → ObeliskV6.Analysis.Memory.ContractedPolygon.V :=
fun (t : ℝ) (p q : ObeliskV6.Analysis.Memory.ContractedPolygon.V) =>
  ObeliskV6.Analysis.Memory.ContractedPolygon.add (ObeliskV6.Analysis.Memory.ContractedPolygon.scale (1 - t) p)
    (ObeliskV6.Analysis.Memory.ContractedPolygon.scale t q)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.ContractedPolygon.mix

/--
info: 'ObeliskV6.Analysis.Memory.ContractedPolygon.segment_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.ContractedPolygon.segment_bound

/--
info: ObeliskV6.Analysis.Memory.ContractedPolygon.segment_bound (c a b u v t : ℝ)
  (p q : ObeliskV6.Analysis.Memory.ContractedPolygon.V) (hu : 0 ≤ u) (hv : 0 ≤ v) (hu2 : c ^ 2 + u ^ 2 = a ^ 2)
  (hv2 : c ^ 2 + v ^ 2 = b ^ 2) (hp : ObeliskV6.Analysis.Memory.ContractedPolygon.normSq p = a ^ 2)
  (hq : ObeliskV6.Analysis.Memory.ContractedPolygon.normSq q = b ^ 2) (ht : 0 < t) (ht' : t < 1)
  (hm :
    ObeliskV6.Analysis.Memory.ContractedPolygon.normSq (ObeliskV6.Analysis.Memory.ContractedPolygon.mix t p q) ≤
      c ^ 2) :
  ObeliskV6.Analysis.Memory.ContractedPolygon.dot p q ≤ c ^ 2 - u * v
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.ContractedPolygon.segment_bound

/--
info: 'ObeliskV6.Analysis.Memory.ContractedPolygon.corner_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.ContractedPolygon.corner_bounds

/--
info: ObeliskV6.Analysis.Memory.ContractedPolygon.corner_bounds (c s a u r α β x y mx my : ℝ) (hc : 0 < c) (hs : 0 ≤ s)
  (ha : 0 < a) (hu : 0 ≤ u) (hus : u ≤ s) (hc2 : c ^ 2 + s ^ 2 = 1) (hu2 : c ^ 2 + u ^ 2 = a ^ 2) (hr : 0 ≤ r)
  (hr' : r ≤ 1) (hα : 0 < α) (hβ : 0 ≤ β) (hab : α + β ≤ 1) (hxy : x ^ 2 + y ^ 2 = a ^ 2) (hm : mx ^ 2 + my ^ 2 ≤ c ^ 2)
  (hx : x = α * r + β * mx) (hy : y = β * my) : c ^ 2 + s * u ≤ x ∧ |y| ≤ c * (s - u)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.ContractedPolygon.corner_bounds

/--
info: 'ObeliskV6.Analysis.Memory.ContractedPolygon.common_corner_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.ContractedPolygon.common_corner_bound

/--
info: ObeliskV6.Analysis.Memory.ContractedPolygon.common_corner_bound (c s a b u v α β γ δ : ℝ)
  (p q z m n : ObeliskV6.Analysis.Memory.ContractedPolygon.V) (hc : 0 < c) (hs : 0 ≤ s) (ha : 0 < a) (hb : 0 < b)
  (hu : 0 ≤ u) (hv : 0 ≤ v) (hus : u ≤ s) (hvs : v ≤ s) (hc2 : c ^ 2 + s ^ 2 = 1) (hu2 : c ^ 2 + u ^ 2 = a ^ 2)
  (hv2 : c ^ 2 + v ^ 2 = b ^ 2) (hz : ObeliskV6.Analysis.Memory.ContractedPolygon.normSq z ≤ 1)
  (hm : ObeliskV6.Analysis.Memory.ContractedPolygon.normSq m ≤ c ^ 2)
  (hn : ObeliskV6.Analysis.Memory.ContractedPolygon.normSq n ≤ c ^ 2)
  (hp : ObeliskV6.Analysis.Memory.ContractedPolygon.normSq p = a ^ 2)
  (hq : ObeliskV6.Analysis.Memory.ContractedPolygon.normSq q = b ^ 2) (hα : 0 < α) (hβ : 0 ≤ β) (hab : α + β ≤ 1)
  (hγ : 0 < γ) (hδ : 0 ≤ δ) (hgd : γ + δ ≤ 1)
  (hpd :
    p =
      ObeliskV6.Analysis.Memory.ContractedPolygon.add (ObeliskV6.Analysis.Memory.ContractedPolygon.scale α z)
        (ObeliskV6.Analysis.Memory.ContractedPolygon.scale β m))
  (hqd :
    q =
      ObeliskV6.Analysis.Memory.ContractedPolygon.add (ObeliskV6.Analysis.Memory.ContractedPolygon.scale γ z)
        (ObeliskV6.Analysis.Memory.ContractedPolygon.scale δ n)) :
  (c ^ 2 + s * u) * (c ^ 2 + s * v) - c ^ 2 * (s - u) * (s - v) ≤ ObeliskV6.Analysis.Memory.ContractedPolygon.dot p q
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.ContractedPolygon.common_corner_bound

/--
info: def ObeliskV6.Analysis.Memory.ContractedPolygon.s3 : ℝ :=
√3 / 2
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.ContractedPolygon.s3

/--
info: def ObeliskV6.Analysis.Memory.ContractedPolygon.cornerUpper : ℝ → ℝ → ℝ :=
fun (u v : ℝ) =>
  (1 / 4 + ObeliskV6.Analysis.Memory.ContractedPolygon.s3 * u) *
      (1 / 4 + ObeliskV6.Analysis.Memory.ContractedPolygon.s3 * v) -
    1 / 4 * (ObeliskV6.Analysis.Memory.ContractedPolygon.s3 - u) * (ObeliskV6.Analysis.Memory.ContractedPolygon.s3 - v)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.ContractedPolygon.cornerUpper

/--
info: 'ObeliskV6.Analysis.Memory.ContractedPolygon.triangle_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.ContractedPolygon.triangle_pair

/--
info: ObeliskV6.Analysis.Memory.ContractedPolygon.triangle_pair (v₀ v₁ v₂ : ObeliskV6.Analysis.Memory.ContractedPolygon.V)
  (a₀ a₁ a₂ b₀ b₁ b₂ a b u v : ℝ) (hcx : v₀.1 + v₁.1 + v₂.1 = 0) (hcy : v₀.2 + v₁.2 + v₂.2 = 0)
  (hv₀ : ObeliskV6.Analysis.Memory.ContractedPolygon.normSq v₀ ≤ 1)
  (hv₁ : ObeliskV6.Analysis.Memory.ContractedPolygon.normSq v₁ ≤ 1)
  (hv₂ : ObeliskV6.Analysis.Memory.ContractedPolygon.normSq v₂ ≤ 1) (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
  (hsuma : a₀ + a₁ + a₂ = 1) (hb₀ : 0 ≤ b₀) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) (hsumb : b₀ + b₁ + b₂ = 1) (ha : 1 / 2 < a)
  (hb : 1 / 2 < b) (ha' : a ≤ 1) (hb' : b ≤ 1) (hu : 0 ≤ u) (hv : 0 ≤ v) (hu2 : (1 / 2) ^ 2 + u ^ 2 = a ^ 2)
  (hv2 : (1 / 2) ^ 2 + v ^ 2 = b ^ 2)
  (hp :
    ObeliskV6.Analysis.Memory.ContractedPolygon.normSq
        (ObeliskV6.Analysis.Memory.ContractedPolygon.bary v₀ v₁ v₂ a₀ a₁ a₂) =
      a ^ 2)
  (hq :
    ObeliskV6.Analysis.Memory.ContractedPolygon.normSq
        (ObeliskV6.Analysis.Memory.ContractedPolygon.bary v₀ v₁ v₂ b₀ b₁ b₂) =
      b ^ 2) :
  ObeliskV6.Analysis.Memory.ContractedPolygon.dot (ObeliskV6.Analysis.Memory.ContractedPolygon.bary v₀ v₁ v₂ a₀ a₁ a₂)
        (ObeliskV6.Analysis.Memory.ContractedPolygon.bary v₀ v₁ v₂ b₀ b₁ b₂) ≤
      1 / 4 - u * v ∨
    ObeliskV6.Analysis.Memory.ContractedPolygon.cornerUpper u v ≤
      ObeliskV6.Analysis.Memory.ContractedPolygon.dot
        (ObeliskV6.Analysis.Memory.ContractedPolygon.bary v₀ v₁ v₂ a₀ a₁ a₂)
        (ObeliskV6.Analysis.Memory.ContractedPolygon.bary v₀ v₁ v₂ b₀ b₁ b₂)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.ContractedPolygon.triangle_pair

/--
info: def ObeliskV6.Analysis.Memory.ContractedPolygon.image : ObeliskV6.Analysis.Memory.ContractedPolygon.V →
  ObeliskV6.Analysis.Memory.ContractedPolygon.V →
    ObeliskV6.Analysis.Memory.ContractedPolygon.V →
      ObeliskV6.Analysis.Memory.ContractedPolygon.V →
        ObeliskV6.Analysis.Memory.ContractedPolygon.V → ObeliskV6.Analysis.Memory.ContractedPolygon.V :=
fun (P Q p q w : ObeliskV6.Analysis.Memory.ContractedPolygon.V) =>
  ObeliskV6.Analysis.Memory.ContractedPolygon.add
    (ObeliskV6.Analysis.Memory.ContractedPolygon.scale
      (ObeliskV6.Analysis.Memory.ContractedPolygon.cross w Q / ObeliskV6.Analysis.Memory.ContractedPolygon.cross P Q) p)
    (ObeliskV6.Analysis.Memory.ContractedPolygon.scale
      (ObeliskV6.Analysis.Memory.ContractedPolygon.cross P w / ObeliskV6.Analysis.Memory.ContractedPolygon.cross P Q) q)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.ContractedPolygon.image

/--
info: 'ObeliskV6.Analysis.Memory.ContractedPolygon.gram_contraction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.ContractedPolygon.gram_contraction

/--
info: ObeliskV6.Analysis.Memory.ContractedPolygon.gram_contraction (P Q p q : ObeliskV6.Analysis.Memory.ContractedPolygon.V)
  (z₁ z₂ : ℝ) (hindep : ObeliskV6.Analysis.Memory.ContractedPolygon.cross p q ≠ 0)
  (hP :
    ObeliskV6.Analysis.Memory.ContractedPolygon.normSq P =
      ObeliskV6.Analysis.Memory.ContractedPolygon.normSq p + z₁ ^ 2)
  (hQ :
    ObeliskV6.Analysis.Memory.ContractedPolygon.normSq Q =
      ObeliskV6.Analysis.Memory.ContractedPolygon.normSq q + z₂ ^ 2)
  (hPQ :
    ObeliskV6.Analysis.Memory.ContractedPolygon.dot P Q =
      ObeliskV6.Analysis.Memory.ContractedPolygon.dot p q + z₁ * z₂) :
  ObeliskV6.Analysis.Memory.ContractedPolygon.cross P Q ≠ 0 ∧
    ∀ (w : ObeliskV6.Analysis.Memory.ContractedPolygon.V),
      ObeliskV6.Analysis.Memory.ContractedPolygon.normSq (ObeliskV6.Analysis.Memory.ContractedPolygon.image P Q p q w) ≤
        ObeliskV6.Analysis.Memory.ContractedPolygon.normSq w
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.ContractedPolygon.gram_contraction

/--
info: 'ObeliskV6.Analysis.Memory.ContractedPolygon.gram_triangle_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.ContractedPolygon.gram_triangle_bound

/--
info: ObeliskV6.Analysis.Memory.ContractedPolygon.gram_triangle_bound
  (n₀ n₁ n₂ P Q p q : ObeliskV6.Analysis.Memory.ContractedPolygon.V) (a₀ a₁ a₂ b₀ b₁ b₂ a b u v z₁ z₂ : ℝ)
  (hcx : n₀.1 + n₁.1 + n₂.1 = 0) (hcy : n₀.2 + n₁.2 + n₂.2 = 0)
  (hn₀ : ObeliskV6.Analysis.Memory.ContractedPolygon.normSq n₀ ≤ 1)
  (hn₁ : ObeliskV6.Analysis.Memory.ContractedPolygon.normSq n₁ ≤ 1)
  (hn₂ : ObeliskV6.Analysis.Memory.ContractedPolygon.normSq n₂ ≤ 1) (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
  (hsuma : a₀ + a₁ + a₂ = 1) (hb₀ : 0 ≤ b₀) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) (hsumb : b₀ + b₁ + b₂ = 1)
  (hPb : P = ObeliskV6.Analysis.Memory.ContractedPolygon.bary n₀ n₁ n₂ a₀ a₁ a₂)
  (hQb : Q = ObeliskV6.Analysis.Memory.ContractedPolygon.bary n₀ n₁ n₂ b₀ b₁ b₂)
  (hindep : ObeliskV6.Analysis.Memory.ContractedPolygon.cross p q ≠ 0)
  (hP :
    ObeliskV6.Analysis.Memory.ContractedPolygon.normSq P =
      ObeliskV6.Analysis.Memory.ContractedPolygon.normSq p + z₁ ^ 2)
  (hQ :
    ObeliskV6.Analysis.Memory.ContractedPolygon.normSq Q =
      ObeliskV6.Analysis.Memory.ContractedPolygon.normSq q + z₂ ^ 2)
  (hPQ :
    ObeliskV6.Analysis.Memory.ContractedPolygon.dot P Q = ObeliskV6.Analysis.Memory.ContractedPolygon.dot p q + z₁ * z₂)
  (ha : 1 / 2 < a) (hb : 1 / 2 < b) (ha' : a ≤ 1) (hb' : b ≤ 1) (hu : 0 ≤ u) (hv : 0 ≤ v)
  (hu2 : (1 / 2) ^ 2 + u ^ 2 = a ^ 2) (hv2 : (1 / 2) ^ 2 + v ^ 2 = b ^ 2)
  (hp : ObeliskV6.Analysis.Memory.ContractedPolygon.normSq p = a ^ 2)
  (hq : ObeliskV6.Analysis.Memory.ContractedPolygon.normSq q = b ^ 2) :
  ObeliskV6.Analysis.Memory.ContractedPolygon.dot p q ≤ 1 / 4 - u * v ∨
    ObeliskV6.Analysis.Memory.ContractedPolygon.cornerUpper u v ≤ ObeliskV6.Analysis.Memory.ContractedPolygon.dot p q
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.ContractedPolygon.gram_triangle_bound

/--
info: 'ObeliskV6.Analysis.Memory.ContractedPolygon.angular_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.ContractedPolygon.angular_bound

/--
info: ObeliskV6.Analysis.Memory.ContractedPolygon.angular_bound (a b u v α β φ : ℝ) (ha : 0 < a) (hb : 0 < b) (hα : 0 ≤ α)
  (hα' : α ≤ Real.pi / 3) (hβ : 0 ≤ β) (hβ' : β ≤ Real.pi / 3) (hφ : 0 ≤ φ) (hφ' : φ ≤ 2 * Real.pi / 3)
  (hca : a * Real.cos α = 1 / 2) (hcb : b * Real.cos β = 1 / 2) (hsa : a * Real.sin α = u) (hsb : b * Real.sin β = v)
  (hdisj :
    a * b * Real.cos φ ≤ 1 / 4 - u * v ∨
      ObeliskV6.Analysis.Memory.ContractedPolygon.cornerUpper u v ≤ a * b * Real.cos φ) :
  α + β ≤ max φ (2 * Real.pi / 3 - φ)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.ContractedPolygon.angular_bound

/--
info: 'ObeliskV6.Analysis.Memory.ContractedPolygon.equal_pair_le_threshold' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.ContractedPolygon.equal_pair_le_threshold

/--
info: ObeliskV6.Analysis.Memory.ContractedPolygon.equal_pair_le_threshold (r u α φ : ℝ) (hr : 0 < r) (hα : 0 ≤ α)
  (hα' : α ≤ Real.pi / 3) (hφ : 0 ≤ φ) (hφ' : φ ≤ 2 * Real.pi / 3) (hcr : r * Real.cos α = 1 / 2)
  (hsr : r * Real.sin α = u)
  (hdisj :
    r * r * Real.cos φ ≤ 1 / 4 - u * u ∨
      ObeliskV6.Analysis.Memory.ContractedPolygon.cornerUpper u u ≤ r * r * Real.cos φ) :
  r ≤ ObeliskV6.Analysis.Memory.CentredPair.threshold φ
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.ContractedPolygon.equal_pair_le_threshold

/--
info: 'ObeliskV6.Analysis.Memory.ContractedPolygon.orthogonal_disj_four_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.ContractedPolygon.orthogonal_disj_four_le

/--
info: ObeliskV6.Analysis.Memory.ContractedPolygon.orthogonal_disj_four_le (a b u v : ℝ) (ha : 1 / 2 < a) (hb : 1 / 2 < b)
  (hu : 0 ≤ u) (hv : 0 ≤ v) (hu2 : (1 / 2) ^ 2 + u ^ 2 = a ^ 2) (hv2 : (1 / 2) ^ 2 + v ^ 2 = b ^ 2)
  (hdisj : 0 ≤ 1 / 4 - u * v ∨ ObeliskV6.Analysis.Memory.ContractedPolygon.cornerUpper u v ≤ 0) :
  4 ≤ 1 / a ^ 2 + 1 / b ^ 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.ContractedPolygon.orthogonal_disj_four_le
