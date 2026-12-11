import ObeliskV6.Analysis.Memory.CentredPair
import ObeliskV6.Analysis.Memory.CommonMemory

/-!
# Contracted polygon: angle-free corner inequalities and Gram-excess triangle bound

Mathlib, over `ℝ`. Connects the angle-free contracted-triangle corner inequality (`triangle_pair`,
`gram_triangle_bound`, `angular_bound`) directly to `Analysis.Memory.CommonMemory` (`4 ≤ a⁻² + b⁻²`
at `dot p q = 0`) and `Analysis.Memory.CentredPair` (`r ≤ CentredPair.threshold φ` at equal radii).

**Reading:** Euclidean response-coefficient plane (`V = ℝ × ℝ`), extending `CommonMemory`'s
orthogonal-gate normal-cone bound to arbitrary angle `φ ∈ [0, 2π/3]` and positive rank-one Gram
excess (`gram_contraction`).

**Proved.**
* `segment_bound`, `corner_bounds`, `common_corner_bound`: angle-free dot-product bounds for two
  points in different corners vs a common corner of a disk-inscribed triangle.
* `triangle_pair`: for any centred triangle `v₀ + v₁ + v₂ = 0` in the closed unit disk and any two
  barycentric points of norms `a, b ∈ (1/2, 1]` (`u² = a² − 1/4`, `v² = b² − 1/4`), either
  `dot p q ≤ 1/4 − u v` or `cornerUpper u v ≤ dot p q`.
* `gram_contraction`, `gram_triangle_bound`: eliminates the similarity transformation via rank-one
  Gram excess (`normSq P = normSq p + z₁²`, `normSq Q = normSq q + z₂²`, `dot P Q = dot p q + z₁ z₂`).
* `angular_bound`: translates the disjunction into `α + β ≤ max φ (2π/3 − φ)` when `a cos α = 1/2`
  and `b cos β = 1/2`.
* `equal_pair_le_threshold`: at `a = b = r` (`α = β`), `angular_bound` yields
  `r ≤ CentredPair.threshold φ`.
* `orthogonal_gram_four_le`: at `dot p q = 0`, `gram_triangle_bound` rules out the common-corner
  branch (`0 < cornerUpper u v` whenever `u v > 1/4`) and recovers `CommonMemory`'s sharp
  three-state boundary `4 ≤ 1 / a ^ 2 + 1 / b ^ 2`.
-/

namespace ObeliskV6.Analysis.Memory.ContractedPolygon

noncomputable section

abbrev V := ℝ × ℝ

def add (p q : V) : V := (p.1 + q.1, p.2 + q.2)
def scale (t : ℝ) (p : V) : V := (t * p.1, t * p.2)
def dot (p q : V) : ℝ := p.1*q.1 + p.2*q.2
def cross (p q : V) : ℝ := p.1*q.2 - p.2*q.1
def normSq (p : V) : ℝ := p.1^2 + p.2^2
def bary (v₀ v₁ v₂ : V) (a₀ a₁ a₂ : ℝ) : V :=
  add (scale a₀ v₀) (add (scale a₁ v₁) (scale a₂ v₂))
def mix (t : ℝ) (p q : V) : V := add (scale (1-t) p) (scale t q)

private theorem square_mono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : x^2 ≤ y^2 := by
  have hp := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ x+y by linarith)
  nlinarith

private theorem le_from_squares {x y : ℝ} (hy : 0 ≤ y) (h : x^2 ≤ y^2) : x ≤ y := by
  by_contra! hn
  have hp := mul_pos (sub_pos.mpr hn) (show 0 < x+y by linarith)
  nlinarith

private theorem norm_nonneg (p : V) : 0 ≤ normSq p := by
  unfold normSq; positivity

private theorem norm_scale (t : ℝ) (p : V) : normSq (scale t p) = t^2 * normSq p := by
  unfold normSq scale; dsimp; ring

private theorem lagrange (p q : V) :
    dot p q ^ 2 + cross p q ^ 2 = normSq p * normSq q := by
  unfold dot cross normSq; ring

private theorem dot_frame (e p q : V) (he : normSq e = 1) :
    dot e p * dot e q + cross e p * cross e q = dot p q := by
  calc
    _ = normSq e * dot p q := by unfold dot cross normSq; ring
    _ = _ := by rw [he, one_mul]

private theorem norm_mix (t : ℝ) (p q : V) :
    normSq (mix t p q) = (1-t)^2 * normSq p + t^2 * normSq q +
      2*t*(1-t)*dot p q := by
  unfold normSq mix add scale dot; dsimp; ring

/-- Different corners: a segment meeting the inner disk bounds its endpoint dot product. -/
theorem segment_bound (c a b u v t : ℝ) (p q : V)
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hu2 : c^2+u^2 = a^2) (hv2 : c^2+v^2 = b^2)
    (hp : normSq p = a^2) (hq : normSq q = b^2)
    (ht : 0 < t) (ht' : t < 1)
    (hm : normSq (mix t p q) ≤ c^2) :
    dot p q ≤ c^2-u*v := by
  have hid : normSq (mix t p q)-c^2 =
      ((1-t)*u-t*v)^2 + 2*t*(1-t)*(dot p q-c^2+u*v) := by
    rw [norm_mix, hp, hq, ← hu2, ← hv2]; ring
  by_contra! hn
  have hpos : 0 < 2*t*(1-t)*(dot p q-c^2+u*v) := by
    apply mul_pos
    · exact mul_pos (mul_pos (by norm_num) ht) (by linarith)
    · linarith
  nlinarith [sq_nonneg ((1-t)*u-t*v)]

/-- A supporting normal to the disk, chosen perpendicular to a tangent from p. -/
private theorem corner_normal (c a u r α β x y mx my : ℝ)
    (hc : 0 < c) (ha : 0 < a) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hα : 0 < α) (hβ : 0 ≤ β) (hab : α+β ≤ 1)
    (hu2 : c^2+u^2=a^2) (hxy : x^2+y^2=a^2)
    (hm : mx^2+my^2 ≤ c^2)
    (hx : x=α*r+β*mx) (hy : y=β*my) :
    c*x-u*y ≥ c*a^2 := by
  let nx := c*x-u*y
  let ny := c*y+u*x
  have hn : nx^2+ny^2=a^4 := by
    calc
      _ = (c^2+u^2)*(x^2+y^2) := by dsimp [nx,ny]; ring
      _ = a^4 := by rw [hu2,hxy]; ring
  have hd : nx*mx+ny*my ≤ c*a^2 := by
    apply le_from_squares (by positivity : 0 ≤ c*a^2)
    calc
      (nx*mx+ny*my)^2 ≤ (nx^2+ny^2)*(mx^2+my^2) := by
        nlinarith [sq_nonneg (nx*my-ny*mx)]
      _ = a^4*(mx^2+my^2) := by rw [hn]
      _ ≤ a^4*c^2 := mul_le_mul_of_nonneg_left hm (by positivity)
      _ = (c*a^2)^2 := by ring
  have he : c*a^2=α*(r*nx)+β*(nx*mx+ny*my) := by
    calc
      _ = nx*x+ny*y := by dsimp [nx,ny]; rw [← hxy]; ring
      _ = _ := by linear_combination nx*hx + ny*hy
  have hca : 0 < c*a^2 := by positivity
  have hrv : c*a^2 ≤ r*nx := by
    by_contra! hn'
    have h1 := mul_pos hα (show 0 < c*a^2-r*nx by linarith)
    have h2 := mul_nonneg hβ (sub_nonneg.mpr hd)
    have h3 := mul_nonneg (show 0 ≤ 1-α-β by linarith) hca.le
    nlinarith only [he,h1,h2,h3]
  have hnx : 0 ≤ nx := by
    by_contra! hneg
    have h0 := mul_nonpos_of_nonneg_of_nonpos hr hneg.le
    linarith
  calc
    c*a^2 ≤ r*nx := hrv
    _ ≤ nx := by nlinarith [mul_nonneg (sub_nonneg.mpr hr') hnx]
    _ = c*x-u*y := rfl

/-- Same corner, in the orthonormal frame of the corner vertex.
The point is in conv({(r,0)} ∪ disk(c)), where r ≤ 1. -/
theorem corner_bounds (c s a u r α β x y mx my : ℝ)
    (hc : 0 < c) (hs : 0 ≤ s) (ha : 0 < a) (hu : 0 ≤ u)
    (hus : u ≤ s) (hc2 : c^2+s^2=1) (hu2 : c^2+u^2=a^2)
    (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hα : 0 < α) (hβ : 0 ≤ β) (hab : α+β ≤ 1)
    (hxy : x^2+y^2=a^2) (hm : mx^2+my^2 ≤ c^2)
    (hx : x=α*r+β*mx) (hy : y=β*my) :
    c^2+s*u ≤ x ∧ |y| ≤ c*(s-u) := by
  have hminus := corner_normal c a u r α β x y mx my hc ha hr hr' hα hβ hab hu2 hxy hm hx hy
  have hplus := corner_normal c a u r α β x (-y) mx (-my) hc ha hr hr' hα hβ hab hu2
    (by nlinarith only [hxy]) (by nlinarith only [hm]) hx (by nlinarith only [hy])
  have hC : c*a^2 ≤ c*x-u*|y| := by
    rcases le_total 0 y with h|h
    · simpa [abs_of_nonneg h] using hminus
    · simpa [abs_of_nonpos h] using hplus
  have hy2 : |y|^2=y^2 := by
    rcases le_total 0 y with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h]; ring
  have hC2 := square_mono (by positivity : 0 ≤ c*a^2) hC
  have hsum : (c*x-u*|y|)^2+(u*x+c*|y|)^2=a^4 := by
    calc
      _ = (c^2+u^2)*(x^2+|y|^2) := by ring
      _ = _ := by rw [hu2,hy2,hxy]; ring
  have hS : u*x+c*|y| ≤ s*a^2 := by
    apply le_from_squares (by positivity : 0 ≤ s*a^2)
    have hid : (c*a^2)^2+(s*a^2)^2=a^4 := by
      calc
        _ = (c^2+s^2)*a^4 := by ring
        _ = _ := by rw [hc2,one_mul]
    nlinarith only [hC2,hsum,hid]
  have hxyid : a^2*|y| = c*(u*x+c*|y|)-u*(c*x-u*|y|) := by
    rw [← hu2]; ring
  have hY : |y| ≤ c*(s-u) := by
    have h1 := mul_nonneg hc.le (sub_nonneg.mpr hS)
    have h2 := mul_nonneg hu (sub_nonneg.mpr hC)
    by_contra! hbad
    have h3 := mul_pos (show 0 < a^2 by positivity) (show 0 < |y|-c*(s-u) by linarith)
    nlinarith only [hxyid,h1,h2,h3]
  have hxnon : 0 ≤ x := by
    have h1 := mul_nonneg hu (abs_nonneg y)
    by_contra! hn
    have h2 := mul_neg_of_pos_of_neg hc hn
    have h3 : 0 < c*a^2 := by positivity
    linarith
  have hY2 := square_mono (abs_nonneg y) hY
  have hid : (c^2+s*u)^2+(c*(s-u))^2=a^2 := by
    calc
      _ = (c^2+s^2)*(c^2+u^2) := by ring
      _ = _ := by rw [hc2,hu2,one_mul]
  exact ⟨le_from_squares hxnon (by nlinarith only [hY2,hid,hy2,hxy]),hY⟩

/-- Every point of the unit disk has a unit direction and a radius in [0,1]. -/
private theorem unit_frame (v : V) (hv : normSq v ≤ 1) :
    ∃ r : ℝ, ∃ e : V, 0 ≤ r ∧ r ≤ 1 ∧ normSq e = 1 ∧ v=scale r e := by
  by_cases hz : normSq v=0
  · have h1 : v.1^2=0 := by unfold normSq at hz; nlinarith [sq_nonneg v.1,sq_nonneg v.2]
    have h2 : v.2^2=0 := by unfold normSq at hz; nlinarith [sq_nonneg v.1,sq_nonneg v.2]
    have hx : v.1=0 := by
      exact mul_self_eq_zero.mp (by simpa [pow_two] using h1)
    have hy : v.2=0 := by
      exact mul_self_eq_zero.mp (by simpa [pow_two] using h2)
    refine ⟨0,(1,0),by norm_num,by norm_num,by norm_num [normSq],?_⟩
    apply Prod.ext <;> simp [scale,hx,hy]
  · let r := Real.sqrt (normSq v)
    have hr : 0 < r := Real.sqrt_pos.2 (lt_of_le_of_ne (norm_nonneg v) (Ne.symm hz))
    have hr2 : r^2=normSq v := Real.sq_sqrt (norm_nonneg v)
    have hr1 : r≤1 := le_from_squares (by norm_num) (by rw [hr2]; simpa using hv)
    let e : V := (v.1/r,v.2/r)
    have he : normSq e=1 := by
      calc
        normSq e = normSq v / r^2 := by
          dsimp [normSq,e]; ring
        _ = r^2 / r^2 := by rw [hr2]
        _ = 1 := div_self (by positivity)
    refine ⟨r,e,hr.le,hr1,he,?_⟩
    apply Prod.ext <;> dsimp [scale,e] <;> field_simp [ne_of_gt hr] <;> ring

/-- In the chosen corner frame, apply the scalar corner lemma to a planar point. -/
private theorem frame_corner (c s a u r α β : ℝ) (p m e : V)
    (hc : 0 < c) (hs : 0 ≤ s) (ha : 0 < a) (hu : 0 ≤ u) (hus : u ≤ s)
    (hc2 : c^2+s^2=1) (hu2 : c^2+u^2=a^2)
    (hr : 0 ≤ r) (hr' : r≤1) (he : normSq e=1)
    (hα : 0 < α) (hβ : 0 ≤ β) (hab : α+β≤1)
    (hp : normSq p=a^2) (hm : normSq m≤c^2)
    (hdecomp : p=add (scale α (scale r e)) (scale β m)) :
    c^2+s*u≤dot e p ∧ |cross e p|≤c*(s-u) := by
  apply corner_bounds c s a u r α β (dot e p) (cross e p) (dot e m) (cross e m)
    hc hs ha hu hus hc2 hu2 hr hr' hα hβ hab
  · rw [lagrange,he,hp,one_mul]
  · rw [lagrange,he,one_mul]; exact hm
  · rw [hdecomp]
    calc
      _ = α*r*normSq e+β*dot e m := by unfold dot add scale normSq; dsimp; ring
      _ = _ := by rw [he]; ring
  · rw [hdecomp]; unfold cross add scale; dsimp; ring

/-- Same corner: lower bound on the mutual dot product of two radial endpoints.
The two points may have different convex coefficients and different disk points. -/
theorem common_corner_bound (c s a b u v α β γ δ : ℝ) (p q z m n : V)
    (hc : 0<c) (hs : 0≤ s) (ha : 0<a) (hb : 0<b)
    (hu : 0≤u) (hv : 0≤v) (hus : u≤ s) (hvs : v≤ s)
    (hc2 : c^2+s^2=1) (hu2 : c^2+u^2=a^2) (hv2 : c^2+v^2=b^2)
    (hz : normSq z≤1) (hm : normSq m≤c^2) (hn : normSq n≤c^2)
    (hp : normSq p=a^2) (hq : normSq q=b^2)
    (hα : 0<α) (hβ : 0≤β) (hab : α+β≤1)
    (hγ : 0<γ) (hδ : 0≤δ) (hgd : γ+δ≤1)
    (hpd : p=add (scale α z) (scale β m))
    (hqd : q=add (scale γ z) (scale δ n)) :
    (c^2+s*u)*(c^2+s*v)-c^2*(s-u)*(s-v)≤dot p q := by
  obtain ⟨r,e,hr,hr',he,hz'⟩ := unit_frame z hz
  rw [hz'] at hpd hqd
  obtain ⟨hpx,hpy⟩ := frame_corner c s a u r α β p m e hc hs ha hu hus hc2 hu2 hr hr' he hα hβ hab hp hm hpd
  obtain ⟨hqx,hqy⟩ := frame_corner c s b v r γ δ q n e hc hs hb hv hvs hc2 hv2 hr hr' he hγ hδ hgd hq hn hqd
  have hprod : (c^2+s*u)*(c^2+s*v)≤dot e p*dot e q :=
    mul_le_mul hpx hqx (by positivity) (le_trans (by positivity) hpx)
  have hprod' : |cross e p| * |cross e q| ≤ (c*(s-u))*(c*(s-v)) :=
    mul_le_mul hpy hqy (abs_nonneg _) (mul_nonneg hc.le (sub_nonneg.mpr hus))
  have hneg : -((c*(s-u))*(c*(s-v)))≤cross e p*cross e q := by
    rw [← abs_mul] at hprod'
    linarith [neg_abs_le (cross e p*cross e q)]
  have hframe := dot_frame e p q he
  calc
    _ = (c^2+s*u)*(c^2+s*v)-(c*(s-u))*(c*(s-v)) := by ring
    _ ≤ dot e p*dot e q+cross e p*cross e q := by linarith
    _ = _ := hframe

/-! ## Triangle partition, with no topology or angle library -/

private theorem bary_perm01 (v₀ v₁ v₂ : V) (a₀ a₁ a₂ : ℝ) :
    bary v₀ v₁ v₂ a₀ a₁ a₂=bary v₁ v₀ v₂ a₁ a₀ a₂ := by
  apply Prod.ext <;> simp only [bary,add,scale] <;> ring

private theorem bary_perm12 (v₀ v₁ v₂ : V) (a₀ a₁ a₂ : ℝ) :
    bary v₀ v₁ v₂ a₀ a₁ a₂=bary v₀ v₂ v₁ a₀ a₂ a₁ := by
  apply Prod.ext <;> simp only [bary,add,scale] <;> ring

/-- A tie for the largest barycentric weight lies in the half-radius disk. -/
private theorem tie_first (v₀ v₁ v₂ : V) (a₀ a₁ a₂ : ℝ)
    (hcx : v₀.1+v₁.1+v₂.1=0) (hcy : v₀.2+v₁.2+v₂.2=0)
    (hv₂ : normSq v₂≤1) (ha₀ : 0≤a₀) (ha₂ : 0≤a₂)
    (hsum : a₀+a₁+a₂=1) (htie : a₀=a₁) (hmax : a₂≤a₀) :
    normSq (bary v₀ v₁ v₂ a₀ a₁ a₂)≤1/4 := by
  have hB : bary v₀ v₁ v₂ a₀ a₁ a₂=scale (a₂-a₀) v₂ := by
    apply Prod.ext <;> simp only [bary,add,scale]
    · linear_combination a₀*hcx - v₁.1*htie
    · linear_combination a₀*hcy - v₁.2*htie
  have hlow : 0≤a₀-a₂ := by linarith
  have hhi : a₀-a₂≤1/2 := by linarith
  have hs := square_mono hlow hhi
  rw [hB,norm_scale]
  calc
    (a₂-a₀)^2*normSq v₂≤(a₂-a₀)^2*1 := mul_le_mul_of_nonneg_left hv₂ (by positivity)
    _≤1/4 := by nlinarith only [hs]

/-- A point strictly outside the half-radius disk and in corner zero has a
positive coefficient on v₀ and all remaining mass in the half-radius disk. -/
private theorem corner_first (v₀ v₁ v₂ : V) (a₀ a₁ a₂ : ℝ)
    (hcx : v₀.1+v₁.1+v₂.1=0) (hcy : v₀.2+v₁.2+v₂.2=0)
    (hv₁ : normSq v₁≤1) (hv₂ : normSq v₂≤1)
    (ha₀ : 0≤a₀) (ha₁ : 0≤a₁) (ha₂ : 0≤a₂) (hsum : a₀+a₁+a₂=1)
    (h01 : a₁≤a₀) (h02 : a₂≤a₀)
    (hout : 1/4<normSq (bary v₀ v₁ v₂ a₀ a₁ a₂)) :
    ∃ α β : ℝ, ∃ m : V, 0<α ∧ 0≤β ∧ α+β≤1 ∧ normSq m≤1/4 ∧
      bary v₀ v₁ v₂ a₀ a₁ a₂=add (scale α v₀) (scale β m) := by
  have hstrict1 : a₁<a₀ := by
    by_contra! hn
    have ht : a₀=a₁ := by linarith
    have h := tie_first v₀ v₁ v₂ a₀ a₁ a₂ hcx hcy hv₂ ha₀ ha₂ hsum ht h02
    linarith
  have hstrict2 : a₂<a₀ := by
    by_contra! hn
    have ht : a₀=a₂ := by linarith
    have h := tie_first v₀ v₂ v₁ a₀ a₂ a₁ (by linarith) (by linarith) hv₁ ha₀ ha₁
      (by linarith) ht h01
    rw [← bary_perm12 v₀ v₁ v₂ a₀ a₁ a₂] at h
    linarith
  rcases le_total a₂ a₁ with h|h
  · refine ⟨a₀-a₁,2*(a₁-a₂),scale (-1/2) v₂,by linarith,by linarith,by linarith,?_,?_⟩
    · rw [norm_scale]; nlinarith only [hv₂]
    · apply Prod.ext <;> simp only [bary,add,scale]
      · linear_combination a₁*hcx
      · linear_combination a₁*hcy
  · refine ⟨a₀-a₂,2*(a₂-a₁),scale (-1/2) v₁,by linarith,by linarith,by linarith,?_,?_⟩
    · rw [norm_scale]; nlinarith only [hv₁]
    · apply Prod.ext <;> simp only [bary,add,scale]
      · linear_combination a₂*hcx
      · linear_combination a₂*hcy

/-- First zero crossing of a nonnegative-to-negative affine function. -/
private theorem zero_time (d e : ℝ) (hd : 0≤d) (he : e<0) :
    ∃ t : ℝ, 0≤t ∧ t<1 ∧ (1-t)*d+t*e=0 := by
  have hden : 0<d-e := by linarith
  refine ⟨d/(d-e),div_nonneg hd hden.le,?_,?_⟩
  · exact (div_lt_one hden).2 (by linarith)
  · field_simp [ne_of_gt hden]; ring

/-- If corner zero ceases to be maximal, a segment must encounter a maximal tie. -/
private theorem crossing_two (d₁ d₂ e₁ e₂ : ℝ) (hd₁ : 0≤d₁) (hd₂ : 0≤d₂)
    (he₁ : e₁<0) :
    ∃ t : ℝ, 0≤t ∧ t<1 ∧ 0≤(1-t)*d₁+t*e₁ ∧ 0≤(1-t)*d₂+t*e₂ ∧
      ((1-t)*d₁+t*e₁=0 ∨ (1-t)*d₂+t*e₂=0) := by
  obtain ⟨t₁,ht₁,ht₁',hzero₁⟩ := zero_time d₁ e₁ hd₁ he₁
  by_cases he₂ : 0≤e₂
  · refine ⟨t₁,ht₁,ht₁',hzero₁.ge,?_,Or.inl hzero₁⟩
    exact add_nonneg (mul_nonneg (by linarith) hd₂) (mul_nonneg ht₁ he₂)
  · have he₂' : e₂<0 := lt_of_not_ge he₂
    obtain ⟨t₂,ht₂,ht₂',hzero₂⟩ := zero_time d₂ e₂ hd₂ he₂'
    rcases le_total t₁ t₂ with h|h
    · refine ⟨t₁,ht₁,ht₁',hzero₁.ge,?_,Or.inl hzero₁⟩
      have hprod := mul_nonneg (sub_nonneg.mpr h) (show 0≤d₂-e₂ by linarith)
      nlinarith only [hprod,hzero₂]
    · refine ⟨t₂,ht₂,ht₂',?_,hzero₂.ge,Or.inr hzero₂⟩
      have hprod := mul_nonneg (sub_nonneg.mpr h) (show 0≤d₁-e₁ by linarith)
      nlinarith only [hprod,hzero₁]

private theorem bary_mix (v₀ v₁ v₂ : V) (a₀ a₁ a₂ b₀ b₁ b₂ t : ℝ) :
    mix t (bary v₀ v₁ v₂ a₀ a₁ a₂) (bary v₀ v₁ v₂ b₀ b₁ b₂)=
      bary v₀ v₁ v₂ ((1-t)*a₀+t*b₀) ((1-t)*a₁+t*b₁) ((1-t)*a₂+t*b₂) := by
  apply Prod.ext <;> simp only [mix,bary,add,scale] <;> ring

/-- If the two barycentric points belong to different corners, the joining
segment meets the half-radius disk. The first point is in corner zero. -/
private theorem different_first (v₀ v₁ v₂ : V) (a₀ a₁ a₂ b₀ b₁ b₂ : ℝ)
    (hcx : v₀.1+v₁.1+v₂.1=0) (hcy : v₀.2+v₁.2+v₂.2=0)
    (hv₁ : normSq v₁≤1) (hv₂ : normSq v₂≤1)
    (ha₀ : 0≤a₀) (ha₁ : 0≤a₁) (ha₂ : 0≤a₂) (hsuma : a₀+a₁+a₂=1)
    (hb₀ : 0≤b₀) (hb₁ : 0≤b₁) (hb₂ : 0≤b₂) (hsumb : b₀+b₁+b₂=1)
    (h01 : a₁≤a₀) (h02 : a₂≤a₀) (hnot : b₀<b₁ ∨ b₀<b₂)
    (hp : 1/4<normSq (bary v₀ v₁ v₂ a₀ a₁ a₂)) :
    ∃ t : ℝ, 0<t ∧ t<1 ∧ normSq (mix t (bary v₀ v₁ v₂ a₀ a₁ a₂)
      (bary v₀ v₁ v₂ b₀ b₁ b₂))≤1/4 := by
  have H : ∃ t : ℝ, 0≤t ∧ t<1 ∧ 0≤(1-t)*(a₀-a₁)+t*(b₀-b₁) ∧
      0≤(1-t)*(a₀-a₂)+t*(b₀-b₂) ∧
      ((1-t)*(a₀-a₁)+t*(b₀-b₁)=0 ∨ (1-t)*(a₀-a₂)+t*(b₀-b₂)=0) := by
    rcases hnot with h|h
    · exact crossing_two _ _ _ _ (by linarith) (by linarith) (by linarith)
    · obtain ⟨t,ht,ht',hd₂,hd₁,htie⟩ := crossing_two (a₀-a₂) (a₀-a₁) (b₀-b₂) (b₀-b₁)
        (by linarith) (by linarith) (by linarith)
      exact ⟨t,ht,ht',hd₁,hd₂,(htie.elim Or.inr Or.inl)⟩
  obtain ⟨t,ht,ht',hd₁,hd₂,htie⟩ := H
  let z₀ := (1-t)*a₀+t*b₀
  let z₁ := (1-t)*a₁+t*b₁
  let z₂ := (1-t)*a₂+t*b₂
  have hz₀ : 0≤z₀ := add_nonneg (mul_nonneg (by linarith) ha₀) (mul_nonneg ht hb₀)
  have hz₁ : 0≤z₁ := add_nonneg (mul_nonneg (by linarith) ha₁) (mul_nonneg ht hb₁)
  have hz₂ : 0≤z₂ := add_nonneg (mul_nonneg (by linarith) ha₂) (mul_nonneg ht hb₂)
  have hsum : z₀+z₁+z₂=1 := by
    dsimp [z₀,z₁,z₂]; linear_combination (1-t)*hsuma+t*hsumb
  have hmax₁ : z₁≤z₀ := by dsimp [z₀,z₁]; nlinarith only [hd₁]
  have hmax₂ : z₂≤z₀ := by dsimp [z₀,z₂]; nlinarith only [hd₂]
  have hlow : normSq (bary v₀ v₁ v₂ z₀ z₁ z₂)≤1/4 := by
    rcases htie with he|he
    · exact tie_first v₀ v₁ v₂ z₀ z₁ z₂ hcx hcy hv₂ hz₀ hz₂ hsum
        (by dsimp [z₀,z₁]; nlinarith only [he]) hmax₂
    · rw [bary_perm12 v₀ v₁ v₂ z₀ z₁ z₂]
      exact tie_first v₀ v₂ v₁ z₀ z₂ z₁ (by linarith) (by linarith) hv₁ hz₀ hz₁
        (by linarith) (by dsimp [z₀,z₂]; nlinarith only [he]) hmax₁
  have hmix : normSq (mix t (bary v₀ v₁ v₂ a₀ a₁ a₂) (bary v₀ v₁ v₂ b₀ b₁ b₂))≤1/4 := by
    rw [bary_mix]; exact hlow
  have htpos : 0<t := by
    by_contra! hneg
    have ht0 : t=0 := by linarith
    rw [ht0] at hmix
    have hid : mix 0 (bary v₀ v₁ v₂ a₀ a₁ a₂) (bary v₀ v₁ v₂ b₀ b₁ b₂)=bary v₀ v₁ v₂ a₀ a₁ a₂ := by
      apply Prod.ext <;> simp [mix,add,scale]
    rw [hid] at hmix
    linarith
  exact ⟨t,htpos,ht',hmix⟩

/-! ## Complete angle-free triangle theorem -/

def s3 : ℝ := Real.sqrt 3 / 2

def cornerUpper (u v : ℝ) : ℝ :=
  (1/4+s3*u)*(1/4+s3*v)-(1/4)*(s3-u)*(s3-v)

private theorem s3_nonneg : 0≤ s3 := by unfold s3; positivity
private theorem s3_sq : (1/2 : ℝ)^2+s3^2=1 := by
  have h : (Real.sqrt 3)^2=3 := Real.sq_sqrt (by norm_num)
  unfold s3; nlinarith

private theorem triangle_pair_first (v₀ v₁ v₂ : V) (a₀ a₁ a₂ b₀ b₁ b₂ a b u v : ℝ)
    (hcx : v₀.1+v₁.1+v₂.1=0) (hcy : v₀.2+v₁.2+v₂.2=0)
    (hv₀ : normSq v₀≤1) (hv₁ : normSq v₁≤1) (hv₂ : normSq v₂≤1)
    (ha₀ : 0≤a₀) (ha₁ : 0≤a₁) (ha₂ : 0≤a₂) (hsuma : a₀+a₁+a₂=1)
    (hb₀ : 0≤b₀) (hb₁ : 0≤b₁) (hb₂ : 0≤b₂) (hsumb : b₀+b₁+b₂=1)
    (h01 : a₁≤a₀) (h02 : a₂≤a₀)
    (ha : 1/2<a) (hb : 1/2<b) (ha' : a≤1) (hb' : b≤1)
    (hu : 0≤u) (hv : 0≤v) (hu2 : (1/2 : ℝ)^2+u^2=a^2) (hv2 : (1/2 : ℝ)^2+v^2=b^2)
    (hp : normSq (bary v₀ v₁ v₂ a₀ a₁ a₂)=a^2)
    (hq : normSq (bary v₀ v₁ v₂ b₀ b₁ b₂)=b^2) :
    dot (bary v₀ v₁ v₂ a₀ a₁ a₂) (bary v₀ v₁ v₂ b₀ b₁ b₂)≤1/4-u*v ∨
      cornerUpper u v≤dot (bary v₀ v₁ v₂ a₀ a₁ a₂) (bary v₀ v₁ v₂ b₀ b₁ b₂) := by
  have hp' : 1/4<normSq (bary v₀ v₁ v₂ a₀ a₁ a₂)  := by
    rw [hp]
    have h := mul_pos (show 0<a-1/2 by linarith) (show 0<a+1/2 by linarith)
    nlinarith
  have hq' : 1/4<normSq (bary v₀ v₁ v₂ b₀ b₁ b₂)  := by
    rw [hq]
    have h := mul_pos (show 0<b-1/2 by linarith) (show 0<b+1/2 by linarith)
    nlinarith
  by_cases hcommon : b₁≤b₀ ∧ b₂≤b₀
  · right
    obtain ⟨α,β,m,hα,hβ,hab,hm,hpd⟩ := corner_first v₀ v₁ v₂ a₀ a₁ a₂ hcx hcy hv₁ hv₂ ha₀ ha₁ ha₂ hsuma h01 h02 hp'
    obtain ⟨γ,δ,n,hγ,hδ,hgd,hn,hqd⟩ := corner_first v₀ v₁ v₂ b₀ b₁ b₂ hcx hcy hv₁ hv₂ hb₀ hb₁ hb₂ hsumb hcommon.1 hcommon.2 hq'
    have hus : u≤ s3 := le_from_squares s3_nonneg (by nlinarith only [s3_sq,hu2,square_mono (show 0≤a by linarith) ha'])
    have hvs : v≤ s3 := le_from_squares s3_nonneg (by nlinarith only [s3_sq,hv2,square_mono (show 0≤b by linarith) hb'])
    have h := common_corner_bound (1/2) s3 a b u v α β γ δ
      (bary v₀ v₁ v₂ a₀ a₁ a₂) (bary v₀ v₁ v₂ b₀ b₁ b₂) v₀ m n
      (by norm_num) s3_nonneg (by linarith) (by linarith) hu hv hus hvs s3_sq hu2 hv2 hv₀
      (by nlinarith only [hm]) (by nlinarith only [hn]) hp hq hα hβ hab hγ hδ hgd hpd hqd
    unfold cornerUpper; nlinarith only [h]
  · left
    have hnot : b₀ < b₁ ∨ b₀ < b₂ := by
      rcases lt_or_ge b₀ b₁ with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (lt_of_not_ge fun h2 => hcommon ⟨h1, h2⟩)
    obtain ⟨t,ht,ht',hm⟩ := different_first v₀ v₁ v₂ a₀ a₁ a₂ b₀ b₁ b₂ hcx hcy hv₁ hv₂
      ha₀ ha₁ ha₂ hsuma hb₀ hb₁ hb₂ hsumb h01 h02 hnot hp'
    have h := segment_bound (1/2) a b u v t (bary v₀ v₁ v₂ a₀ a₁ a₂) (bary v₀ v₁ v₂ b₀ b₁ b₂)
      hu hv hu2 hv2 hp hq ht ht' (by nlinarith only [hm])
    nlinarith only [h]

/-- The contracted-triangle lemma, with no regularity assumption beyond the
centred vertices being in the unit disk. This includes every linear contraction
of the unit regular triangle. The two alternatives are precisely the two
angular branches of the claimed sharp memory boundary. -/
theorem triangle_pair (v₀ v₁ v₂ : V) (a₀ a₁ a₂ b₀ b₁ b₂ a b u v : ℝ)
    (hcx : v₀.1+v₁.1+v₂.1=0) (hcy : v₀.2+v₁.2+v₂.2=0)
    (hv₀ : normSq v₀≤1) (hv₁ : normSq v₁≤1) (hv₂ : normSq v₂≤1)
    (ha₀ : 0≤a₀) (ha₁ : 0≤a₁) (ha₂ : 0≤a₂) (hsuma : a₀+a₁+a₂=1)
    (hb₀ : 0≤b₀) (hb₁ : 0≤b₁) (hb₂ : 0≤b₂) (hsumb : b₀+b₁+b₂=1)
    (ha : 1/2<a) (hb : 1/2<b) (ha' : a≤1) (hb' : b≤1)
    (hu : 0≤u) (hv : 0≤v) (hu2 : (1/2 : ℝ)^2+u^2=a^2) (hv2 : (1/2 : ℝ)^2+v^2=b^2)
    (hp : normSq (bary v₀ v₁ v₂ a₀ a₁ a₂)=a^2)
    (hq : normSq (bary v₀ v₁ v₂ b₀ b₁ b₂)=b^2) :
    dot (bary v₀ v₁ v₂ a₀ a₁ a₂) (bary v₀ v₁ v₂ b₀ b₁ b₂)≤1/4-u*v ∨
      cornerUpper u v≤dot (bary v₀ v₁ v₂ a₀ a₁ a₂) (bary v₀ v₁ v₂ b₀ b₁ b₂) := by
  by_cases h0 : a₁≤a₀ ∧ a₂≤a₀
  · exact triangle_pair_first v₀ v₁ v₂ a₀ a₁ a₂ b₀ b₁ b₂ a b u v hcx hcy hv₀ hv₁ hv₂
      ha₀ ha₁ ha₂ hsuma hb₀ hb₁ hb₂ hsumb h0.1 h0.2 ha hb ha' hb' hu hv hu2 hv2 hp hq
  by_cases h1 : a₀≤a₁ ∧ a₂≤a₁
  · rw [bary_perm01 v₀ v₁ v₂ a₀ a₁ a₂] at hp ⊢
    rw [bary_perm01 v₀ v₁ v₂ b₀ b₁ b₂] at hq ⊢
    exact triangle_pair_first v₁ v₀ v₂ a₁ a₀ a₂ b₁ b₀ b₂ a b u v (by linarith) (by linarith) hv₁ hv₀ hv₂
      ha₁ ha₀ ha₂ (by linarith) hb₁ hb₀ hb₂ (by linarith) h1.1 h1.2 ha hb ha' hb' hu hv hu2 hv2 hp hq
  · have h20 : a₀≤a₂ := by
      by_contra! h
      have h01 : a₀<a₁ := by
        by_contra! hn; exact h0 ⟨hn,h.le⟩
      exact h1 ⟨h01.le,(lt_trans h h01).le⟩
    have h21 : a₁≤a₂ := by
      by_contra! h; exact h1 ⟨(lt_of_le_of_lt h20 h).le,h.le⟩
    rw [bary_perm12 v₀ v₁ v₂ a₀ a₁ a₂,bary_perm01 v₀ v₂ v₁ a₀ a₂ a₁] at hp ⊢
    rw [bary_perm12 v₀ v₁ v₂ b₀ b₁ b₂,bary_perm01 v₀ v₂ v₁ b₀ b₂ b₁] at hq ⊢
    exact triangle_pair_first v₂ v₀ v₁ a₂ a₀ a₁ b₂ b₀ b₁ a b u v (by linarith) (by linarith) hv₂ hv₀ hv₁
      ha₂ ha₀ ha₁ (by linarith) hb₂ hb₀ hb₁ (by linarith) h20 h21 ha hb ha' hb' hu hv hu2 hv2 hp hq

/-! ## Gram reduction: eliminate the hidden similarity transformation -/

private theorem norm_two (x y : V) (a b : ℝ) :
    normSq (add (scale a x) (scale b y)) =
      a^2*normSq x+b^2*normSq y+2*a*b*dot x y := by
  unfold normSq add scale dot; dsimp; ring

private theorem cross_self (x : V) : cross x x=0 := by unfold cross; ring

private theorem basis_expand (P Q w : V) (h : cross P Q≠0) :
    add (scale (cross w Q/cross P Q) P) (scale (cross P w/cross P Q) Q)=w := by
  apply Prod.ext <;> simp only [add,scale] <;> field_simp [h] <;> unfold cross <;> ring

/-- The unique linear map carrying the source coefficient pair to the target pair. -/
def image (P Q p q w : V) : V :=
  add (scale (cross w Q/cross P Q) p) (scale (cross P w/cross P Q) q)

private theorem image_first (P Q p q : V) (h : cross P Q≠0) : image P Q p q P=p := by
  apply Prod.ext <;> simp [image,add,scale,cross_self,h]

private theorem image_second (P Q p q : V) (h : cross P Q≠0) : image P Q p q Q=q := by
  apply Prod.ext <;> simp [image,add,scale,cross_self,h]

private theorem image_bary (P Q p q n₀ n₁ n₂ : V) (a₀ a₁ a₂ : ℝ) :
    image P Q p q (bary n₀ n₁ n₂ a₀ a₁ a₂)=
      bary (image P Q p q n₀) (image P Q p q n₁) (image P Q p q n₂) a₀ a₁ a₂ := by
  apply Prod.ext <;> simp only [image,bary,add,scale,cross,div_eq_mul_inv] <;> ring

/-- Positive rank-one Gram excess implies a contractive linear map from the
source coefficient pair to the target pair. No orthogonal-reflection angle
assumption is needed. -/
theorem gram_contraction (P Q p q : V) (z₁ z₂ : ℝ)
    (hindep : cross p q≠0)
    (hP : normSq P=normSq p+z₁^2)
    (hQ : normSq Q=normSq q+z₂^2)
    (hPQ : dot P Q=dot p q+z₁*z₂) :
    cross P Q≠0 ∧ ∀ w : V, normSq (image P Q p q w)≤normSq w := by
  have hd : cross P Q^2=cross p q^2+(z₂*p.1-z₁*q.1)^2+(z₂*p.2-z₁*q.2)^2 := by
    calc
      _ = normSq P*normSq Q-dot P Q^2 := by nlinarith only [lagrange P Q]
      _ = _ := by rw [hP,hQ,hPQ]; unfold normSq dot cross; ring
  have h : cross P Q≠0 := by
    intro hzero
    rw [hzero] at hd
    have hpos : 0<cross p q^2 := sq_pos_of_ne_zero hindep
    nlinarith only [hd,hpos,sq_nonneg (z₂*p.1-z₁*q.1),sq_nonneg (z₂*p.2-z₁*q.2)]
  refine ⟨h,fun w=>?_⟩
  let α := cross w Q/cross P Q
  let β := cross P w/cross P Q
  have hex : add (scale α P) (scale β Q)=w := basis_expand P Q w h
  have hw : normSq w=α^2*normSq P+β^2*normSq Q+2*α*β*dot P Q := by
    calc
      _ = normSq (add (scale α P) (scale β Q)) := congrArg normSq hex.symm
      _ = _ := norm_two P Q α β
  have hi : normSq (image P Q p q w)=α^2*normSq p+β^2*normSq q+2*α*β*dot p q :=
    norm_two p q α β
  rw [hw,hi,hP,hQ,hPQ]
  nlinarith only [sq_nonneg (α*z₁+β*z₂)]

/-- Gram-excess form of `triangle_pair`. The nᵢ are the original unit triangle,
P,Q are the symmetric parts of the stochastic quotient matrices, p,q are the
prescribed reflection coefficient vectors, and z₁,z₂ are the skew parts. -/
theorem gram_triangle_bound (n₀ n₁ n₂ P Q p q : V)
    (a₀ a₁ a₂ b₀ b₁ b₂ a b u v z₁ z₂ : ℝ)
    (hcx : n₀.1+n₁.1+n₂.1=0) (hcy : n₀.2+n₁.2+n₂.2=0)
    (hn₀ : normSq n₀≤1) (hn₁ : normSq n₁≤1) (hn₂ : normSq n₂≤1)
    (ha₀ : 0≤a₀) (ha₁ : 0≤a₁) (ha₂ : 0≤a₂) (hsuma : a₀+a₁+a₂=1)
    (hb₀ : 0≤b₀) (hb₁ : 0≤b₁) (hb₂ : 0≤b₂) (hsumb : b₀+b₁+b₂=1)
    (hPb : P=bary n₀ n₁ n₂ a₀ a₁ a₂) (hQb : Q=bary n₀ n₁ n₂ b₀ b₁ b₂)
    (hindep : cross p q≠0)
    (hP : normSq P=normSq p+z₁^2) (hQ : normSq Q=normSq q+z₂^2)
    (hPQ : dot P Q=dot p q+z₁*z₂)
    (ha : 1/2<a) (hb : 1/2<b) (ha' : a≤1) (hb' : b≤1)
    (hu : 0≤u) (hv : 0≤v) (hu2 : (1/2 : ℝ)^2+u^2=a^2) (hv2 : (1/2 : ℝ)^2+v^2=b^2)
    (hp : normSq p=a^2) (hq : normSq q=b^2) :
    dot p q≤1/4-u*v ∨ cornerUpper u v≤dot p q := by
  obtain ⟨h,hle⟩ := gram_contraction P Q p q z₁ z₂ hindep hP hQ hPQ
  let v₀ := image P Q p q n₀
  let v₁ := image P Q p q n₁
  let v₂ := image P Q p q n₂
  have hv₀ : normSq v₀≤1 := le_trans (hle n₀) hn₀
  have hv₁ : normSq v₁≤1 := le_trans (hle n₁) hn₁
  have hv₂ : normSq v₂≤1 := le_trans (hle n₂) hn₂
  have hc1 : cross n₀ Q+cross n₁ Q+cross n₂ Q=0 := by
    unfold cross; linear_combination Q.2*hcx-Q.1*hcy
  have hc2 : cross P n₀+cross P n₁+cross P n₂=0 := by
    unfold cross; linear_combination P.1*hcy-P.2*hcx
  have hvx : v₀.1+v₁.1+v₂.1=0 := by
    simp only [v₀,v₁,v₂,image,add,scale,div_eq_mul_inv]
    linear_combination (p.1*(cross P Q)⁻¹)*hc1+(q.1*(cross P Q)⁻¹)*hc2
  have hvy : v₀.2+v₁.2+v₂.2=0 := by
    simp only [v₀,v₁,v₂,image,add,scale,div_eq_mul_inv]
    linear_combination (p.2*(cross P Q)⁻¹)*hc1+(q.2*(cross P Q)⁻¹)*hc2
  have hpb : p=bary v₀ v₁ v₂ a₀ a₁ a₂ := by
    calc
      _ = image P Q p q P := (image_first P Q p q h).symm
      _ = image P Q p q (bary n₀ n₁ n₂ a₀ a₁ a₂) := congrArg (image P Q p q) hPb
      _ = _ := image_bary P Q p q n₀ n₁ n₂ a₀ a₁ a₂
  have hqb : q=bary v₀ v₁ v₂ b₀ b₁ b₂ := by
    calc
      _ = image P Q p q Q := (image_second P Q p q h).symm
      _ = image P Q p q (bary n₀ n₁ n₂ b₀ b₁ b₂) := congrArg (image P Q p q) hQb
      _ = _ := image_bary P Q p q n₀ n₁ n₂ b₀ b₁ b₂
  have hfinal := triangle_pair v₀ v₁ v₂ a₀ a₁ a₂ b₀ b₁ b₂ a b u v hvx hvy hv₀ hv₁ hv₂
    ha₀ ha₁ ha₂ hsuma hb₀ hb₁ hb₂ hsumb ha hb ha' hb' hu hv hu2 hv2
    (by rw [← hpb]; exact hp) (by rw [← hqb]; exact hq)
  rwa [← hpb,← hqb] at hfinal

/-! ## Translate the angle-free alternatives into the sharp angular condition -/

/-- The cosine form of the two alternatives is equivalent to the angular
condition. Alpha and beta are the two angles whose cosines are 1/(2a), 1/(2b).
The statement deliberately separates the arccos normalization from the geometry. -/
theorem angular_bound (a b u v α β φ : ℝ)
    (ha : 0<a) (hb : 0<b)
    (hα : 0≤α) (hα' : α≤Real.pi/3)
    (hβ : 0≤β) (hβ' : β≤Real.pi/3)
    (hφ : 0≤φ) (hφ' : φ≤2*Real.pi/3)
    (hca : a*Real.cos α=1/2) (hcb : b*Real.cos β=1/2)
    (hsa : a*Real.sin α=u) (hsb : b*Real.sin β=v)
    (hdisj : a*b*Real.cos φ≤1/4-u*v ∨ cornerUpper u v≤a*b*Real.cos φ) :
    α+β≤ max φ (2*Real.pi/3-φ) := by
  have hπ := Real.pi_pos
  have hprod : 0<a*b := mul_pos ha hb
  have hcos : a*b*Real.cos (α+β)=1/4-u*v := by
    rw [Real.cos_add]
    calc
      _ = (a*Real.cos α)*(b*Real.cos β)-(a*Real.sin α)*(b*Real.sin β) := by ring
      _ = _ := by rw [hca,hcb,hsa,hsb]; ring
  have cx (d γ w : ℝ) (hc : d*Real.cos γ=1/2) (hs : d*Real.sin γ=w) :
      d*Real.cos (Real.pi/3-γ)=1/4+s3*w := by
    rw [Real.cos_sub,Real.cos_pi_div_three,Real.sin_pi_div_three]
    unfold s3
    linear_combination (1/2 : ℝ)*hc+(Real.sqrt 3/2)*hs
  have sx (d γ w : ℝ) (hc : d*Real.cos γ=1/2) (hs : d*Real.sin γ=w) :
      d*Real.sin (Real.pi/3-γ)=1/2*(s3-w) := by
    rw [Real.sin_sub,Real.cos_pi_div_three,Real.sin_pi_div_three]
    unfold s3
    linear_combination (Real.sqrt 3/2)*hc-(1/2 : ℝ)*hs
  have hcorner : a*b*Real.cos (2*Real.pi/3-α-β)=cornerUpper u v := by
    rw [show 2*Real.pi/3-α-β=(Real.pi/3-α)+(Real.pi/3-β) by ring,Real.cos_add]
    calc
      _ = (a*Real.cos (Real.pi/3-α))*(b*Real.cos (Real.pi/3-β))-
          (a*Real.sin (Real.pi/3-α))*(b*Real.sin (Real.pi/3-β)) := by ring
      _ = _ := by rw [cx a α u hca hsa,cx b β v hcb hsb,sx a α u hca hsa,sx b β v hcb hsb]; unfold cornerUpper; ring
  rcases hdisj with h|h
  · have hangle : α+β≤φ := by
      by_contra! hn
      have hlt := Real.cos_lt_cos_of_nonneg_of_le_pi hφ (show α+β≤Real.pi by linarith) hn
      have hlt' := mul_lt_mul_of_pos_left hlt hprod
      linarith only [hlt',hcos,h]
    exact le_trans hangle (le_max_left _ _)
  · have hangle : φ≤2*Real.pi/3-α-β := by
      by_contra! hn
      have hlt := Real.cos_lt_cos_of_nonneg_of_le_pi (show 0≤2*Real.pi/3-α-β by linarith)
        (show φ≤Real.pi by linarith) hn
      have hlt' := mul_lt_mul_of_pos_left hlt hprod
      linarith only [hlt',hcorner,h]
    exact le_trans (show α+β≤2*Real.pi/3-φ by linarith) (le_max_right _ _)

/-! ## Spine joins to `CentredPair.threshold` and `CommonMemory` -/

/-- **Equal-radius corollary (`CentredPair.threshold`).** At `a = b = r` (`α = β`, `u = v`),
`angular_bound` gives `r ≤ CentredPair.threshold φ`. -/
theorem equal_pair_le_threshold (r u α φ : ℝ)
    (hr : 0 < r) (hα : 0 ≤ α) (hα' : α ≤ Real.pi / 3)
    (hφ : 0 ≤ φ) (hφ' : φ ≤ 2 * Real.pi / 3)
    (hcr : r * Real.cos α = 1 / 2) (hsr : r * Real.sin α = u)
    (hdisj : r * r * Real.cos φ ≤ 1 / 4 - u * u ∨ cornerUpper u u ≤ r * r * Real.cos φ) :
    r ≤ CentredPair.threshold φ := by
  have h2α := angular_bound r r u u α α φ hr hr hα hα' hα hα' hφ hφ' hcr hcr hsr hsr hdisj
  set δ := max (φ / 2) (Real.pi / 3 - φ / 2) with hδ
  have hmax : max φ (2 * Real.pi / 3 - φ) = 2 * δ := by
    simp only [hδ]
    rcases le_total (φ / 2) (Real.pi / 3 - φ / 2) with h | h
    · rw [max_eq_right h, max_eq_right (by linarith)]
      ring
    · rw [max_eq_left h, max_eq_left (by linarith)]
      ring
  have hαδ : α ≤ δ := by linarith
  have hδ0 : 0 ≤ δ := le_trans hα hαδ
  have hδlt : δ < Real.pi / 2 := by
    have hπ := Real.pi_pos
    simp only [hδ, max_lt_iff]
    exact ⟨by linarith, by linarith⟩
  have hcos_pos : 0 < Real.cos δ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hδlt⟩
  have hcos_le : Real.cos δ ≤ Real.cos α :=
    Real.cos_le_cos_of_nonneg_of_le_pi hα (by linarith [Real.pi_pos]) hαδ
  have hrcos : r * Real.cos δ ≤ 1 / 2 := by
    calc r * Real.cos δ ≤ r * Real.cos α := mul_le_mul_of_nonneg_left hcos_le hr.le
      _ = 1 / 2 := hcr
  rw [CentredPair.threshold, ← hδ]
  exact (le_div_iff₀ (by positivity : 0 < 2 * Real.cos δ)).mpr (by linarith)

/-- **Orthogonal-pair corollary (`CommonMemory` boundary `4 ≤ a⁻² + b⁻²`).** At `dot p q = 0`,
`triangle_pair`'s disjunction forces `u * v ≤ 1 / 4`, hence `4 ≤ 1 / a ^ 2 + 1 / b ^ 2`. -/
theorem orthogonal_disj_four_le (a b u v : ℝ)
    (ha : 1 / 2 < a) (hb : 1 / 2 < b)
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hu2 : (1 / 2 : ℝ) ^ 2 + u ^ 2 = a ^ 2) (hv2 : (1 / 2 : ℝ) ^ 2 + v ^ 2 = b ^ 2)
    (hdisj : 0 ≤ 1 / 4 - u * v ∨ cornerUpper u v ≤ 0) :
    4 ≤ 1 / a ^ 2 + 1 / b ^ 2 := by
  have huv_le : u * v ≤ 1 / 4 := by
    rcases hdisj with h1 | h2
    · linarith
    · by_contra! hgt
      have hexpand : cornerUpper u v = -1 / 8 + (s3 / 2) * (u + v) + (1 / 2) * (u * v) := by
        have hs := s3_sq
        unfold cornerUpper
        nlinarith
      have huv_pos : 0 < u + v := by nlinarith
      have hs3_pos : 0 < s3 := by
        unfold s3
        have : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
        positivity
      have hterm1 : 0 < (s3 / 2) * (u + v) := by positivity
      linarith
  have hsq : u ^ 2 * v ^ 2 ≤ 1 / 16 := by
    have h1 : (u * v) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := square_mono (mul_nonneg hu hv) huv_le
    nlinarith
  have ha2 : 0 < a ^ 2 := by positivity
  have hb2 : 0 < b ^ 2 := by positivity
  have hab2 : 0 < a ^ 2 * b ^ 2 := mul_pos ha2 hb2
  have hprod : 4 * (a ^ 2 * b ^ 2) ≤ a ^ 2 + b ^ 2 := by
    nlinarith [hu2, hv2, hsq]
  rw [div_add_div _ _ (ne_of_gt ha2) (ne_of_gt hb2), le_div_iff₀ hab2]
  linarith

end

end ObeliskV6.Analysis.Memory.ContractedPolygon
