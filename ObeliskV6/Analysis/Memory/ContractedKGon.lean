import ObeliskV6.Analysis.Memory.ContractedPolygon

/-!
# Contracted `k`-gon: all-`k` corner-cap angular bound and Fejes Tóth `m`-gon necessity

Mathlib, over `ℝ`. Extends `Analysis.Memory.ContractedPolygon` from triangles (`k = 3`,
`c = cos(π/3) = 1/2`) to arbitrary `k`-gons (`k ≥ 3`, `c = cos(π/k)`, `s = sin(π/k)`):

**Reading:** Euclidean response-coefficient plane (`V = ℝ × ℝ`), extending the three-state
triangle contraction bound (`ContractedPolygon.angular_bound`, `CentredPair.threshold`) to `k`-state
classical polygons (`k ≥ 3`).

**Proved.**
1. **All-`k` corner-cap pair disjunction (`kgon_cap_pair_disjunction`).** Let `c = cos(π/k)` and
   `s = sin(π/k)` (`k ≥ 3`). For any two points `p, q ∈ V` of norms `a, b ∈ (c, 1]`
   (`c² + u² = a²`, `c² + v² = b²`, `u, v ≥ 0`) lying in a union of vertex caps
   `conv({z} ∪ disk(c))` (`normSq z ≤ 1`) whose distinct caps are separated across `disk(c)`,
   `ContractedPolygon.segment_bound` and `ContractedPolygon.common_corner_bound` force
   `dot p q ≤ c² − u v ∨ (c² + s u)(c² + s v) − c² (s − u)(s − v) ≤ dot p q`.
2. **All-`k` angular bound (`kgon_angular_bound`).** Under `a cos α = cos(π/k)`, `a sin α = u`,
   `b cos β = cos(π/k)`, `b sin β = v` (`0 ≤ α, β ≤ π/k`, `0 ≤ φ ≤ 2π/k`), the disjunction above
   is equivalent to `cos φ ≤ cos(α + β) ∨ cos(2π/k − α − β) ≤ cos φ`, forcing
   `α + β ≤ max φ (2π/k − φ)`.
3. **Exact `k > 3` `k`-gon necessity bound (`kgon_necessity_bound`).** At equal contraction `a = b`
   (`α = β`) and step angle `φ = 2π/m` (`m ≥ k ≥ 3`), `kgon_angular_bound` yields
   `a · cos(max(π/m, π/k − π/m)) ≤ cos(π/k)`.
4. **Global convex-polygon `m`-gon containment bound (`convex_kgon_contains_mgon_bound`).** For
   **any** `k`-gon (`k ≥ 3`, regular or irregular) whose vertices lie on the unit circle at sorted
   angles `θ₀ ≤ θ₁ ≤ … ≤ θ_{k−1}` (`θ_k = θ₀ + 2π`) with consecutive gaps `Δᵢ = θ_{i+1} − θᵢ ≤ π`,
   if every point of the regular `m`-gon `q_j = a (cos(φ₀ + 2π j / m), sin(φ₀ + 2π j / m))`
   (`m ≥ 3`, `a ≥ 0`) satisfies the supporting chord inequalities of the `k`-gon (in particular,
   whenever `q_j ∈ conv{u₀, …, u_{k−1}}`), then at the widest gap (`Δᵢ ≥ 2π/k`) the nearest
   `m`-gon vertex (`|ψ| ≤ π/m`) forces the stronger Fejes Tóth inequality
   `a · cos(π/m) ≤ cos(π/k)`, and consequently `a · cos(max(π/m, π/k − π/m)) ≤ cos(π/k)` for all
   `m ≥ k ≥ 3`.
-/
namespace ObeliskV6.Analysis.Memory.ContractedKGon

open ObeliskV6.Analysis.Memory.ContractedPolygon

noncomputable section

/-- Upper-branch dot-product expression `(c² + s u)(c² + s v) − c² (s − u)(s − v)` for a `k`-gon
with inradius `c = cos(π/k)` and half-chord `s = sin(π/k)`. -/
def kgonCornerUpper (c s u v : ℝ) : ℝ :=
  (c ^ 2 + s * u) * (c ^ 2 + s * v) - c ^ 2 * (s - u) * (s - v)

/-- Membership of `p` in the vertex cap `conv({z} ∪ disk(c))` with positive vertex weight. -/
def InVertexCap (c : ℝ) (z p : V) : Prop :=
  normSq z ≤ 1 ∧
    ∃ α β : ℝ, ∃ m : V,
      0 < α ∧ 0 ≤ β ∧ α + β ≤ 1 ∧ normSq m ≤ c ^ 2 ∧
        p = add (scale α z) (scale β m)

/-- **1. All-`k` corner-cap pair disjunction:** two points `p, q` of norms `a, b ∈ [c, 1]` either
have a convex combination meeting `disk(c)` (`dot p q ≤ c² − u v`) or share a common vertex cap
`conv({z} ∪ disk(c))` (`kgonCornerUpper c s u v ≤ dot p q`). -/
theorem kgon_cap_pair_disjunction (c s a b u v : ℝ) (p q : V)
    (hc : 0 < c) (hs : 0 ≤ s) (hc2 : c ^ 2 + s ^ 2 = 1)
    (ha : 0 < a) (hb : 0 < b) (ha1 : a ≤ 1) (hb1 : b ≤ 1)
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hu2 : c ^ 2 + u ^ 2 = a ^ 2) (hv2 : c ^ 2 + v ^ 2 = b ^ 2)
    (hp : normSq p = a ^ 2) (hq : normSq q = b ^ 2)
    (hcases : (∃ t : ℝ, 0 < t ∧ t < 1 ∧ normSq (mix t p q) ≤ c ^ 2) ∨
              (∃ z : V, InVertexCap c z p ∧ InVertexCap c z q)) :
    dot p q ≤ c ^ 2 - u * v ∨ kgonCornerUpper c s u v ≤ dot p q := by
  have hus : u ≤ s := by
    have ha_sq : a ^ 2 ≤ 1 := by nlinarith only [ha, ha1]
    have hu_sq : u ^ 2 ≤ s ^ 2 := by linarith only [hc2, hu2, ha_sq, hc]
    by_contra! hgt
    have : s ^ 2 < u ^ 2 := by nlinarith only [hs, hgt]
    linarith only [this, hu_sq]
  have hvs : v ≤ s := by
    have hb_sq : b ^ 2 ≤ 1 := by nlinarith only [hb, hb1]
    have hv_sq : v ^ 2 ≤ s ^ 2 := by linarith only [hc2, hv2, hb_sq, hc]
    by_contra! hgt
    have : s ^ 2 < v ^ 2 := by nlinarith only [hs, hgt]
    linarith only [this, hv_sq]
  rcases hcases with ⟨t, ht0, ht1, hmix⟩ | ⟨z, ⟨hz, α, β, m, hα, hβ, hab, hm, hpd⟩,
      ⟨_, γ, δ, n, hγ, hδ, hgd, hn, hqd⟩⟩
  · exact Or.inl (segment_bound c a b u v t p q hu hv hu2 hv2 hp hq ht0 ht1 hmix)
  · exact Or.inr (common_corner_bound c s a b u v α β γ δ p q z m n
      hc hs ha hb hu hv hus hvs hc2 hu2 hv2 hz hm hn hp hq hα hβ hab hγ hδ hgd hpd hqd)

/-- **2. All-`k` angular bound (`k ≥ 3`):** under `a cos α = cos(π/k)`, `a sin α = u`,
`b cos β = cos(π/k)`, `b sin β = v`, the `k`-gon corner disjunction forces
`α + β ≤ max φ (2π/k − φ)`. -/
theorem kgon_angular_bound (k : ℕ) (hk : 3 ≤ k)
    (a b u v α β φ : ℝ)
    (ha : 0 < a) (hb : 0 < b)
    (_hα : 0 ≤ α) (hα' : α ≤ Real.pi / k)
    (_hβ : 0 ≤ β) (hβ' : β ≤ Real.pi / k)
    (hφ : 0 ≤ φ) (hφ' : φ ≤ 2 * Real.pi / k)
    (hca : a * Real.cos α = Real.cos (Real.pi / k))
    (hcb : b * Real.cos β = Real.cos (Real.pi / k))
    (hsa : a * Real.sin α = u)
    (hsb : b * Real.sin β = v)
    (hdisj : a * b * Real.cos φ ≤ (Real.cos (Real.pi / k)) ^ 2 - u * v ∨
      kgonCornerUpper (Real.cos (Real.pi / k)) (Real.sin (Real.pi / k)) u v ≤
        a * b * Real.cos φ) :
    α + β ≤ max φ (2 * Real.pi / k - φ) := by
  have hπ := Real.pi_pos
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hk_ge3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h2pik_le_pi : 2 * Real.pi / k ≤ Real.pi := by
    rw [div_le_iff₀ hk_pos]
    nlinarith only [hπ, hk_ge3]
  have hpik_le_pi : Real.pi / k ≤ Real.pi := by
    rw [div_le_iff₀ hk_pos]
    nlinarith only [hπ, hk_ge3]
  have hprod : 0 < a * b := mul_pos ha hb
  set c := Real.cos (Real.pi / k)
  set s := Real.sin (Real.pi / k)
  have hcos : a * b * Real.cos (α + β) = c ^ 2 - u * v := by
    rw [Real.cos_add]
    calc
      a * b * (Real.cos α * Real.cos β - Real.sin α * Real.sin β)
          = (a * Real.cos α) * (b * Real.cos β) - (a * Real.sin α) * (b * Real.sin β) := by ring
      _ = c ^ 2 - u * v := by rw [hca, hcb, hsa, hsb]; ring
  have cx (d γ w : ℝ) (hc_eq : d * Real.cos γ = c) (hs_eq : d * Real.sin γ = w) :
      d * Real.cos (Real.pi / k - γ) = c ^ 2 + s * w := by
    rw [Real.cos_sub]
    calc
      d * (c * Real.cos γ + s * Real.sin γ) = c * (d * Real.cos γ) + s * (d * Real.sin γ) := by
        ring
      _ = c ^ 2 + s * w := by rw [hc_eq, hs_eq]; ring
  have sx (d γ w : ℝ) (hc_eq : d * Real.cos γ = c) (hs_eq : d * Real.sin γ = w) :
      d * Real.sin (Real.pi / k - γ) = c * (s - w) := by
    rw [Real.sin_sub]
    calc
      d * (s * Real.cos γ - c * Real.sin γ) = s * (d * Real.cos γ) - c * (d * Real.sin γ) := by
        ring
      _ = c * (s - w) := by rw [hc_eq, hs_eq]; ring
  have hcorner : a * b * Real.cos (2 * Real.pi / k - α - β) = kgonCornerUpper c s u v := by
    rw [show 2 * Real.pi / k - α - β = (Real.pi / k - α) + (Real.pi / k - β) by ring,
      Real.cos_add]
    calc
      a * b * (Real.cos (Real.pi / k - α) * Real.cos (Real.pi / k - β) -
          Real.sin (Real.pi / k - α) * Real.sin (Real.pi / k - β))
        = (a * Real.cos (Real.pi / k - α)) * (b * Real.cos (Real.pi / k - β)) -
          (a * Real.sin (Real.pi / k - α)) * (b * Real.sin (Real.pi / k - β)) := by ring
      _ = kgonCornerUpper c s u v := by
        rw [cx a α u hca hsa, cx b β v hcb hsb, sx a α u hca hsa, sx b β v hcb hsb]
        unfold kgonCornerUpper; ring
  rcases hdisj with h | h
  · have hangle : α + β ≤ φ := by
      by_contra! hn
      have hsum_le_pi : α + β ≤ Real.pi := by
        calc α + β ≤ Real.pi / k + Real.pi / k := add_le_add hα' hβ'
          _ = 2 * Real.pi / k := by ring
          _ ≤ Real.pi := h2pik_le_pi
      have hlt := Real.cos_lt_cos_of_nonneg_of_le_pi hφ hsum_le_pi hn
      have hlt' := mul_lt_mul_of_pos_left hlt hprod
      linarith only [hlt', hcos, h]
    exact le_trans hangle (le_max_left _ _)
  · have hangle : φ ≤ 2 * Real.pi / k - α - β := by
      by_contra! hn
      have hnonneg : 0 ≤ 2 * Real.pi / k - α - β := by
        have : α + β ≤ 2 * Real.pi / k := by
          calc α + β ≤ Real.pi / k + Real.pi / k := add_le_add hα' hβ'
            _ = 2 * Real.pi / k := by ring
        linarith
      have hphi_le_pi : φ ≤ Real.pi := le_trans hφ' h2pik_le_pi
      have hlt := Real.cos_lt_cos_of_nonneg_of_le_pi hnonneg hphi_le_pi hn
      have hlt' := mul_lt_mul_of_pos_left hlt hprod
      linarith only [hlt', hcorner, h]
    exact le_trans (show α + β ≤ 2 * Real.pi / k - φ by linarith) (le_max_right _ _)

/-- **3. Exact `k ≥ 3` `k`-gon necessity bound (`a · cos(max(π/m, π/k − π/m)) ≤ cos(π/k)`):**
At equal contraction `a = b` and rotation/reflection step `φ = 2π/m` (`m ≥ k ≥ 3`), the `k`-gon
corner disjunction forces `a * Real.cos (max (Real.pi / m) (Real.pi / k - Real.pi / m)) ≤
Real.cos (Real.pi / k)`. -/
theorem kgon_necessity_bound (k m : ℕ) (hk : 3 ≤ k) (hmk : k ≤ m)
    (a u α : ℝ)
    (ha : 0 < a)
    (hα : 0 ≤ α) (hα' : α ≤ Real.pi / k)
    (hca : a * Real.cos α = Real.cos (Real.pi / k))
    (hsa : a * Real.sin α = u)
    (hdisj : a * a * Real.cos (2 * Real.pi / m) ≤ (Real.cos (Real.pi / k)) ^ 2 - u * u ∨
      kgonCornerUpper (Real.cos (Real.pi / k)) (Real.sin (Real.pi / k)) u u ≤
        a * a * Real.cos (2 * Real.pi / m)) :
    a * Real.cos (max (Real.pi / m) (Real.pi / k - Real.pi / m)) ≤ Real.cos (Real.pi / k) := by
  have hπ := Real.pi_pos
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hkm : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmk
  have hφ0 : 0 ≤ 2 * Real.pi / m := by positivity
  have hφ1 : 2 * Real.pi / m ≤ 2 * Real.pi / k :=
    div_le_div_of_nonneg_left (by positivity) hk_pos hkm
  have h2α := kgon_angular_bound k hk a a u u α α (2 * Real.pi / m)
    ha ha hα hα' hα hα' hφ0 hφ1 hca hca hsa hsa hdisj
  set δ := max (Real.pi / m) (Real.pi / k - Real.pi / m) with hδ
  have hmax : max (2 * Real.pi / m) (2 * Real.pi / k - 2 * Real.pi / m) = 2 * δ := by
    simp only [hδ]
    have e1 : 2 * Real.pi / (m : ℝ) = 2 * (Real.pi / (m : ℝ)) := by ring
    have e2 : 2 * Real.pi / (k : ℝ) = 2 * (Real.pi / (k : ℝ)) := by ring
    rw [e1, e2]
    rcases le_total (Real.pi / m) (Real.pi / k - Real.pi / m) with h | h
    · rw [max_eq_right h, max_eq_right (by linarith)]
      ring
    · rw [max_eq_left h, max_eq_left (by linarith)]
  have hαδ : α ≤ δ := by linarith
  have hk_ge3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hm_ge3 : (3 : ℝ) ≤ (m : ℝ) := le_trans hk_ge3 hkm
  have hδ_le_pi : δ ≤ Real.pi := by
    simp only [hδ, max_le_iff]
    constructor
    · rw [div_le_iff₀ hm_pos]; nlinarith only [hπ, hm_ge3]
    · have hpik : Real.pi / k ≤ Real.pi := by rw [div_le_iff₀ hk_pos]; nlinarith only [hπ, hk_ge3]
      have hpim : 0 ≤ Real.pi / m := by positivity
      linarith only [hpik, hpim]
  have hcos_le : Real.cos δ ≤ Real.cos α :=
    Real.cos_le_cos_of_nonneg_of_le_pi hα hδ_le_pi hαδ
  calc
    a * Real.cos δ ≤ a * Real.cos α := mul_le_mul_of_nonneg_left hcos_le ha.le
    _ = Real.cos (Real.pi / k) := hca

/-- **4. Global Fejes Tóth `k`-gon vs `m`-gon necessity theorem (irregular or regular `k`-gons):**
Let `θ : ℕ → ℝ` satisfy `θ k = θ 0 + 2π` and `0 ≤ θ (i + 1) − θ i ≤ π` for all `i < k` (`k ≥ 3`).
Suppose every point `q_j = a (cos(φ₀ + 2π j / m), sin(φ₀ + 2π j / m))` (`j < m`, `m ≥ 3`, `a ≥ 0`)
of a radius-`a` regular `m`-gon satisfies the `k` supporting-chord inequalities
`dot q_j (cos((θ i + θ(i+1))/2), sin((θ i + θ(i+1))/2)) ≤ cos((θ(i+1) − θ i)/2)`.
Then `a * Real.cos (Real.pi / m) ≤ Real.cos (Real.pi / k)`, and whenever `k ≤ m`,
`a * Real.cos (max (Real.pi / m) (Real.pi / k - Real.pi / m)) ≤ Real.cos (Real.pi / k)`. -/
theorem convex_kgon_contains_mgon_bound (k m : ℕ) (hk : 3 ≤ k) (hm : 3 ≤ m)
    (θ : ℕ → ℝ) (hwrap : θ k = θ 0 + 2 * Real.pi)
    (_hmono : ∀ i < k, θ i ≤ θ (i + 1))
    (hgap_le : ∀ i < k, θ (i + 1) - θ i ≤ Real.pi)
    (a φ₀ : ℝ) (ha : 0 ≤ a)
    (hsupp : ∀ i < k, ∀ j < m,
      let mid := (θ i + θ (i + 1)) / 2
      let qj : V := (a * Real.cos (φ₀ + 2 * Real.pi * (j : ℝ) / m),
                     a * Real.sin (φ₀ + 2 * Real.pi * (j : ℝ) / m))
      dot qj (Real.cos mid, Real.sin mid) ≤ Real.cos ((θ (i + 1) - θ i) / 2)) :
    a * Real.cos (Real.pi / m) ≤ Real.cos (Real.pi / k) ∧
      (k ≤ m →
        a * Real.cos (max (Real.pi / m) (Real.pi / k - Real.pi / m)) ≤
          Real.cos (Real.pi / k)) := by
  have hπ := Real.pi_pos
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  -- Step 1: Telescoping sum of gaps `∑_{i < k} (θ(i+1) − θ i) = θ k − θ 0 = 2π`, so some `i < k`
  -- has `θ(i+1) − θ i ≥ 2π / k`!
  have hwide : ∃ i < k, 2 * Real.pi / k ≤ θ (i + 1) - θ i := by
    by_contra! hlt
    have htele : ∀ n ≤ k, θ n - θ 0 < (n : ℝ) * (2 * Real.pi / k) ∨ n = 0 := by
      intro n hn
      induction n with
      | zero => exact Or.inr rfl
      | succ n ih =>
        left
        have hstep := hlt n (by omega)
        rcases ih (by omega) with hprev | rfl
        · push_cast; linarith
        · simp; linarith
    rcases htele k (le_refl k) with hk_lt | hk0
    · rw [hwrap, mul_div_cancel₀ _ (ne_of_gt hk_pos)] at hk_lt
      linarith
    · omega
  obtain ⟨i₀, hi₀, hgap_ge⟩ := hwide
  set mid := (θ i₀ + θ (i₀ + 1)) / 2
  -- Step 2: Among the `m` angles `φ₀ + 2π j / m`, round `(mid - φ₀) * m / (2π)` to the nearest
  -- integer `z : ℤ` and reduce `j₀ = z.emod m` (`0 ≤ j₀ < m`) so `|φ₀ + 2π j₀/m - (mid + 2π q)| ≤ π/m`!
  let x : ℝ := (mid - φ₀) * (m : ℝ) / (2 * Real.pi)
  let z : ℤ := ⌊x + 1 / 2⌋
  have hz_low : (z : ℝ) ≤ x + 1 / 2 := Int.floor_le (x + 1 / 2)
  have hz_high : x - 1 / 2 < (z : ℝ) := by
    have := Int.lt_floor_add_one (x + 1 / 2)
    linarith
  have hm_int_pos : (0 : ℤ) < (m : ℤ) := by exact_mod_cast (show 0 < m by omega)
  let rℤ : ℤ := z % (m : ℤ)
  let qℤ : ℤ := z / (m : ℤ)
  have hr_nonneg : 0 ≤ rℤ := Int.emod_nonneg z (ne_of_gt hm_int_pos)
  have hr_lt : rℤ < (m : ℤ) := Int.emod_lt_of_pos z hm_int_pos
  let j₀ : ℕ := rℤ.toNat
  have hj₀_lt : j₀ < m := by
    have h1 : (j₀ : ℤ) = rℤ := Int.toNat_of_nonneg hr_nonneg
    omega
  have hj₀_cast : (j₀ : ℝ) = (z : ℝ) - (m : ℝ) * (qℤ : ℝ) := by
    have hdiv : (m : ℤ) * qℤ + rℤ = z := Int.mul_ediv_add_emod z (m : ℤ)
    have h1 : (j₀ : ℤ) = rℤ := Int.toNat_of_nonneg hr_nonneg
    have h2 : (j₀ : ℤ) = z - (m : ℤ) * qℤ := by omega
    exact_mod_cast h2
  -- Angle difference `δ_ang = (φ₀ + 2π j₀ / m - mid) + 2π qℤ` satisfies `|δ_ang| ≤ π / m`!
  set ang := φ₀ + 2 * Real.pi * (j₀ : ℝ) / m
  set δ_ang := ang - mid + 2 * Real.pi * (qℤ : ℝ)
  have hδ_eq : δ_ang = (2 * Real.pi / (m : ℝ)) * ((z : ℝ) - x) := by
    dsimp only [δ_ang, ang, x]
    rw [hj₀_cast]
    field_simp [ne_of_gt hm_pos, ne_of_gt hπ]
    ring
  have hδ_le : |δ_ang| ≤ Real.pi / m := by
    rw [abs_le]
    have hfactor : 0 < 2 * Real.pi / (m : ℝ) := by positivity
    constructor
    · have : -(1 / 2 : ℝ) ≤ (z : ℝ) - x := by linarith
      have hm1 := mul_le_mul_of_nonneg_left this hfactor.le
      have heq1 : 2 * Real.pi / (m : ℝ) * -(1 / 2 : ℝ) = -(Real.pi / (m : ℝ)) := by ring
      rw [hδ_eq]; linarith
    · have : (z : ℝ) - x ≤ 1 / 2 := by linarith
      have hm1 := mul_le_mul_of_nonneg_left this hfactor.le
      have heq1 : 2 * Real.pi / (m : ℝ) * (1 / 2 : ℝ) = Real.pi / (m : ℝ) := by ring
      rw [hδ_eq]; linarith
  -- Step 3: `dot q_{j₀} (cos mid, sin mid) = a * cos(ang - mid) = a * cos(δ_ang) ≥ a * cos(π/m)`!
  have hdot_eq :
      dot (a * Real.cos ang, a * Real.sin ang) (Real.cos mid, Real.sin mid) =
        a * Real.cos δ_ang := by
    have hper : Real.cos δ_ang = Real.cos (ang - mid) := by
      dsimp only [δ_ang]
      have : ang - mid + 2 * Real.pi * (qℤ : ℝ) = (ang - mid) + (qℤ : ℝ) * (2 * Real.pi) := by
        ring
      rw [this, Real.cos_add_int_mul_two_pi]
    rw [hper, Real.cos_sub]
    unfold dot; dsimp; ring
  have hcos_δ : Real.cos (Real.pi / m) ≤ Real.cos δ_ang := by
    rw [← Real.cos_abs δ_ang]
    have hpim_le_pi : Real.pi / m ≤ Real.pi := by
      have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      rw [div_le_iff₀ hm_pos]; nlinarith only [hπ, hm3]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hpim_le_pi hδ_le
  have hcos_gap : Real.cos ((θ (i₀ + 1) - θ i₀) / 2) ≤ Real.cos (Real.pi / k) := by
    have he2 : 2 * Real.pi / (k : ℝ) = 2 * (Real.pi / (k : ℝ)) := by ring
    have hlow : Real.pi / k ≤ (θ (i₀ + 1) - θ i₀) / 2 := by linarith only [hgap_ge, he2]
    have hhigh : (θ (i₀ + 1) - θ i₀) / 2 ≤ Real.pi := by
      have hg := hgap_le i₀ hi₀
      linarith only [hg, hπ]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) hhigh hlow
  have hmain : a * Real.cos (Real.pi / m) ≤ Real.cos (Real.pi / k) := by
    calc
      a * Real.cos (Real.pi / m) ≤ a * Real.cos δ_ang :=
        mul_le_mul_of_nonneg_left hcos_δ ha
      _ = dot (a * Real.cos ang, a * Real.sin ang) (Real.cos mid, Real.sin mid) := hdot_eq.symm
      _ ≤ Real.cos ((θ (i₀ + 1) - θ i₀) / 2) := hsupp i₀ hi₀ j₀ hj₀_lt
      _ ≤ Real.cos (Real.pi / k) := hcos_gap
  refine ⟨hmain, fun _hkm => ?_⟩
  have hmax_ge : Real.pi / m ≤ max (Real.pi / m) (Real.pi / k - Real.pi / m) := le_max_left _ _
  have hmax_le_pi : max (Real.pi / m) (Real.pi / k - Real.pi / m) ≤ Real.pi := by
    simp only [max_le_iff]
    have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    constructor
    · rw [div_le_iff₀ hm_pos]; nlinarith only [hπ, hm3]
    · have hpik : Real.pi / k ≤ Real.pi := by rw [div_le_iff₀ hk_pos]; nlinarith only [hπ, hk3]
      have hpim : 0 ≤ Real.pi / m := by positivity
      linarith only [hpik, hpim]
  have hcos_max :
      Real.cos (max (Real.pi / m) (Real.pi / k - Real.pi / m)) ≤ Real.cos (Real.pi / m) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) hmax_le_pi hmax_ge
  exact le_trans (mul_le_mul_of_nonneg_left hcos_max ha) hmain

end

end ObeliskV6.Analysis.Memory.ContractedKGon
