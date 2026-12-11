import ObeliskV6.Forms.Traceless
import ObeliskV6.Forms.TriangleCapacity
import ObeliskV6.Forms.PencilInvariant
import ObeliskV6.Forms.PathTrace
import ObeliskV6.Forms.SaturationFace
import ObeliskV6.Forms.CommonFace
import ObeliskV6.Forms.ContrastComposition

/-!
# Native three-state realisation from triangle capacity `Ξ = A* B* ≤ 1`

Lean core only (`ObeliskV6.Forms`). Formalises the explicit capacity invariant `Ξ = A* · B*` and
the full native three-state positive-realisation sufficiency theorem (`C90`) over any ordered field
with `ρ² = 3`, joining `Forms.TriangleCapacity`, `Forms.PencilInvariant`, `Forms.PathTrace`,
`Forms.SaturationFace`, `Forms.CommonFace`, and `Forms.ContrastComposition` directly onto
`Forms.Traceless`:

1. `capacity`: `Ξ(A*, B*) = A* · B*`, invariant under simultaneous rescaling `(μ A*, B* / μ)`
   (`capacity_scale_invariant`), exceeding `1` on the sheared pair (`sheared_capacity_gt_one`).
2. `NativeRealisation`: a genuine three-state positive realisation of two traceless `2 × 2` gates
   `L_A, L_B` and four centred preparations `±p₀, ±p₁`:
   - three readout vertices `Q₁, Q₂, Q₃ ∈ [−1, 1]²`,
   - two nonnegative row-stochastic `3 × 3` path gates `T(c_A), T(c_B)` (`0 ≤ c_A, c_B ≤ 1`)
     satisfying `T(c_g) Q = Q L_g` on every vertex,
   - four nonnegative barycentric preparation rows summing to `1` and reproducing `±p₀, ±p₁` on
     `Q₁, Q₂, Q₃`.
3. `native_realisation_of_capacity_le_one`: **C90 sufficiency in Lean.** Whenever `L_A = L₀ + s_A D`
   and `L_B = L₀ + s_B D` lie on a saturated eigenrow pencil (`w L₀ = −w/2`, `v L₀ = v/2`,
   `w D = σ v`, `v D = σ w`) with `q(L_A) = 1/4 + (s_A σ)² ≤ 1`, `q(L_B) = 1/4 + (s_B σ)² ≤ 1`,
   dual facet normals `n₁, n₂, n₃`, vertex coordinate bound `A* > 0`, preparation facet bound
   `B* ≥ 0`, and **`capacity A* B* ≤ 1`**, scaling `T*` by `r = 1 / A*` yields a full
   `NativeRealisation`.
4. `traceless_q_eq_sq` and `traceless_pencil_invariant`: identifies `TriangleCapacity.TL Rat` with
   `Forms.Traceless` (`q L = (toTraceless L).sq`) and connects `PencilInvariant.inv` on traceless
   pairs to `4 det G / q(L_B − L_A)` (`SaturationFace`), `CommonFace.Coord.nrm`, `PathTrace`, and
   `ContrastComposition.contrast`.
-/

namespace ObeliskV6.Forms.TriangleCapacityRealisation

open ObeliskV6.Forms.TriangleCapacity

/-! ## 1. Join to `Forms.Traceless`, `PencilInvariant`, `PathTrace`, `CommonFace`, `ContrastComposition` -/

/-- Identification of `TriangleCapacity.TL Rat` with `Forms.Traceless.Traceless`. -/
def toTraceless (L : TL Rat) : ObeliskV6.Forms.Traceless.Traceless := ⟨L.a, L.b, L.c⟩

theorem traceless_q_eq_sq (L : TL Rat) : q L = (toTraceless L).sq := rfl

/-- Conversion of `TL K` into `PencilInvariant.M K`. -/
def toPencilMat {K : Type} [Ring : Lean.Grind.Field K] (L : TL K) :
    ObeliskV6.Forms.PencilInvariant.M K :=
  ⟨L.a, L.b, L.c, -L.a⟩

/-- On traceless `2 × 2` gates with `q(L_B − L_A) ≠ 0`, `PencilInvariant.inv` equals the
`SaturationFace` / `TriangleCapacity` ratio `(4 q(A) q(B) − p₂(A, B)²) / q(B − A)`. -/
theorem traceless_pencil_invariant {K : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0]
    (LA LB : TL K) :
    let D : TL K := ⟨LB.a - LA.a, LB.b - LA.b, LB.c - LA.c⟩
    ObeliskV6.Forms.PencilInvariant.det
        (ObeliskV6.Forms.PencilInvariant.sub (toPencilMat LB) (toPencilMat LA)) = -q D ∧
    ObeliskV6.Forms.PencilInvariant.tr
        (ObeliskV6.Forms.PencilInvariant.mul
          (ObeliskV6.Forms.PencilInvariant.comm (toPencilMat LA) (toPencilMat LB))
          (ObeliskV6.Forms.PencilInvariant.comm (toPencilMat LA) (toPencilMat LB))) =
      -2 * (4 * q LA * q LB - p2 LA LB * p2 LA LB) := by
  intro D
  obtain ⟨a1, b1, c1⟩ := LA
  obtain ⟨a2, b2, c2⟩ := LB
  simp only [D, toPencilMat, q, p2, ObeliskV6.Forms.PencilInvariant.det,
    ObeliskV6.Forms.PencilInvariant.sub, ObeliskV6.Forms.PencilInvariant.tr,
    ObeliskV6.Forms.PencilInvariant.mul, ObeliskV6.Forms.PencilInvariant.comm]
  constructor <;> grind

/-- `CommonFace.Coord` face coordinates `(n, t, z)` satisfy `SaturationFace.q ⟨n, t, z⟩ = q(L°)`
for any traceless `L = [[a, b], [c, −a]]`. -/
theorem commonFace_q_eq_saturationFace {K : Type}
    [Lean.Grind.Field K] [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K]
    [Lean.Grind.OrderedRing K] [Lean.Grind.IsCharP K 0] (a b c : K) :
    let L4 : K × K × K × K := (a, b, c, -a)
    let C : ObeliskV6.Forms.SaturationFace.Comp K :=
      ⟨ObeliskV6.Forms.CommonFace.Coord.nrm L4,
       ObeliskV6.Forms.CommonFace.Coord.tan L4,
       ObeliskV6.Forms.CommonFace.Coord.skw L4⟩
    ObeliskV6.Forms.SaturationFace.q C = q (⟨a, b, c⟩ : TL K) := by
  intro L4 C
  simp only [L4, C, ObeliskV6.Forms.CommonFace.Coord.nrm, ObeliskV6.Forms.CommonFace.Coord.tan,
    ObeliskV6.Forms.CommonFace.Coord.skw, ObeliskV6.Forms.SaturationFace.q, q]
  have h2 : (2 : K) ≠ 0 := by
    intro h; have := Lean.Grind.IsCharP.ofNat_eq_zero_iff (α := K) 0 2; simp at this; exact this h
  grind

/-- Two-step contrast closure on a `PathTrace.gate` pair (`ContrastComposition.composition`). -/
theorem pathGate_contrast_closure {K : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0]
    (F Q : ObeliskV6.Forms.ContrastComposition.N3 K)
    (a b c d e f : K)
    (hF : ObeliskV6.Forms.ContrastComposition.ZeroRows F) :
    let U := ObeliskV6.Forms.PathTrace.gate a b c (1 : K)
    let V := ObeliskV6.Forms.PathTrace.gate d e f (1 : K)
    let C0 := ObeliskV6.Forms.ContrastComposition.contrast0 F Q
    let CU := ObeliskV6.Forms.ContrastComposition.contrast F U Q
    let CV := ObeliskV6.Forms.ContrastComposition.contrast F V Q
    let CUV := ObeliskV6.Forms.ContrastComposition.contrast F
      (ObeliskV6.Forms.ContrastComposition.mul3 U V) Q
    ObeliskV6.Forms.PencilInvariant.smul (ObeliskV6.Forms.PencilInvariant.det C0) CUV =
      ObeliskV6.Forms.PencilInvariant.mul
        (ObeliskV6.Forms.PencilInvariant.mul CU (ObeliskV6.Forms.PencilInvariant.adj C0)) CV := by
  intro U V C0 CU CV CUV
  have hU : ObeliskV6.Forms.ContrastComposition.RowSum U 1 := by
    intro j
    by_cases h0 : j = 0
    · subst h0; simp [U, ObeliskV6.Forms.PathTrace.gate]; grind
    · by_cases h1 : j = 1
      · subst h1; simp [U, ObeliskV6.Forms.PathTrace.gate]; grind
      · simp [U, ObeliskV6.Forms.PathTrace.gate, h0, h1]; grind
  have hV : ObeliskV6.Forms.ContrastComposition.RowSum V 1 := by
    intro j
    by_cases h0 : j = 0
    · subst h0; simp [V, ObeliskV6.Forms.PathTrace.gate]; grind
    · by_cases h1 : j = 1
      · subst h1; simp [V, ObeliskV6.Forms.PathTrace.gate]; grind
      · simp [V, ObeliskV6.Forms.PathTrace.gate, h0, h1]; grind
  exact ObeliskV6.Forms.ContrastComposition.composition F U V Q 1 1 hF hU hV

/-! ## 2. Explicit triangle capacity `Ξ = A* · B*` and native three-state realisation (`C90`) -/

section Ordered
variable {K : Type} [Lean.Grind.Field K] [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K]
  [Lean.Grind.OrderedRing K] [Lean.Grind.IsCharP K 0]

/-- **Triangle capacity invariant** `Ξ = A* · B*`. -/
def capacity (Astar Bstar : K) : K := Astar * Bstar

omit [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K]
  [Lean.Grind.IsCharP K 0] in
theorem capacity_scale_invariant (μ Astar Bstar : K) (hμ : μ ≠ 0) :
    capacity (μ * Astar) (Bstar / μ) = capacity Astar Bstar := by
  simp only [capacity]; grind

omit [Lean.Grind.IsCharP K 0] in
theorem sheared_capacity_gt_one (ρ : K) (hρ : 0 < ρ) (h3 : ρ * ρ = 3) :
    1 < capacity (1 / 4 + ρ / 2) 1 := by
  have h := (sheared_capacity ρ hρ h3).1
  simp only [capacity]
  grind

/-- Path transition table `T(c)` with rows `(1 − c, 0, c)`, `(0, c, 1 − c)`, `(c, 1 − c, 0)`. -/
def pathTable (c : K) (i j : Nat) : K :=
  if i = 0 then (if j = 0 then 1 - c else if j = 2 then c else 0)
  else if i = 1 then (if j = 1 then c else if j = 2 then 1 - c else 0)
  else (if j = 0 then c else if j = 1 then 1 - c else 0)

omit [Lean.Grind.IsCharP K 0] in
theorem pathTable_stochastic (c : K) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    (∀ i j, i < 3 → j < 3 → 0 ≤ pathTable c i j) ∧
      (∀ i, i < 3 → pathTable c i 0 + pathTable c i 1 + pathTable c i 2 = 1) := by
  refine ⟨fun i j hi hj => ?_, fun i hi => ?_⟩
  · match i, j with
    | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 =>
      simp only [pathTable]; grind
  · match i with
    | 0 | 1 | 2 => simp only [pathTable]; grind

/-- A native three-state positive realisation of two traceless `2 × 2` gates `L_A, L_B` and two
centred preparation pairs `±p₀, ±p₁` (`4` preparations total):
readout vertices `q₁, q₂, q₃ ∈ [−1, 1]²`, stochastic path parameters `c_A, c_B ∈ [0, 1]` whose
tables `pathTable c_A, pathTable c_B` act on `(q₁, q₂, q₃)` as `L_A, L_B`, and nonnegative
barycentric preparation rows `(λ₁, λ₂, λ₃)` summing to `1` for every preparation `±p₀, ±p₁`. -/
structure NativeRealisation (LA LB : TL K) (p0 p1 : K × K) where
  q1 : K × K
  q2 : K × K
  q3 : K × K
  cA : K
  cB : K
  q1_in_box : -1 ≤ q1.1 ∧ q1.1 ≤ 1 ∧ -1 ≤ q1.2 ∧ q1.2 ≤ 1
  q2_in_box : -1 ≤ q2.1 ∧ q2.1 ≤ 1 ∧ -1 ≤ q2.2 ∧ q2.2 ≤ 1
  q3_in_box : -1 ≤ q3.1 ∧ q3.1 ≤ 1 ∧ -1 ≤ q3.2 ∧ q3.2 ≤ 1
  cA_prob : 0 ≤ cA ∧ cA ≤ 1
  cB_prob : 0 ≤ cB ∧ cB ≤ 1
  actA_1 : act q1.1 q1.2 LA = ((1 - cA) * q1.1 + cA * q3.1, (1 - cA) * q1.2 + cA * q3.2)
  actA_2 : act q2.1 q2.2 LA = (cA * q2.1 + (1 - cA) * q3.1, cA * q2.2 + (1 - cA) * q3.2)
  actA_3 : act q3.1 q3.2 LA = (cA * q1.1 + (1 - cA) * q2.1, cA * q1.2 + (1 - cA) * q2.2)
  actB_1 : act q1.1 q1.2 LB = ((1 - cB) * q1.1 + cB * q3.1, (1 - cB) * q1.2 + cB * q3.2)
  actB_2 : act q2.1 q2.2 LB = (cB * q2.1 + (1 - cB) * q3.1, cB * q2.2 + (1 - cB) * q3.2)
  actB_3 : act q3.1 q3.2 LB = (cB * q1.1 + (1 - cB) * q2.1, cB * q1.2 + (1 - cB) * q2.2)
  prep_holds : ∀ x : K × K,
    (x = p0 ∨ x = (-p0.1, -p0.2) ∨ x = p1 ∨ x = (-p1.1, -p1.2)) →
      ∃ l1 l2 l3 : K, 0 ≤ l1 ∧ 0 ≤ l2 ∧ 0 ≤ l3 ∧ l1 + l2 + l3 = 1 ∧
        l1 * q1.1 + l2 * q2.1 + l3 * q3.1 = x.1 ∧
        l1 * q1.2 + l2 * q2.2 + l3 * q3.2 = x.2

private theorem c_in_unit_of_sq_le {k ρ : K} (_hρ0 : 0 < ρ) (hρ3 : ρ * ρ = 3)
    (hk : 1 / 4 + k * k ≤ 1) :
    0 ≤ 1 / 2 + k * ρ / 3 ∧ 1 / 2 + k * ρ / 3 ≤ 1 := by
  have hk2 : (k * ρ) * (k * ρ) ≤ 9 / 4 := by
    have h4 : k * k ≤ 3 / 4 := by grind
    have hmul := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right h4 (show (0 : K) ≤ 3 by grind)
    have heq : (k * ρ) * (k * ρ) = (k * k) * 3 := by grind
    grind
  have hlo : -(3 / 2) ≤ k * ρ := Classical.byContradiction fun hn => by
    have ha : 0 < -(3 / 2) - k * ρ := by grind
    have hb : 0 < 3 / 2 - k * ρ := by grind
    have hp := Lean.Grind.OrderedRing.mul_pos ha hb
    have hexp : (-(3 / 2) - k * ρ) * (3 / 2 - k * ρ) = (k * ρ) * (k * ρ) - 9 / 4 := by grind
    grind
  have hhi : k * ρ ≤ 3 / 2 := Classical.byContradiction fun hn => by
    have ha : 0 < k * ρ - 3 / 2 := by grind
    have hb : 0 < k * ρ + 3 / 2 := by grind
    have hp := Lean.Grind.OrderedRing.mul_pos ha hb
    have hexp : (k * ρ - 3 / 2) * (k * ρ + 3 / 2) = (k * ρ) * (k * ρ) - 9 / 4 := by grind
    grind
  exact ⟨by grind, by grind⟩

/-- **C90 Sufficiency Theorem (`q(L_A), q(L_B) ≤ 1` and `Ξ = A* B* ≤ 1` give a native three-state
realisation):** scaling the intrinsic triangle `T* = vtx ρ w₁ w₂ v₁ v₂` by `r = 1 / A*` places all
three readout vertices in `[−1, 1]²`, keeps both path gates `T(c_A)` and `T(c_B)` stochastic on
`[0, 1]` intertwining `L_A` and `L_B`, and encloses all four centred preparations `±p₀, ±p₁` with
nonnegative barycentric mixtures. -/
theorem native_realisation_of_capacity_le_one
    (L0 D : TL K) (sA sB σ ρ w1 w2 v1 v2 : K)
    (n1 n2 n3 p0 p1 : K × K) (Astar Bstar : K)
    (hρ0 : 0 < ρ) (hρ3 : ρ * ρ = 3)
    (hw : act w1 w2 L0 = (-(w1 / 2), -(w2 / 2)))
    (hv : act v1 v2 L0 = (v1 / 2, v2 / 2))
    (hwD : act w1 w2 D = (σ * v1, σ * v2))
    (hvD : act v1 v2 D = (σ * w1, σ * w2))
    (hqA : 1 / 4 + (sA * σ) * (sA * σ) ≤ 1)
    (hqB : 1 / 4 + (sB * σ) * (sB * σ) ≤ 1)
    (hd : ∀ i j : Nat, i < 3 → j < 3 →
      let V := vtx ρ w1 w2 v1 v2
      let Q := [V 1, V 2, V 3]; let N := [n1, n2, n3]
      (Q.getD j (0, 0)).1 * (N.getD i (0, 0)).1 + (Q.getD j (0, 0)).2 * (N.getD i (0, 0)).2 =
        if i = j then -2 else 1)
    (hspan0 : ∃ α0 β0 : K, p0 =
      (α0 * (vtx ρ w1 w2 v1 v2 1).1 + β0 * (vtx ρ w1 w2 v1 v2 2).1,
       α0 * (vtx ρ w1 w2 v1 v2 1).2 + β0 * (vtx ρ w1 w2 v1 v2 2).2))
    (hspan1 : ∃ α1 β1 : K, p1 =
      (α1 * (vtx ρ w1 w2 v1 v2 1).1 + β1 * (vtx ρ w1 w2 v1 v2 2).1,
       α1 * (vtx ρ w1 w2 v1 v2 1).2 + β1 * (vtx ρ w1 w2 v1 v2 2).2))
    (hApos : 0 < Astar)
    (_hBnn : 0 ≤ Bstar)
    (hVbox : ∀ i : Nat, i ∈ ([1, 2, 3] : List Nat) →
      -Astar ≤ (vtx ρ w1 w2 v1 v2 i).1 ∧ (vtx ρ w1 w2 v1 v2 i).1 ≤ Astar ∧
      -Astar ≤ (vtx ρ w1 w2 v1 v2 i).2 ∧ (vtx ρ w1 w2 v1 v2 i).2 ≤ Astar)
    (hPfacet : ∀ p ∈ ([p0, p1] : List (K × K)), ∀ n ∈ ([n1, n2, n3] : List (K × K)),
      -Bstar ≤ p.1 * n.1 + p.2 * n.2 ∧ p.1 * n.1 + p.2 * n.2 ≤ Bstar)
    (hcap : capacity Astar Bstar ≤ 1) :
    Nonempty (NativeRealisation (addS L0 D sA) (addS L0 D sB) p0 p1) := by
  let r : K := 1 / Astar
  have hrpos : 0 < r := by
    refine Classical.byContradiction fun hn => ?_
    have hrle : r ≤ 0 := by grind
    have := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right hrle (show 0 ≤ Astar by grind)
    have hAne : Astar ≠ 0 := by grind
    have h1 : r * Astar = 1 := by simp only [r]; grind
    grind
  have hrne : r ≠ 0 := by grind
  have hAne : Astar ≠ 0 := by grind
  have hrA : r * Astar = 1 := by simp only [r]; grind
  let V := vtx ρ w1 w2 v1 v2
  let q1 : K × K := (r * (V 1).1, r * (V 1).2)
  let q2 : K × K := (r * (V 2).1, r * (V 2).2)
  let q3 : K × K := (r * (V 3).1, r * (V 3).2)
  have hbox : ∀ i ∈ ([1, 2, 3] : List Nat),
      -1 ≤ r * (V i).1 ∧ r * (V i).1 ≤ 1 ∧ -1 ≤ r * (V i).2 ∧ r * (V i).2 ≤ 1 := by
    intro i hi
    obtain ⟨b1, b2, b3, b4⟩ := hVbox i hi
    have hr0 : 0 ≤ r := by grind
    have m1 := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left b1 hr0
    have m2 := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left b2 hr0
    have m3 := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left b3 hr0
    have m4 := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left b4 hr0
    exact ⟨by grind, by grind, by grind, by grind⟩
  have vA := vertex_action L0 D sA σ ρ w1 w2 v1 v2 hρ3 hw hv hwD hvD
  have vB := vertex_action L0 D sB σ ρ w1 w2 v1 v2 hρ3 hw hv hwD hvD
  have hscale_act : ∀ (L : TL K) (x y a b : K),
      act x y L = (a, b) → act (r * x) (r * y) L = (r * a, r * b) := by
    intro L x y a b hxy
    simp only [act, Prod.mk.injEq] at hxy ⊢
    obtain ⟨e1, e2⟩ := hxy
    exact ⟨by grind, by grind⟩
  refine ⟨{
    q1 := q1
    q2 := q2
    q3 := q3
    cA := 1 / 2 + sA * σ * ρ / 3
    cB := 1 / 2 + sB * σ * ρ / 3
    q1_in_box := hbox 1 (by decide)
    q2_in_box := hbox 2 (by decide)
    q3_in_box := hbox 3 (by decide)
    cA_prob := by
      have := c_in_unit_of_sq_le hρ0 hρ3 hqA
      exact ⟨by grind, by grind⟩
    cB_prob := by
      have := c_in_unit_of_sq_le hρ0 hρ3 hqB
      exact ⟨by grind, by grind⟩
    actA_1 := by
      have h := hscale_act _ _ _ _ _ vA.1
      dsimp only [q1, q3]
      rw [h, Prod.mk.injEq]
      exact ⟨by grind, by grind⟩
    actA_2 := by
      have h := hscale_act _ _ _ _ _ vA.2.1
      dsimp only [q2, q3]
      rw [h, Prod.mk.injEq]
      exact ⟨by grind, by grind⟩
    actA_3 := by
      have h := hscale_act _ _ _ _ _ vA.2.2
      dsimp only [q1, q2, q3]
      rw [h, Prod.mk.injEq]
      exact ⟨by grind, by grind⟩
    actB_1 := by
      have h := hscale_act _ _ _ _ _ vB.1
      dsimp only [q1, q3]
      rw [h, Prod.mk.injEq]
      exact ⟨by grind, by grind⟩
    actB_2 := by
      have h := hscale_act _ _ _ _ _ vB.2.1
      dsimp only [q2, q3]
      rw [h, Prod.mk.injEq]
      exact ⟨by grind, by grind⟩
    actB_3 := by
      have h := hscale_act _ _ _ _ _ vB.2.2
      dsimp only [q1, q2, q3]
      rw [h, Prod.mk.injEq]
      exact ⟨by grind, by grind⟩
    prep_holds := fun x hx => by
      let m1 : K × K := (n1.1 / r, n1.2 / r)
      let m2 : K × K := (n2.1 / r, n2.2 / r)
      let m3 : K × K := (n3.1 / r, n3.2 / r)
      have hsumQ : q1.1 + q2.1 + q3.1 = 0 ∧ q1.2 + q2.2 + q3.2 = 0 := by
        simp only [q1, q2, q3, V, vtx]; simp; constructor <;> grind
      have hdQ : ∀ i j : Nat, i < 3 → j < 3 →
          let Q := [q1, q2, q3]; let N := [m1, m2, m3]
          (Q.getD j (0, 0)).1 * (N.getD i (0, 0)).1 + (Q.getD j (0, 0)).2 * (N.getD i (0, 0)).2 =
            if i = j then -2 else 1 := by
        intro i j hi hj
        have hij := hd i j hi hj
        match i, j with
        | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 =>
          simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
            q1, q2, q3, m1, m2, m3, V] at hij ⊢
          grind
      have hB_le_r : Bstar ≤ r := by
        simp only [capacity] at hcap
        have hm := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left hcap (show 0 ≤ r by grind)
        grind
      have hdot_le_one : ∀ n ∈ ([n1, n2, n3] : List (K × K)),
          x.1 * (n.1 / r) + x.2 * (n.2 / r) ≤ 1 := by
        intro n hn
        have hx_le : x.1 * n.1 + x.2 * n.2 ≤ Bstar := by
          rcases hx with hxeq | hxeq | hxeq | hxeq
          · rw [hxeq]; exact (hPfacet p0 (by simp) n hn).2
          · rw [hxeq]; have h0 := (hPfacet p0 (by simp) n hn).1; grind
          · rw [hxeq]; exact (hPfacet p1 (by simp) n hn).2
          · rw [hxeq]; have h1 := (hPfacet p1 (by simp) n hn).1; grind
        have hstep : x.1 * n.1 + x.2 * n.2 ≤ r := by grind
        have hrinv : 0 ≤ 1 / r := by
          refine Classical.byContradiction fun hn => ?_
          have hle : 1 / r ≤ 0 := by grind
          have := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left hle (show 0 ≤ r by grind)
          have : r * (1 / r) = 1 := by grind
          grind
        have hm := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right hstep hrinv
        grind
      have hspan_x : ∃ α β : K, x = (α * q1.1 + β * q2.1, α * q1.2 + β * q2.2) := by
        obtain ⟨α0, β0, hp0⟩ := hspan0
        obtain ⟨α1, β1, hp1⟩ := hspan1
        rcases hx with hxeq | hxeq | hxeq | hxeq
        · refine ⟨α0 / r, β0 / r, ?_⟩; rw [hxeq, hp0]; simp only [q1, q2, V, Prod.mk.injEq]; constructor <;> grind
        · refine ⟨-(α0 / r), -(β0 / r), ?_⟩; rw [hxeq, hp0]; simp only [q1, q2, V, Prod.mk.injEq]; constructor <;> grind
        · refine ⟨α1 / r, β1 / r, ?_⟩; rw [hxeq, hp1]; simp only [q1, q2, V, Prod.mk.injEq]; constructor <;> grind
        · refine ⟨-(α1 / r), -(β1 / r), ?_⟩; rw [hxeq, hp1]; simp only [q1, q2, V, Prod.mk.injEq]; constructor <;> grind
      obtain ⟨α, β, hx_eq⟩ := hspan_x
      have hbary := barycentric q1 q2 q3 m1 m2 m3 α β hsumQ hdQ
      dsimp only at hbary
      have hx1 : x.1 = α * q1.1 + β * q2.1 := congrArg Prod.fst hx_eq
      have hx2 : x.2 = α * q1.2 + β * q2.2 := congrArg Prod.snd hx_eq
      rw [← hx1, ← hx2] at hbary
      have h3pos : (0 : K) < 1 / 3 := by
        refine Classical.byContradiction fun hn => ?_
        have hle : (1 : K) / 3 ≤ 0 := by grind
        have := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left hle (show (0 : K) ≤ 3 by grind)
        have h3ne : (3 : K) ≠ 0 := by
          intro h; have := Lean.Grind.IsCharP.ofNat_eq_zero_iff (α := K) 0 3; simp at this; exact this h
        grind
      have l1_nn : 0 ≤ (1 - (x.1 * m1.1 + x.2 * m1.2)) / 3 := by
        have := hdot_le_one n1 (by simp)
        have := Lean.Grind.OrderedRing.mul_nonneg (show 0 ≤ 1 - (x.1 * m1.1 + x.2 * m1.2) by
          simp only [m1]; grind) (show (0 : K) ≤ 1 / 3 by grind)
        grind
      have l2_nn : 0 ≤ (1 - (x.1 * m2.1 + x.2 * m2.2)) / 3 := by
        have := hdot_le_one n2 (by simp)
        have := Lean.Grind.OrderedRing.mul_nonneg (show 0 ≤ 1 - (x.1 * m2.1 + x.2 * m2.2) by
          simp only [m2]; grind) (show (0 : K) ≤ 1 / 3 by grind)
        grind
      have l3_nn : 0 ≤ (1 - (x.1 * m3.1 + x.2 * m3.2)) / 3 := by
        have := hdot_le_one n3 (by simp)
        have := Lean.Grind.OrderedRing.mul_nonneg (show 0 ≤ 1 - (x.1 * m3.1 + x.2 * m3.2) by
          simp only [m3]; grind) (show (0 : K) ≤ 1 / 3 by grind)
        grind
      exact ⟨_, _, _, l1_nn, l2_nn, l3_nn, hbary.1, hbary.2.1, hbary.2.2⟩
  }⟩

end Ordered

end ObeliskV6.Forms.TriangleCapacityRealisation
