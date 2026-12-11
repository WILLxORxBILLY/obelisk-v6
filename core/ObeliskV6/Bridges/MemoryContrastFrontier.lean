import Obelisk.Primitives
import ObeliskV6.Bridges.HubThreshold

/-!
# Join: the memory-contrast frontier — golden-ratio obstruction at `a = 1` and `λ = 2/3` triangle

Lean core only (over `ℚ`). Resolves the contrast band `1/2 < λ ≤ 2/3` between the `λ ≤ 1/2`
damping sufficiency theorem (`Analysis.Memory.CommonMemorySuff`) and the static `λ ≤ 2/3` diamond
bound (`Analysis.Memory.TriangleDiamond`):

1. **Golden-ratio obstruction for `S₀`-invariant readout triangles (`reflection_triangle_golden_bound`):**
   At `a = 1`, the reflection gate `S₀(x, z) = (x, −z)` is an involution, so any 3-state classical
   readout triangle `conv{A, B, C} ⊆ [−1, 1]²` invariant under `S₀` must fix one vertex on the axis
   `z = 0` and swap the other two as `(v, w), (v, −w)`. Containing the contrast-`λ` diamond
   `{(±λ, 0), (0, ±λ)}` (`λ > 0`) forces `λ² + λ ≤ 1` (i.e. `λ ≤ (√5 − 1)/2`).
2. **Refutation of extending the damping iff to `λ = 2/3` (`refute_damping_iff_at_two_thirds`):**
   At `(a, b, λ) = (1, 1/2, 2/3)`, both the damping inequality `a⁻² + b⁻² = 5 ≥ 4` and the static
   diamond threshold `λ ≤ 2/3` hold, yet `(2/3)² + 2/3 = 10/9 > 1`, so no `S₀`-invariant triangle
   in `[−1, 1]²` contains the diamond.
3. **Explicit sufficient region at `λ = 2/3` (`sufficient_two_thirds_region`):**
   The triangle `T = conv{(−1, −1), (1, −1/3), (−1/3, 1)} ⊆ [−1, 1]²` contains the full
   contrast-`2/3` diamond (`diamond_in_T`) and is invariant under `a S₀` for every `0 ≤ a ≤ 1/2`
   and under `b S₁` for every `0 ≤ b ≤ 1`, with explicit nonnegative barycentric stochastic matrices
   (`T_invariant_aS0`, `T_invariant_bS1`).

Together, the obstruction at `(1, 1/2, 2/3)` and the explicit witness at `(1/2, 1, 2/3)` prove that
three-state memory capacity in the band `1/2 < λ ≤ 2/3` depends on gate orientation, not only on
the symmetric damping sum `a⁻² + b⁻²`.
-/

namespace ObeliskV6.Bridges.MemoryContrastFrontier

/-- A point `(x, z)` in the readout plane. -/
abbrev Pt2 := Rat × Rat

/-- Membership in the effect square `[−1, 1]²`. -/
def inSquare (p : Pt2) : Prop :=
  -1 ≤ p.1 ∧ p.1 ≤ 1 ∧ -1 ≤ p.2 ∧ p.2 ≤ 1

/-- Membership in the convex hull `conv{A, B, C}` with rational barycentric weights. -/
def inTri (A B C p : Pt2) : Prop :=
  ∃ w1 w2 w3 : Rat, 0 ≤ w1 ∧ 0 ≤ w2 ∧ 0 ≤ w3 ∧ w1 + w2 + w3 = 1 ∧
    p.1 = w1 * A.1 + w2 * B.1 + w3 * C.1 ∧
    p.2 = w1 * A.2 + w2 * B.2 + w3 * C.2

/-- Containment of the four contrast-`λ` preparation points `(±λ, 0), (0, ±λ)`. -/
def containsDiamond (lam : Rat) (A B C : Pt2) : Prop :=
  inTri A B C (lam, 0) ∧ inTri A B C (-lam, 0) ∧
  inTri A B C (0, lam) ∧ inTri A B C (0, -lam)

/-- The first reflection gate `S₀(x, z) = (x, −z)` with damping `a`. -/
def gateS0 (a : Rat) (p : Pt2) : Pt2 := (a * p.1, -(a * p.2))

/-- The second reflection gate `S₁(x, z) = (z, x)` with damping `b`. -/
def gateS1 (b : Rat) (p : Pt2) : Pt2 := (b * p.2, b * p.1)

/-! ## 1. Golden-ratio obstruction `λ² + λ ≤ 1` for `S₀`-invariant triangles -/

/-- **Core inequality (`u ≥ λ, v ≤ −λ` case):** if `A = (u, 0)`, `B = (v, w)`, `C = (v, −w)` lie in
`[−1, 1]²` and contain the contrast-`λ` diamond (`0 < λ`), then `λ² + λ ≤ 1`. -/
theorem golden_bound_axis_pair (u v w lam : Rat)
    (hu : -1 ≤ u ∧ u ≤ 1) (hv : -1 ≤ v ∧ v ≤ 1) (hw : -1 ≤ w ∧ w ≤ 1)
    (hlam : 0 < lam)
    (hD : containsDiamond lam (u, 0) (v, w) (v, -w)) :
    lam * lam + lam ≤ 1 := by
  rcases hD with ⟨hR, hL, hU, _⟩
  rcases hR with ⟨r1, r2, r3, hr1, hr2, hr3, hrsum, hrx, _⟩
  rcases hL with ⟨l1, l2, l3, hl1, hl2, hl3, hlsum, hlx, _⟩
  rcases hU with ⟨u1, u2, u3, hu1, hu2, hu3, husum, hux, huz⟩
  -- Since `u, v ∈ [-1, 1]` and convex combinations hit both `lam` and `-lam`, either
  -- `u ≥ lam ∧ v ≤ -lam` or `u ≤ -lam ∧ v ≥ lam`.
  have h1 : lam ≤ 1 := by
    have : r1 * u + r2 * v + r3 * v ≤ r1 * 1 + r2 * 1 + r3 * 1 := by
      have ha : r1 * u ≤ r1 * 1 := by
        have := Rat.mul_nonneg hr1 (show (0 : Rat) ≤ 1 - u by grind); grind
      have hb : r2 * v ≤ r2 * 1 := by
        have := Rat.mul_nonneg hr2 (show (0 : Rat) ≤ 1 - v by grind); grind
      have hc : r3 * v ≤ r3 * 1 := by
        have := Rat.mul_nonneg hr3 (show (0 : Rat) ≤ 1 - v by grind); grind
      grind
    grind
  -- Bound `lam = (u2 - u3) * w ≤ 1 - u1`:
  have hlam_le : lam ≤ 1 - u1 := by
    have hdiff_le : u2 - u3 ≤ 1 - u1 := by grind
    have hdiff_ge : -(1 - u1) ≤ u2 - u3 := by grind
    by_cases hw0 : 0 ≤ w
    · have h1' : (u2 - u3) * w ≤ (1 - u1) * w := by
        have := Rat.mul_nonneg (show (0 : Rat) ≤ (1 - u1) - (u2 - u3) by grind) hw0; grind
      have h2' : (1 - u1) * w ≤ (1 - u1) * 1 := by
        have := Rat.mul_nonneg (show (0 : Rat) ≤ 1 - u1 by grind) (show (0 : Rat) ≤ 1 - w by grind); grind
      grind
    · have hwn : 0 ≤ -w := by grind
      have h1' : (u3 - u2) * (-w) ≤ (1 - u1) * (-w) := by
        have := Rat.mul_nonneg (show (0 : Rat) ≤ (1 - u1) - (u3 - u2) by grind) hwn; grind
      have h2' : (1 - u1) * (-w) ≤ (1 - u1) * 1 := by
        have := Rat.mul_nonneg (show (0 : Rat) ≤ 1 - u1 by grind) (show (0 : Rat) ≤ 1 + w by grind); grind
      grind
  by_cases huv : v ≤ u
  · -- Then `v ≤ -lam` and `lam ≤ u`.
    have hv_le : v ≤ -lam := by
      have hpos := Rat.mul_nonneg hl1 (show (0 : Rat) ≤ u - v by grind)
      have hexp : l1 * u + l2 * v + l3 * v - v = l1 * (u - v) := by grind
      grind
    have hu_ge : lam ≤ u := by
      have hpos := Rat.mul_nonneg (show (0 : Rat) ≤ r2 + r3 by grind) (show (0 : Rat) ≤ u - v by grind)
      have hexp : u - (r1 * u + r2 * v + r3 * v) = (r2 + r3) * (u - v) := by grind
      grind
    -- From `hux`: `0 = u1 * u + (1 - u1) * v`, so `(1 - u1) * (u - v) = u`.
    have hbal : (1 - u1) * (u - v) = u := by grind
    have hmul : lam * (u - v) ≤ (1 - u1) * (u - v) := by
      have hpos := Rat.mul_nonneg (show (0 : Rat) ≤ (1 - u1) - lam by grind) (show (0 : Rat) ≤ u - v by grind)
      have hexp : (1 - u1) * (u - v) - lam * (u - v) = ((1 - u1) - lam) * (u - v) := by grind
      grind
    have hstep1 : lam * (-v) ≤ u * (1 - lam) := by grind
    have hstep2 : lam * lam ≤ lam * (-v) := by
      have hpos := Rat.mul_nonneg (show (0 : Rat) ≤ lam by grind) (show (0 : Rat) ≤ -v - lam by grind)
      have hexp : lam * (-v) - lam * lam = lam * (-v - lam) := by grind
      grind
    have hstep3 : u * (1 - lam) ≤ 1 * (1 - lam) := by
      have hpos := Rat.mul_nonneg (show (0 : Rat) ≤ 1 - u by grind) (show (0 : Rat) ≤ 1 - lam by grind)
      have hexp : 1 * (1 - lam) - u * (1 - lam) = (1 - u) * (1 - lam) := by grind
      grind
    grind
  · -- Symmetric case `u < v`: then `u ≤ -lam` and `lam ≤ v`.
    have hu_le : u ≤ -lam := by
      have hpos := Rat.mul_nonneg (show (0 : Rat) ≤ l2 + l3 by grind) (show (0 : Rat) ≤ v - u by grind)
      have hexp : l1 * u + l2 * v + l3 * v - u = (l2 + l3) * (v - u) := by grind
      grind
    have hv_ge : lam ≤ v := by
      have hpos := Rat.mul_nonneg hr1 (show (0 : Rat) ≤ v - u by grind)
      have hexp : v - (r1 * u + r2 * v + r3 * v) = r1 * (v - u) := by grind
      grind
    have hbal : (1 - u1) * (v - u) = -u := by grind
    have hmul : lam * (v - u) ≤ (1 - u1) * (v - u) := by
      have hpos := Rat.mul_nonneg (show (0 : Rat) ≤ (1 - u1) - lam by grind) (show (0 : Rat) ≤ v - u by grind)
      have hexp : (1 - u1) * (v - u) - lam * (v - u) = ((1 - u1) - lam) * (v - u) := by grind
      grind
    have hstep1 : lam * v ≤ (-u) * (1 - lam) := by grind
    have hstep2 : lam * lam ≤ lam * v := by
      have hpos := Rat.mul_nonneg (show (0 : Rat) ≤ lam by grind) (show (0 : Rat) ≤ v - lam by grind)
      have hexp : lam * v - lam * lam = lam * (v - lam) := by grind
      grind
    have hstep3 : (-u) * (1 - lam) ≤ 1 * (1 - lam) := by
      have hpos := Rat.mul_nonneg (show (0 : Rat) ≤ 1 + u by grind) (show (0 : Rat) ≤ 1 - lam by grind)
      have hexp : 1 * (1 - lam) - (-u) * (1 - lam) = (1 + u) * (1 - lam) := by grind
      grind
    grind

/-- **General `S₀`-invariant readout triangle obstruction:** if `{A, B, C} ⊆ [−1, 1]²` is preserved
as a set by the involution `S₀(x, z) = (x, −z)` (one vertex fixed on `z = 0`, the other two
swapped, or all three on `z = 0`) and contains the contrast-`λ` diamond (`0 < λ`), then
`λ² + λ ≤ 1`. -/
theorem reflection_triangle_golden_bound (A B C : Pt2) (lam : Rat)
    (hA : inSquare A) (hB : inSquare B) (hC : inSquare C) (hlam : 0 < lam)
    (hS0 : (gateS0 1 A = A ∧ gateS0 1 B = C) ∨
           (gateS0 1 B = B ∧ gateS0 1 A = C) ∨
           (gateS0 1 C = C ∧ gateS0 1 A = B) ∨
           (gateS0 1 A = A ∧ gateS0 1 B = B ∧ gateS0 1 C = C))
    (hD : containsDiamond lam A B C) :
    lam * lam + lam ≤ 1 := by
  have permBAC : ∀ p, inTri A B C p → inTri B A C p := by
    rintro p ⟨w1, w2, w3, h1, h2, h3, hs, hx, hz⟩
    exact ⟨w2, w1, w3, h2, h1, h3, by grind, by grind, by grind⟩
  have permCAB : ∀ p, inTri A B C p → inTri C A B p := by
    rintro p ⟨w1, w2, w3, h1, h2, h3, hs, hx, hz⟩
    exact ⟨w3, w1, w2, h3, h1, h2, by grind, by grind, by grind⟩
  rcases hS0 with ⟨hfa, hbc⟩ | ⟨hfb, hac⟩ | ⟨hfc, hab⟩ | ⟨hfa, hfb, hfc⟩
  · have ha2 : A.2 = 0 := by simp only [gateS0] at hfa; grind
    have hc1 : C.1 = B.1 := by simp only [gateS0] at hbc; grind
    have hc2 : C.2 = -B.2 := by simp only [gateS0] at hbc; grind
    have hD' : containsDiamond lam (A.1, 0) (B.1, B.2) (B.1, -B.2) := by
      rcases A with ⟨a1, a2⟩; rcases B with ⟨b1, b2⟩; rcases C with ⟨c1, c2⟩
      simp only at ha2 hc1 hc2; subst ha2; subst hc1; subst hc2; exact hD
    exact golden_bound_axis_pair A.1 B.1 B.2 lam ⟨hA.1, hA.2.1⟩ ⟨hB.1, hB.2.1⟩ ⟨hB.2.2.1, hB.2.2.2⟩ hlam hD'
  · have hb2 : B.2 = 0 := by simp only [gateS0] at hfb; grind
    have hc1 : C.1 = A.1 := by simp only [gateS0] at hac; grind
    have hc2 : C.2 = -A.2 := by simp only [gateS0] at hac; grind
    have hD0 : containsDiamond lam B A C :=
      ⟨permBAC _ hD.1, permBAC _ hD.2.1, permBAC _ hD.2.2.1, permBAC _ hD.2.2.2⟩
    have hD' : containsDiamond lam (B.1, 0) (A.1, A.2) (A.1, -A.2) := by
      rcases A with ⟨a1, a2⟩; rcases B with ⟨b1, b2⟩; rcases C with ⟨c1, c2⟩
      simp only at hb2 hc1 hc2; subst hb2; subst hc1; subst hc2; exact hD0
    exact golden_bound_axis_pair B.1 A.1 A.2 lam ⟨hB.1, hB.2.1⟩ ⟨hA.1, hA.2.1⟩ ⟨hA.2.2.1, hA.2.2.2⟩ hlam hD'
  · have hc2 : C.2 = 0 := by simp only [gateS0] at hfc; grind
    have hb1 : B.1 = A.1 := by simp only [gateS0] at hab; grind
    have hb2 : B.2 = -A.2 := by simp only [gateS0] at hab; grind
    have hD0 : containsDiamond lam C A B :=
      ⟨permCAB _ hD.1, permCAB _ hD.2.1, permCAB _ hD.2.2.1, permCAB _ hD.2.2.2⟩
    have hD' : containsDiamond lam (C.1, 0) (A.1, A.2) (A.1, -A.2) := by
      rcases A with ⟨a1, a2⟩; rcases B with ⟨b1, b2⟩; rcases C with ⟨c1, c2⟩
      simp only at hc2 hb1 hb2; subst hc2; subst hb1; subst hb2; exact hD0
    exact golden_bound_axis_pair C.1 A.1 A.2 lam ⟨hC.1, hC.2.1⟩ ⟨hA.1, hA.2.1⟩ ⟨hA.2.2.1, hA.2.2.2⟩ hlam hD'
  · -- All three vertices have `z = 0`, contradicting `(0, lam) ∈ conv{A, B, C}` for `lam > 0`.
    have ha2 : A.2 = 0 := by simp only [gateS0] at hfa; grind
    have hb2 : B.2 = 0 := by simp only [gateS0] at hfb; grind
    have hc2 : C.2 = 0 := by simp only [gateS0] at hfc; grind
    rcases hD.2.2.1 with ⟨w1, w2, w3, _, _, _, _, _, hz⟩
    rw [ha2, hb2, hc2] at hz
    grind

/-- **Explicit refutation at `(a, b, λ) = (1, 1/2, 2/3)`:** satisfies both `a⁻² + b⁻² ≥ 4` (`5 ≥ 4`)
and the static diamond threshold `λ ≤ 2/3`, yet no `S₀`-invariant readout triangle in `[−1, 1]²`
contains the contrast-`2/3` diamond (`(2/3)² + 2/3 = 10/9 > 1`). -/
theorem refute_damping_iff_at_two_thirds :
    let a : Rat := 1
    let b : Rat := 1 / 2
    let lam : Rat := 2 / 3
    (1 / (a * a) + 1 / (b * b) ≥ 4) ∧
    (lam ≤ 2 / 3) ∧
    ¬ ∃ A B C : Pt2, inSquare A ∧ inSquare B ∧ inSquare C ∧
        ((gateS0 1 A = A ∧ gateS0 1 B = C) ∨
         (gateS0 1 B = B ∧ gateS0 1 A = C) ∨
         (gateS0 1 C = C ∧ gateS0 1 A = B) ∨
         (gateS0 1 A = A ∧ gateS0 1 B = B ∧ gateS0 1 C = C)) ∧
        containsDiamond lam A B C := by
  refine ⟨by grind, by grind, ?_⟩
  rintro ⟨A, B, C, hA, hB, hC, hS0, hD⟩
  have h := reflection_triangle_golden_bound A B C (2 / 3) hA hB hC (by grind) hS0 hD
  grind

/-! ## 2. Explicit sufficient region at `λ = 2/3`, `0 ≤ a ≤ 1/2`, `0 ≤ b ≤ 1` -/

def T1 : Pt2 := (-1, -1)
def T2 : Pt2 := (1, -1 / 3)
def T3 : Pt2 := (-1 / 3, 1)

theorem T_in_square : inSquare T1 ∧ inSquare T2 ∧ inSquare T3 := by
  simp only [inSquare, T1, T2, T3]
  refine ⟨⟨by grind, by grind, by grind, by grind⟩,
          ⟨by grind, by grind, by grind, by grind⟩,
          ⟨by grind, by grind, by grind, by grind⟩⟩

/-- **The triangle `T = conv{(−1, −1), (1, −1/3), (−1/3, 1)}` contains the contrast-`2/3` diamond.** -/
theorem diamond_in_T : containsDiamond (2 / 3) T1 T2 T3 := by
  refine ⟨⟨0, 3 / 4, 1 / 4, by grind, by grind, by grind, by grind,
            by simp only [T1, T2, T3]; grind, by simp only [T1, T2, T3]; grind⟩,
          ⟨1 / 2, 0, 1 / 2, by grind, by grind, by grind, by grind,
            by simp only [T1, T2, T3]; grind, by simp only [T1, T2, T3]; grind⟩,
          ⟨0, 1 / 4, 3 / 4, by grind, by grind, by grind, by grind,
            by simp only [T1, T2, T3]; grind, by simp only [T1, T2, T3]; grind⟩,
          ⟨1 / 2, 1 / 2, 0, by grind, by grind, by grind, by grind,
            by simp only [T1, T2, T3]; grind, by simp only [T1, T2, T3]; grind⟩⟩

/-- **`T` is invariant under `a S₀` for every `0 ≤ a ≤ 1/2`** (with explicit nonnegative
barycentric stochastic rows). -/
theorem T_invariant_aS0 (a : Rat) (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 2) :
    inTri T1 T2 T3 (gateS0 a T1) ∧
    inTri T1 T2 T3 (gateS0 a T2) ∧
    inTri T1 T2 T3 (gateS0 a T3) := by
  refine ⟨?_, ?_, ?_⟩
  · -- `gateS0 a (-1, -1) = (-a, a)`
    refine ⟨1 / 4, (3 - 6 * a) / 8, (3 + 6 * a) / 8,
      by grind, by grind, by grind, by grind, ?_, ?_⟩
    · simp only [gateS0, T1, T2, T3]; grind
    · simp only [gateS0, T1, T2, T3]; grind
  · -- `gateS0 a (1, -1/3) = (a, a/3)`
    refine ⟨(1 - 2 * a) / 4, (3 + 4 * a) / 8, 3 / 8,
      by grind, by grind, by grind, by grind, ?_, ?_⟩
    · simp only [gateS0, T1, T2, T3]; grind
    · simp only [gateS0, T1, T2, T3]; grind
  · -- `gateS0 a (-1/3, 1) = (-a/3, -a)`
    refine ⟨(1 + 2 * a) / 4, 3 / 8, (3 - 4 * a) / 8,
      by grind, by grind, by grind, by grind, ?_, ?_⟩
    · simp only [gateS0, T1, T2, T3]; grind
    · simp only [gateS0, T1, T2, T3]; grind

/-- **`T` is invariant under `b S₁` for every `0 ≤ b ≤ 1`** (since `S₁` swaps `T2` and `T3`, fixes
`T1`, and `(0, 0) = (1/4) T1 + (3/8) T2 + (3/8) T3 ∈ T`). -/
theorem T_invariant_bS1 (b : Rat) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    inTri T1 T2 T3 (gateS1 b T1) ∧
    inTri T1 T2 T3 (gateS1 b T2) ∧
    inTri T1 T2 T3 (gateS1 b T3) := by
  refine ⟨?_, ?_, ?_⟩
  · -- `gateS1 b (-1, -1) = (-b, -b) = b * T1 + (1 - b) * (0, 0)`
    refine ⟨(1 + 3 * b) / 4, 3 * (1 - b) / 8, 3 * (1 - b) / 8,
      by grind, by grind, by grind, by grind, ?_, ?_⟩
    · simp only [gateS1, T1, T2, T3]; grind
    · simp only [gateS1, T1, T2, T3]; grind
  · -- `gateS1 b (1, -1/3) = (-b/3, b) = b * T3 + (1 - b) * (0, 0)`
    refine ⟨(1 - b) / 4, 3 * (1 - b) / 8, (3 + 5 * b) / 8,
      by grind, by grind, by grind, by grind, ?_, ?_⟩
    · simp only [gateS1, T1, T2, T3]; grind
    · simp only [gateS1, T1, T2, T3]; grind
  · -- `gateS1 b (-1/3, 1) = (b, -b/3) = b * T2 + (1 - b) * (0, 0)`
    refine ⟨(1 - b) / 4, (3 + 5 * b) / 8, 3 * (1 - b) / 8,
      by grind, by grind, by grind, by grind, ?_, ?_⟩
    · simp only [gateS1, T1, T2, T3]; grind
    · simp only [gateS1, T1, T2, T3]; grind

/-- **Orientation dependence at `λ = 2/3`:** `(a, b) = (1/2, 1)` admits an explicit 3-state model
at `λ = 2/3` (in `T`), whereas the swapped pair `(a, b) = (1, 1/2)` — with the identical damping sum
`a⁻² + b⁻² = 5` — has no `S₀`-invariant 3-state triangle in `[−1, 1]²`. -/
theorem sufficient_two_thirds_region :
    inSquare T1 ∧ inSquare T2 ∧ inSquare T3 ∧
    containsDiamond (2 / 3) T1 T2 T3 ∧
    (∀ a : Rat, 0 ≤ a → a ≤ 1 / 2 →
      inTri T1 T2 T3 (gateS0 a T1) ∧ inTri T1 T2 T3 (gateS0 a T2) ∧ inTri T1 T2 T3 (gateS0 a T3)) ∧
    (∀ b : Rat, 0 ≤ b → b ≤ 1 →
      inTri T1 T2 T3 (gateS1 b T1) ∧ inTri T1 T2 T3 (gateS1 b T2) ∧ inTri T1 T2 T3 (gateS1 b T3)) :=
  ⟨T_in_square.1, T_in_square.2.1, T_in_square.2.2, diamond_in_T,
   fun a h0 h1 => T_invariant_aS0 a h0 h1, fun b h0 h1 => T_invariant_bS1 b h0 h1⟩

end ObeliskV6.Bridges.MemoryContrastFrontier
