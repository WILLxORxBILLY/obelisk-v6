import Mathlib

/-! **Carried into v6** from obelisk-v3 `lean/Mathlib/ObeliskMathlib/ConeMirror.lean` (Lean 4.34, Mathlib v4.34.0). Namespaces `Obelisk` and `ObeliskMathlib` are renamed `ObeliskV3` and `ObeliskV3M`; imports point here. Proofs unchanged except where the newer Mathlib and Lean needed a local fix. v3 has its own geometry (`ObeliskV6.Analysis.V3.Canon`); nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels such as `R-026` are v3's. -/


/-!
# The radius-depth mirror, as a map of the half-plane

Nothing here is canon. This file restates the part of the old `Obelisk.ConeMirror` that is a
map of places, without the landing law, the cell lattice, or the flow. Those depended on
`CastGeometry`, `TheWall`, and `DriftDiffusion`, which are not in this repository.

**How a place is represented.** `Point` is a horizontal vector in `EuclideanSpace ℝ (Fin 2)`
and a height. Radius is `‖x‖`, depth below the top is `D = 1 − h`. Off the axis,

`mirrorPt (x, h) = ((D / ‖x‖) • x, 1 − ‖x‖)`.

That is the swap of radius and depth, keeping the horizontal direction. At height `1` and off
the axis the direction is lost: the mirror of the mirror is the apex, not the point.

**What is proved.** The swap of `(r, D)` is an involution of the unit square, exchanging the
two triangles and fixing the diagonal. Off the axis and below the top, `mirrorPt` is an
involution. In the `(r, h)` half-plane the same swap is the Euclidean reflection in the line
`r + h = 1`, and the slope-`k` corner map preserves distances exactly when `k = 1`.
-/

namespace ObeliskV3M.ConeMirror

noncomputable section

abbrev Point := EuclideanSpace ℝ (Fin 2) × ℝ

def cone : Set Point := {p | 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ ‖p.1‖ ≤ 1 - p.2}

def apexPt : Point := (0, 1)

def rd (p : Point) : ℝ × ℝ := (‖p.1‖, 1 - p.2)

def mirror (q : ℝ × ℝ) : ℝ × ℝ := Prod.swap q

def unitSq : Set (ℝ × ℝ) := Set.Icc 0 1 ×ˢ Set.Icc 0 1

def outsideRD : Set (ℝ × ℝ) := {q | q ∈ unitSq ∧ q.2 ≤ q.1}

def insideRD : Set (ℝ × ℝ) := {q | q ∈ unitSq ∧ q.1 ≤ q.2}

def surfaceRD : Set (ℝ × ℝ) := {q | q ∈ unitSq ∧ q.1 = q.2}

theorem mirror_involutive : Function.Involutive mirror := fun q => Prod.swap_swap q

theorem mirror_eq_self_iff (q : ℝ × ℝ) : mirror q = q ↔ q.1 = q.2 := by
  obtain ⟨a, b⟩ := q
  simp only [mirror, Prod.swap_prod_mk, Prod.mk.injEq]
  constructor
  · rintro ⟨h, -⟩
    exact h.symm
  · rintro rfl
    exact ⟨rfl, rfl⟩

theorem mirror_unitSq : mirror '' unitSq = unitSq := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨hr, hD⟩ := hp
    exact ⟨hD, hr⟩
  · intro hq
    exact ⟨mirror q, by simpa [mirror, unitSq, Set.mem_prod] using hq, mirror_involutive q⟩

theorem mirror_outside : mirror '' outsideRD = insideRD := by
  ext q
  constructor
  · rintro ⟨p, ⟨hp, hle⟩, rfl⟩
    exact ⟨by simpa [mirror, unitSq] using hp, by simpa [mirror] using hle⟩
  · intro ⟨hq, hle⟩
    refine ⟨mirror q, ⟨?_, ?_⟩, mirror_involutive q⟩
    · simpa [mirror, unitSq] using hq
    · simpa [mirror] using hle

theorem mirror_inside : mirror '' insideRD = outsideRD := by
  ext q
  constructor
  · rintro ⟨p, ⟨hp, hle⟩, rfl⟩
    exact ⟨by simpa [mirror, unitSq] using hp, by simpa [mirror] using hle⟩
  · intro ⟨hq, hle⟩
    refine ⟨mirror q, ⟨?_, ?_⟩, mirror_involutive q⟩
    · simpa [mirror, unitSq] using hq
    · simpa [mirror] using hle

theorem outside_union_inside : outsideRD ∪ insideRD = unitSq := by
  ext q
  simp only [outsideRD, insideRD, Set.mem_union]
  constructor
  · rintro (⟨hq, _⟩ | ⟨hq, _⟩)
    · exact hq
    · exact hq
  · intro hq
    rcases le_total q.2 q.1 with h | h
    · exact Or.inl ⟨hq, h⟩
    · exact Or.inr ⟨hq, h⟩

theorem outside_inter_inside : outsideRD ∩ insideRD = surfaceRD := by
  ext q
  simp only [outsideRD, insideRD, surfaceRD, Set.mem_inter_iff]
  constructor
  · rintro ⟨⟨hq, h1⟩, ⟨-, h2⟩⟩
    exact ⟨hq, le_antisymm h2 h1⟩
  · rintro ⟨hq, he⟩
    exact ⟨⟨hq, he.ge⟩, ⟨hq, he.le⟩⟩

def mirrorPt (p : Point) : Point :=
  (((1 - p.2) / ‖p.1‖) • p.1, 1 - ‖p.1‖)

theorem mirrorPt_snd (p : Point) : (mirrorPt p).2 = 1 - ‖p.1‖ := rfl

theorem mirrorPt_mirrorPt {p : Point} (hr : 0 < ‖p.1‖) (hh : p.2 < 1) :
    mirrorPt (mirrorPt p) = p := by
  have hD : 0 < 1 - p.2 := by linarith
  have hn : ‖((1 - p.2) / ‖p.1‖) • p.1‖ = 1 - p.2 := by
    rw [norm_smul_of_nonneg (div_nonneg hD.le hr.le), div_mul_cancel₀ _ hr.ne']
  apply Prod.ext
  · have hfst : (mirrorPt (mirrorPt p)).1 =
        ((1 - (1 - ‖p.1‖)) / ‖((1 - p.2) / ‖p.1‖) • p.1‖) •
          (((1 - p.2) / ‖p.1‖) • p.1) := rfl
    rw [hfst, hn, sub_sub_cancel, smul_smul]
    have : ‖p.1‖ / (1 - p.2) * ((1 - p.2) / ‖p.1‖) = 1 := by field_simp
    rw [this, one_smul]
  · have hsnd : (mirrorPt (mirrorPt p)).2 = 1 - ‖((1 - p.2) / ‖p.1‖) • p.1‖ := rfl
    rw [hsnd, hn]
    ring

theorem mirrorPt_top {p : Point} (hr : 0 < ‖p.1‖) (hh : p.2 = 1) :
    mirrorPt p = (0, 1 - ‖p.1‖) ∧ mirrorPt (mirrorPt p) = apexPt ∧ mirrorPt (mirrorPt p) ≠ p := by
  have h1 : mirrorPt p = (0, 1 - ‖p.1‖) := by
    simp [mirrorPt, hh, zero_div, zero_smul]
  refine ⟨h1, ?_, ?_⟩
  · rw [h1]
    simp only [mirrorPt, norm_zero, apexPt, smul_zero, sub_zero]
  · rw [h1]
    intro he
    have hfst : (mirrorPt ((0 : EuclideanSpace ℝ (Fin 2)), 1 - ‖p.1‖)).1 = 0 := by
      simp only [mirrorPt, norm_zero, smul_zero]
    have : p.1 = 0 := by
      have hcong := congrArg Prod.fst he
      rw [hfst] at hcong
      exact hcong.symm
    exact hr.ne' (by simp [this])

def halfMirror (q : ℝ × ℝ) : ℝ × ℝ := (1 - q.2, 1 - q.1)

def sqd (a b : ℝ × ℝ) : ℝ := (a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2

theorem halfMirror_dist (a b : ℝ × ℝ) : sqd (halfMirror a) (halfMirror b) = sqd a b := by
  simp only [sqd, halfMirror]
  ring

theorem halfMirror_fixed_iff (q : ℝ × ℝ) : halfMirror q = q ↔ q.1 + q.2 = 1 := by
  obtain ⟨r, h⟩ := q
  simp only [halfMirror, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, -⟩
    linarith
  · intro h1
    constructor <;> linarith

def cornerMap (k : ℝ) (q : ℝ × ℝ) : ℝ × ℝ := (k * (1 - q.2), 1 - q.1 / k)

theorem cornerMap_one : cornerMap 1 = halfMirror := by
  funext q
  simp [cornerMap, halfMirror]

theorem cornerMap_isometry_iff {k : ℝ} (hk : 0 < k) :
    (∀ a b, sqd (cornerMap k a) (cornerMap k b) = sqd a b) ↔ k = 1 := by
  constructor
  · intro h
    have h1 := h (0, 0) (1, 0)
    have e1 : sqd (cornerMap k (0, 0)) (cornerMap k (1, 0)) = (1 / k) ^ 2 := by
      simp only [sqd, cornerMap]
      ring
    have e2 : sqd ((0 : ℝ), (0 : ℝ)) (1, 0) = 1 := by simp only [sqd]; ring
    rw [e1, e2] at h1
    rcases sq_eq_one_iff.mp h1 with h4 | h4
    · exact ((div_eq_one_iff_eq hk.ne').mp h4).symm
    · have : 0 < 1 / k := one_div_pos.mpr hk
      linarith
  · rintro rfl
    rw [cornerMap_one]
    exact halfMirror_dist

end

end ObeliskV3M.ConeMirror
