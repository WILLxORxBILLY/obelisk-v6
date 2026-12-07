import Mathlib
import ObeliskV6.Analysis.V1.Geometry

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/ConeStateSpace.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
ADDED candidate encoding, adopts nothing (tracker #203).

# The states of a fact with three outcomes and the solid cone

Agent-written (Claude Code subagent alpha-trion for the
worker session on branch `claude/cone-state-space-af3d66`), 2026-11-13 UTC, **tracker #203**,
target T6 of Gate 0. Brief: `records/runs/20261113-cone-state-space/brief.md`; notes:
`records/runs/20261113-cone-state-space/T3-T6-NOTES.md`. Outside the build root (not imported by
`Obelisk.lean`); checked standalone against the main checkout's existing build. No existing module
is changed. It uses only `Obelisk.Geometry` (`Point`, `cone`, `apexPt`, `Place`,
`Place.departure`, `coneRadius`).

**What is encoded, and what is not.** Every definition below is an agent's encoding of the
brief's statement T6. A "fact" is a real system with three outcomes, numbered `0` ("is"), `1`
("isn't") and `2` ("neither"); a state is a real positive semidefinite `3 × 3` matrix of trace one
(`IsState`). The point read off a state (`toPt`) has horizontal coordinates `z = ρ₀₀ − ρ₁₁` and
`x = 2ρ₀₁` and height `w = ρ₂₂`. Reading the height as weight on "neither", the apex as anything,
or the cone as the space of what a fact can be is the brief's proposed reading and is not adopted
here; nothing below gives a meaning to A, to the 45° angle, to departure, or to any item Will is
holding (L3, V, the residual space, the density line, H1). Nothing here is read as, or measures,
activation. No definition is motivated by Canonicle or any other application.

## What is proved (plain words)

* **(a) The block inequality** (`block_ineq`, `block_identity`, `block_eq_iff`). For `a, c ≥ 0`
  with `a·c ≥ b²`: `(a − c)² + (2b)² ≤ (a + c)²`; the difference is `4(a·c − b²)`, so equality
  holds exactly when `a·c = b²` (for any reals).
* **(b) States land in the cone, and fill it** (`state_mem_cone`, `pure_isState`,
  `pure_on_surface`, `on_surface_iff`, `mixed_on_surface`, `toPt_not_injective`, `apex_fibre`,
  `diag_slice`, `blockState_isState`, `toPt_blockState`, `image_states`). Every state's point is in `Obelisk.cone`. A pure state
  `v vᵀ` with `‖v‖ = 1` lands on the slanted surface. A state lands on the surface exactly when its
  is/isn't block has zero determinant; the surface also holds states that are not pure
  (`diag(1/2, 0, 1/2)`), so [the owner's words; kept in the source repository] is weaker than "pure". A state with no
  superposition term (`ρ₀₁ = 0`) lands on the slice `x = 0`. Every point of the solid cone is
  the point of some state (a block-diagonal one), so the image of the states is exactly the cone.
  The point forgets the entries `ρ₀₂` and `ρ₁₂`, so the cone is the image of the
  five-dimensional set of states, not a copy of it: a pure and a mixed state can share a point
  (`toPt_not_injective`). The apex is the image of exactly one state, all weight on "neither"
  (`apex_fibre`); that is a consequence of the coordinates, not a reading of A.
* **(c) Self-duality only at 45°** (`K`, `dual`, `dual_K`, `dual_K_one`, `K_inj`,
  `dual_K_eq_self_iff`, `dualW`, `dualW_K`, `cone_eq_K_one`, `K_one_eq_rays`). In coordinates
  (horizontal position, depth below the apex), the round cone of slope `k > 0` is `K k`; its dual
  under the Euclidean pairing is `K (1/k)`; so it is its own dual exactly when `k = 1`. `K 1` is the
  set of rays from the apex `apexPt` (which `Geometry.lean` names A) through `Obelisk.cone`, and
  `Obelisk.cone` is `K 1` cut at depth one. The 45° statement depends on the pairing: under the
  pairing that weights depth by `c > 0` the dual of `K k` is `K (c/k)`, self-dual exactly when
  `c = k²` (`dualW_K`). So [the owner's words; kept in the source repository] holds when horizontal distance and height are measured in
  the same unit, as Geometry.lean's true scales do; it is not a property of the cone alone.
* **(d) Departure as the smallest value** (`blockM`, `blockQ`, `blockM_quad`, `blockQ_ge_hom`,
  `blockQ_ge`, `blockQ_attained`, `blockM_smallest_eigen`, `blockQ_isLeast`, `place_isLeast`,
  `state_block`, `block_psd_iff`,
  `mem_cone_iff_block_nonneg`). For `B = ½[[t + z, x], [x, t − z]]` and `r = √(z² + x²)`, the
  smallest value of `uᵀBu` over unit vectors `u` is `(t − r)/2`, and it is the smallest
  eigenvalue of `B` (with a real eigenvector; every real eigenvalue is at least it). With
  `t = 1 − h` this is
  `−departure/2` for `Place.departure` (`place_isLeast`). A state's is/isn't block is exactly
  `B` at `t = 1 − w` (`state_block`); and a point of height in `[0, 1]` lies in the cone exactly
  when that block is positive semidefinite (`mem_cone_iff_block_nonneg`), i.e. when departure is
  at most zero.

## What is not established

That the cone *is* the state space of anything in the theory; any reading of A, of height, or of
departure. The word "state" here is the brief's (a positive semidefinite matrix of trace one); it
is not the theory's geometric state space (`theory/CURRENT-POSITION.md`: the enclosing region
whose volume less the cone's is the residual, an item Will is holding), and nothing here bears on
that region. Under this encoding a point strictly outside the cone is the image of no state;
nothing here says whether expressions are states; that pure states are the only surface states (false, `mixed_on_surface`); anything
about complex states (only real symmetric matrices are treated, which is what makes the surface a
round cone in three dimensions rather than a higher-dimensional body); any dynamics.
-/

namespace ObeliskV1.ConeStateSpace

open ObeliskV1 Matrix

noncomputable section

/-! ## (a) The block inequality -/

/-- The identity behind the block inequality. -/
theorem block_identity (a b c : ℝ) :
    (a + c) ^ 2 - ((a - c) ^ 2 + (2 * b) ^ 2) = 4 * (a * c - b ^ 2) := by ring

/-- **(a)** For `a·c ≥ b²`: `(a − c)² + (2b)² ≤ (a + c)²`. The brief also assumes `a, c ≥ 0`;
the identity `block_identity` shows that is not needed for the inequality (it is needed to take
square roots, as in `state_mem_cone`). -/
theorem block_ineq {a b c : ℝ} (h : b ^ 2 ≤ a * c) :
    (a - c) ^ 2 + (2 * b) ^ 2 ≤ (a + c) ^ 2 := by
  nlinarith [block_identity a b c]

/-- **(a), equality.** Equality holds exactly when `a·c = b²` (for any reals). -/
theorem block_eq_iff (a b c : ℝ) :
    (a - c) ^ 2 + (2 * b) ^ 2 = (a + c) ^ 2 ↔ a * c = b ^ 2 := by
  constructor <;> intro h <;> nlinarith [block_identity a b c]

/-- A quadratic form `a s² + 2 b s t + c t²` that is never negative has `b² ≤ a c`, `a ≥ 0`,
`c ≥ 0`. -/
theorem disc_of_forall {A B C : ℝ} (h : ∀ s t : ℝ, 0 ≤ s ^ 2 * A + 2 * s * t * B + t ^ 2 * C) :
    0 ≤ A ∧ 0 ≤ C ∧ B ^ 2 ≤ A * C := by
  have hA : 0 ≤ A := by simpa using h 1 0
  have hC : 0 ≤ C := by simpa using h 0 1
  refine ⟨hA, hC, ?_⟩
  rcases hA.lt_or_eq with hA' | hA'
  · have h1 := h (-B) A
    have h2 : 0 ≤ A * (A * C - B ^ 2) := by nlinarith
    have := (mul_nonneg_iff_of_pos_left hA').1 h2
    linarith
  · have h1 := h (-(C + 1)) (2 * B)
    rw [← hA'] at h1 ⊢
    nlinarith [sq_nonneg B]

/-- The converse: `a, c ≥ 0` and `b² ≤ a c` make `a s² + 2 b s t + c t²` never negative. -/
theorem form_nonneg {a b c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (h : b ^ 2 ≤ a * c) (s t : ℝ) :
    0 ≤ s ^ 2 * a + 2 * s * t * b + t ^ 2 * c := by
  rcases ha.lt_or_eq with ha' | ha'
  · have key : a * (s ^ 2 * a + 2 * s * t * b + t ^ 2 * c) = (a * s + b * t) ^ 2 + (a * c - b ^ 2) * t ^ 2 := by
      ring
    have h2 : 0 ≤ a * (s ^ 2 * a + 2 * s * t * b + t ^ 2 * c) := by
      rw [key]; have := sq_nonneg (a * s + b * t); have := sq_nonneg t; nlinarith
    exact (mul_nonneg_iff_of_pos_left ha').1 h2
  · subst ha'
    have hb : b = 0 := by nlinarith [sq_nonneg b]
    subst hb
    nlinarith [sq_nonneg t]

/-! ## (b) States and the cone -/

/-- ADDED candidate encoding, adopts nothing. A state of a fact with three outcomes (`0` is,
`1` isn't, `2` neither): a real positive semidefinite `3 × 3` matrix of trace one. -/
def IsState (ρ : Matrix (Fin 3) (Fin 3) ℝ) : Prop := ρ.PosSemidef ∧ ρ.trace = 1

/-- ADDED candidate encoding, adopts nothing. The point read off a matrix: horizontal coordinates
`z = ρ₀₀ − ρ₁₁` (is minus isn't) and `x = 2ρ₀₁` (the superposition term), height `w = ρ₂₂`. -/
def toPt (ρ : Matrix (Fin 3) (Fin 3) ℝ) : Point := (!₂[ρ 0 0 - ρ 1 1, 2 * ρ 0 1], ρ 2 2)

theorem norm_vec2 (u v : ℝ) :
    ‖(!₂[u, v] : EuclideanSpace ℝ (Fin 2))‖ = Real.sqrt (u ^ 2 + v ^ 2) := by
  rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]

theorem norm_plane (y : EuclideanSpace ℝ (Fin 2)) : ‖y‖ = Real.sqrt (y 0 ^ 2 + y 1 ^ 2) := by
  rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]

theorem quad_nonneg {ρ : Matrix (Fin 3) (Fin 3) ℝ} (h : ρ.PosSemidef) (v : Fin 3 → ℝ) :
    0 ≤ v ⬝ᵥ (ρ *ᵥ v) := by
  simpa using h.dotProduct_mulVec_nonneg v

theorem symm01 {ρ : Matrix (Fin 3) (Fin 3) ℝ} (h : ρ.PosSemidef) : ρ 1 0 = ρ 0 1 := by
  simpa using h.1.apply 0 1

/-- The is/isn't block of a positive semidefinite matrix: `ρ₀₀ ≥ 0`, `ρ₁₁ ≥ 0`,
`ρ₀₁² ≤ ρ₀₀ ρ₁₁`. -/
theorem block_of_psd {ρ : Matrix (Fin 3) (Fin 3) ℝ} (h : ρ.PosSemidef) :
    0 ≤ ρ 0 0 ∧ 0 ≤ ρ 1 1 ∧ ρ 0 1 ^ 2 ≤ ρ 0 0 * ρ 1 1 := by
  apply disc_of_forall
  intro s t
  have := quad_nonneg h ![s, t, 0]
  simp [dotProduct, mulVec, Fin.sum_univ_three, symm01 h] at this
  nlinarith [this]

/-- **(b) Every state lands in the cone.** -/
theorem state_mem_cone {ρ : Matrix (Fin 3) (Fin 3) ℝ} (hρ : IsState ρ) : toPt ρ ∈ cone := by
  obtain ⟨hpsd, htr⟩ := hρ
  rw [Matrix.trace_fin_three] at htr
  obtain ⟨h0, h1, hb⟩ := block_of_psd hpsd
  have h2 : 0 ≤ ρ 2 2 := hpsd.diag_nonneg
  refine ⟨h2, by simp only [toPt]; linarith, ?_⟩
  simp only [toPt]
  rw [norm_vec2, Real.sqrt_le_iff]
  refine ⟨by linarith, ?_⟩
  have := block_ineq hb
  have e : 1 - ρ 2 2 = ρ 0 0 + ρ 1 1 := by linarith
  rw [e]; linarith

/-- ADDED candidate encoding, adopts nothing. The pure state of a vector: `v vᵀ`. -/
def pure (v : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ := vecMulVec v v

/-- A unit vector's pure state is a state. -/
theorem pure_isState {v : Fin 3 → ℝ} (hv : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1) : IsState (pure v) := by
  refine ⟨?_, ?_⟩
  · simpa [pure] using posSemidef_vecMulVec_self_star v
  · rw [Matrix.trace_fin_three]; simp only [pure, vecMulVec_apply]; nlinarith [hv]

/-- **(b) Pure states land on the slanted surface.** -/
theorem pure_on_surface {v : Fin 3 → ℝ} (hv : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1) :
    ‖(toPt (pure v)).1‖ = 1 - (toPt (pure v)).2 := by
  simp only [toPt, pure, vecMulVec_apply]
  rw [norm_vec2]
  have e : (v 0 * v 0 - v 1 * v 1) ^ 2 + (2 * (v 0 * v 1)) ^ 2 = (v 0 ^ 2 + v 1 ^ 2) ^ 2 := by ring
  rw [e, Real.sqrt_sq (by positivity)]
  linarith

/-- **(b) Surface states.** A state lands on the slanted surface exactly when its is/isn't block
has zero determinant. -/
theorem on_surface_iff {ρ : Matrix (Fin 3) (Fin 3) ℝ} (hρ : IsState ρ) :
    ‖(toPt ρ).1‖ = 1 - (toPt ρ).2 ↔ ρ 0 0 * ρ 1 1 = ρ 0 1 ^ 2 := by
  obtain ⟨hpsd, htr⟩ := hρ
  rw [Matrix.trace_fin_three] at htr
  obtain ⟨h0, h1, -⟩ := block_of_psd hpsd
  have e : 1 - ρ 2 2 = ρ 0 0 + ρ 1 1 := by linarith
  simp only [toPt]
  rw [norm_vec2, e, ← block_eq_iff]
  constructor
  · intro h
    rw [← Real.sqrt_sq (show 0 ≤ ρ 0 0 + ρ 1 1 by linarith)] at h
    exact (Real.sqrt_inj (by positivity) (by positivity)).1 h
  · intro h
    rw [h, Real.sqrt_sq (by linarith)]

/-- ADDED candidate encoding, adopts nothing, an example. Half on "is", half on "neither". -/
def halfHalf : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1 / 2, 0, 1 / 2]

/-- **(b) The surface is not only pure states.** `diag(1/2, 0, 1/2)` is a state on the surface
that is not `v vᵀ` for any `v`. -/
theorem mixed_on_surface :
    IsState halfHalf ∧ ‖(toPt halfHalf).1‖ = 1 - (toPt halfHalf).2 ∧
      ∀ v : Fin 3 → ℝ, pure v ≠ halfHalf := by
  have hst : IsState halfHalf := by
    refine ⟨?_, ?_⟩
    · rw [halfHalf, posSemidef_diagonal_iff]
      intro i; fin_cases i <;> simp
    · rw [Matrix.trace_fin_three]; simp [halfHalf]; norm_num
  refine ⟨hst, (on_surface_iff hst).2 (by simp [halfHalf]), ?_⟩
  intro v hv
  have e00 := congrFun (congrFun hv 0) 0
  have e22 := congrFun (congrFun hv 2) 2
  have e02 := congrFun (congrFun hv 0) 2
  simp [pure, halfHalf, vecMulVec_apply] at e00 e22 e02
  rcases e02 with h | h
  · rw [h] at e00; norm_num at e00
  · rw [h] at e22; norm_num at e22

/-- ADDED candidate encoding, adopts nothing, an example. The pure state of `(e₀ + e₂)/√2`:
half on "is", half on "neither", with the superposition term between them. -/
def halfCoherent : Matrix (Fin 3) (Fin 3) ℝ := !![1 / 2, 0, 1 / 2; 0, 0, 0; 1 / 2, 0, 1 / 2]

/-- **(b) The point forgets two entries.** `toPt` does not read `ρ₀₂` or `ρ₁₂`, so different
states can land on the same point: the pure state `halfCoherent` and the mixed state `halfHalf`
land on the same surface point. The cone is the image (a shadow) of the five-dimensional set of
states, not a copy of it. -/
theorem toPt_not_injective :
    IsState halfCoherent ∧ IsState halfHalf ∧ toPt halfCoherent = toPt halfHalf ∧
      halfCoherent ≠ halfHalf := by
  have hc : IsState halfCoherent := by
    refine ⟨PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [halfCoherent]
    · intro v
      simp only [star_trivial]
      simp [halfCoherent, dotProduct, mulVec, Fin.sum_univ_three]
      nlinarith [sq_nonneg (v 0 + v 2)]
    · rw [Matrix.trace_fin_three]; simp [halfCoherent]; norm_num
  have hh : IsState halfHalf := by
    refine ⟨?_, ?_⟩
    · rw [halfHalf, posSemidef_diagonal_iff]
      intro i; fin_cases i <;> simp
    · rw [Matrix.trace_fin_three]; simp [halfHalf]; norm_num
  refine ⟨hc, hh, ?_, ?_⟩
  · refine Prod.ext ?_ ?_
    · ext i; fin_cases i <;> simp [toPt, halfCoherent, halfHalf]
    · simp [toPt, halfCoherent, halfHalf]
  · intro h
    have := congrFun (congrFun h 0) 2
    simp [halfCoherent, halfHalf] at this

/-- The `(0, 2)` and `(1, 2)` blocks of a positive semidefinite matrix. -/
theorem pairs_of_psd {ρ : Matrix (Fin 3) (Fin 3) ℝ} (h : ρ.PosSemidef) :
    ρ 0 2 ^ 2 ≤ ρ 0 0 * ρ 2 2 ∧ ρ 1 2 ^ 2 ≤ ρ 1 1 * ρ 2 2 := by
  have s20 : ρ 2 0 = ρ 0 2 := by simpa using h.1.apply 0 2
  have s21 : ρ 2 1 = ρ 1 2 := by simpa using h.1.apply 1 2
  constructor
  · refine (disc_of_forall fun s t => ?_).2.2
    have := quad_nonneg h ![s, 0, t]
    simp [dotProduct, mulVec, Fin.sum_univ_three, s20] at this
    nlinarith [this]
  · refine (disc_of_forall fun s t => ?_).2.2
    have := quad_nonneg h ![0, s, t]
    simp [dotProduct, mulVec, Fin.sum_univ_three, s21] at this
    nlinarith [this]

/-- **(b) The apex is the image of one state only**, the one with all weight on "neither". This is
what the encoding's choice of coordinates implies; it is not a reading of A. -/
theorem apex_fibre {ρ : Matrix (Fin 3) (Fin 3) ℝ} (hρ : IsState ρ) :
    toPt ρ = apexPt ↔ ρ = Matrix.diagonal ![0, 0, 1] := by
  constructor
  · intro h
    obtain ⟨hpsd, htr⟩ := hρ
    rw [Matrix.trace_fin_three] at htr
    have hz := congrArg (fun q : Point => q.1 0) h
    have hx := congrArg (fun q : Point => q.1 1) h
    have hw := congrArg (fun q : Point => q.2) h
    simp [toPt, apexPt] at hz hx hw
    obtain ⟨h0, h1, -⟩ := block_of_psd hpsd
    have e00 : ρ 0 0 = 0 := by linarith
    have e11 : ρ 1 1 = 0 := by linarith
    obtain ⟨p02, p12⟩ := pairs_of_psd hpsd
    rw [e00, zero_mul] at p02
    rw [e11, zero_mul] at p12
    have e02 : ρ 0 2 = 0 := by nlinarith [sq_nonneg (ρ 0 2)]
    have e12 : ρ 1 2 = 0 := by nlinarith [sq_nonneg (ρ 1 2)]
    have s10 := symm01 hpsd
    have s20 : ρ 2 0 = ρ 0 2 := by simpa using hpsd.1.apply 0 2
    have s21 : ρ 2 1 = ρ 1 2 := by simpa using hpsd.1.apply 1 2
    ext i j; fin_cases i <;> fin_cases j <;> simp [e00, e11, e02, e12, s10, s20, s21, hx, hw]
  · rintro rfl
    refine Prod.ext ?_ ?_
    · ext i; fin_cases i <;> simp [toPt, apexPt]
    · simp [toPt, apexPt]

/-- **(b) No superposition term, the slice `x = 0`.** -/
theorem diag_slice {ρ : Matrix (Fin 3) (Fin 3) ℝ} (hρ : IsState ρ) (h01 : ρ 0 1 = 0) :
    toPt ρ ∈ cone ∧ (toPt ρ).1 1 = 0 := by
  refine ⟨state_mem_cone hρ, ?_⟩
  simp [toPt, h01]

/-- ADDED candidate encoding, adopts nothing. A block-diagonal matrix whose point is `p`. -/
def blockState (p : Point) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(1 - p.2 + p.1 0) / 2, p.1 1 / 2, 0;
     p.1 1 / 2, (1 - p.2 - p.1 0) / 2, 0;
     0, 0, p.2]

theorem toPt_blockState (p : Point) : toPt (blockState p) = p := by
  obtain ⟨y, w⟩ := p
  refine Prod.ext ?_ ?_
  · ext i; fin_cases i <;> simp [toPt, blockState] <;> ring
  · simp [toPt, blockState]

theorem blockState_isState {p : Point} (hp : p ∈ cone) : IsState (blockState p) := by
  obtain ⟨y, w⟩ := p
  obtain ⟨hw0, hw1, hn⟩ := hp
  simp only at hw0 hw1 hn
  rw [norm_plane, Real.sqrt_le_iff] at hn
  obtain ⟨hpos, hsq⟩ := hn
  have hz : |y 0| ≤ 1 - w := by
    have : y 0 ^ 2 ≤ (1 - w) ^ 2 := by nlinarith [sq_nonneg (y 1)]
    exact abs_le_of_sq_le_sq' this hpos |> fun h => abs_le.2 h
  have ha : 0 ≤ (1 - w + y 0) / 2 := by have := (abs_le.1 hz).1; linarith
  have hc : 0 ≤ (1 - w - y 0) / 2 := by have := (abs_le.1 hz).2; linarith
  have hb : (y 1 / 2) ^ 2 ≤ (1 - w + y 0) / 2 * ((1 - w - y 0) / 2) := by nlinarith
  refine ⟨?_, ?_⟩
  · refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
    · ext i j; fin_cases i <;> fin_cases j <;> simp [blockState]
    · intro v
      simp only [star_trivial]
      have hf := form_nonneg ha hc hb (v 0) (v 1)
      have hv2 : 0 ≤ v 2 ^ 2 * w := by positivity
      simp [blockState, dotProduct, mulVec, Fin.sum_univ_three]
      nlinarith [hf, hv2]
  · rw [Matrix.trace_fin_three]; simp [blockState]; ring

/-- **(b) The states fill the cone exactly.** The image of the states under `toPt` is
`Obelisk.cone`. -/
theorem image_states : toPt '' {ρ | IsState ρ} = cone := by
  ext p
  constructor
  · rintro ⟨ρ, hρ, rfl⟩; exact state_mem_cone hρ
  · intro hp; exact ⟨blockState p, blockState_isState hp, toPt_blockState p⟩

/-! ## (c) Self-duality only at 45° -/

/-- ADDED candidate encoding, adopts nothing, used for comparison. In coordinates (horizontal
position, depth `D` below the apex), the round cone of slope `k`: `‖x‖ ≤ k·D`, `D ≥ 0`. The
second coordinate here is depth, not height. -/
def K (k : ℝ) : Set (EuclideanSpace ℝ (Fin 2) × ℝ) := {p | 0 ≤ p.2 ∧ ‖p.1‖ ≤ k * p.2}

/-- The dual of a set under the Euclidean pairing `⟪p.1, q.1⟫ + p.2·q.2`. -/
def dual (S : Set (EuclideanSpace ℝ (Fin 2) × ℝ)) : Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  {q | ∀ p ∈ S, 0 ≤ inner ℝ p.1 q.1 + p.2 * q.2}

/-- The dual under the pairing that weights depth by `c`: `⟪p.1, q.1⟫ + c·p.2·q.2`. -/
def dualW (c : ℝ) (S : Set (EuclideanSpace ℝ (Fin 2) × ℝ)) : Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  {q | ∀ p ∈ S, 0 ≤ inner ℝ p.1 q.1 + c * p.2 * q.2}

theorem dual_eq_dualW_one (S : Set (EuclideanSpace ℝ (Fin 2) × ℝ)) : dual S = dualW 1 S := by
  ext q; simp [dual, dualW]

/-- **(c), weighted.** For `k > 0` and `c > 0`, the dual of `K k` under the pairing that weights
depth by `c` is `K (c/k)`. -/
theorem dualW_K {k c : ℝ} (hk : 0 < k) (hc : 0 < c) : dualW c (K k) = K (c / k) := by
  ext q
  constructor
  · intro hq
    have hq2 : 0 ≤ q.2 := by
      have := hq (0, 1) ⟨zero_le_one, by simpa using hk.le⟩
      simp at this; exact (mul_nonneg_iff_of_pos_left hc).1 this
    refine ⟨hq2, ?_⟩
    have hmem : ((-k) • q.1, ‖q.1‖) ∈ K k := ⟨norm_nonneg _, by
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hk]⟩
    have h := hq _ hmem
    simp only [inner_smul_left, real_inner_self_eq_norm_sq] at h
    simp only [RCLike.conj_to_real] at h
    rcases (norm_nonneg q.1).lt_or_eq with hn | hn
    · have h' : 0 ≤ ‖q.1‖ * (c * q.2 - k * ‖q.1‖) := by nlinarith
      have h'' := (mul_nonneg_iff_of_pos_left hn).1 h'
      rw [div_mul_eq_mul_div, le_div_iff₀ hk]
      linarith
    · rw [← hn]; positivity
  · rintro ⟨hq2, hq1⟩ p ⟨hp2, hp1⟩
    have hcs := neg_le_of_abs_le (abs_real_inner_le_norm p.1 q.1)
    have : ‖p.1‖ * ‖q.1‖ ≤ (k * p.2) * (c / k * q.2) :=
      mul_le_mul hp1 hq1 (norm_nonneg _) (by positivity)
    have e : (k * p.2) * (c / k * q.2) = c * p.2 * q.2 := by field_simp
    linarith

/-- **(c)** For `k > 0`, the dual of `K k` under the Euclidean pairing is `K (1/k)`. -/
theorem dual_K {k : ℝ} (hk : 0 < k) : dual (K k) = K (1 / k) := by
  rw [dual_eq_dualW_one, dualW_K hk one_pos]

/-- **(c)** The 45° cone `K 1` is its own dual. -/
theorem dual_K_one : dual (K 1) = K 1 := by
  rw [dual_K one_pos]; norm_num

/-- Cones of different positive slopes are different sets. -/
theorem K_inj {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : K a = K b) : a = b := by
  set e : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp [e]
  have h1 : (a • e, (1 : ℝ)) ∈ K a := ⟨zero_le_one, by rw [norm_smul, he]; simp [abs_of_pos ha]⟩
  have h2 : (b • e, (1 : ℝ)) ∈ K b := ⟨zero_le_one, by rw [norm_smul, he]; simp [abs_of_pos hb]⟩
  rw [h] at h1; rw [← h] at h2
  have := h1.2; have := h2.2
  simp only [norm_smul, he, Real.norm_eq_abs, abs_of_pos ha, abs_of_pos hb, mul_one] at *
  linarith

/-- **(c) Only at 45°.** For `k > 0`, the round cone of slope `k` is its own dual under the
Euclidean pairing exactly when `k = 1`. -/
theorem dual_K_eq_self_iff {k : ℝ} (hk : 0 < k) : dual (K k) = K k ↔ k = 1 := by
  rw [dual_K hk]
  constructor
  · intro h
    have := K_inj (by positivity) hk h
    field_simp at this
    nlinarith
  · rintro rfl; norm_num

/-- **(c), the relation to Obelisk's cone.** A point of height `h` is in `Obelisk.cone` exactly
when its (horizontal position, depth `1 − h`) is in `K 1` with depth at most one. -/
theorem cone_eq_K_one (p : Point) : p ∈ cone ↔ (p.1, 1 - p.2) ∈ K 1 ∧ 1 - p.2 ≤ 1 := by
  simp only [cone, K, Set.mem_ofPred_eq, one_mul]
  constructor
  · rintro ⟨h0, h1, h2⟩; exact ⟨⟨by linarith, h2⟩, by linarith⟩
  · rintro ⟨⟨h0, h2⟩, h1⟩; exact ⟨by linarith, by linarith, h2⟩

/-- **(c), the rays from the apex.** `K 1` is the set of non-negative multiples of the
displacements (horizontal position, depth below the apex) of points of `Obelisk.cone`: the rays
from the apex `apexPt` through the cone. -/
theorem K_one_eq_rays :
    K 1 = {v | ∃ t : ℝ, 0 ≤ t ∧ ∃ c ∈ cone, v = (t • c.1, t * (1 - c.2))} := by
  ext ⟨y, D⟩
  simp only [K, Set.mem_ofPred_eq, one_mul]
  constructor
  · rintro ⟨hD, hy⟩
    rcases hD.lt_or_eq with hD' | hD'
    · refine ⟨D, hD, (D⁻¹ • y, 0), ⟨le_rfl, zero_le_one, ?_⟩, ?_⟩
      · simp only [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hD', sub_zero]
        rw [inv_mul_le_iff₀ hD']; linarith
      · simp only [sub_zero, mul_one, smul_smul, mul_inv_cancel₀ hD'.ne', one_smul]
    · subst hD'
      have : y = 0 := norm_le_zero_iff.1 (by simpa using hy)
      subst this
      exact ⟨0, le_rfl, apexPt, apex_mem_cone, by simp [apexPt]⟩
  · rintro ⟨t, ht, c, ⟨hc0, hc1, hc2⟩, he⟩
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    refine ⟨mul_nonneg ht (by linarith), ?_⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_left hc2 ht

/-! ## (d) Departure as the smallest value -/

/-- ADDED candidate encoding, adopts nothing. The block `½[[t + z, x], [x, t − z]]`. -/
def blockM (t z x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(t + z) / 2, x / 2; x / 2, (t - z) / 2]

/-- Its quadratic form at `(u₀, u₁)`. -/
def blockQ (t z x u0 u1 : ℝ) : ℝ := ((t + z) * u0 ^ 2 + 2 * x * u0 * u1 + (t - z) * u1 ^ 2) / 2

theorem blockM_quad (t z x : ℝ) (u : Fin 2 → ℝ) :
    u ⬝ᵥ (blockM t z x *ᵥ u) = blockQ t z x (u 0) (u 1) := by
  simp [blockM, blockQ, dotProduct, mulVec, Fin.sum_univ_two]; ring

theorem blockQ_smul (t z x c u0 u1 : ℝ) :
    blockQ t z x (c * u0) (c * u1) = c ^ 2 * blockQ t z x u0 u1 := by
  unfold blockQ; ring

/-- **(d), homogeneous form.** `uᵀBu ≥ ((t − r)/2)·‖u‖²`. -/
theorem blockQ_ge_hom (t z x u0 u1 : ℝ) :
    (t - Real.sqrt (z ^ 2 + x ^ 2)) / 2 * (u0 ^ 2 + u1 ^ 2) ≤ blockQ t z x u0 u1 := by
  set r := Real.sqrt (z ^ 2 + x ^ 2) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = z ^ 2 + x ^ 2 := Real.sq_sqrt (by positivity)
  set a := u0 ^ 2 - u1 ^ 2
  set b := 2 * u0 * u1
  set s := u0 ^ 2 + u1 ^ 2
  have hs : 0 ≤ s := by positivity
  have hab : a ^ 2 + b ^ 2 = s ^ 2 := by simp only [a, b, s]; ring
  have hcs : (z * a + x * b) ^ 2 ≤ (r * s) ^ 2 := by
    have : (z ^ 2 + x ^ 2) * (a ^ 2 + b ^ 2) - (z * a + x * b) ^ 2 = (z * b - x * a) ^ 2 := by ring
    rw [mul_pow, hr2, ← hab]; nlinarith [sq_nonneg (z * b - x * a)]
  have hlow := (abs_le_of_sq_le_sq' hcs (mul_nonneg hr0 hs)).1
  have e : blockQ t z x u0 u1 = (t * s + z * a + x * b) / 2 := by
    unfold blockQ; simp only [a, b, s]; ring
  rw [e]
  nlinarith

/-- **(d)** For every unit vector `u`, `uᵀBu ≥ (t − r)/2`. -/
theorem blockQ_ge (t z x : ℝ) {u0 u1 : ℝ} (hu : u0 ^ 2 + u1 ^ 2 = 1) :
    (t - Real.sqrt (z ^ 2 + x ^ 2)) / 2 ≤ blockQ t z x u0 u1 := by
  have := blockQ_ge_hom t z x u0 u1
  rw [hu, mul_one] at this; exact this

/-- **(d)** The value `(t − r)/2` is attained at a unit vector. -/
theorem blockQ_attained (t z x : ℝ) :
    ∃ u0 u1 : ℝ, u0 ^ 2 + u1 ^ 2 = 1 ∧ blockQ t z x u0 u1 = (t - Real.sqrt (z ^ 2 + x ^ 2)) / 2 := by
  set r := Real.sqrt (z ^ 2 + x ^ 2) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = z ^ 2 + x ^ 2 := Real.sq_sqrt (by positivity)
  have hzr : -z ≤ r := by
    have : z ^ 2 ≤ r ^ 2 := by rw [hr2]; nlinarith [sq_nonneg x]
    have := (abs_le_of_sq_le_sq' this hr0).1
    linarith
  rcases (show 0 ≤ z + r by linarith).lt_or_eq with hpos | hzero
  · -- the eigenvector `(x, −(z + r))`, normalised
    set v0 := x
    set v1 := -(z + r)
    set s := v0 ^ 2 + v1 ^ 2 with hs
    have hspos : 0 < s := by
      have : 0 < v1 ^ 2 := by simp only [v1]; nlinarith
      positivity
    have hval : blockQ t z x v0 v1 = (t - r) / 2 * s := by
      unfold blockQ; simp only [s, v0, v1]
      have hx2 : x ^ 2 = r ^ 2 - z ^ 2 := by linarith
      nlinarith [hx2]
    set c := (Real.sqrt s)⁻¹
    have hc2 : c ^ 2 = s⁻¹ := by
      simp only [c, inv_pow, Real.sq_sqrt hspos.le]
    refine ⟨c * v0, c * v1, ?_, ?_⟩
    · have : (c * v0) ^ 2 + (c * v1) ^ 2 = c ^ 2 * s := by simp only [s]; ring
      rw [this, hc2, inv_mul_cancel₀ hspos.ne']
    · rw [blockQ_smul, hval, hc2]; field_simp
  · refine ⟨1, 0, by norm_num, ?_⟩
    unfold blockQ
    have : z = -r := by linarith
    rw [this]; ring

/-- **(d), as the smallest eigenvalue.** `(t − r)/2` is an eigenvalue of the block, with a
non-zero real eigenvector, and every real eigenvalue is at least it. So departure is minus twice
the smallest eigenvalue (with `place_isLeast`). -/
theorem blockM_smallest_eigen (t z x : ℝ) :
    (∃ v : Fin 2 → ℝ, v ≠ 0 ∧
      blockM t z x *ᵥ v = ((t - Real.sqrt (z ^ 2 + x ^ 2)) / 2) • v) ∧
    ∀ μ : ℝ, ∀ v : Fin 2 → ℝ, v ≠ 0 → blockM t z x *ᵥ v = μ • v →
      (t - Real.sqrt (z ^ 2 + x ^ 2)) / 2 ≤ μ := by
  set r := Real.sqrt (z ^ 2 + x ^ 2) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = z ^ 2 + x ^ 2 := Real.sq_sqrt (by positivity)
  have hzr : -z ≤ r := by
    have : z ^ 2 ≤ r ^ 2 := by rw [hr2]; nlinarith [sq_nonneg x]
    have := (abs_le_of_sq_le_sq' this hr0).1
    linarith
  constructor
  · rcases (show 0 ≤ z + r by linarith).lt_or_eq with hpos | hzero
    · refine ⟨![x, -(z + r)], ?_, ?_⟩
      · intro h
        have := congrFun h 1
        simp at this; linarith
      · ext i; fin_cases i
        · simp [blockM, mulVec, dotProduct, Fin.sum_univ_two]; ring
        · simp [blockM, mulVec, dotProduct, Fin.sum_univ_two]; linear_combination (-1/2 : ℝ) * hr2
    · have hz : z = -r := by linarith
      have hx : x = 0 := by
        have : x ^ 2 = 0 := by rw [hz] at hr2; nlinarith
        exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
      refine ⟨![1, 0], ?_, ?_⟩
      · intro h
        have := congrFun h 0
        simp at this
      · ext i; fin_cases i <;> simp [blockM, mulVec, dotProduct, Fin.sum_univ_two, hx, hz]; ring
  · intro μ v hv he
    have hq := blockQ_ge_hom t z x (v 0) (v 1)
    have hval : blockQ t z x (v 0) (v 1) = μ * (v 0 ^ 2 + v 1 ^ 2) := by
      rw [← blockM_quad, he]; simp [dotProduct, Fin.sum_univ_two]; ring
    have hs : 0 < v 0 ^ 2 + v 1 ^ 2 := by
      by_contra hcon
      have hcon := not_lt.1 hcon
      apply hv
      have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      ext i; fin_cases i <;> simp [h0, h1]
    rw [hval] at hq
    rw [← hr] at hq
    by_contra hcon
    have hcon := not_le.1 hcon
    nlinarith

/-- **(d) The smallest value over unit vectors is `(t − r)/2`.** -/
theorem blockQ_isLeast (t z x : ℝ) :
    IsLeast {v | ∃ u0 u1 : ℝ, u0 ^ 2 + u1 ^ 2 = 1 ∧ v = blockQ t z x u0 u1}
      ((t - Real.sqrt (z ^ 2 + x ^ 2)) / 2) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨u0, u1, hu, he⟩ := blockQ_attained t z x
    exact ⟨u0, u1, hu, he.symm⟩
  · rintro v ⟨u0, u1, hu, rfl⟩
    exact blockQ_ge t z x hu

/-- **(d), departure.** For a place at distance `√(z² + x²)` from the axis and height `h`, the
smallest value over unit vectors of the block at `t = 1 − h` is minus half its departure. -/
theorem place_isLeast (P : Place) {z x : ℝ} (hzx : Real.sqrt (z ^ 2 + x ^ 2) = P.axisDist) :
    IsLeast {v | ∃ u0 u1 : ℝ, u0 ^ 2 + u1 ^ 2 = 1 ∧ v = blockQ (1 - P.height) z x u0 u1}
      (-P.departure / 2) := by
  have := blockQ_isLeast (1 - P.height) z x
  rw [hzx] at this
  have e : (1 - P.height - P.axisDist) / 2 = -P.departure / 2 := by
    unfold Place.departure coneRadius; ring
  rwa [e] at this

/-- **(d), the state's block.** The is/isn't block of a state is `blockM (1 − w) z x` with
`z = ρ₀₀ − ρ₁₁`, `x = 2ρ₀₁`, `w = ρ₂₂`. -/
theorem state_block {ρ : Matrix (Fin 3) (Fin 3) ℝ} (hρ : IsState ρ) :
    ρ.submatrix ![0, 1] ![0, 1] = blockM (1 - ρ 2 2) (ρ 0 0 - ρ 1 1) (2 * ρ 0 1) := by
  obtain ⟨hpsd, htr⟩ := hρ
  rw [Matrix.trace_fin_three] at htr
  have hs := symm01 hpsd
  ext i j; fin_cases i <;> fin_cases j <;> simp [blockM, hs] <;> linarith

/-- **(d), realisable exactly when departure is at most zero.** A point with height in `[0, 1]`
lies in the cone exactly when the block `blockM (1 − h) z x` built from it has no negative value,
i.e. is positive semidefinite. -/
theorem mem_cone_iff_block_nonneg (p : Point) (h0 : 0 ≤ p.2) (h1 : p.2 ≤ 1) :
    p ∈ cone ↔ ∀ u0 u1 : ℝ, 0 ≤ blockQ (1 - p.2) (p.1 0) (p.1 1) u0 u1 := by
  have hn : ‖p.1‖ = Real.sqrt (p.1 0 ^ 2 + p.1 1 ^ 2) := norm_plane p.1
  constructor
  · rintro ⟨-, -, hc⟩ u0 u1
    have := blockQ_ge_hom (1 - p.2) (p.1 0) (p.1 1) u0 u1
    rw [← hn] at this
    have : 0 ≤ (1 - p.2 - ‖p.1‖) / 2 * (u0 ^ 2 + u1 ^ 2) := by
      apply mul_nonneg <;> [linarith; positivity]
    linarith
  · intro h
    refine ⟨h0, h1, ?_⟩
    obtain ⟨u0, u1, hu, he⟩ := blockQ_attained (1 - p.2) (p.1 0) (p.1 1)
    have := h u0 u1
    rw [he, ← hn] at this
    linarith

theorem block_psd_iff (t z x : ℝ) :
    (blockM t z x).PosSemidef ↔ ∀ u0 u1 : ℝ, 0 ≤ blockQ t z x u0 u1 := by
  rw [posSemidef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨-, h⟩ u0 u1
    have := h ![u0, u1]
    rw [star_trivial, blockM_quad] at this
    simpa using this
  · intro h
    refine ⟨?_, fun u => ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [blockM]
    · simp only [star_trivial, blockM_quad]; exact h _ _

end

end ObeliskV1.ConeStateSpace

#print axioms ObeliskV1.ConeStateSpace.block_identity
#print axioms ObeliskV1.ConeStateSpace.block_ineq
#print axioms ObeliskV1.ConeStateSpace.block_eq_iff
#print axioms ObeliskV1.ConeStateSpace.disc_of_forall
#print axioms ObeliskV1.ConeStateSpace.form_nonneg
#print axioms ObeliskV1.ConeStateSpace.block_of_psd
#print axioms ObeliskV1.ConeStateSpace.state_mem_cone
#print axioms ObeliskV1.ConeStateSpace.pure_isState
#print axioms ObeliskV1.ConeStateSpace.pure_on_surface
#print axioms ObeliskV1.ConeStateSpace.on_surface_iff
#print axioms ObeliskV1.ConeStateSpace.mixed_on_surface
#print axioms ObeliskV1.ConeStateSpace.toPt_not_injective
#print axioms ObeliskV1.ConeStateSpace.pairs_of_psd
#print axioms ObeliskV1.ConeStateSpace.apex_fibre
#print axioms ObeliskV1.ConeStateSpace.diag_slice
#print axioms ObeliskV1.ConeStateSpace.toPt_blockState
#print axioms ObeliskV1.ConeStateSpace.blockState_isState
#print axioms ObeliskV1.ConeStateSpace.image_states
#print axioms ObeliskV1.ConeStateSpace.dualW_K
#print axioms ObeliskV1.ConeStateSpace.dual_K
#print axioms ObeliskV1.ConeStateSpace.dual_K_one
#print axioms ObeliskV1.ConeStateSpace.K_inj
#print axioms ObeliskV1.ConeStateSpace.dual_K_eq_self_iff
#print axioms ObeliskV1.ConeStateSpace.cone_eq_K_one
#print axioms ObeliskV1.ConeStateSpace.K_one_eq_rays
#print axioms ObeliskV1.ConeStateSpace.blockM_quad
#print axioms ObeliskV1.ConeStateSpace.blockQ_ge_hom
#print axioms ObeliskV1.ConeStateSpace.blockQ_ge
#print axioms ObeliskV1.ConeStateSpace.blockQ_attained
#print axioms ObeliskV1.ConeStateSpace.blockM_smallest_eigen
#print axioms ObeliskV1.ConeStateSpace.blockQ_isLeast
#print axioms ObeliskV1.ConeStateSpace.place_isLeast
#print axioms ObeliskV1.ConeStateSpace.state_block
#print axioms ObeliskV1.ConeStateSpace.mem_cone_iff_block_nonneg
#print axioms ObeliskV1.ConeStateSpace.block_psd_iff
