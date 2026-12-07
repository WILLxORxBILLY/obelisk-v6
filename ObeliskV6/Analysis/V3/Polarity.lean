import Mathlib
import ObeliskV6.Analysis.V3.ConeMirror

/-! **Carried into v6** from obelisk-v3 `lean/Mathlib/ObeliskMathlib/Polarity.lean` (Lean 4.34, Mathlib v4.34.0). Namespaces `Obelisk` and `ObeliskMathlib` are renamed `ObeliskV3` and `ObeliskV3M`; imports point here. Proofs unchanged except where the newer Mathlib and Lean needed a local fix. v3 has its own geometry (`ObeliskV6.Analysis.V3.Canon`); nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels such as `R-026` are v3's. -/


/-!
# The half-turn about the axle

Nothing here is canon. This restates the geometric content of `StrandedV1/Polarity.lean` on
`ObeliskV3M.ConeMirror.Point`. The old names "is", "isn't", "both", and "neither" were a
candidate reading of four points. They are not part of the primitive.

`flip (x, h) = (−x, h)` is an involution, keeps the cone, and fixes exactly the axis `x = 0`.
Every linear isometry of the horizontal space, at constant height, keeps the cone and commutes
with `flip`. The reading along a direction changes sign under `flip` and is unchanged when the
place and the direction are turned together.
-/

namespace ObeliskV3M.Polarity

open ObeliskV3M.ConeMirror

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def coneOver (E : Type*) [NormedAddCommGroup E] : Set (E × ℝ) :=
  {p | 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ ‖p.1‖ ≤ 1 - p.2}

theorem cone_eq_coneOver : cone = coneOver (EuclideanSpace ℝ (Fin 2)) := rfl

def flip (p : E × ℝ) : E × ℝ := (-p.1, p.2)

omit [InnerProductSpace ℝ E] in
theorem flip_flip (p : E × ℝ) : flip (flip p) = p := by
  ext <;> simp [flip]

omit [InnerProductSpace ℝ E] in
theorem flip_mem_cone (p : E × ℝ) : flip p ∈ coneOver E ↔ p ∈ coneOver E := by
  simp [coneOver, flip, norm_neg]

theorem neg_eq_self_iff_zero (v : E) : -v = v ↔ v = 0 := by
  constructor
  · intro h
    have h2 : (2 : ℝ) • v = 0 := by
      rw [two_smul]
      nth_rewrite 1 [← h]
      exact neg_add_cancel v
    rcases smul_eq_zero.mp h2 with h' | h'
    · norm_num at h'
    · exact h'
  · rintro rfl
    simp

theorem flip_eq_self_iff (p : E × ℝ) : flip p = p ↔ p.1 = 0 := by
  constructor
  · intro h
    exact (neg_eq_self_iff_zero p.1).1 (congrArg Prod.fst h)
  · intro h
    ext <;> simp [flip, h]

def turn (g : E ≃ₗᵢ[ℝ] E) (p : E × ℝ) : E × ℝ := (g p.1, p.2)

theorem turn_mem_cone (g : E ≃ₗᵢ[ℝ] E) (p : E × ℝ) :
    turn g p ∈ coneOver E ↔ p ∈ coneOver E := by
  simp [coneOver, turn, g.norm_map]

theorem turn_flip (g : E ≃ₗᵢ[ℝ] E) (p : E × ℝ) : turn g (flip p) = flip (turn g p) := by
  ext <;> simp [turn, flip]

theorem turn_neg (p : E × ℝ) : turn (LinearIsometryEquiv.neg ℝ) p = flip p := by
  ext <;> simp [turn, flip]

def reading (u : E) (p : E × ℝ) : ℝ := inner ℝ p.1 u

theorem reading_neg_pole (u : E) (p : E × ℝ) : reading (-u) p = -reading u p := by
  simp [reading, inner_neg_right]

theorem reading_flip (u : E) (p : E × ℝ) : reading u (flip p) = -reading u p := by
  simp [reading, flip, inner_neg_left]

theorem reading_turn (g : E ≃ₗᵢ[ℝ] E) (u : E) (p : E × ℝ) :
    reading (g u) (turn g p) = reading u p := by
  simp [reading, turn, g.inner_map_map]

end

end ObeliskV3M.Polarity
