import ObeliskV6.Bridges.PortStabiliser
import ObeliskV6.Forms.PortDecide
import ObeliskV6.Forms.SquareClass

/-!
# Join: the lines a matrix keeps are the ports of its traceless part

Lean core only, over any field in which `2 ≠ 0`. Joins `Bridges.PortStabiliser` (how many port
lines a transport keeps) to `Forms.SquareClass` (a port exists exactly when `sq` is a square).

**The stated choice:** the traceless part of `M = [[a, b], [c, d]]` is
`[[(a − d)/2, b], [c, −(a − d)/2]]`. Its square is `(tr² − 4 det)/4`.

**Proved.**
* `keeps_iff_isPort`: `M` keeps the line of a nonzero port `p` exactly when that vector is a
  port of the traceless part.
* `sq_disc`: the square of the traceless part is `(tr M)² − 4 det M`, divided by `4`.
* `no_kept_line`: a non-square gives no kept line.
* `one_kept_line`: square `0`, and the traceless part not zero, gives exactly one kept line.
* `two_kept_lines`: a nonzero square gives exactly two kept lines, not the same line.
* `rat_hasPort`: over `ℚ` the existence of a kept line is `PortDecide.hasPort` of the traceless part.

Not built here: the scalar matrix, which keeps every line, and the Petrov names of the three counts.
-/

namespace ObeliskV6.Bridges.PortSquareClass

open Obelisk.ExteriorField
open ObeliskV6.Bridges.PortStabiliser
open ObeliskV6.Forms.SquareClass
open ObeliskV6.Forms.HarmonicQuadruple (M2)
open Lean.Grind

variable {α : Type} [Field α]

/-- The traceless part of a `2 × 2` matrix. -/
noncomputable def tracelessPart (M : M2 α) : T α :=
  ⟨(M.a - M.d) * (2 : α)⁻¹, M.b, M.c⟩

/-- The traceless part is zero. -/
def Vanishes (A : T α) : Prop := A.a = 0 ∧ A.b = 0 ∧ A.c = 0

theorem keeps_iff_isPort (M : M2 α) (p : Port α) (h2 : (2 : α) ≠ 0) (hp : p.u ≠ 0 ∨ p.v ≠ 0) :
    Keeps M p ↔ IsPort (tracelessPart M) p.u p.v := by
  have h2i : (2 : α) * (2 : α)⁻¹ = 1 := Field.mul_inv_cancel h2
  simp only [Keeps, app, bracket, IsPort, T.fixPoly, tracelessPart] at *
  constructor
  · intro h
    refine ⟨hp, ?_⟩
    grind
  · intro h
    grind

theorem sq_disc (M : M2 α) (h2 : (2 : α) ≠ 0) :
    (tracelessPart M).sq * 4 = (M.a + M.d) * (M.a + M.d) - 4 * (M.a * M.d - M.b * M.c) := by
  have h2i : (2 : α) * (2 : α)⁻¹ = 1 := Field.mul_inv_cancel h2
  simp only [tracelessPart, T.sq]
  grind

theorem no_kept_line (M : M2 α) (h2 : (2 : α) ≠ 0)
    (hs : ¬ IsSquare (tracelessPart M).sq) (p : Port α) (hp : p.u ≠ 0 ∨ p.v ≠ 0) :
    ¬ Keeps M p := by
  intro hk
  exact hs (square_of_port _ _ _ ((keeps_iff_isPort M p h2 hp).mp hk))

/-- Square zero and not zero: one line, the kernel line. -/
theorem one_kept_line (M : M2 α) (h2 : (2 : α) ≠ 0)
    (hz : (tracelessPart M).sq = 0) (hn : ¬ Vanishes (tracelessPart M)) :
    ∃ p : Port α, (p.u ≠ 0 ∨ p.v ≠ 0) ∧ Keeps M p ∧
      ∀ q : Port α, (q.u ≠ 0 ∨ q.v ≠ 0) → Keeps M q → bracket p q = 0 := by
  let A := tracelessPart M
  have h2i : (2 : α) * (2 : α)⁻¹ = 1 := Field.mul_inv_cancel h2
  by_cases hb : A.b = 0
  · have ha : A.a = 0 := by
      have hsq : A.a * A.a + A.b * A.c = 0 := by simpa [T.sq] using hz
      grind
    have hc : A.c ≠ 0 := by
      intro hc
      exact hn ⟨ha, hb, hc⟩
    refine ⟨⟨0, 1⟩, Or.inr (by grind), ?_, ?_⟩
    · rw [keeps_iff_isPort M ⟨0, 1⟩ h2 (Or.inr (by grind))]
      refine ⟨Or.inr (by grind), ?_⟩
      simp only [T.fixPoly]
      grind
    · intro q hq hk
      have hport : IsPort A q.u q.v := (keeps_iff_isPort M q h2 hq).mp hk
      have hfix : A.fixPoly q.u q.v = 0 := hport.2
      simp only [T.fixPoly] at hfix
      have hu : q.u = 0 := by grind
      simp only [bracket, hu]
      grind
  · refine ⟨⟨A.b, -A.a⟩, Or.inl hb, ?_, ?_⟩
    · rw [keeps_iff_isPort M ⟨A.b, -A.a⟩ h2 (Or.inl hb)]
      refine ⟨Or.inl hb, ?_⟩
      simp only [T.fixPoly, T.sq] at hz ⊢
      grind
    · intro q hq hk
      have hport : IsPort A q.u q.v := (keeps_iff_isPort M q h2 hq).mp hk
      have hfix : A.fixPoly q.u q.v = 0 := hport.2
      simp only [T.fixPoly, T.sq] at hfix hz
      -- `b · fixPoly = −(a u + b w)²` when `a² + bc = 0`
      have hlin : A.a * q.u + A.b * q.v = 0 := by grind
      simp only [bracket]
      grind

theorem two_kept_lines (M : M2 α) (h2 : (2 : α) ≠ 0) (s : α)
    (hs : (tracelessPart M).sq = s * s) (hs0 : s ≠ 0) :
    ∃ p q : Port α, (p.u ≠ 0 ∨ p.v ≠ 0) ∧ (q.u ≠ 0 ∨ q.v ≠ 0) ∧
      Keeps M p ∧ Keeps M q ∧ bracket p q ≠ 0 ∧
      ∀ r : Port α, (r.u ≠ 0 ∨ r.v ≠ 0) → Keeps M r →
        bracket p r = 0 ∨ bracket q r = 0 := by
  let A := tracelessPart M
  have h2i : (2 : α) * (2 : α)⁻¹ = 1 := Field.mul_inv_cancel h2
  by_cases hc : A.c = 0
  · have ha : A.a ≠ 0 := by
      have hsq : A.a * A.a + A.b * A.c = s * s := by simpa [T.sq] using hs
      grind
    refine ⟨⟨1, 0⟩, ⟨A.b, -(2 * A.a)⟩, Or.inl (by grind), Or.inr ?_, ?_, ?_, ?_, ?_⟩
    · grind
    · rw [keeps_iff_isPort M ⟨1, 0⟩ h2 (Or.inl (by grind))]
      refine ⟨Or.inl (by grind), ?_⟩
      simp only [T.fixPoly]
      grind
    · rw [keeps_iff_isPort M ⟨A.b, -(2 * A.a)⟩ h2 (Or.inr (by grind))]
      refine ⟨Or.inr (by grind), ?_⟩
      simp only [T.fixPoly, T.sq] at hs ⊢
      grind
    · simp only [bracket]
      grind
    · intro r hr hk
      have hfix : A.fixPoly r.u r.v = 0 :=
        ((keeps_iff_isPort M r h2 hr).mp hk).2
      simp only [T.fixPoly] at hfix
      by_cases hw : r.v = 0
      · left
        simp only [bracket, hw]
        grind
      · right
        have hlin : 2 * A.a * r.u + A.b * r.v = 0 := by grind
        simp only [bracket]
        grind
  · refine ⟨⟨A.a + s, A.c⟩, ⟨A.a - s, A.c⟩, Or.inr hc, Or.inr hc, ?_, ?_, ?_, ?_⟩
    · rw [keeps_iff_isPort M ⟨A.a + s, A.c⟩ h2 (Or.inr hc)]
      refine ⟨Or.inr hc, ?_⟩
      simp only [T.fixPoly, T.sq] at hs ⊢
      grind
    · rw [keeps_iff_isPort M ⟨A.a - s, A.c⟩ h2 (Or.inr hc)]
      refine ⟨Or.inr hc, ?_⟩
      simp only [T.fixPoly, T.sq] at hs ⊢
      grind
    · simp only [bracket]
      grind
    · intro r hr hk
      have hfix : A.fixPoly r.u r.v = 0 :=
        ((keeps_iff_isPort M r h2 hr).mp hk).2
      simp only [T.fixPoly, T.sq] at hfix hs
      by_cases hw : r.v = 0
      · have hu : r.u = 0 := by grind
        exact absurd hu (by grind)
      · -- `(c (u/w) − a)² = s²`, so the slope is `(a ± s)/c`
        have hroot :
            A.c * r.u = (A.a + s) * r.v ∨ A.c * r.u = (A.a - s) * r.v := by
          grind
        rcases hroot with hroot | hroot
        · left
          simp only [bracket]
          grind
        · right
          simp only [bracket]
          grind

/-- Over `ℚ`, a kept line exists exactly when `PortDecide` says the traceless part has a port. -/
theorem rat_hasPort (M : M2 Rat) :
    ObeliskV6.Forms.PortDecide.hasPort (tracelessPart M) = true ↔
      ∃ p : Port Rat, (p.u ≠ 0 ∨ p.v ≠ 0) ∧ Keeps M p := by
  have h2 : (2 : Rat) ≠ 0 := by decide
  rw [ObeliskV6.Forms.PortDecide.hasPort_iff]
  constructor
  · rintro ⟨u, w, h⟩
    refine ⟨⟨u, w⟩, h.1, (keeps_iff_isPort M ⟨u, w⟩ h2 h.1).mpr h⟩
  · rintro ⟨p, hp, hk⟩
    exact ⟨p.u, p.v, (keeps_iff_isPort M p h2 hp).mp hk⟩

end ObeliskV6.Bridges.PortSquareClass
