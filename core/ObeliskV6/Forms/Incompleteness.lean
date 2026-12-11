import ObeliskV6.Forms.SquareClass
import ObeliskV6.Forms.Gauss

/-!
# Forms — incompleteness of the diagonal: every field with an interior has a self-description it
cannot close, and closing all of them removes the interior

Lean core only. Continues `ObeliskV6.Forms.SquareClass`, where over any field `F` (`2 ≠ 0`) an
element defeats every self-description of directions exactly when `A²` is not a square
(`escape_iff_not_square`).

* **`obstruction_iff_missing_root`: some element defeats every self-description exactly when some
  element of `F` has no square root.** The witness is `[[0, x], [1, 0]]`, whose square is `x`.
* `closed_no_obstruction`: in a field where everything is a square, no element defeats
  self-description, and `J` has a port (`−1` is a square): there is no interior.
* `interior_incomplete`: if `F` has an interior (`−1` not a square), then `F` has an obstruction.
  Together: **the interior and an unclosable self-description come together; removing every
  obstruction removes the interior.**
* **Adjoining the missing root does not close it** (`gauss_J_port`, `gauss_still_incomplete`): over
  `ℚ` the obstruction is `J` (`−1` is not a square, `SquareClass.rat_negative_not_square`); over
  `ℚ(i)` `J` has the port `[i : 1]`, but `i` itself is not a square in `ℚ(i)` (`i_not_square`: it
  would need `2` to be a rational square, `no_sqrt2`), so `[[0, i], [1, 0]]` defeats every
  self-description there.

Reading. The shape is that of the incompleteness theorems: a system with an interior has a
self-reference it cannot settle; extending the system to settle it leaves another; only the
system that settles all of them (the quadratic closure) has none, and it has no interior left.
This is a theorem about fields and the diagonal of `Diagonal`, not Gödel's theorem about
arithmetic. That `ℚ(i)` is not quadratically closed, and that quadratic closure is an infinite
tower, are classical; the content here is that the diagonal obstruction of the invariants is
exactly the missing square root.
-/
namespace ObeliskV6.Forms.Incompleteness

open Lean.Grind
open ObeliskV6.Forms.SquareClass

section General
variable {F : Type} [Field F]

/-- **Some element defeats every self-description exactly when some element has no square
root.** -/
theorem obstruction_iff_missing_root (h2 : (2 : F) ≠ 0) :
    (∃ A : T F, Diagonal.Escape SameDir (act A)) ↔ ∃ x : F, ¬ IsSquare x := by
  constructor
  · rintro ⟨A, hA⟩
    exact ⟨A.sq, (escape_iff_not_square A h2).mp hA⟩
  · rintro ⟨x, hx⟩
    refine ⟨⟨0, x, 1⟩, (escape_iff_not_square _ h2).mpr ?_⟩
    have : (⟨0, x, 1⟩ : T F).sq = x := by simp only [T.sq]; grind
    rw [this]; exact hx

/-- **Where everything is a square, nothing defeats self-description, and `J` has a port.** -/
theorem closed_no_obstruction (h2 : (2 : F) ≠ 0) (hc : ∀ x : F, IsSquare x) :
    (∀ A : T F, ¬ Diagonal.Escape SameDir (act A)) ∧ ∃ u w : F, IsPort (J : T F) u w :=
  ⟨fun A hA => (escape_iff_not_square A h2).mp hA (hc _), (J_port_iff h2).mpr (hc _)⟩

/-- **A field with an interior has an obstruction.** -/
theorem interior_incomplete (h2 : (2 : F) ≠ 0) (hi : ¬ IsSquare (-1 : F)) :
    Diagonal.Escape SameDir (act (J : T F)) :=
  (J_escape_iff h2).mpr hi

end General

/-! ## Adjoining `i` does not close it -/

theorem two_dvd_sq (a : Int) (h : 2 ∣ a * a) : 2 ∣ a := by
  have e : a = a % 2 + 2 * (a / 2) := by omega
  have hr : a % 2 = 0 ∨ a % 2 = 1 := by omega
  obtain ⟨m, hm⟩ := h
  generalize a % 2 = r at e hr
  generalize a / 2 = k at e
  subst e
  rcases hr with rfl | rfl
  · exact ⟨k, by omega⟩
  · exfalso
    have : (1 + 2 * k) * (1 + 2 * k) = 2 * (2 * k * k + 2 * k) + 1 := by grind
    omega

theorem no_sqrt2_int (a b : Int) (h : a * a = 2 * (b * b)) : b = 0 := by
  obtain ⟨a', ha⟩ := two_dvd_sq a ⟨b * b, h⟩
  subst ha
  have h2 : b * b = 2 * (a' * a') := by grind
  obtain ⟨b', hb'⟩ := two_dvd_sq b ⟨a' * a', h2⟩
  subst hb'
  have h3 : a' * a' = 2 * (b' * b') := by grind
  by_cases z : b' = 0
  · subst z; simp
  · exact absurd (no_sqrt2_int a' b' h3) z
termination_by b.natAbs
decreasing_by
  have e : b.natAbs = 2 * b'.natAbs := by rw [hb', Int.natAbs_mul]; rfl
  have : 0 < b'.natAbs := Int.natAbs_pos.mpr z
  omega

/-- **`2` is not the square of a rational.** -/
theorem no_sqrt2 (q : Rat) : q * q ≠ 2 := by
  intro hq2
  have hself : q = (q.num : Rat) / (q.den : Rat) := by
    rw [← Rat.mkRat_eq_div, Rat.mkRat_self]
  have hd : (q.den : Rat) ≠ 0 := by
    have := q.den_nz
    intro e; apply this; exact_mod_cast e
  rw [hself] at hq2
  have hR : (q.num : Rat) * q.num = 2 * ((q.den : Rat) * q.den) := by grind
  have hZ : q.num * q.num = 2 * ((q.den : Int) * q.den) := by
    apply Rat.intCast_inj.mp
    rw [Rat.intCast_mul, Rat.intCast_mul, Rat.intCast_mul, Rat.intCast_natCast]
    have : ((2 : Int) : Rat) = 2 := rfl
    rw [this]; exact hR
  have := no_sqrt2_int _ _ hZ
  have := q.den_nz
  omega

open ObeliskV6.Forms.Gauss
open ObeliskV6.Forms.Gauss.GQ (I)

theorem I_mul_I : (I : GQ) * I = -1 := by ext <;> simp [I] <;> grind

/-- **`i` is not a square in `ℚ(i)`.** -/
theorem i_not_square : ¬ IsSquare (I : GQ) := by
  rintro ⟨z, hz⟩
  have h1 := congrArg GQ.re hz
  have h2 := congrArg GQ.im hz
  simp [I] at h1 h2
  -- `re² = im²` and `2 re im = 1`
  have hsq : (z.re - z.im) * (z.re + z.im) = 0 := by grind
  rcases Rat.mul_eq_zero.mp hsq with e | e
  · have : z.re = z.im := by grind
    apply no_sqrt2 (2 * z.re)
    grind
  · have him : z.im = -z.re := by grind
    rw [him] at h2
    have e2 : z.re * -z.re + -z.re * z.re = -2 * (z.re * z.re) := by grind
    rw [e2] at h2
    have := ObeliskV6.Forms.BinaryForm.sq_nn z.re
    grind

theorem gauss_two_ne_zero : (2 : GQ) ≠ 0 := by
  intro h; have := congrArg GQ.re h; simp at this

/-- **Over `ℚ(i)`, `J` has a port**: the obstruction of `ℚ` is settled. -/
theorem gauss_J_port : ∃ u w : GQ, IsPort (J : T GQ) u w :=
  (J_port_iff gauss_two_ne_zero).mpr ⟨I, I_mul_I.symm⟩

/-- **But `ℚ(i)` is still incomplete**: `[[0, i], [1, 0]]` defeats every self-description. -/
theorem gauss_still_incomplete :
    Diagonal.Escape SameDir (act (⟨0, I, 1⟩ : T GQ)) := by
  rw [escape_iff_not_square _ gauss_two_ne_zero]
  have : (⟨0, I, 1⟩ : T GQ).sq = I := by simp only [T.sq]; grind
  rw [this]; exact i_not_square

/-- **Over `ℚ` the obstruction is `J`.** -/
theorem rat_J_obstruction : Diagonal.Escape SameDir (act (J : T Rat)) :=
  interior_incomplete (by decide) (rat_negative_not_square (-1) (by decide))

end ObeliskV6.Forms.Incompleteness
