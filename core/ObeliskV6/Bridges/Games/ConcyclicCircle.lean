import ObeliskV6.Bridges.Games.ComplexPorts

/-!
# Join: a cross-ratio is real exactly when the four directions lie on one circle

Lean core only, over the Gaussian rationals `ℚ(i)` (`Forms.Gauss`); polynomial identities are
closed by `grind`.

**Setting.** A direction of `ℚ(i)²` is `P = (u, w)`. A circle (or line) of directions is the zero
set of a Hermitian form `H = [[A, (X + iY)/2], [(X − iY)/2, D]]`,
`H(P) = A|u|² + X Re(u w̄) + Y Im(u w̄) + D|w|²` (`Herm`, `hval`). `Bridges.Games.ComplexPorts`
calls four directions concyclic when `num · conj(den)`, the cross-ratio times `|den|²`, is real
(`ComplexPorts.Concyclic`). Here the circle itself is built.

**Theorems.**
* `im_ratio_eq_det`: `Im(num · conj(den))` is exactly the determinant of the `4 × 4` matrix whose
  rows are `(|u|², Re(u w̄), Im(u w̄), |w|²)` of the four directions.
* `circ_through`: the cofactor form `circ a b c` vanishes at `a`, `b` and `c`; `circ_at`: its value at
  `d` is that determinant.
* `circ_det`: `det (circ a b c) = −¼ |[a, b]|² |[b, c]|² |[c, a]|²`. So for three distinct directions
  the form through them is exterior (`det < 0`, `circ_exterior`): a genuine circle, the circle of
  isotropic directions of an exterior Hermitian form (`Forms.Hermitian`).
* `concyclic_iff_on_circ`: for three distinct directions `a, b, c`, the cross-ratio of `a, b, c, d`
  is real exactly when `d` lies on the circle through `a, b, c`.
* `concyclic_iff`: for three distinct directions, the cross-ratio is real exactly when some
  nonzero Hermitian form vanishes at all four directions.
-/

namespace ObeliskV6.Bridges.Games.ConcyclicCircle

open ObeliskV6.Forms.Gauss ObeliskV6.Forms.ComplexChange ObeliskV6.Bridges.Games.ComplexPorts
open ObeliskV6.Forms.Gauss.GQ (conj)

/-! ## Generic `4 × 4` determinants -/

/-- A row of four rationals. -/
structure R4 where
  a : Rat
  b : Rat
  c : Rat
  d : Rat

def dot (r h : R4) : Rat := r.a * h.a + r.b * h.b + r.c * h.c + r.d * h.d

/-- The signed `3 × 3` minors of three rows: the cofactors of a fourth row. -/
def cof (r1 r2 r3 : R4) : R4 :=
  ⟨-(r1.b * (r2.c * r3.d - r2.d * r3.c) - r1.c * (r2.b * r3.d - r2.d * r3.b) +
      r1.d * (r2.b * r3.c - r2.c * r3.b)),
    r1.a * (r2.c * r3.d - r2.d * r3.c) - r1.c * (r2.a * r3.d - r2.d * r3.a) +
      r1.d * (r2.a * r3.c - r2.c * r3.a),
    -(r1.a * (r2.b * r3.d - r2.d * r3.b) - r1.b * (r2.a * r3.d - r2.d * r3.a) +
      r1.d * (r2.a * r3.b - r2.b * r3.a)),
    r1.a * (r2.b * r3.c - r2.c * r3.b) - r1.b * (r2.a * r3.c - r2.c * r3.a) +
      r1.c * (r2.a * r3.b - r2.b * r3.a)⟩

/-- The determinant, expanded along the fourth row. -/
def det4 (r1 r2 r3 r4 : R4) : Rat := dot r4 (cof r1 r2 r3)

theorem cof_dot (r1 r2 r3 : R4) :
    dot r1 (cof r1 r2 r3) = 0 ∧ dot r2 (cof r1 r2 r3) = 0 ∧ dot r3 (cof r1 r2 r3) = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [dot, cof] <;> grind

/-- Cramer: `h_k · det M` is the determinant with column `k` replaced by `M h`. -/
theorem kernel_det (r1 r2 r3 r4 h : R4)
    (h1 : dot r1 h = 0) (h2 : dot r2 h = 0) (h3 : dot r3 h = 0) (h4 : dot r4 h = 0) :
    h.a * det4 r1 r2 r3 r4 = 0 ∧ h.b * det4 r1 r2 r3 r4 = 0 ∧ h.c * det4 r1 r2 r3 r4 = 0 ∧
      h.d * det4 r1 r2 r3 r4 = 0 := by
  simp only [dot] at h1 h2 h3 h4
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [det4, dot, cof] <;> grind

theorem det_zero_of_kernel (r1 r2 r3 r4 h : R4) (hne : h ≠ ⟨0, 0, 0, 0⟩)
    (h1 : dot r1 h = 0) (h2 : dot r2 h = 0) (h3 : dot r3 h = 0) (h4 : dot r4 h = 0) :
    det4 r1 r2 r3 r4 = 0 := by
  obtain ⟨ka, kb, kc, kd⟩ := kernel_det r1 r2 r3 r4 h h1 h2 h3 h4
  apply Classical.byContradiction; intro hD
  apply hne
  have e : ∀ x : Rat, x * det4 r1 r2 r3 r4 = 0 → x = 0 := fun x hx =>
    (Rat.mul_eq_zero.mp hx).elim id (fun e => absurd e hD)
  cases h with
  | mk a b c d => simp only at ka kb kc kd; rw [e a ka, e b kb, e c kc, e d kd]

/-! ## Directions and Hermitian forms -/

/-- The row `(|u|², Re(u w̄), Im(u w̄), |w|²)` of a direction. -/
def row (P : PC) : R4 :=
  ⟨GQ.normSq P.1, (P.1 * conj P.2).re, (P.1 * conj P.2).im, GQ.normSq P.2⟩

/-- A Hermitian form `[[A, (X + iY)/2], [(X − iY)/2, D]]`, stored as `(A, X, Y, D)`. -/
abbrev Herm := R4

/-- Its value at a direction. -/
def hval (h : Herm) (P : PC) : Rat := dot (row P) h

/-- Its determinant `AD − (X² + Y²)/4`. -/
def hdet (h : Herm) : Rat := h.a * h.d - (h.b * h.b + h.c * h.c) / 4

/-- The circle through three directions. -/
def circ (a b c : PC) : Herm := cof (row a) (row b) (row c)

theorem circ_through (a b c : PC) : hval (circ a b c) a = 0 ∧ hval (circ a b c) b = 0 ∧
    hval (circ a b c) c = 0 := cof_dot _ _ _

theorem circ_at (a b c d : PC) :
    hval (circ a b c) d = det4 (row a) (row b) (row c) (row d) := rfl

set_option maxRecDepth 100000 in
/-- **The imaginary part of the cross-ratio is the circle determinant.** -/
theorem im_ratio_eq_det (a b c d : PC) :
    (ratio a b c d).im = det4 (row a) (row b) (row c) (row d) := by
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩ := a
  obtain ⟨⟨b1, b2⟩, ⟨b3, b4⟩⟩ := b
  obtain ⟨⟨c1, c2⟩, ⟨c3, c4⟩⟩ := c
  obtain ⟨⟨d1, d2⟩, ⟨d3, d4⟩⟩ := d
  simp only [ratio, crossNumC, crossDenC, br, det4, dot, cof, row, GQ.normSq, conj, GQ.mul_re,
    GQ.mul_im, GQ.sub_re, GQ.sub_im]
  grobner

/-- The dual form on rows, `B*(r, s) = (r.a s.d + r.d s.a)/2 − r.b s.b − r.c s.c`: rows of
directions are its null vectors. -/
def bs (r s : R4) : Rat := (r.a * s.d + r.d * s.a) / 2 - r.b * s.b - r.c * s.c

/-- The determinant of a symmetric `3 × 3` matrix. -/
def det3s (x y z p q r : Rat) : Rat :=
  x * (y * z - r * r) - p * (p * z - r * q) + q * (p * r - y * q)

/-- The form of the cofactors is minus the Gram determinant of the three rows. -/
theorem hdet_cof (r1 r2 r3 : R4) :
    hdet (cof r1 r2 r3) =
      -det3s (bs r1 r1) (bs r2 r2) (bs r3 r3) (bs r1 r2) (bs r1 r3) (bs r2 r3) := by
  simp only [hdet, cof, det3s, bs]
  grobner

theorem bs_row_self (a : PC) : bs (row a) (row a) = 0 := by
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩ := a
  simp only [bs, row, GQ.normSq, conj, GQ.mul_re, GQ.mul_im]
  grobner

theorem bs_row (a b : PC) : bs (row a) (row b) = GQ.normSq (br a b) / 2 := by
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩ := a
  obtain ⟨⟨b1, b2⟩, ⟨b3, b4⟩⟩ := b
  simp only [bs, row, br, GQ.normSq, conj, GQ.mul_re, GQ.mul_im, GQ.sub_re, GQ.sub_im]
  grobner

theorem normSq_br_symm (a b : PC) : GQ.normSq (br b a) = GQ.normSq (br a b) := by
  simp only [br, GQ.normSq, GQ.mul_re, GQ.mul_im, GQ.sub_re, GQ.sub_im]
  grobner

/-- **The circle through three directions has determinant `−¼ |[a,b]|² |[b,c]|² |[c,a]|²`.** -/
theorem circ_det (a b c : PC) :
    hdet (circ a b c) = -(1 / 4) * GQ.normSq (br a b) * GQ.normSq (br b c) * GQ.normSq (br c a) := by
  unfold circ
  rw [hdet_cof, bs_row_self, bs_row_self, bs_row_self, bs_row, bs_row, bs_row,
    normSq_br_symm a c]
  simp only [det3s]
  grobner

theorem normSq_pos (z : GQ) (h : z ≠ 0) : 0 < GQ.normSq z := by
  unfold GQ.normSq
  have : z.re ≠ 0 ∨ z.im ≠ 0 := by
    apply Classical.byContradiction; intro hc
    apply h; ext
    · exact Classical.byContradiction fun e => hc (Or.inl e)
    · exact Classical.byContradiction fun e => hc (Or.inr e)
  have sq : ∀ x : Rat, 0 ≤ x * x := fun x => by
    by_cases hx : x < 0
    · have := Rat.mul_pos (show 0 < -x by grind) (show 0 < -x by grind); grind
    · exact Rat.mul_nonneg (by grind) (by grind)
  have sqp : ∀ x : Rat, x ≠ 0 → 0 < x * x := fun x hx => by
    by_cases h' : x < 0
    · have := Rat.mul_pos (show 0 < -x by grind) (show 0 < -x by grind); grind
    · exact Rat.mul_pos (by grind) (by grind)
  rcases this with h1 | h1
  · have := sqp _ h1; have := sq z.im; grind
  · have := sqp _ h1; have := sq z.re; grind

/-- **For three distinct directions the form through them is exterior: a genuine circle.** -/
theorem circ_exterior (a b c : PC) (hab : br a b ≠ 0) (hbc : br b c ≠ 0) (hca : br c a ≠ 0) :
    hdet (circ a b c) < 0 := by
  rw [circ_det]
  have p1 := normSq_pos _ hab
  have p2 := normSq_pos _ hbc
  have p3 := normSq_pos _ hca
  have := Rat.mul_pos (Rat.mul_pos p1 p2) p3
  grind

theorem circ_ne_zero (a b c : PC) (hab : br a b ≠ 0) (hbc : br b c ≠ 0) (hca : br c a ≠ 0) :
    circ a b c ≠ ⟨0, 0, 0, 0⟩ := by
  intro h
  have := circ_exterior a b c hab hbc hca
  rw [h] at this
  unfold hdet at this
  grind

/-- **The cross-ratio is real exactly when the fourth direction is on the circle through the
other three.** -/
theorem concyclic_iff_on_circ (a b c d : PC) :
    Concyclic a b c d ↔ hval (circ a b c) d = 0 := by
  unfold Concyclic; rw [im_ratio_eq_det, circ_at]

/-- **For three distinct directions: the cross-ratio is real exactly when one nonzero Hermitian
form vanishes at all four.** -/
theorem concyclic_iff (a b c d : PC) (hab : br a b ≠ 0) (hbc : br b c ≠ 0) (hca : br c a ≠ 0) :
    Concyclic a b c d ↔ ∃ h : Herm, h ≠ ⟨0, 0, 0, 0⟩ ∧ hval h a = 0 ∧ hval h b = 0 ∧
      hval h c = 0 ∧ hval h d = 0 := by
  constructor
  · intro hc
    exact ⟨circ a b c, circ_ne_zero a b c hab hbc hca, (circ_through a b c).1,
      (circ_through a b c).2.1, (circ_through a b c).2.2, (concyclic_iff_on_circ a b c d).mp hc⟩
  · rintro ⟨h, hne, ha, hb, hc, hd⟩
    unfold Concyclic; rw [im_ratio_eq_det]
    exact det_zero_of_kernel _ _ _ _ h hne ha hb hc hd

end ObeliskV6.Bridges.Games.ConcyclicCircle
