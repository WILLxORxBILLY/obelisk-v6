import ObeliskV6.Forms.ComplexChange

/-!
# Forms — Hermitian 2 × 2 forms: three and one

Lean core only, over the Gaussian rationals (`Forms.Gauss`). Puts back the product `J = XZ` that
the real derivation left out: `Y = iXZ`. The real derivation is the slice `y = 0`.

**1. The algebra.** `X`, `Y`, `Z` square to `I`, pairwise anticommute, and `XYZ = i I`
(`pauli_relations`). `pauliWord (p, i, j) = p X^i Z^j` with `p` a fourth root of unity:
`pauliWord_mul` gives the product rule `(p, i, j)(p', i', j') = (p p' (−1)^{j i'}, i + i', j + j')`,
so the sixteen words form the Pauli group of one qubit (order 16: four phases times the Klein
group of `(i, j)`); `pauli_center`: a word commutes with both `X` and `Z` only when `i = j = 0`,
so the center is the four phases and the quotient is the Klein group of `Forms.HarmonicQuadruple`.
* `herm`: the forms `Q = tI + xX + yY + zZ = [[t + z, x − iy], [x + iy, t − z]]`;
  `herm_iff`: a matrix over `ℚ(i)` is Hermitian (real diagonal, `b = c̄`) exactly when it is one
  of these.
* `det_herm`: `det Q = t² − x² − y² − z²`: three and one.
* `herm_slice`: at `y = 0` the form is the symmetric form `BinaryForm` of `⟨t, x, z⟩`;
  `conj_herm`: entrywise conjugation sends `y` to `−y`, so it fixes exactly the real slice
  (`conj_fixed_iff`).

**2. The parts.** The value of `Q` at `v = (p + qi, r + si)` is the rational
`hval = (t + z)(p² + q²) + (t − z)(r² + s²) + 2x(pr + qs) + 2y(ps − qr)` (`hval_eq`).
* `psd_iff`: `Q` is positive semidefinite exactly when `t ≥ 0` and `det Q ≥ 0`;
  `indefinite_of_det_neg`: `det Q < 0` gives both signs; `posDef_of`: `t > 0`, `det > 0` gives
  positive values off zero.
* `rank_one_outer`: a rank-one form with `t + z ≠ 0` is `(1/(t + z)) w w†` for
  `w = (t + z, x + iy)`; `outer_rank_one`: every `w w†` is Hermitian with `det = 0` and trace
  `|w|²`. So the rank-one positive forms, up to scale, are the directions of `ℂ²`: the complex
  projective line, a sphere.
* `boundary_angle_iff`: `2⟨Q, I⟩² = ⟨Q, Q⟩⟨I, I⟩` (`cos² = 1/2`) exactly when `det Q = 0`.
* `Z_isotropic_circle`: the isotropic directions of the exterior form `Z` are the `(1, a + bi)`
  with `a² + b² = 1`: a circle. In the real slice only `b = 0`, `a = ±1`: the two real ports.
  So in 3 + 1 an exterior form has a circle of isotropic directions, the boundary one, the
  interior none. The fixed directions of a change (`Forms.ComplexChange`) are a different thing:
  two, one or all, with no interior.
-/
namespace ObeliskV6.Forms.Hermitian

open ObeliskV6.Forms.Gauss
open ObeliskV6.Forms.Gauss.GQ (I conj)
open ObeliskV6.Forms.HarmonicQuadruple (M2)

abbrev MC := M2 GQ

def rq (q : Rat) : GQ := ⟨q, 0⟩

def Ic : MC := ⟨1, 0, 0, 1⟩
def Xc : MC := ⟨0, 1, 1, 0⟩
def Yc : MC := ⟨0, -I, I, 0⟩
def Zc : MC := ⟨1, 0, 0, -1⟩

def smulM (k : GQ) (M : MC) : MC := ⟨k * M.a, k * M.b, k * M.c, k * M.d⟩

theorem hI : I * I = -1 := GQ.I_sq

/-! ## 1. The algebra -/

theorem pauli_relations :
    Xc.mul Xc = Ic ∧ Yc.mul Yc = Ic ∧ Zc.mul Zc = Ic ∧
      Xc.mul Yc = (Yc.mul Xc).neg ∧ Yc.mul Zc = (Zc.mul Yc).neg ∧ Xc.mul Zc = (Zc.mul Xc).neg ∧
      (Xc.mul Yc).mul Zc = smulM I Ic ∧ Yc = smulM I (Xc.mul Zc) := by
  have := hI
  simp only [Xc, Yc, Zc, Ic, smulM, M2.mul, M2.neg, M2.mk.injEq]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;> grind

/-- `p X^i Z^j`. -/
def pauliWord (p : GQ) (i j : Bool) : MC :=
  smulM p ((if i then Xc else Ic).mul (if j then Zc else Ic))

def sgn (b : Bool) : GQ := if b then -1 else 1

/-- **The product rule of the Pauli group.** -/
theorem pauliWord_mul (p p' : GQ) (i j i' j' : Bool) :
    (pauliWord p i j).mul (pauliWord p' i' j') =
      pauliWord (p * p' * sgn (j && i')) (xor i i') (xor j j') := by
  cases i <;> cases j <;> cases i' <;> cases j' <;>
    simp only [pauliWord, sgn, Xc, Zc, Ic, smulM, M2.mul, M2.mk.injEq, Bool.and_true,
      Bool.and_false, Bool.true_and, Bool.false_and, Bool.xor_true, Bool.xor_false, Bool.not_true,
      Bool.not_false, ite_true, ite_false] <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- The phases `1, i, −1, −i` close under the product rule: sixteen words. -/
theorem phases_close (p p' : GQ) (hp : p = 1 ∨ p = I ∨ p = -1 ∨ p = -I)
    (hp' : p' = 1 ∨ p' = I ∨ p' = -1 ∨ p' = -I) (b : Bool) :
    let q := p * p' * sgn b
    q = 1 ∨ q = I ∨ q = -1 ∨ q = -I := by
  have := hI
  intro q
  rcases hp with rfl | rfl | rfl | rfl <;> rcases hp' with rfl | rfl | rfl | rfl <;> cases b <;>
    simp only [q, sgn] <;> first
      | (left; grind) | (right; left; grind) | (right; right; left; grind) | (right; right; right; grind)

/-- **The center is the phases.** A word commutes with `X` and with `Z` only when `i = j = 0`. -/
theorem pauli_center (i j : Bool)
    (hX : (pauliWord 1 i j).mul Xc = Xc.mul (pauliWord 1 i j))
    (hZ : (pauliWord 1 i j).mul Zc = Zc.mul (pauliWord 1 i j)) : i = false ∧ j = false := by
  cases i <;> cases j <;>
    simp only [pauliWord, Xc, Zc, Ic, smulM, M2.mul, M2.mk.injEq, ite_true, ite_false,
      Bool.false_eq_true] at hX hZ
  · exact ⟨rfl, rfl⟩
  all_goals exfalso
  all_goals simp only [GQ.ext_iff] at hX hZ
  all_goals simp at hX hZ
  all_goals grind

/-! ## Hermitian forms -/

/-- `tI + xX + yY + zZ`. -/
def herm (t x y z : Rat) : MC := ⟨rq (t + z), ⟨x, -y⟩, ⟨x, y⟩, rq (t - z)⟩

theorem herm_eq (t x y z : Rat) :
    herm t x y z = ⟨rq t * Ic.a + rq x * Xc.a + rq y * Yc.a + rq z * Zc.a,
      rq t * Ic.b + rq x * Xc.b + rq y * Yc.b + rq z * Zc.b,
      rq t * Ic.c + rq x * Xc.c + rq y * Yc.c + rq z * Zc.c,
      rq t * Ic.d + rq x * Xc.d + rq y * Yc.d + rq z * Zc.d⟩ := by
  simp only [herm, rq, Ic, Xc, Yc, Zc, M2.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;> simp [GQ.I] <;> grind

def IsHerm (M : MC) : Prop := M.a.im = 0 ∧ M.d.im = 0 ∧ M.b = conj M.c

theorem herm_iff (M : MC) : IsHerm M ↔ ∃ t x y z, M = herm t x y z := by
  constructor
  · rintro ⟨ha, hd, hb⟩
    refine ⟨(M.a.re + M.d.re) / 2, M.c.re, M.c.im, (M.a.re - M.d.re) / 2, ?_⟩
    obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨d1, d2⟩⟩ := M
    simp only [GQ.ext_iff, conj] at ha hd hb
    simp only [herm, rq, M2.mk.injEq, GQ.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (try constructor) <;> grind
  · rintro ⟨t, x, y, z, rfl⟩
    exact ⟨rfl, rfl, by simp [herm, conj]⟩

def detM (M : MC) : GQ := M.a * M.d - M.b * M.c

/-- **Three and one.** -/
theorem det_herm (t x y z : Rat) : detM (herm t x y z) = rq (t * t - x * x - y * y - z * z) := by
  simp only [detM, herm, rq]; ext <;> simp <;> grind

/-- The real slice is `BinaryForm`. -/
theorem herm_slice (t x z : Rat) :
    herm t x 0 z = ⟨rq (ObeliskV6.Forms.BinaryForm.Form.matrix ⟨t, x, z⟩).a,
      rq (ObeliskV6.Forms.BinaryForm.Form.matrix ⟨t, x, z⟩).b,
      rq (ObeliskV6.Forms.BinaryForm.Form.matrix ⟨t, x, z⟩).c,
      rq (ObeliskV6.Forms.BinaryForm.Form.matrix ⟨t, x, z⟩).d⟩ := by
  simp only [herm, rq, ObeliskV6.Forms.BinaryForm.Form.matrix, M2.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [GQ.ext_iff]

def conjM (M : MC) : MC := ⟨conj M.a, conj M.b, conj M.c, conj M.d⟩

theorem conj_herm (t x y z : Rat) : conjM (herm t x y z) = herm t x (-y) z := by
  simp only [conjM, herm, rq, conj, M2.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [GQ.ext_iff]

theorem conj_fixed_iff (t x y z : Rat) : conjM (herm t x y z) = herm t x y z ↔ y = 0 := by
  rw [conj_herm]
  constructor
  · intro h; have := congrArg (fun M : MC => M.c.im) h; simp [herm] at this <;> grind
  · rintro rfl; simp

/-! ## 2. The parts -/

/-- The value `v† Q v` at `v = (p + qi, r + si)`, a rational. -/
def hval (t x y z p q r s : Rat) : Rat :=
  (t + z) * (p * p + q * q) + (t - z) * (r * r + s * s) + 2 * x * (p * r + q * s) +
    2 * y * (p * s - q * r)

/-- `hval` is `v† Q v`. -/
theorem hval_eq (t x y z p q r s : Rat) :
    let v1 : GQ := ⟨p, q⟩
    let v2 : GQ := ⟨r, s⟩
    let Q := herm t x y z
    conj v1 * (Q.a * v1 + Q.b * v2) + conj v2 * (Q.c * v1 + Q.d * v2) =
      rq (hval t x y z p q r s) := by
  intro v1 v2 Q
  simp only [v1, v2, Q, herm, rq, hval, conj]; ext <;> simp <;> grind

theorem sqnn (a : Rat) : 0 ≤ a * a := ObeliskV6.Forms.BinaryForm.sq_nn a

/-- `(t + z) v†Qv` is a sum of two squares plus `det · |v₂|²`. -/
theorem complete (t x y z p q r s : Rat) :
    (t + z) * hval t x y z p q r s =
      ((t + z) * p + x * r + y * s) * ((t + z) * p + x * r + y * s) +
        ((t + z) * q + x * s - y * r) * ((t + z) * q + x * s - y * r) +
        (t * t - x * x - y * y - z * z) * (r * r + s * s) := by
  simp only [hval]; grind

theorem complete' (t x y z p q r s : Rat) :
    (t - z) * hval t x y z p q r s =
      ((t - z) * r + x * p - y * q) * ((t - z) * r + x * p - y * q) +
        ((t - z) * s + x * q + y * p) * ((t - z) * s + x * q + y * p) +
        (t * t - x * x - y * y - z * z) * (p * p + q * q) := by
  simp only [hval]; grind

def PSD (t x y z : Rat) : Prop := ∀ p q r s, 0 ≤ hval t x y z p q r s

open ObeliskV6.Forms.BinaryForm (mul_pos')

theorem psd_iff (t x y z : Rat) :
    PSD t x y z ↔ 0 ≤ t ∧ 0 ≤ t * t - x * x - y * y - z * z := by
  constructor
  · intro h
    have a := h 1 0 0 0; have b := h 0 0 1 0
    simp only [hval] at a b
    refine ⟨by grind, ?_⟩
    refine Classical.byContradiction fun hd => ?_
    by_cases hp : 0 < t + z
    · -- `v = (x, −(t + z), ...)`-type witness: `p = −x, r = t + z, s = −y`-style.
      have c := h (-x) y (t + z) 0
      have e := complete t x y z (-x) y (t + z) 0
      have : 0 ≤ (t + z) * hval t x y z (-x) y (t + z) 0 := Rat.mul_nonneg (by grind) c
      have s1 : ((t + z) * -x + x * (t + z) + y * 0) = 0 := by grind
      have s2 : ((t + z) * y + x * 0 - y * (t + z)) = 0 := by grind
      rw [s1, s2] at e
      have := mul_pos' ((t + z) * (t + z)) (-(t * t - x * x - y * y - z * z))
        (mul_pos' _ _ hp hp) (by grind)
      grind
    · by_cases hm : 0 < t - z
      · have c := h (t - z) 0 (-x) (-y)
        have e := complete' t x y z (t - z) 0 (-x) (-y)
        have : 0 ≤ (t - z) * hval t x y z (t - z) 0 (-x) (-y) := Rat.mul_nonneg (by grind) c
        have s1 : ((t - z) * -x + x * (t - z) - y * 0) = 0 := by grind
        have s2 : ((t - z) * -y + x * 0 + y * (t - z)) = 0 := by grind
        rw [s1, s2] at e
        have := mul_pos' ((t - z) * (t - z)) (-(t * t - x * x - y * y - z * z))
          (mul_pos' _ _ hm hm) (by grind)
        grind
      · have ht : t = 0 := by grind
        have hz : z = 0 := by grind
        subst ht hz
        have c1 := h 1 0 (-x) (-y)
        simp only [hval] at c1
        have := sqnn x; have := sqnn y
        have : x * x + y * y = 0 := by grind
        grind
  · rintro ⟨ht, hd⟩ p q r s
    by_cases hp : 0 < t + z
    · have e := complete t x y z p q r s
      have s1 := sqnn ((t + z) * p + x * r + y * s)
      have s2 := sqnn ((t + z) * q + x * s - y * r)
      have s3 := Rat.mul_nonneg hd (show 0 ≤ r * r + s * s by have := sqnn r; have := sqnn s; grind)
      refine Classical.byContradiction fun hn => ?_
      have := mul_pos' (t + z) (-hval t x y z p q r s) hp (by grind)
      grind
    · by_cases hm : 0 < t - z
      · have e := complete' t x y z p q r s
        have s1 := sqnn ((t - z) * r + x * p - y * q)
        have s2 := sqnn ((t - z) * s + x * q + y * p)
        have s3 := Rat.mul_nonneg hd (show 0 ≤ p * p + q * q by have := sqnn p; have := sqnn q; grind)
        refine Classical.byContradiction fun hn => ?_
        have := mul_pos' (t - z) (-hval t x y z p q r s) hm (by grind)
        grind
      · have ht0 : t = 0 := by grind
        have hz : z = 0 := by grind
        subst ht0 hz
        have := sqnn x; have := sqnn y
        have hx : x * x = 0 := by grind
        have hy : y * y = 0 := by grind
        have hx0 : x = 0 := by rcases Rat.mul_eq_zero.mp hx with e | e <;> exact e
        have hy0 : y = 0 := by rcases Rat.mul_eq_zero.mp hy with e | e <;> exact e
        subst hx0 hy0
        simp only [hval]; grind

/-- **An exterior form takes both signs.** -/
theorem indefinite_of_det_neg (t x y z : Rat) (hd : t * t - x * x - y * y - z * z < 0) :
    (∃ p q r s, 0 < hval t x y z p q r s) ∧ (∃ p q r s, hval t x y z p q r s < 0) := by
  have hn : ¬ PSD t x y z := fun h => by have := ((psd_iff t x y z).mp h).2; grind
  have hn' : ¬ PSD (-t) (-x) (-y) (-z) := fun h => by have := ((psd_iff _ _ _ _).mp h).2; grind
  have neg : ∀ p q r s, hval (-t) (-x) (-y) (-z) p q r s = -hval t x y z p q r s := by
    intro p q r s; simp only [hval]; grind
  constructor
  · refine Classical.byContradiction fun h => hn' fun p q r s => ?_
    rw [neg]
    refine Classical.byContradiction fun h' => h ⟨p, q, r, s, by grind⟩
  · refine Classical.byContradiction fun h => hn fun p q r s => ?_
    exact Classical.byContradiction fun h' => h ⟨p, q, r, s, by grind⟩

/-- `w w†`. -/
def outer (w1 w2 : GQ) : MC := ⟨w1 * conj w1, w1 * conj w2, w2 * conj w1, w2 * conj w2⟩

/-- **Every `w w†` is a Hermitian rank-one form with trace `|w|²`.** -/
theorem outer_rank_one (w1 w2 : GQ) :
    IsHerm (outer w1 w2) ∧ detM (outer w1 w2) = 0 ∧
      (outer w1 w2).a + (outer w1 w2).d = rq (GQ.normSq w1 + GQ.normSq w2) := by
  simp only [IsHerm, outer, detM, rq, GQ.normSq, conj]
  refine ⟨⟨by simp; grind, by simp; grind, by ext <;> simp <;> grind⟩, by ext <;> simp <;> grind,
    by ext <;> simp <;> grind⟩

/-- **A rank-one form is `(1/(t + z)) w w†`.** -/
theorem rank_one_outer (t x y z : Rat) (hd : t * t - x * x - y * y - z * z = 0)
    (hp : t + z ≠ 0) :
    herm t x y z = smulM (rq (1 / (t + z))) (outer (rq (t + z)) ⟨x, y⟩) := by
  simp only [herm, smulM, outer, rq, conj, M2.mk.injEq]
  have e : (x * x + y * y) / (t + z) = t - z := by
    have : x * x + y * y = (t + z) * (t - z) := by grind
    rw [this]; grind
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;> simp <;> grind

/-- **`cos² = 1/2` exactly on the boundary.** -/
theorem boundary_angle_iff (t x y z : Rat) :
    2 * (t * t) = (t * t + x * x + y * y + z * z) * 1 ↔ t * t - x * x - y * y - z * z = 0 := by
  constructor <;> intro h <;> grind

/-- **The exterior form `Z` has a circle of isotropic directions.** -/
theorem Z_isotropic_circle (a b : Rat) :
    hval 0 0 0 1 1 0 a b = 0 ↔ a * a + b * b = 1 := by
  simp only [hval]; constructor <;> intro h <;> grind

theorem Z_real_isotropic (a : Rat) : hval 0 0 0 1 1 0 a 0 = 0 ↔ a = 1 ∨ a = -1 := by
  rw [Z_isotropic_circle]
  constructor
  · intro h
    have : (a - 1) * (a + 1) = 0 := by grind
    rcases Rat.mul_eq_zero.mp this with e | e
    · left; grind
    · right; grind
  · rintro (rfl | rfl) <;> grind

end ObeliskV6.Forms.Hermitian
