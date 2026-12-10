import ObeliskV6.Forms.HarmonicResponse

/-!
# Forms — responses at the boundary, the boundary as an envelope, and the modular generators

Lean core only. Rational arithmetic.

**1. At the boundary every response is the probe or the merged port.** Normalise a nonzero
square-zero element to `N = [[0, 1], [0, 0]]` and a probe off its port to `x = [0 : 1]`
(`N x = [1 : 0]`, the merged port: kernel = image of `N`, `Traceless.boundary_image_eq_kernel`).
`dilation_stabilises`: every dilation `D = diag(1, λ)`, `λ ≠ 0`, sends `N` to `N/λ` (the same
element up to scale) and fixes the line of `x`: it stabilises the input. `dilation_fixed`: the
directions fixed by `D` with `λ ≠ 1` are exactly `[1 : 0]` and `[0 : 1]`. So
`boundary_response`: a response that is equivariant under these dilations is the probe itself or
the merged port. Off the boundary the stabiliser of the input is finite and allows the harmonic
conjugate (`HarmonicResponse`); on the boundary the dilations leave only these two.

**2. The boundary is the envelope of the planes of wired forms.** For a port `v`, the forms wired
to `v` (`Q(v) = 0`) make a plane `P_v`.
* `wired_outside`: no form of `P_v` is in the interior (`det Q ≤ 0`).
* `wired_contains_square`: `P_v` contains the boundary form `[v, ·]²` (determinant zero).
* `wired_touches_once`: a boundary form in `P_v` is a multiple of `[v, ·]²`: the plane meets the
  boundary along one ray.
* `boundary_in_its_plane`: every boundary form `λℓ²` lies in the plane of its own port.
So the boundary is swept out by the rays `[v, ·]²`, each the line along which its plane `P_v`
touches it, with the interior on one side of every plane: the boundary is the envelope of the
planes `P_v`.

**3. Three ports and the modular generators.** `T = I + N₁`, `U = I + N₂` with
`N₁ = [[0, 1], [0, 0]]`, `N₂ = [[0, 0], [1, 0]]` (both boundary elements, square zero, with the
terminating flows of `Traceless.flow_invertible`). `modular_relations`: `S = T U⁻¹ T` is
`[[0, 1], [−1, 0]]`, `S² = −I`, `(ST)³ = I`: the relations of `SL(2, ℤ)` (that `T`, `U` generate it
is classical, cited, not proved here). `farey_reflections`: harmonic conjugation from
`{0, 1, ∞}` gives `−1` (`{0, ∞}` reflecting `1`), `2` (`{1, ∞}` reflecting `0`) and `1/2`
(`{0, 1}` reflecting `∞`): the first new vertices of the Farey tessellation.

**4. One bit from the two lifts** (`lifts_exchange`): `A` and `−A` have the same ports, with the
eigenvalues `±[P,Q]/2` on them exchanged: an ordered pair of ports is an element together with a
sign, and forgetting the order forgets exactly one binary choice.
-/
namespace ObeliskV6.Forms.BoundaryResponse

open ObeliskV6.Forms.HarmonicQuadruple (M2 bracket det)
open ObeliskV6.Forms.BinaryForm (Same Form)
open ObeliskV6.Forms.BinaryForm.Form
open ObeliskV6.Forms.HarmonicResponse (act NZ respond zeroP infP oneP portElt_eigen)
open ObeliskV6.Forms.PortCrossRatio (portElt)

/-! ## 1. The boundary -/

def dil (l : Rat) : M2 Rat := ⟨1, 0, 0, l⟩
def Nb : M2 Rat := ⟨0, 1, 0, 0⟩

theorem dilation_stabilises (l : Rat) (hl : l ≠ 0) :
    ((dil l).mul Nb).mul ⟨1, 0, 0, 1 / l⟩ = ⟨0, 1 / l, 0, 0⟩ ∧
      Same (act (dil l) zeroP).1 (act (dil l) zeroP).2 0 1 ∧
      act Nb zeroP = infP := by
  simp only [dil, Nb, M2.mul, act, zeroP, infP, Same, M2.mk.injEq, Prod.mk.injEq]
  refine ⟨⟨by grind, by grind, by grind, by grind⟩, by grind, by grind, by grind⟩

theorem dilation_fixed (l : Rat) (hl : l ≠ 1) (y : Rat × Rat)
    (h : Same (act (dil l) y).1 (act (dil l) y).2 y.1 y.2) : y.1 = 0 ∨ y.2 = 0 := by
  simp only [Same, act, dil] at h
  have : (1 - l) * (y.1 * y.2) = 0 := by grind
  rcases Rat.mul_eq_zero.mp this with e | e
  · exact absurd (by grind) hl
  · exact Rat.mul_eq_zero.mp e

/-- **A dilation-equivariant response at the boundary is the probe or the merged port.** -/
theorem boundary_response (y : Rat × Rat) (hy : NZ y)
    (h : Same (act (dil 2) y).1 (act (dil 2) y).2 y.1 y.2) :
    Same y.1 y.2 0 1 ∨ Same y.1 y.2 1 0 := by
  rcases dilation_fixed 2 (by decide) y h with e | e
  · left; simp only [Same]; rw [e]; grind
  · right; simp only [Same]; rw [e]; grind

/-! ## 2. The envelope -/

/-- **A plane of wired forms meets no interior form.** -/
theorem wired_outside (Q : Form) (u w : Rat) (hv : u ≠ 0 ∨ w ≠ 0) (h : Q.val u w = 0) :
    Q.det ≤ 0 := by
  refine Classical.byContradiction fun hn => ?_
  have hs : (ObeliskV6.Forms.Traceless.ofForm Q).sq < 0 := by
    rw [ObeliskV6.Forms.Traceless.sq_ofForm]; grind
  have := ObeliskV6.Forms.Traceless.interior_no_port _ hs u w
    (by rw [ObeliskV6.Forms.Traceless.fixPoly_ofForm]; exact h)
  rcases hv with e | e <;> grind

/-- The boundary form `[v, ·]²`. -/
def sqAt (u w : Rat) : Form := ObeliskV6.Forms.BinaryForm.square 1 (-w) u

theorem wired_contains_square (u w : Rat) :
    (sqAt u w).val u w = 0 ∧ (sqAt u w).det = 0 := by
  refine ⟨?_, ObeliskV6.Forms.BinaryForm.square_is_rank_one _ _ _⟩
  rw [sqAt, ObeliskV6.Forms.BinaryForm.square_val]; grind

/-- Forms with equal values are equal. -/
theorem form_ext (Q R : Form) (h : ∀ u w, Q.val u w = R.val u w) : Q = R := by
  have a := h 1 0; have b := h 0 1; have c := h 1 1
  simp only [val] at a b c
  obtain ⟨t, x, z⟩ := Q; obtain ⟨t', x', z'⟩ := R
  simp only [Form.mk.injEq] at *
  refine ⟨by grind, by grind, by grind⟩

/-- **The plane touches the boundary along one ray.** -/
theorem wired_touches_once (Q : Form) (u w : Rat) (hv : u ≠ 0 ∨ w ≠ 0) (hd : Q.det = 0)
    (hz : ¬ Q.IsZero) (h : Q.val u w = 0) :
    ∃ c : Rat, ∀ u' w', Q.val u' w' = c * (sqAt u w).val u' w' := by
  obtain ⟨lam, p, q, hl, hpq, hf⟩ := ObeliskV6.Forms.BinaryForm.rank_one_is_square Q hd hz
  have hr : p * u + q * w = 0 := by
    rw [hf] at h
    rcases Rat.mul_eq_zero.mp h with e | e
    · exact absurd e hl
    · rcases Rat.mul_eq_zero.mp e with e | e <;> exact e
  -- `(p, q)` is a multiple of `(−w, u)`.
  obtain ⟨κ, hp, hq⟩ : ∃ κ : Rat, p = κ * (-w) ∧ q = κ * u := by
    rcases hv with hu | hw
    · exact ⟨q / u, by grind, by grind⟩
    · exact ⟨-p / w, by grind, by grind⟩
  refine ⟨lam * κ * κ, fun u' w' => ?_⟩
  rw [hf, sqAt, ObeliskV6.Forms.BinaryForm.square_val, hp, hq]; grind

/-- **Every boundary form lies in the plane of its own port.** -/
theorem boundary_in_its_plane (lam p q : Rat) :
    (ObeliskV6.Forms.BinaryForm.square lam p q).val (-q) p = 0 := by
  rw [ObeliskV6.Forms.BinaryForm.square_val]; grind

/-! ## 3. The modular generators -/

def Tm : M2 Int := ⟨1, 1, 0, 1⟩
def Um : M2 Int := ⟨1, 0, 1, 1⟩
def Uinv : M2 Int := ⟨1, 0, -1, 1⟩
def Sm : M2 Int := (Tm.mul Uinv).mul Tm

theorem modular_relations :
    Um.mul Uinv = M2.one ∧ Sm = ⟨0, 1, -1, 0⟩ ∧ Sm.mul Sm = (M2.one : M2 Int).neg ∧
      ((Sm.mul Tm).mul (Sm.mul Tm)).mul (Sm.mul Tm) = M2.one ∧
      (M2.mk (0 : Int) 1 0 0).mul ⟨0, 1, 0, 0⟩ = ⟨0, 0, 0, 0⟩ ∧
      (M2.mk (0 : Int) 0 1 0).mul ⟨0, 0, 1, 0⟩ = ⟨0, 0, 0, 0⟩ := by decide

/-- **Harmonic reflections from `{0, 1, ∞}`.** -/
theorem farey_reflections :
    Same (respond zeroP infP oneP).1 (respond zeroP infP oneP).2 (-1) 1 ∧
      Same (respond oneP infP zeroP).1 (respond oneP infP zeroP).2 2 1 ∧
      Same (respond zeroP oneP infP).1 (respond zeroP oneP infP).2 1 2 := by
  simp only [Same, respond, portElt, zeroP, infP, oneP, ObeliskV6.Forms.Traceless.Traceless.app]
  refine ⟨by grind, by grind, by grind⟩

/-! ## 4. The two lifts -/

theorem lifts_exchange (P Q : Rat × Rat) :
    portElt Q P = portElt P Q ∧
      (portElt P Q).app P.1 P.2 = (bracket P Q / 2 * P.1, bracket P Q / 2 * P.2) ∧
      (portElt Q P).app Q.1 Q.2 = (bracket Q P / 2 * Q.1, bracket Q P / 2 * Q.2) ∧
      bracket Q P = -bracket P Q := by
  refine ⟨ObeliskV6.Forms.PortCrossRatio.portElt_symm Q P, (portElt_eigen P Q).1, (portElt_eigen Q P).1,
    ObeliskV6.Forms.PortCrossRatio.bracket_anti P Q⟩

end ObeliskV6.Forms.BoundaryResponse
