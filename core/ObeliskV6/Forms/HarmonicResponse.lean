import ObeliskV6.Forms.PortCrossRatio

/-!
# Forms — every exterior element is a harmonic conjugation, and the symmetry forces it

Lean core only. Rational arithmetic. Directions are nonzero pairs read up to scale
(`BinaryForm.Same`); `[P, Q]` is `HarmonicQuadruple.bracket`.

**1. The response of an element.** A traceless `A` acts on directions by `[v] ↦ [Av]`
(`respond`). `response_involution`: `A(Av) = sq A · v`, so for `sq A ≠ 0` this is an involution of
the projective line. `response_fixed_iff_port`: its fixed directions are exactly the ports of `A`.
For the exterior element with ports `P`, `Q` (`PortCrossRatio.portElt`): `portElt_eigen`,
`A P = ([P,Q]/2) P` and `A Q = −([P,Q]/2) Q`; `harmonic_response`: for every `R`,
`[P,R][Q,AR] + [P,AR][Q,R] = 0`: `AR` is the harmonic conjugate of `R` with respect to `P, Q`
(cross-ratio `−1`); `respond_split`: for `R = λQ + μP`, `AR` is on the line of `λQ − μP`.

**2. Uniqueness.** A *response rule* `F(p, q, r)` gives a direction for two ports and a probe.
`response_unique`: if `F` respects directions (it depends only on the lines of its inputs), is
symmetric in the two ports, is equivariant under every invertible rational `2 × 2` matrix (both
signs of determinant), and does not return the probe at the frame `({0, ∞}, 1)`, then `F(p, q, r)` is
the harmonic conjugate `respond p q r` for all distinct `p, q, r`. The proof reduces to the frame,
where `x ↦ 1/x` fixes the input, so the output is `±1`, and `+1` is the probe.

**Which group.** `PGL(2, ℚ)`, determinant of either sign. `swap_frame_det_neg`: a map exchanging
`0` and `∞` and fixing `1` has negative determinant; `frame_stabiliser_scalar`: a map fixing `0`,
`∞` and `1` is a scalar. So the maps of positive determinant fix the frame only trivially, and the
step of the proof that uses `x ↦ 1/x` is unavailable without orientation reversal.
-/
namespace ObeliskV6.Forms.HarmonicResponse

open ObeliskV6.Forms.HarmonicQuadruple (M2 bracket det)
open ObeliskV6.Forms.BinaryForm (Same mlc mdc)
open ObeliskV6.Forms.Traceless
open ObeliskV6.Forms.Traceless.Traceless
open ObeliskV6.Forms.PortCrossRatio (portElt)

/-- The response of `A` to the probe `R`: `[R] ↦ [A R]`. -/
def respond (P Q R : Rat × Rat) : Rat × Rat := (portElt P Q).app R.1 R.2

/-! ## 1. The response of an element -/

theorem response_involution (A : Traceless) (u w : Rat) :
    A.app (A.app u w).1 (A.app u w).2 = (A.sq * u, A.sq * w) := by
  simp only [app, Traceless.sq, Prod.mk.injEq]; constructor <;> grind

theorem response_fixed_iff_port (A : Traceless) (u w : Rat) :
    Same u w (A.app u w).1 (A.app u w).2 ↔ A.fixPoly u w = 0 :=
  ObeliskV6.Forms.SharedPort.same_app_iff A u w

theorem portElt_eigen (P Q : Rat × Rat) :
    (portElt P Q).app P.1 P.2 = (bracket P Q / 2 * P.1, bracket P Q / 2 * P.2) ∧
      (portElt P Q).app Q.1 Q.2 = (-(bracket P Q / 2) * Q.1, -(bracket P Q / 2) * Q.2) := by
  simp only [portElt, app, bracket, Prod.mk.injEq]
  refine ⟨⟨by grind, by grind⟩, ⟨by grind, by grind⟩⟩

/-- **Harmonic conjugation.** `[P,R][Q,S] + [P,S][Q,R] = 0` for `S = A R`. -/
theorem harmonic_response (P Q R : Rat × Rat) :
    bracket P R * bracket Q (respond P Q R) + bracket P (respond P Q R) * bracket Q R = 0 := by
  simp only [respond, portElt, app, bracket]; grind

/-- For `R = λQ + μP`, the response is on the line of `λQ − μP`. -/
theorem respond_split (P Q : Rat × Rat) (l m : Rat) :
    respond P Q (l * Q.1 + m * P.1, l * Q.2 + m * P.2) =
      (bracket P Q / 2 * (m * P.1 - l * Q.1), bracket P Q / 2 * (m * P.2 - l * Q.2)) := by
  simp only [respond, portElt, app, bracket, Prod.mk.injEq]; constructor <;> grind

/-! ## 2. Uniqueness -/

def act (g : M2 Rat) (v : Rat × Rat) : Rat × Rat := (g.a * v.1 + g.b * v.2, g.c * v.1 + g.d * v.2)

def NZ (v : Rat × Rat) : Prop := v.1 ≠ 0 ∨ v.2 ≠ 0

def zeroP : Rat × Rat := (0, 1)
def infP : Rat × Rat := (1, 0)
def oneP : Rat × Rat := (1, 1)
def swapM : M2 Rat := ⟨0, 1, 1, 0⟩

/-- A response rule and its four properties. -/
structure ResponseRule (F : Rat × Rat → Rat × Rat → Rat × Rat → Rat × Rat) : Prop where
  /-- It depends only on the lines of its inputs. -/
  lines : ∀ p q r p' q' r', NZ p → NZ q → NZ r → NZ p' → NZ q' → NZ r' →
    Same p.1 p.2 p'.1 p'.2 → Same q.1 q.2 q'.1 q'.2 → Same r.1 r.2 r'.1 r'.2 →
    Same (F p q r).1 (F p q r).2 (F p' q' r').1 (F p' q' r').2
  /-- The two ports are interchangeable. -/
  symm : ∀ p q r, Same (F p q r).1 (F p q r).2 (F q p r).1 (F q p r).2
  /-- It is equivariant under every invertible matrix. -/
  equiv : ∀ g p q r, det g ≠ 0 →
    Same (F (act g p) (act g q) (act g r)).1 (F (act g p) (act g q) (act g r)).2
      (act g (F p q r)).1 (act g (F p q r)).2
  /-- Its output is a direction. -/
  nz : ∀ p q r, NZ (F p q r)
  /-- It does not return the probe at the frame. -/
  nontrivial : ¬ Same (F zeroP infP oneP).1 (F zeroP infP oneP).2 1 1

/-- `Same` is transitive through a direction. -/
theorem same_trans (a b c : Rat × Rat) (hb : NZ b) (h1 : Same a.1 a.2 b.1 b.2)
    (h2 : Same b.1 b.2 c.1 c.2) : Same a.1 a.2 c.1 c.2 := by
  have := ObeliskV6.Forms.PortCrossRatio.same_trans a c b.1 b.2 hb
    (by simp only [bracket, Same] at *; grind) (by simp only [bracket, Same] at *; grind)
  simp only [bracket, Same] at *; grind

/-- At the frame the output is `[1 : −1]`. -/
theorem frame_value (F : Rat × Rat → Rat × Rat → Rat × Rat → Rat × Rat) (hF : ResponseRule F) :
    Same (F zeroP infP oneP).1 (F zeroP infP oneP).2 1 (-1) := by
  have e1 := hF.equiv swapM zeroP infP oneP (by simp only [det, swapM]; grind)
  have s1 : act swapM zeroP = infP := by simp only [act, swapM, zeroP, infP, Prod.mk.injEq]; grind
  have s2 : act swapM infP = zeroP := by simp only [act, swapM, zeroP, infP, Prod.mk.injEq]; grind
  have s3 : act swapM oneP = oneP := by simp only [act, swapM, oneP, Prod.mk.injEq]; grind
  rw [s1, s2, s3] at e1
  have e2 := hF.symm infP zeroP oneP
  -- `s` and `X s` are the same line.
  have hs := same_trans (F zeroP infP oneP) (F infP zeroP oneP) (act swapM (F zeroP infP oneP))
    (hF.nz _ _ _) (by simp only [Same] at e2 ⊢; grind) e1
  have nt := hF.nontrivial
  generalize F zeroP infP oneP = s at *
  simp only [Same, act, swapM] at hs
  have : (s.1 - s.2) * (s.1 + s.2) = 0 := by grind
  rcases Rat.mul_eq_zero.mp this with e | e
  · exact absurd (by simp only [Same]; grind) nt
  · simp only [Same]; grind

/-- **The harmonic conjugate is the only response.** -/
theorem response_unique (F : Rat × Rat → Rat × Rat → Rat × Rat → Rat × Rat) (hF : ResponseRule F)
    (p q r : Rat × Rat) (hp : NZ p) (hq : NZ q) (hpq : bracket p q ≠ 0) (hpr : bracket p r ≠ 0)
    (hrq : bracket r q ≠ 0) :
    Same (F p q r).1 (F p q r).2 (respond p q r).1 (respond p q r).2 := by
  -- `r = λ q + μ p`, and `g = [λq | μp]` carries the frame to `(p, q, r)`.
  let D := bracket p q
  let l := bracket p r / D
  let m := bracket r q / D
  have hD : D ≠ 0 := hpq
  have hl : l ≠ 0 := by simp only [l]; intro e; apply hpr; grind
  have hm : m ≠ 0 := by simp only [m]; intro e; apply hrq; grind
  have hr : r = (l * q.1 + m * p.1, l * q.2 + m * p.2) := by
    simp only [l, m, D, bracket] at *; simp only [Prod.ext_iff]; constructor <;> grind
  let g : M2 Rat := ⟨l * q.1, m * p.1, l * q.2, m * p.2⟩
  have hg : det g ≠ 0 := by
    simp only [det, g]
    have : l * q.1 * (m * p.2) - m * p.1 * (l * q.2) = -(l * m * D) := by simp only [D, bracket]; grind
    rw [this]; intro e
    have : l * m * D = 0 := by grind
    rcases Rat.mul_eq_zero.mp this with e | e
    · rcases Rat.mul_eq_zero.mp e with e | e; exact hl e; exact hm e
    · exact hD e
  have g0 : act g zeroP = (m * p.1, m * p.2) := by simp only [act, g, zeroP, Prod.mk.injEq]; grind
  have g1 : act g infP = (l * q.1, l * q.2) := by simp only [act, g, infP, Prod.mk.injEq]; grind
  have g2 : act g oneP = r := by rw [hr]; simp only [act, g, oneP, Prod.mk.injEq]; grind
  have e := hF.equiv g zeroP infP oneP hg
  rw [g0, g1, g2] at e
  have nzs : ∀ k : Rat, ∀ v : Rat × Rat, k ≠ 0 → NZ v → NZ (k * v.1, k * v.2) := by
    intro k v hk hv
    rcases hv with h | h
    · left; intro e; rcases Rat.mul_eq_zero.mp e with e | e; exact hk e; exact h e
    · right; intro e; rcases Rat.mul_eq_zero.mp e with e | e; exact hk e; exact h e
  have hr0 : NZ r := by
    simp only [NZ]; refine Classical.byContradiction fun h => hpr ?_
    have a : r.1 = 0 := Classical.byContradiction fun e => h (Or.inl e)
    have b : r.2 = 0 := Classical.byContradiction fun e => h (Or.inr e)
    simp only [bracket, a, b]; grind
  -- `F(p, q, r)` is `F(μp, λq, r)`, which is `g s` with `s` on `[1 : −1]`.
  have l1 := hF.lines p q r (m * p.1, m * p.2) (l * q.1, l * q.2) r hp hq hr0 (nzs m p hm hp)
    (nzs l q hl hq) hr0 (by simp only [Same]; grind) (by simp only [Same]; grind)
    (by simp only [Same]; grind)
  have fv := frame_value F hF
  have gs : Same (act g (F zeroP infP oneP)).1 (act g (F zeroP infP oneP)).2
      (act g (1, -1)).1 (act g (1, -1)).2 := by
    generalize F zeroP infP oneP = s at *
    simp only [Same, act] at fv ⊢; grind
  have hgs : act g (1, -1) = (l * q.1 - m * p.1, l * q.2 - m * p.2) := by
    simp only [act, g, Prod.mk.injEq]; grind
  have rs := respond_split p q l m
  rw [← hr] at rs
  -- Chain the lines together.
  have nz1 : NZ (act g (F zeroP infP oneP)) := hF.nz _ _ _ |> fun h => by
    simp only [NZ, act] at h ⊢
    refine Classical.byContradiction fun hn => ?_
    have a : g.a * (F zeroP infP oneP).1 + g.b * (F zeroP infP oneP).2 = 0 :=
      Classical.byContradiction fun e => hn (Or.inl e)
    have b : g.c * (F zeroP infP oneP).1 + g.d * (F zeroP infP oneP).2 = 0 :=
      Classical.byContradiction fun e => hn (Or.inr e)
    have k1 : det g * (F zeroP infP oneP).1 = 0 := by simp only [det]; grind
    have k2 : det g * (F zeroP infP oneP).2 = 0 := by simp only [det]; grind
    rcases h with h | h
    · rcases Rat.mul_eq_zero.mp k1 with e | e; exact hg e; exact h e
    · rcases Rat.mul_eq_zero.mp k2 with e | e; exact hg e; exact h e
  have nzF : NZ (F (m * p.1, m * p.2) (l * q.1, l * q.2) r) := hF.nz _ _ _
  have c1 := same_trans _ _ _ nzF l1 e
  have c2 := same_trans _ _ _ nz1 c1 gs
  rw [hgs] at c2
  rw [rs]
  simp only [Same] at c2 ⊢
  grind

/-! ## Which group -/

/-- A map exchanging `0` and `∞` and fixing `1` has negative determinant. -/
theorem swap_frame_det_neg (g : M2 Rat) (h0 : Same (act g zeroP).1 (act g zeroP).2 1 0)
    (hi : Same (act g infP).1 (act g infP).2 0 1) (h1 : Same (act g oneP).1 (act g oneP).2 1 1)
    (hg : det g ≠ 0) : det g < 0 := by
  simp only [Same, act, zeroP, infP, oneP] at h0 hi h1
  have hd : g.d = 0 := by grind
  have ha : g.a = 0 := by grind
  have hbc : g.b = g.c := by grind
  simp only [det, ha, hd, hbc] at hg ⊢
  have := ObeliskV6.Forms.BinaryForm.sq_pos g.c (by intro e; apply hg; rw [e]; grind)
  grind

/-- A map fixing `0`, `∞` and `1` is a scalar. -/
theorem frame_stabiliser_scalar (g : M2 Rat) (h0 : Same (act g zeroP).1 (act g zeroP).2 0 1)
    (hi : Same (act g infP).1 (act g infP).2 1 0) (h1 : Same (act g oneP).1 (act g oneP).2 1 1) :
    g.b = 0 ∧ g.c = 0 ∧ g.a = g.d := by
  simp only [Same, act, zeroP, infP, oneP] at h0 hi h1
  refine ⟨by grind, by grind, by grind⟩

end ObeliskV6.Forms.HarmonicResponse
