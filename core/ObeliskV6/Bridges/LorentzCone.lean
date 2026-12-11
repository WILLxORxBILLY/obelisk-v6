import ObeliskV6.Forms.Hermitian
import ObeliskV6.Bridges.DualityResponse

/-!
# Join: the derivation's cone is the light cone the duality response produces

Lean core only, over the Gaussian rationals (`Forms.Gauss`). Joins `Forms.Hermitian` (the forms
`Q = tI + xX + yY + zZ`, `det Q = t² − x² − y² − z²`) and `Forms.ComplexChange` (traceless complex
changes) to `Bridges.DualityResponse` (an interior duality generator and a Lagrangian boundary give
a Lorentzian conformal structure, under a cited theorem).

**1. The Lorentz action.** For a complex `2 × 2` matrix `g`, `Q ↦ g Q g†` (`lorentz`).
`lorentz_herm`: it keeps Hermitian forms Hermitian; `lorentz_det`: `det (g Q g†) = |det g|² det Q`,
so for `det g = 1` it keeps `det`. `lorentz_neg`: `g` and `−g` act alike. `lorentz_kernel`: if
`g` fixes `I, Z, X` (hence every form) and `det g = 1` then `g = ±I`: the action is that of `SL(2, ℂ)/{±1}`, the
proper orthochronous Lorentz group. `real_slice`: a real `g` keeps the real forms (`y = 0`): the
action of `SL(2, ℝ)` on the `2 + 1` cone of `Forms.BinaryForm`.

**2. The strata are the causal classes.** In plain words: the derivation's interior field is the
future timelike cone, its exterior field is the spacelike region, its boundary is the future light
cone, and the point `A` is the origin.
* `future_causal_iff`: `Q` is positive semidefinite exactly when `t ≥ 0` and `det Q ≥ 0`
  (future causal; `Hermitian.psd_iff`).
* `timelike_iff_posDef`: `Q` is positive definite exactly when `t > 0` and `det Q > 0` (future
  timelike).
* `spacelike_iff`: `Q` takes both signs exactly when `det Q < 0` (spacelike).
* `null_is_square` (`Hermitian.rank_one_outer`, `outer_rank_one`): over `ℚ(i)`, every future null
  form is a positive rational multiple `c · w w†` of a spinor outer product (not always unscaled
  `w w†`, since e.g. `diag(1/3, 0)` cannot equal `w w†` over `ℚ(i)` as `a² + b² = 1/3` has no
  rational solution; over `ℝ`/`ℂ` the factor `√c` absorbs into `w`); `spinor_unique`:
  `w w† = w' w'†` with `w ≠ 0` gives `w' = λ w` with `|λ| = 1`: the spinor is unique up to a phase.

**3. The self-dual 2-forms and the traceless matrices.** On the 2-forms of a four-dimensional space
in `DualityResponse`'s basis `e₀₁, e₀₂, e₀₃, e₂₃, e₃₁, e₁₂`, the star `J₋` (`DualityResponse.jMinus`) has
`J₋² = −1`. `selfdual_basis`: `Sᵢ = e₀ᵢ + i e_{jk}` satisfy `J₋ Sᵢ = i Sᵢ`: a basis of the self-dual
2-forms; `selfdual_wedge`: `Sᵢ ∧ Sⱼ = 2i δᵢⱼ`. `sigma_sq`: the traceless matrix `z₁X + z₂Y + z₃Z` has
`A² = (z₁² + z₂² + z₃²) I`. So `Σ zᵢ Sᵢ ↦ Σ zᵢ σᵢ` carries the wedge form on self-dual 2-forms to
`2i · sq` on traceless matrices, and `conj_keeps_sq`: conjugation by `g` with `det g = 1` keeps `sq`:
the Lorentz group acts on the self-dual 2-forms as `SO(3, ℂ)`, the complexified traceless
matrices of `Forms.ComplexChange`. The equivariance of this map for the action of `SL(2, ℂ)` on
2-forms induced from `g Q g†` is proved in `Bridges.SpinorTwoForms`: the `+i` half of `J₋`
carries `A ↦ (g†)⁻¹ A g†`, the `−i` half carries `A ↦ g A g⁻¹`.

**4. The two cones are one.** `hodge_of_det`: the Hodge star on 2-forms of a diagonal metric
`η = diag(η₀, η₁, η₂, η₃)`, `*(e⁰ⁱ) = η₀ηᵢ e^{jk}`, `*(e^{jk}) = ηⱼηₖ e⁰ⁱ`, is exactly `J₋` for
`η = diag(−1, 1, 1, 1)` and for `η = diag(1, −1, −1, −1)`, the signature of `det Q = t² − x² − y² − z²`
in the coordinates `(t, x, y, z)`; `hodge_euclid`: for `diag(1, 1, 1, 1)` it is `J₊`, the control.
So the Hodge star of the metric of `det Q` (and of its negative) is `J₋`. Assuming the classical
fact that a Hodge star on 2-forms in four dimensions determines its conformal class
(`Cited.PremetricLightCone.StarDeterminesConformalClass`; proved here for diagonal metrics,
`Bridges.StarConformal.diag_star_unique`), the conformal structure
`DualityResponse.light_cone_from_interior` assigns to the response `J₋` has, as its null cone, the
cone `det Q = 0` of the Hermitian forms, under the one stated
identification of the boundary's four-dimensional space with the Hermitian forms by
`v ↦ tI + xX + yY + zZ`. The cones agree as cones (conformal classes); the scale is not fixed by either
(`DualityResponse` §4). The caution that the derivation's cone is internal is answered exactly to
this extent: it is the light cone of the boundary spacetime once that identification is made, and
`Bridges.SpinorTwoForms` shows what the wedge pairing and `J₋` fix of the identification
(`lambda_two_id`, `center`), and what is the classical stabiliser of the Hodge star.

**Prior work.** `g Q g†` as the proper orthochronous Lorentz group with kernel `±I`, positive
semidefinite as future causal, rank one as `w w†` with the spinor unique up to phase, and the
self-dual 2-forms as the traceless complex matrices with `SO(3, ℂ)`, are classical (Penrose–Rindler, *Spinors and Space-Time*, vol. 1 (Cambridge University Press, 1984), ch. 1 and 3;
Bengtsson–Życzkowski, *Geometry of Quantum States: An Introduction to Quantum Entanglement* (Cambridge University Press, 2nd ed. 2017)). This module adds the proofs over the Gaussian rationals in Lean core and the join to
`DualityResponse`: the Hodge star of `det` is exactly `J₋`.
-/
namespace ObeliskV6.Bridges.LorentzCone

open ObeliskV6.Forms.Gauss
open ObeliskV6.Forms.Gauss.GQ (I conj)
open ObeliskV6.Forms.HarmonicQuadruple (M2)
open ObeliskV6.Forms.Hermitian

/-! ## 1. The Lorentz action -/

/-- `M†`. -/
def dagger (M : MC) : MC := ⟨conj M.a, conj M.c, conj M.b, conj M.d⟩

def lorentz (g Q : MC) : MC := (g.mul Q).mul (dagger g)

theorem conj_conj' (a : GQ) : conj (conj a) = a := GQ.conj_conj a

theorem dagger_mul (A B : MC) : dagger (A.mul B) = (dagger B).mul (dagger A) := by
  simp only [dagger, M2.mul, M2.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;> simp <;> grind

theorem isHerm_iff (M : MC) : IsHerm M ↔ dagger M = M := by
  obtain ⟨a, b, c, d⟩ := M
  simp only [IsHerm, dagger, M2.mk.injEq, GQ.ext_iff, GQ.conj_re, GQ.conj_im]
  constructor <;> intro h <;> grind

theorem mul_assoc' (A B C : MC) : (A.mul B).mul C = A.mul (B.mul C) := by
  obtain ⟨a, b, c, d⟩ := A; obtain ⟨e, f, g, h⟩ := B; obtain ⟨i, j, k, l⟩ := C
  simp only [M2.mul, M2.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem zero_of_mul_conj (c : GQ) (h : c * conj c = 0) : c = 0 := by
  have := GQ.mul_conj c
  rw [h] at this
  exact GQ.normSq_eq_zero c (by have e := congrArg GQ.re this; exact e.symm)

theorem gq_mul_eq_zero {a b : GQ} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  refine Classical.byCases (p := a = 0) Or.inl fun ha => Or.inr ?_
  grind

theorem sqz (a : Rat) (h : a * a = 0) : a = 0 := by
  rcases Rat.mul_eq_zero.mp h with e | e <;> exact e

theorem lorentz_herm (g Q : MC) (hQ : IsHerm Q) : IsHerm (lorentz g Q) := by
  rw [isHerm_iff] at hQ ⊢
  simp only [lorentz]
  rw [dagger_mul, dagger_mul, hQ]
  have : dagger (dagger g) = g := by
    obtain ⟨a, b, c, d⟩ := g
    simp only [dagger, conj_conj']
  rw [this, mul_assoc']

theorem det_mul (A B : MC) : detM (A.mul B) = detM A * detM B := by
  simp only [detM, M2.mul]; grind

theorem det_dagger (A : MC) : detM (dagger A) = conj (detM A) := by
  simp only [detM, dagger]; ext <;> simp <;> grind

theorem lorentz_det (g Q : MC) :
    detM (lorentz g Q) = detM Q * (detM g * conj (detM g)) := by
  simp only [lorentz]; rw [det_mul, det_mul, det_dagger]; grind

theorem lorentz_det_one (g Q : MC) (hg : detM g = 1) : detM (lorentz g Q) = detM Q := by
  rw [lorentz_det, hg]
  have : conj (1 : GQ) = 1 := by ext <;> simp
  rw [this]; grind

def negM (g : MC) : MC := ⟨-g.a, -g.b, -g.c, -g.d⟩

theorem lorentz_neg (g Q : MC) : lorentz (negM g) Q = lorentz g Q := by
  simp only [lorentz, negM, dagger, M2.mul, M2.mk.injEq]
  have c : ∀ z : GQ, conj (-z) = -conj z := fun z => by ext <;> simp
  simp only [c]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- **The kernel is `±I`.** -/
theorem lorentz_kernel (g : MC) (hg : detM g = 1)
    (h1 : lorentz g Ic = Ic) (hz : lorentz g Zc = Zc) (hx : lorentz g Xc = Xc) :
    g = Ic ∨ g = negM Ic := by
  obtain ⟨a, b, c, d⟩ := g
  simp only [lorentz, dagger, Ic, Zc, Xc, M2.mul, M2.mk.injEq] at h1 hz hx
  simp only [detM] at hg
  obtain ⟨i1, i2, i3, i4⟩ := h1
  obtain ⟨z1, z2, z3, z4⟩ := hz
  obtain ⟨x1, x2, x3, x4⟩ := hx
  -- `|c|² = 0` and `|b|² = 0`.
  have hc : c * conj c = 0 := by grind
  have hb : b * conj b = 0 := by grind
  have hc0 : c = 0 := zero_of_mul_conj c hc
  have hb0 : b = 0 := zero_of_mul_conj b hb
  subst hc0 hb0
  -- `a d̄ = 1` and `a d = 1`, so `d = d̄`, `|d|² = 1`, `d = ±1`, `a = d`.
  have e1 : a * conj d = 1 := by grind
  have e2 : a * d = 1 := by grind
  have hd : d = conj d := by
    have ha : a ≠ 0 := by intro e; rw [e] at e2; grind
    grind
  have hd2 : d * d = 1 := by
    have : d * conj d = 1 := by grind
    rw [← hd] at this; exact this
  have had : a = d := by grind
  have : (d - 1) * (d + 1) = 0 := by grind
  rcases gq_mul_eq_zero this with e | e
  · left; simp only [Ic, M2.mk.injEq]; refine ⟨by grind, trivial, trivial, by grind⟩
  · right; simp only [negM, Ic, M2.mk.injEq]; refine ⟨by grind, by ext <;> simp, by ext <;> simp, by grind⟩

/-- **The real slice.** A real `g` keeps the real forms. -/
theorem real_slice (a b c d t x z : Rat) :
    let g : MC := ⟨rq a, rq b, rq c, rq d⟩
    (lorentz g (herm t x 0 z)).b.im = 0 ∧ (lorentz g (herm t x 0 z)).c.im = 0 ∧
      (lorentz g (herm t x 0 z)).a.im = 0 ∧ (lorentz g (herm t x 0 z)).d.im = 0 := by
  intro g
  simp only [g, lorentz, dagger, herm, rq, M2.mul, conj]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> grind

/-! ## 2. The causal classes -/

theorem future_causal_iff (t x y z : Rat) :
    PSD t x y z ↔ 0 ≤ t ∧ 0 ≤ t * t - x * x - y * y - z * z := psd_iff t x y z

def PosDef (t x y z : Rat) : Prop :=
  ∀ p q r s, (p ≠ 0 ∨ q ≠ 0 ∨ r ≠ 0 ∨ s ≠ 0) → 0 < hval t x y z p q r s

theorem timelike_iff_posDef (t x y z : Rat) :
    PosDef t x y z ↔ 0 < t ∧ 0 < t * t - x * x - y * y - z * z := by
  constructor
  · intro h
    have a := h 1 0 0 0 (Or.inl (by decide))
    have b := h 0 0 1 0 (Or.inr (Or.inr (Or.inl (by decide))))
    simp only [hval] at a b
    refine ⟨by grind, ?_⟩
    refine Classical.byContradiction fun hd => ?_
    -- With `t + z > 0`, the vector `(−x/(t+z), y/(t+z), 1, 0)` gives `(t + z)·value = det ≤ 0`.
    have hp : 0 < t + z := by grind
    have e := complete t x y z (-x / (t + z)) (y / (t + z)) 1 0
    have s1 : (t + z) * (-x / (t + z)) + x * 1 + y * 0 = 0 := by grind
    have s2 : (t + z) * (y / (t + z)) + x * 0 - y * 1 = 0 := by grind
    rw [s1, s2] at e
    have v := h (-x / (t + z)) (y / (t + z)) 1 0 (Or.inr (Or.inr (Or.inl (by decide))))
    have := ObeliskV6.Forms.BinaryForm.mul_pos' (t + z) _ hp v
    grind
  · rintro ⟨ht, hd⟩ p q r s hv
    refine Classical.byContradiction fun hn => ?_
    have hp : 0 < t + z ∨ 0 < t - z := by
      refine Classical.byContradiction fun hh => ?_
      have : t * t - z * z ≤ 0 := by
        have := ObeliskV6.Forms.BinaryForm.mul_nn_of_nonpos (t + z) (t - z) (by grind) (by grind)
        grind
      have := sqnn x; have := sqnn y; grind
    rcases hp with hp | hm
    · have e := complete t x y z p q r s
      have s1 := sqnn ((t + z) * p + x * r + y * s)
      have s2 := sqnn ((t + z) * q + x * s - y * r)
      -- everything is zero, so `r = s = 0` and then `p = q = 0`.
      have hrs : r * r + s * s = 0 := by
        have := Rat.mul_nonneg (Rat.le_of_lt hd) (show 0 ≤ r * r + s * s by have := sqnn r; have := sqnn s; grind)
        refine Classical.byContradiction fun hne => ?_
        have : 0 < r * r + s * s := by have := sqnn r; have := sqnn s; grind
        have := ObeliskV6.Forms.BinaryForm.mul_pos' _ _ hd this
        have := Rat.mul_nonneg (Rat.le_of_lt hp) (show 0 ≤ -hval t x y z p q r s by grind)
        grind
      have hr : r = 0 := by have := sqnn r; have := sqnn s; exact sqz r (by grind)
      have hs : s = 0 := by have := sqnn r; have := sqnn s; exact sqz s (by grind)
      subst hr hs
      have : (t + z) * (p * p + q * q) ≤ 0 := by simp only [hval] at hn; grind
      have hpq : p * p + q * q = 0 := by
        have := Rat.mul_nonneg (Rat.le_of_lt hp) (show 0 ≤ p * p + q * q by have := sqnn p; have := sqnn q; grind)
        refine Classical.byContradiction fun hne => ?_
        have : 0 < p * p + q * q := by have := sqnn p; have := sqnn q; grind
        have := ObeliskV6.Forms.BinaryForm.mul_pos' _ _ hp this
        grind
      have := sqnn p; have := sqnn q
      have hp0 := sqz p (by grind)
      have hq0 := sqz q (by grind)
      rcases hv with h | h | h | h <;> grind
    · have e := complete' t x y z p q r s
      have s1 := sqnn ((t - z) * r + x * p - y * q)
      have s2 := sqnn ((t - z) * s + x * q + y * p)
      have hpq : p * p + q * q = 0 := by
        refine Classical.byContradiction fun hne => ?_
        have : 0 < p * p + q * q := by have := sqnn p; have := sqnn q; grind
        have := ObeliskV6.Forms.BinaryForm.mul_pos' _ _ hd this
        have := Rat.mul_nonneg (Rat.le_of_lt hm) (show 0 ≤ -hval t x y z p q r s by grind)
        grind
      have := sqnn p; have := sqnn q
      have hp0 := sqz p (by grind)
      have hq0 := sqz q (by grind)
      subst hp0 hq0
      have : (t - z) * (r * r + s * s) ≤ 0 := by simp only [hval] at hn; grind
      have hrs : r * r + s * s = 0 := by
        refine Classical.byContradiction fun hne => ?_
        have : 0 < r * r + s * s := by have := sqnn r; have := sqnn s; grind
        have := ObeliskV6.Forms.BinaryForm.mul_pos' _ _ hm this
        grind
      have := sqnn r; have := sqnn s
      have hr0 := sqz r (by grind)
      have hs0 := sqz s (by grind)
      rcases hv with h | h | h | h <;> grind

theorem spacelike_iff (t x y z : Rat) :
    ((∃ p q r s, 0 < hval t x y z p q r s) ∧ (∃ p q r s, hval t x y z p q r s < 0)) ↔
      t * t - x * x - y * y - z * z < 0 := by
  constructor
  · rintro ⟨⟨p, q, r, s, hpos⟩, ⟨p', q', r', s', hneg⟩⟩
    refine Classical.byContradiction fun hd => ?_
    by_cases ht : 0 ≤ t
    · have := (psd_iff t x y z).mpr ⟨ht, by grind⟩ p' q' r' s'; grind
    · have := (psd_iff (-t) (-x) (-y) (-z)).mpr ⟨by grind, by grind⟩ p q r s
      simp only [hval] at this hpos; grind
  · exact indefinite_of_det_neg t x y z

/-- **Future null forms are `w w†`.** -/
theorem null_is_square (t x y z : Rat) (hd : t * t - x * x - y * y - z * z = 0) (hp : t + z ≠ 0) :
    herm t x y z = smulM (rq (1 / (t + z))) (outer (rq (t + z)) ⟨x, y⟩) :=
  rank_one_outer t x y z hd hp

/-- **The spinor is unique up to a phase.** -/
theorem spinor_unique (w1 w2 v1 v2 : GQ) (hw : w1 ≠ 0) (h : outer w1 w2 = outer v1 v2) :
    ∃ l : GQ, l * conj l = 1 ∧ v1 = l * w1 ∧ v2 = l * w2 := by
  simp only [outer, M2.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hv : v1 ≠ 0 := by
    intro e; rw [e] at h1
    have : w1 * conj w1 = 0 := by rw [h1]; grind
    exact hw (zero_of_mul_conj w1 this)
  have hcv : conj v1 ≠ 0 := by
    intro e; apply hv; have := congrArg conj e; rw [GQ.conj_conj] at this; rw [this]; ext <;> simp
  refine ⟨v1 / w1, ?_, by grind, ?_⟩
  · -- `|v₁|² = |w₁|²`.
    have hcw : conj w1 ≠ 0 := by
      intro e; apply hw; have := congrArg conj e; rw [GQ.conj_conj] at this; rw [this]; ext <;> simp
    have k : conj (v1 / w1) * conj w1 = conj v1 := by
      rw [← GQ.conj_mul]; congr 1; grind
    have c : conj (v1 / w1) = conj v1 / conj w1 := by grind
    rw [c]; grind
  · -- `v₂ = w₂ · conj w₁ / conj v₁` and `conj w₁ / conj v₁ = v₁ / w₁`.
    have e3 : w2 * conj w1 = v2 * conj v1 := h3
    have : v2 = w2 * conj w1 / conj v1 := by grind
    rw [this]; grind

/-! ## 3. Self-dual 2-forms -/

/-- A complex 2-form in `DualityResponse`'s basis: six Gaussian rationals. -/
abbrev F2 := Nat → GQ

def applyJ (F : F2) : F2 := fun r =>
  ObeliskV6.Bridges.DualityResponse.six.foldl
    (fun s c => s + ((ObeliskV6.Bridges.DualityResponse.jMinus r c : Int) : GQ) * F c) 0

/-- `Sᵢ = e₀ᵢ + i e_{jk}`, `i = 0, 1, 2`. -/
def S (i : Nat) : F2 := fun j => if j = i then 1 else if j = i + 3 then I else 0

theorem selfdual_basis (i : Nat) (hi : i < 3) (j : Nat) (hj : j < 6) : applyJ (S i) j = I * S i j := by
  have hI : I * I = -1 := GQ.I_sq
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
  rcases hi' with rfl | rfl | rfl <;> rcases hj' with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [applyJ, S, ObeliskV6.Bridges.DualityResponse.six, ObeliskV6.Bridges.DualityResponse.jMinus] <;>
    first | rfl | grind

/-- The wedge pairing on complex 2-forms. -/
def wedgeC (F G : F2) : GQ := F 0 * G 3 + F 1 * G 4 + F 2 * G 5 + F 3 * G 0 + F 4 * G 1 + F 5 * G 2

theorem selfdual_wedge (i j : Nat) (hi : i < 3) (hj : j < 3) :
    wedgeC (S i) (S j) = if i = j then 2 * I else 0 := by
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hi' with rfl | rfl | rfl <;> rcases hj' with rfl | rfl | rfl <;>
    simp [wedgeC, S] <;> first | rfl | grind

/-- `(z₁X + z₂Y + z₃Z)² = (z₁² + z₂² + z₃²) I`. -/
theorem sigma_sq (z1 z2 z3 : GQ) :
    (ObeliskV6.Forms.ComplexChange.CT.mk z3 (z1 - I * z2) (z1 + I * z2)).sq =
      z1 * z1 + z2 * z2 + z3 * z3 := by
  have hI : I * I = -1 := GQ.I_sq
  simp only [ObeliskV6.Forms.ComplexChange.CT.sq]; grind

/-- Conjugation by `g` with `det g = 1` keeps `det`, hence `sq = −det` on traceless matrices. -/
theorem conj_keeps_sq (g A : MC) (hg : detM g = 1) :
    detM ((g.mul A).mul ⟨g.d, -g.b, -g.c, g.a⟩) = detM A := by
  rw [det_mul, det_mul]
  have : detM (⟨g.d, -g.b, -g.c, g.a⟩ : MC) = detM g := by simp only [detM]; grind
  rw [this, hg]; grind

/-! ## 4. The Hodge star of a diagonal metric -/

/-- `*(e⁰ⁱ) = η₀ηᵢ e^{jk}`, `*(e^{jk}) = ηⱼηₖ e⁰ⁱ` in the basis `e₀₁, e₀₂, e₀₃, e₂₃, e₃₁, e₁₂`. -/
def hodge (η : Nat → Int) (r c : Nat) : Int :=
  if c < 3 ∧ r = c + 3 then η 0 * η (c + 1)
  else if r < 3 ∧ c = r + 3 then η ((r + 1) % 3 + 1) * η ((r + 2) % 3 + 1)
  else 0

def etaMinkowski : Nat → Int := fun i => if i = 0 then -1 else 1
def etaDet : Nat → Int := fun i => if i = 0 then 1 else -1
def etaEuclid : Nat → Int := fun _ => 1

/-- **The star of `det` is `J₋`**, for both signs of the metric; the Euclidean one is `J₊`. -/
theorem hodge_of_det :
    (List.range 6).all (fun r => (List.range 6).all fun c =>
      hodge etaMinkowski r c == ObeliskV6.Bridges.DualityResponse.jMinus r c &&
      hodge etaDet r c == ObeliskV6.Bridges.DualityResponse.jMinus r c) = true := by decide

theorem hodge_euclid :
    (List.range 6).all (fun r => (List.range 6).all fun c =>
      hodge etaEuclid r c == ObeliskV6.Bridges.DualityResponse.jPlus r c) = true := by decide

/-- `det Q = t² − x² − y² − z²` is the form of `etaDet` on `(t, x, y, z)`. -/
theorem det_is_eta (t x y z : Rat) :
    detM (herm t x y z) =
      rq ((etaDet 0 : Rat) * t * t + (etaDet 1 : Rat) * x * x + (etaDet 2 : Rat) * y * y +
        (etaDet 3 : Rat) * z * z) := by
  rw [det_herm]; simp only [etaDet, rq]; ext <;> simp <;> grind

end ObeliskV6.Bridges.LorentzCone
