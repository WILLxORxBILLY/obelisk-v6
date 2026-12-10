import ObeliskV6.Forms.HarmonicResponse

/-!
# Forms — von Staudt over the rationals: a bijection keeping harmonic quadruples is projective

Lean core only. Directions of `ℚ²` read up to scale (`BinaryForm.Same`). The harmonic relation of
four directions is `H p q r s : [p r][q s] + [p s][q r] = 0` (cross-ratio `−1`; `HarmonicResponse`
shows it is the relation between a probe and the response of the element with ports `p`, `q`).

**The theorem** (`von_staudt`). Let `f` send directions to directions, respect lines, be injective
and onto on directions, and keep `H`. Then there is an invertible rational matrix `g` with
`f x` on the line of `g x` for every direction `x`: `f` is projective.

**The steps.**
1. `normalise`: an invertible `g₀` carries `0, ∞, 1` to `f 0, f ∞, f 1`; with its adjugate `k`,
   `k ∘ f` keeps `H` (`H_map`: a matrix multiplies `H` by `(det)²`) and fixes `0, ∞, 1`.
2. `midpoint`: for a map fixing `∞` and keeping `H`, the affine coordinate `φ` satisfies
   `φ(2a − x) = 2φ(a) − φ(x)`, since `(∞, a; x, 2a − x)` is harmonic.
3. `additive`: with `φ(0) = 0`, `φ` is additive; `fixes_rationals`: with `φ(1) = 1`, `φ(q) = q` for
   every rational `q`. Over `ℚ` there is no order or density step: additivity and `φ(1) = 1`
   already fix every rational.

**The group** (from `HarmonicResponse.swap_frame_det_neg`): the projective maps here have either
sign of determinant; the map `x ↦ 1/x`, which exchanges `0` and `∞` and fixes `1`, has determinant
`−1` and keeps `H`.

**The matched control** (`incidence_not_enough`): exchanging the directions `[2 : 1]` and
`[3 : 1]` (and fixing every other) is a bijection of directions, so it keeps every incidence of
ports (which pairs share a port), but it breaks the harmonic quadruple `(∞, 1; 0, 2)`. Shared-port
incidence alone does not force the projective structure; over the reals the continuous witness is
`x ↦ x³`.
-/
namespace ObeliskV6.Forms.VonStaudt

open ObeliskV6.Forms.HarmonicQuadruple (M2 bracket det)
open ObeliskV6.Forms.BinaryForm (Same mlc mdc)
open ObeliskV6.Forms.HarmonicResponse (act NZ zeroP infP oneP same_trans)

/-- The harmonic relation. -/
def H (p q r s : Rat × Rat) : Prop :=
  bracket p r * bracket q s + bracket p s * bracket q r = 0

theorem H_map (g : M2 Rat) (p q r s : Rat × Rat) :
    bracket (act g p) (act g r) * bracket (act g q) (act g s) +
        bracket (act g p) (act g s) * bracket (act g q) (act g r) =
      det g * det g * (bracket p r * bracket q s + bracket p s * bracket q r) := by
  simp only [bracket, act, det]; grind

theorem H_symm (p q r s : Rat × Rat) : H p q r s ↔ H q p r s := by
  simp only [H, bracket]; constructor <;> intro h <;> grind

theorem H_swap (p q r s : Rat × Rat) : H p q r s ↔ H r s p q := by
  simp only [H, bracket]; constructor <;> intro h <;> grind

/-- Replacing a point by another on its line keeps `H`. -/
theorem H_scale (p p' q r s : Rat × Rat) (hp : NZ p) (hs : Same p.1 p.2 p'.1 p'.2) (hp' : NZ p') :
    H p q r s ↔ H p' q r s := by
  obtain ⟨μ, hμ⟩ := ObeliskV6.Forms.PortCrossRatio.multiple_of_same p p' hp
    (by simp only [Same, bracket] at hs ⊢; grind)
  have hμ0 : μ ≠ 0 := by
    intro e; subst e; rcases hp' with h | h <;> simp [hμ] at h
  subst hμ
  simp only [H, bracket]
  constructor
  · intro h; grind
  · intro h
    have : μ * ((p.1 * r.2 - p.2 * r.1) * (q.1 * s.2 - q.2 * s.1) +
        (p.1 * s.2 - p.2 * s.1) * (q.1 * r.2 - q.2 * r.1)) = 0 := by grind
    rcases Rat.mul_eq_zero.mp this with e | e; exact absurd e hμ0; exact e

theorem nz_inf : NZ infP := by left; show (1 : Rat) ≠ 0; grind

/-- Replacing every point by another on its line keeps `H`. -/
theorem H_replace (p q r s p' q' r' s' : Rat × Rat) (hp : NZ p) (hq : NZ q) (hr : NZ r) (hs : NZ s)
    (hp' : NZ p') (hq' : NZ q') (hr' : NZ r') (hs' : NZ s')
    (ep : Same p.1 p.2 p'.1 p'.2) (eq : Same q.1 q.2 q'.1 q'.2) (er : Same r.1 r.2 r'.1 r'.2)
    (es : Same s.1 s.2 s'.1 s'.2) (h : H p q r s) : H p' q' r' s' := by
  have h1 := (H_scale p p' q r s hp ep hp').mp h
  rw [H_symm] at h1
  have h2 := (H_scale q q' p' r s hq eq hq').mp h1
  rw [H_symm, H_swap] at h2
  have h3 := (H_scale r r' s p' q' hr er hr').mp h2
  rw [H_symm] at h3
  have h4 := (H_scale s s' r' p' q' hs es hs').mp h3
  rw [H_symm, H_swap] at h4
  exact h4

/-- The hypotheses on `f`. -/
structure Harmonic (f : Rat × Rat → Rat × Rat) : Prop where
  nz : ∀ x, NZ x → NZ (f x)
  lines : ∀ x y, NZ x → NZ y → Same x.1 x.2 y.1 y.2 → Same (f x).1 (f x).2 (f y).1 (f y).2
  inj : ∀ x y, NZ x → NZ y → Same (f x).1 (f x).2 (f y).1 (f y).2 → Same x.1 x.2 y.1 y.2
  keeps : ∀ p q r s, NZ p → NZ q → NZ r → NZ s → H p q r s → H (f p) (f q) (f r) (f s)

/-! ## Step 2–3: the normalised map -/

/-- The affine point `[t : 1]`. -/
def pt (t : Rat) : Rat × Rat := (t, 1)

theorem nz_pt (t : Rat) : NZ (pt t) := Or.inr (by simp [pt])

theorem H_mid (a x : Rat) : H infP (pt a) (pt x) (pt (2 * a - x)) := by
  simp only [H, bracket, infP, pt]; grind

/-- A finite direction `[u : w]`, `w ≠ 0`, is `[u/w : 1]`. -/
theorem same_pt (v : Rat × Rat) (hw : v.2 ≠ 0) : Same v.1 v.2 (pt (v.1 / v.2)).1 (pt (v.1 / v.2)).2 := by
  simp only [Same, pt]; grind

/-- The affine coordinate of the image of `[t : 1]`. -/
def phi (f : Rat × Rat → Rat × Rat) (t : Rat) : Rat := (f (pt t)).1 / (f (pt t)).2

/-- For `f` fixing `∞`, the images of finite points are finite. -/
theorem finite_image (f : Rat × Rat → Rat × Rat) (hf : Harmonic f)
    (hinf : Same (f infP).1 (f infP).2 1 0) (t : Rat) : (f (pt t)).2 ≠ 0 := by
  intro e
  have hnz := hf.nz _ (nz_pt t)
  have h1 : Same (f (pt t)).1 (f (pt t)).2 (f infP).1 (f infP).2 := by
    have hinf' := hinf
    simp only [Same] at hinf' ⊢
    have hfi := hf.nz infP nz_inf
    have : (f (pt t)).1 ≠ 0 := by rcases hnz with h | h; exact h; exact absurd e h
    have : (f infP).2 = 0 := by grind
    rw [e, this]; grind
  have := hf.inj _ _ (nz_pt t) nz_inf h1
  simp only [Same, pt, infP] at this; grind

/-- **The midpoint rule.** -/
theorem midpoint (f : Rat × Rat → Rat × Rat) (hf : Harmonic f)
    (hinf : Same (f infP).1 (f infP).2 1 0) (a x : Rat) :
    phi f (2 * a - x) = 2 * phi f a - phi f x := by
  have hk := hf.keeps _ _ _ _ nz_inf (nz_pt a) (nz_pt x) (nz_pt (2 * a - x))
    (H_mid a x)
  have fa := finite_image f hf hinf a
  have fx := finite_image f hf hinf x
  have fy := finite_image f hf hinf (2 * a - x)
  have h4 := H_replace _ _ _ _ infP (pt (phi f a)) (pt (phi f x)) (pt (phi f (2 * a - x)))
    (hf.nz _ nz_inf) (hf.nz _ (nz_pt a)) (hf.nz _ (nz_pt x)) (hf.nz _ (nz_pt _)) nz_inf
    (nz_pt _) (nz_pt _) (nz_pt _) hinf (same_pt _ fa) (same_pt _ fx) (same_pt _ fy) hk
  simp only [H, bracket, infP, pt] at h4
  grind

theorem additive (f : Rat × Rat → Rat × Rat) (hf : Harmonic f)
    (hinf : Same (f infP).1 (f infP).2 1 0) (h0 : phi f 0 = 0) (x y : Rat) :
    phi f (x + y) = phi f x + phi f y := by
  have e1 := midpoint f hf hinf ((x + y) / 2) x
  have e2 := midpoint f hf hinf ((x + y) / 2) 0
  rw [show 2 * ((x + y) / 2) - x = y by grind] at e1
  rw [show 2 * ((x + y) / 2) - 0 = x + y by grind, h0] at e2
  grind

theorem nat_mul (φ : Rat → Rat) (hadd : ∀ x y, φ (x + y) = φ x + φ y) (h0 : φ 0 = 0)
    (n : Nat) (t : Rat) : φ (n * t) = n * φ t := by
  induction n with
  | zero => simp [h0]
  | succ k ih =>
    rw [show ((k + 1 : Nat) : Rat) * t = k * t + t by push_cast; grind, hadd, ih]; push_cast; grind

/-- **Over `ℚ`, additivity and `φ(1) = 1` fix every rational.** -/
theorem fixes_rationals (φ : Rat → Rat) (hadd : ∀ x y, φ (x + y) = φ x + φ y) (h0 : φ 0 = 0)
    (h1 : φ 1 = 1) (q : Rat) : φ q = q := by
  have hneg : ∀ t, φ (-t) = -φ t := by
    intro t; have := hadd t (-t); rw [show t + -t = 0 by grind, h0] at this; grind
  have hint : ∀ z : Int, φ z = z := by
    intro z
    rcases Int.eq_nat_or_neg z with ⟨n, rfl | rfl⟩
    · have := nat_mul φ hadd h0 n 1; rw [h1] at this; push_cast at this ⊢; grind
    · have := nat_mul φ hadd h0 n 1; rw [h1] at this
      push_cast; rw [hneg]; grind
  have hd : (q.den : Rat) ≠ 0 := by exact_mod_cast q.den_nz
  have key := nat_mul φ hadd h0 q.den q
  have h' : q = (q.num : Rat) / (q.den : Rat) := by rw [← Rat.mkRat_eq_div, Rat.mkRat_self]
  have e : (q.den : Rat) * q = q.num := by
    generalize hN : (q.num : Rat) = N at h' ⊢
    generalize hDn : (q.den : Rat) = Dn at h' hd ⊢
    rw [h']; grind
  rw [e, hint] at key
  have : (q.den : Rat) * φ q = q.den * q := by rw [← key, e]
  exact mlc _ _ _ hd this

/-! ## The normalisation and the theorem -/

/-- `g` with `g 0 = μ p`, `g ∞ = λ q`, `g 1 = r` for `r = λ q + μ p`. -/
def frameMap (p q r : Rat × Rat) : M2 Rat :=
  ⟨bracket p r / bracket p q * q.1, bracket r q / bracket p q * p.1,
    bracket p r / bracket p q * q.2, bracket r q / bracket p q * p.2⟩

/-- The adjugate. -/
def adj (g : M2 Rat) : M2 Rat := ⟨g.d, -g.b, -g.c, g.a⟩

theorem adj_act (g : M2 Rat) (v : Rat × Rat) : act (adj g) (act g v) = (det g * v.1, det g * v.2) := by
  simp only [act, adj, det, Prod.mk.injEq]; constructor <;> grind

theorem act_adj (g : M2 Rat) (v : Rat × Rat) : act g (act (adj g) v) = (det g * v.1, det g * v.2) := by
  simp only [act, adj, det, Prod.mk.injEq]; constructor <;> grind

theorem det_adj (g : M2 Rat) : det (adj g) = det g := by simp only [det, adj]; grind

theorem frame_det (p q r : Rat × Rat) (hpq : bracket p q ≠ 0) (hpr : bracket p r ≠ 0)
    (hrq : bracket r q ≠ 0) : det (frameMap p q r) ≠ 0 := by
  simp only [det, frameMap]
  generalize hD : bracket p q = D at *
  have : bracket p r / D * q.1 * (bracket r q / D * p.2) - bracket r q / D * p.1 * (bracket p r / D * q.2)
      = -(bracket p r / D) * (bracket r q / D) * D := by rw [← hD]; simp only [bracket]; grind
  rw [this]
  intro e
  rcases Rat.mul_eq_zero.mp e with e | e
  · rcases Rat.mul_eq_zero.mp e with e | e
    · apply hpr; grind
    · apply hrq; grind
  · exact hpq e

theorem frame_zero (p q r : Rat × Rat) :
    Same (act (frameMap p q r) zeroP).1 (act (frameMap p q r) zeroP).2 p.1 p.2 := by
  simp only [Same, act, frameMap, zeroP]; grind

theorem frame_inf (p q r : Rat × Rat) :
    Same (act (frameMap p q r) infP).1 (act (frameMap p q r) infP).2 q.1 q.2 := by
  simp only [Same, act, frameMap, infP]; grind

theorem frame_one (p q r : Rat × Rat) (hpq : bracket p q ≠ 0) :
    Same (act (frameMap p q r) oneP).1 (act (frameMap p q r) oneP).2 r.1 r.2 := by
  simp only [Same, act, frameMap, oneP, bracket] at *; grind

theorem act_same (g : M2 Rat) (a b : Rat × Rat) (h : Same a.1 a.2 b.1 b.2) :
    Same (act g a).1 (act g a).2 (act g b).1 (act g b).2 := by
  simp only [Same, act] at h ⊢; grind

theorem act_same_inv (g : M2 Rat) (hg : det g ≠ 0) (a b : Rat × Rat)
    (h : Same (act g a).1 (act g a).2 (act g b).1 (act g b).2) : Same a.1 a.2 b.1 b.2 := by
  have e : det g * (a.1 * b.2 - a.2 * b.1) = 0 := by simp only [Same, act, det] at h ⊢; grind
  rcases Rat.mul_eq_zero.mp e with e | e; exact absurd e hg; exact e

theorem act_nz (g : M2 Rat) (hg : det g ≠ 0) (a : Rat × Rat) (ha : NZ a) : NZ (act g a) := by
  have h := adj_act g a
  refine Classical.byContradiction fun hn => ?_
  have z1 : (act g a).1 = 0 := Classical.byContradiction fun e => hn (Or.inl e)
  have z2 : (act g a).2 = 0 := Classical.byContradiction fun e => hn (Or.inr e)
  have e1 : det g * a.1 = 0 := by
    have := congrArg Prod.fst h; simp only [act, adj] at this; rw [← this]
    simp only [act] at z1 z2; rw [z1, z2]; grind
  have e2 : det g * a.2 = 0 := by
    have := congrArg Prod.snd h; simp only [act, adj] at this; rw [← this]
    simp only [act] at z1 z2; rw [z1, z2]; grind
  rcases ha with h' | h'
  · rcases Rat.mul_eq_zero.mp e1 with e | e; exact hg e; exact h' e
  · rcases Rat.mul_eq_zero.mp e2 with e | e; exact hg e; exact h' e

theorem scaled_same (c : Rat) (v : Rat × Rat) : Same (c * v.1) (c * v.2) v.1 v.2 := by
  simp only [Same]; grind

theorem same_symm (a b : Rat × Rat) (h : Same a.1 a.2 b.1 b.2) : Same b.1 b.2 a.1 a.2 := by
  simp only [Same] at h ⊢; grind

theorem nz_zero : NZ zeroP := by right; show (1 : Rat) ≠ 0; grind
theorem nz_one : NZ oneP := by right; show (1 : Rat) ≠ 0; grind

/-- **Von Staudt over `ℚ`.** -/
theorem von_staudt (f : Rat × Rat → Rat × Rat) (hf : Harmonic f) :
    ∃ g : M2 Rat, det g ≠ 0 ∧ ∀ x, NZ x → Same (f x).1 (f x).2 (act g x).1 (act g x).2 := by
  have dist : ∀ a b, NZ a → NZ b → ¬ Same a.1 a.2 b.1 b.2 → bracket (f a) (f b) ≠ 0 :=
    fun a b ha hb hn e => hn (hf.inj a b ha hb e)
  have h0i := dist zeroP infP nz_zero nz_inf (by simp only [Same, zeroP, infP]; grind)
  have h01 := dist zeroP oneP nz_zero nz_one (by simp only [Same, zeroP, oneP]; grind)
  have h1i := dist oneP infP nz_one nz_inf (by simp only [Same, oneP, infP]; grind)
  let g := frameMap (f zeroP) (f infP) (f oneP)
  have hg : det g ≠ 0 := frame_det _ _ _ h0i h01 h1i
  let k := adj g
  have hk : det k ≠ 0 := by rw [det_adj]; exact hg
  let f' : Rat × Rat → Rat × Rat := fun x => act k (f x)
  -- `k (g v) = det g · v`, on the line of `v`.
  have kg : ∀ v, Same (act k (act g v)).1 (act k (act g v)).2 v.1 v.2 := by
    intro v; rw [adj_act]; exact scaled_same _ _
  have hf' : Harmonic f' := by
    refine ⟨fun x hx => act_nz k hk _ (hf.nz x hx), fun x y hx hy h => act_same k _ _ (hf.lines x y hx hy h),
      fun x y hx hy h => hf.inj x y hx hy (act_same_inv k hk _ _ h), fun p q r s hp hq hr hs h => ?_⟩
    have := hf.keeps p q r s hp hq hr hs h
    simp only [H] at this ⊢
    simp only [f']
    rw [H_map, this]; grind
  -- `f'` fixes `0`, `∞`, `1`.
  have fix : ∀ v, NZ v → Same (f v).1 (f v).2 (act g v).1 (act g v).2 →
      Same (f' v).1 (f' v).2 v.1 v.2 := by
    intro v hv h
    exact same_trans _ _ _ (act_nz k hk _ (act_nz g hg _ hv)) (act_same k _ _ h) (kg v)
  have hz : Same (f' zeroP).1 (f' zeroP).2 0 1 :=
    fix zeroP nz_zero (same_symm _ _ (frame_zero (f zeroP) (f infP) (f oneP)))
  have hi : Same (f' infP).1 (f' infP).2 1 0 :=
    fix infP nz_inf (same_symm _ _ (frame_inf (f zeroP) (f infP) (f oneP)))
  have ho : Same (f' oneP).1 (f' oneP).2 1 1 :=
    fix oneP nz_one (same_symm _ _ (frame_one (f zeroP) (f infP) (f oneP) h0i))
  -- The affine coordinate is the identity.
  have fz := finite_image f' hf' hi 0
  have fo := finite_image f' hf' hi 1
  have p0 : phi f' 0 = 0 := by
    have e : pt 0 = zeroP := rfl
    simp only [phi]; rw [e]; rw [e] at fz; simp only [Same] at hz; grind
  have p1 : phi f' 1 = 1 := by
    have e : pt 1 = oneP := rfl
    simp only [phi]; rw [e]; rw [e] at fo; simp only [Same] at ho; grind
  have hid : ∀ t, phi f' t = t :=
    fixes_rationals (phi f') (additive f' hf' hi p0) (by
      have := additive f' hf' hi p0 0 0; rw [show (0 : Rat) + 0 = 0 by grind] at this; grind) p1
  have onPts : ∀ x, NZ x → Same (f' x).1 (f' x).2 x.1 x.2 := by
    intro x hx
    by_cases hw : x.2 = 0
    · have hxi : Same x.1 x.2 (1 : Rat) 0 := by simp only [Same]; rw [hw]; grind
      have l := hf'.lines x infP hx nz_inf hxi
      have := same_trans _ _ (1, 0) (hf'.nz _ nz_inf) l hi
      exact same_trans _ (1, 0) _ nz_inf this (by simp only [Same] at hxi ⊢; grind)
    · have sp := same_pt x hw
      have l := hf'.lines x (pt (x.1 / x.2)) hx (nz_pt _) sp
      have fi := finite_image f' hf' hi (x.1 / x.2)
      have a := same_pt (f' (pt (x.1 / x.2))) fi
      have c1 := same_trans _ _ _ (hf'.nz _ (nz_pt _)) l a
      have e : phi f' (x.1 / x.2) = x.1 / x.2 := hid _
      simp only [phi] at e
      rw [e] at c1
      exact same_trans _ _ _ (nz_pt _) c1 (by simp only [Same, pt] at sp ⊢; grind)
  refine ⟨g, hg, fun x hx => ?_⟩
  -- `f x = g (k (f x))` up to `det g`, and `k (f x)` is on the line of `x`.
  have a := onPts x hx
  have b := act_same g _ _ a
  have c : Same (act g (f' x)).1 (act g (f' x)).2 (f x).1 (f x).2 := by
    simp only [f']; rw [act_adj]; exact scaled_same _ _
  exact same_trans _ _ _ (act_nz g hg _ (hf'.nz x hx)) (same_symm _ _ c) b

/-! ## The matched control -/

/-- Exchange `[2 : 1]` and `[3 : 1]`. -/
def swap23 (x : Rat × Rat) : Rat × Rat :=
  if x.2 ≠ 0 ∧ x.1 / x.2 = 2 then pt 3 else if x.2 ≠ 0 ∧ x.1 / x.2 = 3 then pt 2 else x

/-- **Incidence is not enough.** `(∞, 1; 0, 2)` is harmonic; its image `(∞, 1; 0, 3)` is not. -/
theorem incidence_not_enough :
    H infP (pt 1) (pt 0) (pt 2) ∧ ¬ H (swap23 infP) (swap23 (pt 1)) (swap23 (pt 0)) (swap23 (pt 2)) := by
  refine ⟨by simp only [H, bracket, infP, pt]; grind, ?_⟩
  simp only [swap23, pt, infP, H, bracket]
  simp; grind

end ObeliskV6.Forms.VonStaudt
