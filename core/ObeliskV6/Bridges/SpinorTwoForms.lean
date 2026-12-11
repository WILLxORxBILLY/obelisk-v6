import ObeliskV6.Bridges.LorentzCone

/-!
# Join: the sandwich's 2-form data fixes the identification of 4-vectors with Hermitian forms

Lean core only, over the Gaussian rationals. Builds on `Bridges.LorentzCone`, which identified the
derivation's cone `det Q = 0` with the light cone of the duality response `J₋`
(`Bridges.DualityResponse`) under the chosen identification `v ↦ tI + xX + yY + zZ`. Here the
identification is derived from the sandwich's own data: the wedge pairing on 2-forms (the
symplectic form of the electric–magnetic pair `(F, H)`, whose Lagrangian graphs are the responses)
and the interior response `J₋`. It is fixed by that data up to the freedoms listed in §5, and
nothing else. The equivariance that `LorentzCone` cited from Penrose–Rindler is proved here (§2).

**1. The 2-form of two Hermitian forms.** With `adj [[a, b], [c, d]] = [[d, −b], [−c, a]]`
(`adjM`; `A · adj A = det A · I`), put `pairM P Q = P · adj Q − Q · adj P` and
`dualPair P Q = adj P · Q − adj Q · P`. Both are antisymmetric and bilinear, so they depend only
on the 2-form `v ∧ w` of the vectors of `P = herm v`, `Q = herm w`:
* `pair_coords`: `pairM (herm v) (herm w) = −2 Σ (pᵢ + i qᵢ) σᵢ`,
* `dual_coords`: `dualPair (herm v) (herm w) = 2 Σ (pᵢ − i qᵢ) σᵢ`,
where `pᵢ` is the `e₀ᵢ` component and `qᵢ` the `e_{jk}` component of `v ∧ w` (`twoForm`), in
`DualityResponse`'s basis `e₀₁, e₀₂, e₀₃, e₂₃, e₃₁, e₁₂`, and `σ = (X, Y, Z)`.

**2. The equivariance (the step `LorentzCone` cited).**
* `pair_lorentz`: `pairM (g P g†) (g Q g†) = conj (det g) · g (pairM P Q) adj g`;
* `dual_lorentz`: `dualPair (g P g†) (g Q g†) = det g · adj (g†) (dualPair P Q) g†`.
For `det g = 1`, `adj g = g⁻¹` (`adj_inv`): the first is conjugation by `g`, the second
conjugation by `(g†)⁻¹`. With §1 (`penrose_rindler_minus`, `penrose_rindler_plus`): if `g` sends
`herm v, herm w` to `herm v', herm w'`, then `Φ₋(v' ∧ w') = g Φ₋(v ∧ w) g⁻¹` and
`Φ₊(v' ∧ w') = (g†)⁻¹ Φ₊(v ∧ w) g†`, where `Φ∓(F) = Σ (pᵢ ± i qᵢ) σᵢ`. The simple 2-forms span
the 2-forms, so this is the action of `SL(2, ℂ)` on all 2-forms induced from `g Q g†`.

**3. The halves of `J₋`.** `phiPlus_J`: `Φ₊(J₋ F) = i Φ₊(F)`; `phiMinus_J`: `Φ₋(J₋ F) = −i Φ₋(F)`.
So the `+i` half of `J₋` (the span of `Sᵢ = e₀ᵢ + i e_{jk}` in `LorentzCone`) carries
`A ↦ (g†)⁻¹ A g†`, and the `−i` half carries `A ↦ g A g⁻¹`. Both act as `SO(3, ℂ)` on the square
(`LorentzCone.conj_keeps_sq`); they are the two spinor representations, exchanged by `g ↦ (g†)⁻¹`.
`LorentzCone`'s phrase "the self-dual 2-forms are the traceless matrices" is made exact by this:
the `+i` half with `(g†)⁻¹`-conjugation, or the `−i` half with `g`-conjugation.

**4. The bilinear form comes from the data.** `phiPlus_anticomm`:
`Φ₊(F) Φ₊(G) + Φ₊(G) Φ₊(F) = 2 B(F, G) I` with `B(F, G) = −(F ∧ J₋G) − i (F ∧ G)`. So the
complex quadratic form of the traceless matrices is built from the wedge pairing and `J₋` alone.
Its null elements are the nilpotent matrices, and `nilpotent_null`: for a nonzero nilpotent
traceless `A`, `A A†` is Hermitian with `det = 0` and positive trace: a future null form. So the
null rays of the 4-space, and with them the cone, are read off the 2-form data.

**5. What the data fixes, and what it does not.**
* `lambda_two_id`: a linear map `L` of the 4-space with `L v ∧ L w = v ∧ w` for all `v, w` is `±1`.
  So once the 2-forms are matched with the traceless matrices, the identification of 4-vectors
  with Hermitian forms is fixed up to the sign `v ↦ −v`, which no 2-form sees.
* `center`: a `g` commuting with `X` and `Z` is a scalar `λ I`, and `lorentz_scalar`: it acts on
  the forms as `Q ↦ |λ|² Q`. The matching of 2-forms with traceless matrices is fixed by `B` only
  up to the automorphisms of the traceless matrices, which are conjugations; through §2 these are
  the Lorentz transformations, which are symmetries of all the data. The positive scale `|λ|²`
  is the conformal freedom of `DualityResponse` §4; with `det g = 1` it is `1`.
* `parity_herm`, `parity_swaps`: `adj (herm t x y z) = herm t (−x) (−y) (−z)`, and
  `pairM (adj P) (adj Q) = dualPair P Q`: space inversion exchanges the two halves. Which half is
  matched with `g`-conjugation is the one discrete choice the data leaves; replacing `J₋` by `−J₋`
  (the opposite orientation of the 4-space) makes the other choice.
Fixing the **entire exterior-square action** `Λ² L = I` (every bivector `L v ∧ L w = v ∧ w`)
fixes a map of 4-vectors up to sign (`lambda_two_id`); merely preserving the wedge pairing
`(Λ² L F) ∧ (Λ² L G) = F ∧ G` does **not** force `L = ±I` (every `L ∈ SL(4, ℚ)`, such as
`diag(2, 1/2, 1, 1)`, preserves the wedge pairing). The centraliser of `X`, `Z` is the scalars,
acting by a positive scale (`center`, `lorentz_scalar`). That the remaining freedom is exactly
Lorentz × positive scale × orientation is the classical stabiliser of the Hodge star, not proved
here.

**Prior work.** The correspondence of the two halves of the 2-forms with the two spinor
representations is classical (Penrose–Rindler, *Spinors and Space-Time*, vol. 1 (Cambridge University Press, 1984), ch. 3; Plebański's self-dual formalism). This module adds the
proof over the Gaussian rationals through `P adj Q − Q adj P`, and the derivation of the
identification of 4-vectors with Hermitian forms from the wedge pairing and `J₋`, with what it leaves
free.
-/
namespace ObeliskV6.Bridges.SpinorTwoForms

open ObeliskV6.Forms.Gauss
open ObeliskV6.Forms.Gauss.GQ (I conj)
open ObeliskV6.Forms.HarmonicQuadruple (M2)
open ObeliskV6.Forms.Hermitian
open ObeliskV6.Bridges.LorentzCone (dagger lorentz applyJ wedgeC F2 isHerm_iff dagger_mul
  det_mul det_dagger)

/-! ## 1. The 2-form of two Hermitian forms -/

def adjM (M : MC) : MC := ⟨M.d, -M.b, -M.c, M.a⟩

def subM (A B : MC) : MC := ⟨A.a - B.a, A.b - B.b, A.c - B.c, A.d - B.d⟩

def addM (A B : MC) : MC := ⟨A.a + B.a, A.b + B.b, A.c + B.c, A.d + B.d⟩

def pairM (P Q : MC) : MC := subM (P.mul (adjM Q)) (Q.mul (adjM P))

def dualPair (P Q : MC) : MC := subM ((adjM P).mul Q) ((adjM Q).mul P)

/-- `z₁X + z₂Y + z₃Z`. -/
def sigmaM (z1 z2 z3 : GQ) : MC := ⟨z3, z1 - I * z2, z1 + I * z2, -z3⟩

/-- `v ∧ w` in the basis `e₀₁, e₀₂, e₀₃, e₂₃, e₃₁, e₁₂`, for `v = (t, x, y, z)`. -/
def twoForm (t x y z t' x' y' z' : Rat) : F2 := fun k =>
  rq (if k = 0 then t * x' - x * t' else if k = 1 then t * y' - y * t'
    else if k = 2 then t * z' - z * t' else if k = 3 then y * z' - z * y'
    else if k = 4 then z * x' - x * z' else if k = 5 then x * y' - y * x' else 0)

/-- `Φ₋(F) = Σ (pᵢ + i qᵢ) σᵢ`. -/
def phiMinus (F : F2) : MC := sigmaM (F 0 + I * F 3) (F 1 + I * F 4) (F 2 + I * F 5)

/-- `Φ₊(F) = Σ (pᵢ − i qᵢ) σᵢ`. -/
def phiPlus (F : F2) : MC := sigmaM (F 0 - I * F 3) (F 1 - I * F 4) (F 2 - I * F 5)

theorem hI : I * I = -1 := GQ.I_sq

theorem mul_adj (A : MC) : A.mul (adjM A) = smulM (detM A) Ic := by
  simp only [M2.mul, adjM, smulM, Ic, detM, M2.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem adj_mul_self (A : MC) : (adjM A).mul A = smulM (detM A) Ic := by
  simp only [M2.mul, adjM, smulM, Ic, detM, M2.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- For `det g = 1`, `adj g` is the inverse. -/
theorem adj_inv (g : MC) (hg : detM g = 1) : g.mul (adjM g) = Ic ∧ (adjM g).mul g = Ic := by
  rw [mul_adj, adj_mul_self, hg]
  simp only [smulM, Ic, M2.mk.injEq]; grind

theorem pair_antisymm (P Q : MC) : pairM Q P = M2.neg (pairM P Q) := by
  simp only [pairM, subM, M2.neg, M2.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem pair_coords (t x y z t' x' y' z' : Rat) :
    pairM (herm t x y z) (herm t' x' y' z') =
      smulM (-2) (phiMinus (twoForm t x y z t' x' y' z')) := by
  simp only [pairM, subM, adjM, herm, rq, M2.mul, smulM, phiMinus, sigmaM, twoForm, M2.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;> simp [I] <;> grind

theorem dual_coords (t x y z t' x' y' z' : Rat) :
    dualPair (herm t x y z) (herm t' x' y' z') =
      smulM 2 (phiPlus (twoForm t x y z t' x' y' z')) := by
  simp only [dualPair, subM, adjM, herm, rq, M2.mul, smulM, phiPlus, sigmaM, twoForm, M2.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;> simp [I] <;> grind

/-! ## 2. The equivariance -/

theorem pair_lorentz (g P Q : MC) :
    pairM (lorentz g P) (lorentz g Q) =
      smulM (conj (detM g)) ((g.mul (pairM P Q)).mul (adjM g)) := by
  obtain ⟨a, b, c, d⟩ := g; obtain ⟨p, q, r, s⟩ := P; obtain ⟨p', q', r', s'⟩ := Q
  simp only [pairM, subM, adjM, lorentz, dagger, M2.mul, smulM, detM, GQ.conj_mul,
    GQ.conj_add, M2.mk.injEq]
  have hs : ∀ u v : GQ, conj (u - v) = conj u - conj v := fun u v => by ext <;> simp <;> grind
  simp only [hs, GQ.conj_mul]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem dual_lorentz (g P Q : MC) :
    dualPair (lorentz g P) (lorentz g Q) =
      smulM (detM g) (((adjM (dagger g)).mul (dualPair P Q)).mul (dagger g)) := by
  obtain ⟨a, b, c, d⟩ := g; obtain ⟨p, q, r, s⟩ := P; obtain ⟨p', q', r', s'⟩ := Q
  simp only [dualPair, subM, adjM, lorentz, dagger, M2.mul, smulM, detM, M2.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem conj_one : conj (1 : GQ) = 1 := by ext <;> simp

theorem smul_one (M : MC) : smulM 1 M = M := by
  obtain ⟨a, b, c, d⟩ := M; simp only [smulM, M2.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem smul_cancel (k : GQ) (hk : k ≠ 0) (A B : MC) (h : smulM k A = smulM k B) : A = B := by
  obtain ⟨a, b, c, d⟩ := A; obtain ⟨a', b', c', d'⟩ := B
  simp only [smulM, M2.mk.injEq] at h ⊢
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem two_ne : (2 : GQ) ≠ 0 := by
  intro h; have := congrArg GQ.re h; simp at this

theorem neg_two_ne : (-2 : GQ) ≠ 0 := by
  intro h; have := congrArg GQ.re h; simp at this; grind

/-- **Penrose–Rindler, the `−i` half.** `Φ₋(v' ∧ w') = g Φ₋(v ∧ w) g⁻¹`. -/
theorem penrose_rindler_minus (g : MC) (hg : detM g = 1)
    (t x y z t' x' y' z' T X Y Z T' X' Y' Z' : Rat)
    (h1 : lorentz g (herm t x y z) = herm T X Y Z)
    (h2 : lorentz g (herm t' x' y' z') = herm T' X' Y' Z') :
    phiMinus (twoForm T X Y Z T' X' Y' Z') =
      (g.mul (phiMinus (twoForm t x y z t' x' y' z'))).mul (adjM g) := by
  have e := pair_lorentz g (herm t x y z) (herm t' x' y' z')
  rw [h1, h2, pair_coords, pair_coords, hg, conj_one, smul_one] at e
  apply smul_cancel (-2) neg_two_ne
  rw [e]
  generalize phiMinus (twoForm t x y z t' x' y' z') = A
  obtain ⟨a, b, c, d⟩ := g; obtain ⟨p, q, r, s⟩ := A
  simp only [smulM, M2.mul, adjM, M2.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- **Penrose–Rindler, the `+i` half.** `Φ₊(v' ∧ w') = (g†)⁻¹ Φ₊(v ∧ w) g†`. -/
theorem penrose_rindler_plus (g : MC) (hg : detM g = 1)
    (t x y z t' x' y' z' T X Y Z T' X' Y' Z' : Rat)
    (h1 : lorentz g (herm t x y z) = herm T X Y Z)
    (h2 : lorentz g (herm t' x' y' z') = herm T' X' Y' Z') :
    phiPlus (twoForm T X Y Z T' X' Y' Z') =
      ((adjM (dagger g)).mul (phiPlus (twoForm t x y z t' x' y' z'))).mul (dagger g) := by
  have e := dual_lorentz g (herm t x y z) (herm t' x' y' z')
  rw [h1, h2, dual_coords, dual_coords, hg, smul_one] at e
  apply smul_cancel 2 two_ne
  rw [e]
  generalize phiPlus (twoForm t x y z t' x' y' z') = A
  obtain ⟨a, b, c, d⟩ := g; obtain ⟨p, q, r, s⟩ := A
  simp only [smulM, M2.mul, adjM, dagger, M2.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- `adj (g†)` is the inverse of `g†` when `det g = 1`. -/
theorem adj_dagger_inv (g : MC) (hg : detM g = 1) :
    (dagger g).mul (adjM (dagger g)) = Ic ∧ (adjM (dagger g)).mul (dagger g) = Ic := by
  apply adj_inv; rw [det_dagger, hg, conj_one]

/-! ## 3. The halves of `J₋` -/

theorem applyJ_vals (G : F2) :
    applyJ G 0 = G 3 ∧ applyJ G 1 = G 4 ∧ applyJ G 2 = G 5 ∧
      applyJ G 3 = -G 0 ∧ applyJ G 4 = -G 1 ∧ applyJ G 5 = -G 2 := by
  simp [applyJ, ObeliskV6.Bridges.DualityResponse.six, ObeliskV6.Bridges.DualityResponse.jMinus]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | rfl | grind

theorem phiPlus_J (F : F2) : phiPlus (applyJ F) = smulM I (phiPlus F) := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := applyJ_vals F
  simp only [phiPlus, sigmaM, smulM, h0, h1, h2, h3, h4, h5, M2.mk.injEq]
  have := hI
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem phiMinus_J (F : F2) : phiMinus (applyJ F) = smulM (-I) (phiMinus F) := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := applyJ_vals F
  simp only [phiMinus, sigmaM, smulM, h0, h1, h2, h3, h4, h5, M2.mk.injEq]
  have := hI
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-! ## 4. The bilinear form from the wedge and `J₋` -/

theorem phiPlus_anticomm (F G : F2) :
    addM ((phiPlus F).mul (phiPlus G)) ((phiPlus G).mul (phiPlus F)) =
      smulM (2 * (-(wedgeC F (applyJ G)) - I * wedgeC F G)) Ic := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := applyJ_vals G
  simp only [addM, phiPlus, sigmaM, smulM, M2.mul, Ic, wedgeC, h0, h1, h2, h3, h4, h5,
    M2.mk.injEq]
  have := hI
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- A nonzero nilpotent traceless `A` gives the future null form `A A†`. -/
theorem nilpotent_null (a b c : GQ) (h : a * a + b * c = 0) :
    let A : MC := ⟨a, b, c, -a⟩
    IsHerm (A.mul (dagger A)) ∧ detM (A.mul (dagger A)) = 0 ∧
      ((A.mul (dagger A)).a + (A.mul (dagger A)).d).re =
        GQ.normSq a + GQ.normSq b + GQ.normSq c + GQ.normSq a := by
  intro A
  refine ⟨?_, ?_, ?_⟩
  · rw [isHerm_iff, dagger_mul]
    simp only [A, dagger, ObeliskV6.Bridges.LorentzCone.conj_conj']
  · rw [det_mul, det_dagger]
    have : detM A = 0 := by simp only [A, detM]; grind
    rw [this]; grind
  · simp only [A, M2.mul, dagger, GQ.normSq, conj]; simp; grind

/-! ## 5. What the data fixes -/

/-- The component `(r, s)` of `L eₐ ∧ L e_b`. -/
def wedgeCol (L : Nat → Nat → Rat) (a b r s : Nat) : Rat := L r a * L s b - L s a * L r b

/-- The component `(r, s)` of `eₐ ∧ e_b`. -/
def eWedge (a b r s : Nat) : Rat := if r = a ∧ s = b then 1 else if r = b ∧ s = a then -1 else 0

theorem off_diag (u w : Nat → Rat) (a b r : Nat)
    (h1 : u a * w b - u b * w a = 1) (h2 : u a * w r - u r * w a = 0)
    (h3 : u b * w r - u r * w b = 0) : u r = 0 := by
  have : u r = u a * (u r * w b) - u b * (u r * w a) := by
    have := congrArg (fun k => u r * k) h1; simp at this; grind
  grind

/-- **`Λ² L = 1` forces `L = ±1`.** -/
theorem lambda_two_id (L : Nat → Nat → Rat)
    (h : ∀ a b r s, a < 4 → b < 4 → r < 4 → s < 4 → a ≠ b → wedgeCol L a b r s = eWedge a b r s) :
    (∀ r a, r < 4 → a < 4 → r ≠ a → L r a = 0) ∧
      ((∀ a, a < 4 → L a a = 1) ∨ (∀ a, a < 4 → L a a = -1)) := by
  have off : ∀ r a, r < 4 → a < 4 → r ≠ a → L r a = 0 := by
    intro r a hr ha hra
    let b := if 0 ≠ a ∧ 0 ≠ r then 0 else if 1 ≠ a ∧ 1 ≠ r then 1 else 2
    have hb : b < 4 ∧ b ≠ a ∧ b ≠ r := by
      simp only [b]; split <;> (try split) <;> omega
    have h1 := h a b a b ha hb.1 ha hb.1 (Ne.symm hb.2.1)
    have h2 := h a b a r ha hb.1 ha hr (Ne.symm hb.2.1)
    have h3 := h a b b r ha hb.1 hb.1 hr (Ne.symm hb.2.1)
    have e1 : eWedge a b a b = 1 := by unfold eWedge; simp
    have e2 : eWedge a b a r = 0 := by
      unfold eWedge; split <;> (try split) <;> first | rfl | (exfalso; omega)
    have e3 : eWedge a b b r = 0 := by
      unfold eWedge; split <;> (try split) <;> first | rfl | (exfalso; omega)
    rw [e1] at h1; rw [e2] at h2; rw [e3] at h3
    simp only [wedgeCol] at h1 h2 h3
    exact off_diag (fun k => L k a) (fun k => L k b) a b r h1 h2 h3
  refine ⟨off, ?_⟩
  have prod : ∀ a b, a < 4 → b < 4 → a ≠ b → L a a * L b b = 1 := by
    intro a b ha hb hab
    have h1 := h a b a b ha hb ha hb hab
    have e1 : eWedge a b a b = 1 := by unfold eWedge; simp
    rw [e1] at h1; simp only [wedgeCol] at h1
    rw [off b a hb ha (Ne.symm hab), off a b ha hb hab] at h1
    grind
  have p01 := prod 0 1 (by omega) (by omega) (by omega)
  have p02 := prod 0 2 (by omega) (by omega) (by omega)
  have p03 := prod 0 3 (by omega) (by omega) (by omega)
  have p12 := prod 1 2 (by omega) (by omega) (by omega)
  have e12 : L 1 1 = L 2 2 := by grind
  have e01 : L 0 0 = L 1 1 := by grind
  have e03 : L 0 0 = L 3 3 := by grind
  have hsq : (L 0 0 - 1) * (L 0 0 + 1) = 0 := by grind
  rcases Rat.mul_eq_zero.mp hsq with e | e
  · left; intro a ha
    have : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> grind
  · right; intro a ha
    have : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> grind

/-- `g` commuting with `X` and `Z` is a scalar. -/
theorem center (g : MC) (hx : g.mul Xc = Xc.mul g) (hz : g.mul Zc = Zc.mul g) :
    g = ⟨g.a, 0, 0, g.a⟩ := by
  obtain ⟨a, b, c, d⟩ := g
  simp only [M2.mul, Xc, Zc, M2.mk.injEq] at hx hz ⊢
  obtain ⟨x1, x2, x3, x4⟩ := hx; obtain ⟨z1, z2, z3, z4⟩ := hz
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- A scalar acts on the forms by the positive scale `|λ|²`. -/
theorem lorentz_scalar (l : GQ) (Q : MC) : lorentz ⟨l, 0, 0, l⟩ Q = smulM (l * conj l) Q := by
  obtain ⟨p, q, r, s⟩ := Q
  simp only [lorentz, dagger, M2.mul, smulM, M2.mk.injEq]
  have : conj (0 : GQ) = 0 := by ext <;> simp
  rw [this]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- Space inversion is `adj` on the forms. -/
theorem parity_herm (t x y z : Rat) : adjM (herm t x y z) = herm t (-x) (-y) (-z) := by
  simp only [adjM, herm, rq, M2.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;> simp <;> grind

/-- Space inversion exchanges the two halves. -/
theorem parity_swaps (P Q : MC) : pairM (adjM P) (adjM Q) = dualPair P Q := by
  obtain ⟨p, q, r, s⟩ := P; obtain ⟨p', q', r', s'⟩ := Q
  simp only [pairM, dualPair, subM, adjM, M2.mul, M2.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

end ObeliskV6.Bridges.SpinorTwoForms
