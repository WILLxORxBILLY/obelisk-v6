import Obelisk.Readings.MeridianSymmetry
import ObeliskV6.Sums
import ObeliskV6.Cocycles.Z2xZ2
import ObeliskV6.Fusion.Dimensions
import ObeliskV6.Bridges.TwoCategoryDatum
import ObeliskV6.Forms.BinaryForm

/-!
# Join: the two swaps of the harmonic quadruple on the sandwich side

Lean core only. Joins `ObeliskV6.Forms.HarmonicQuadruple` and `Forms.BinaryForm` to
`Cocycles.Z2xZ2`, `Readings.MeridianSymmetry`, `Bridges.MirrorFusion` (through `Fusion.Rings`),
`Fusion.Dimensions` and `Bridges.TwoCategoryDatum`. No choice is added beyond those of the
forms modules; the identification of `ℤ/2 × ℤ/2` with the projective Klein group,
`(1, 0) ↦ [Z]`, `(0, 1) ↦ [X]`, is a labelling.

**1. The sign is a cocycle class.** Lift `a ∈ ℤ/2 × ℤ/2` to the word `W(a) = X^{a₂} Z^{a₁}`.
* `lift_mul`: `W(a) W(b) = (−1)^{ω(a, b)} W(a + b)` with `ω(a, b) = a₁ b₂` (`omega`).
* `omega_cocycle`: `ω` is a 2-cocycle (mod 2, all 64 triples).
* `omega_not_coboundary_Q`: no rational relabelling `β` makes `ω/2 − δβ` integer-valued: the class
  of `ω` in `H²(ℤ/2 × ℤ/2, ℚ/ℤ)` is not zero. `lift_commutator`: `W(a)` and `W(b)` commute up to
  the sign `(−1)^{ω(a,b) + ω(b,a)}`; `X`, `Z` anticommute.
* `pi_eq_cup`: the repository's 4-cocycle is the cup product `π = ω ⌣ σ`, where
  `σ(c, d) = c₂ d₂` (`sigma`) is the multiplier of the lift `(0, 1) ↦ XZ`, `(1, 0) ↦ 1`
  (`xz_lift_mul`, from `(XZ)² = −1`). So the sign in "commute projectively, anticommute
  linearly" is not `π` itself (it is a degree-2 class, `π` a degree-4 class); `π` is that sign
  cupped with the sign of the complex structure `XZ`.

**2. The signed words are the reflection group of the meridian, and their plane is the line of
`Rep(D₄)`.**
* `toSym_mul`, `toSym_bijective`, `act_matrix`: `w ↦ toSym w` is an isomorphism of the eight signed
  words onto `MeridianSymmetry.Sym`, and each word acts on the signed meridian plane by its matrix:
  `X` is the mirror `s1`, `Z` the half-turn `sy`, `XZ` the quarter turn `r`, `−1` the center `c`.
* `characters_fuse`: the trace `χ₄(w) = tr w` and the four sign characters `χ₀ … χ₃` of
  `D₄ → ℤ/2 × ℤ/2` multiply pointwise as `Fusion.tyKlein`:
  `χ_i χ_j = Σ_k N_{ij}^k χ_k` for all `i, j < 5`. In particular `χ₄² = χ₀ + χ₁ + χ₂ + χ₃`:
  the plane on which `X` and `Z` act is the object `m`, `m ⊗ m = 1 + a + b + ab`, the label `4`
  that `Bridges.MirrorFusion.rho` sends to the mirror `L`. `trace_one_is_dim`: `χ₄(1) = 2`, the
  quantum dimension `Fusion.tyKleinDim 4`.
* `datum_klein_not_projective`: the Klein group of `Bridges.TwoCategoryDatum` (`{e, sx, sy, c}`,
  the words `±1, ±Z`) contains the center and meets the projective Klein group in two classes
  only; the projective Klein group of the document is the quotient by the center. The two
  Klein groups are different groups inside one `D₄`. What they share is `π` (item 1).

**3. The angle.** For the trace pairing `⟨A, B⟩ = tr(AB)`:
* `boundary_angle_iff`: a form `Q = tI + xX + zZ` has `2⟨Q, I⟩² = ⟨Q, Q⟩⟨I, I⟩`
  (`cos² = 1/2` against the identity) exactly when `det Q = 0`: the boundary is the set where `cos² = 1/2`.
* `rank_one_angle`: in every dimension `n`, a rank-one form `P = λ v vᵀ` has
  `n · tr(P)² = tr(P²) · tr(I²)`, so `cos²(P, I) = 1/n`.
* `distinctions_unbiased`: the four distinctions as projectors (`[1:0], [0:1], [1:1], [1:−1]`)
  pair across the two pairs to `1/2 = tr(P ω)` and within a pair to `0`; two unbiased bases.
* `angle_matches_ty_number`: for `n = 2, …, 5`, the number `cos²(P, I) = 1/n` equals the number
  `Fusion.ty_unbiased` gives for the unbiased pairings of `TY(ℤ/n)`, `1/d_m²`, both being `1/n`; at
  `n = 2`, Ising's `1/d_σ² = 1/2`. This is an equality of numbers, with no map between the angle and
  the fusion data (formerly `angle_is_dimension`).
-/
namespace ObeliskV6.Bridges.SignedWords

open ObeliskV6.Forms.HarmonicQuadruple
open ObeliskV6.Cocycles.Z2xZ2
open Obelisk.MeridianSymmetry

/-! ## 1. The multiplier -/

/-- `W(a) = X^{a₂} Z^{a₁}`. -/
def W (a : G) : Word := ⟨false, a.2, a.1⟩

/-- `ω(a, b) = a₁ b₂`. -/
def omega (a b : G) : Int := v a.1 * v b.2

def toBool (n : Int) : Bool := n % 2 == 1

theorem lift_mul (a b : G) : (W a).mul (W b) = ⟨toBool (omega a b), (add a b).2, (add a b).1⟩ := by
  obtain ⟨_ | _, _ | _⟩ := a <;> obtain ⟨_ | _, _ | _⟩ := b <;> rfl

def d2 (f : G → G → Int) (a b c : G) : Int := f b c - f (add a b) c + f a (add b c) - f a b

theorem omega_cocycle :
    allG.all (fun a => allG.all fun b => allG.all fun c => d2 omega a b c % 2 == 0) = true := by
  decide

theorem omega_not_coboundary_Q :
    ¬ ∃ β : G → Rat, ∀ a b, ∃ m : Int,
      (omega a b : Rat) / 2 - (β a + β b - β (add a b)) = m := by
  rintro ⟨β, hβ⟩
  obtain ⟨m1, h1⟩ := hβ (true, false) (false, true)
  obtain ⟨m2, h2⟩ := hβ (false, true) (true, false)
  have e1 : (omega (true, false) (false, true) : Rat) = 1 := by simp [omega, v]
  have e2 : (omega (false, true) (true, false) : Rat) = 0 := by simp [omega, v]
  have ad : add (true, false) (false, true) = add (false, true) (true, false) := rfl
  rw [e1] at h1; rw [e2, ← ad] at h2
  have : ((2 * (m1 - m2) : Int) : Rat) = 1 := by push_cast; grind
  have : (2 * (m1 - m2) : Int) = 1 := by exact_mod_cast this
  omega

theorem lift_commutator :
    (W (true, false)).mul (W (false, true)) ≠ (W (false, true)).mul (W (true, false)) ∧
      ((W (true, false)).mul (W (false, true))).i = ((W (false, true)).mul (W (true, false))).i ∧
      ((W (true, false)).mul (W (false, true))).j = ((W (false, true)).mul (W (true, false))).j ∧
      W (true, false) = wZ ∧ W (false, true) = wX := by decide

/-- `σ(c, d) = c₂ d₂`. -/
def sigma (c d : G) : Int := v c.2 * v d.2

/-- The lift `(0, 1) ↦ XZ`. -/
def Y (a : G) : Word := if a.2 then wXZ else Word.one

theorem xz_lift_mul (a b : G) :
    (Y a).mul (Y b) = (⟨toBool (sigma a b), false, false⟩ : Word).mul (Y (add a b)) := by
  obtain ⟨_ | _, _ | _⟩ := a <;> obtain ⟨_ | _, _ | _⟩ := b <;> rfl

/-- **`π = ω ⌣ σ`.** -/
theorem pi_eq_cup (a b c d : G) : pi a b c d = omega a b * sigma c d := by
  simp only [pi, omega, sigma, Int.mul_assoc]

/-! ## 2. The reflection group of the meridian -/

/-- The signed word as a symmetry of the signed meridian plane. -/
def toSym (w : Word) : Sym :=
  match w.s, w.i, w.j with
  | false, false, false => e
  | false, false, true => sy
  | false, true, false => s1
  | false, true, true => r
  | true, false, false => c
  | true, false, true => sx
  | true, true, false => s2
  | true, true, true => r3

theorem toSym_mul :
    allWords.all (fun w => allWords.all fun w' =>
      toSym (w.mul w') == (toSym w).mul (toSym w')) = true := by decide

theorem toSym_bijective :
    (allWords.map toSym).Nodup ∧
      elts.all (fun g => (allWords.map toSym).any fun h => decide (h = g)) = true := by decide

theorem toSym_generators : toSym wX = s1 ∧ toSym wZ = sy ∧ toSym wXZ = r ∧
    toSym ⟨true, false, false⟩ = c := by decide

/-- Each word acts on the meridian plane by its matrix. -/
theorem act_matrix (w : Word) (x y : Int) :
    act (toSym w) ⟨x, y⟩ = ⟨w.matrix.a * x + w.matrix.b * y, w.matrix.c * x + w.matrix.d * y⟩ := by
  obtain ⟨_ | _, _ | _, _ | _⟩ := w <;>
    simp [toSym, act, smul, Word.matrix, Mpow, X, Z, M2.mul, M2.neg, M2.one, e, sy, s1, r, c, sx,
      s2, r3] <;> omega

/-- The trace character and the four sign characters. -/
def chi (k : Nat) (w : Word) : Int :=
  if k = 4 then w.matrix.a + w.matrix.d
  else (if k % 2 = 1 ∧ w.i then -1 else 1) * (if k / 2 % 2 = 1 ∧ w.j then -1 else 1)

/-- `Σ_{k < 5} N_{ij}^k χ_k(w)` with the structure constants of `Rep(D₄)`. -/
def fuseChi (i j : Nat) (w : Word) : Int :=
  (ObeliskV6.Fusion.tyKlein.N i j 0 : Int) * chi 0 w + (ObeliskV6.Fusion.tyKlein.N i j 1 : Int) * chi 1 w +
    (ObeliskV6.Fusion.tyKlein.N i j 2 : Int) * chi 2 w + (ObeliskV6.Fusion.tyKlein.N i j 3 : Int) * chi 3 w +
    (ObeliskV6.Fusion.tyKlein.N i j 4 : Int) * chi 4 w

/-- **The plane is the line of `Rep(D₄)`.** -/
theorem characters_fuse (w : Word) (i : Nat) (hi : i < 5) (j : Nat) (hj : j < 5) :
    chi i w * chi j w = fuseChi i j w := by
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  obtain ⟨_ | _, _ | _, _ | _⟩ := w <;>
    rcases hi' with rfl | rfl | rfl | rfl | rfl <;> rcases hj' with rfl | rfl | rfl | rfl | rfl <;>
    decide

theorem trace_one_is_dim :
    chi 4 Word.one = 2 ∧ ObeliskV6.Fusion.tyKleinDim 4 = ⟨2, 0⟩ := by decide

/-- The datum's Klein group `{e, sx, sy, c}` is the words `±1, ±Z`; it contains the center, and
its image in the projective Klein group (forget the sign) has two elements. -/
theorem datum_klein_not_projective :
    (allG.map fun g => ObeliskV6.Bridges.TwoCategoryDatum.toSym g) = [e, sy, sx, c] ∧
      [e, sy, sx, c] = [Word.one, wZ, ⟨true, false, true⟩, ⟨true, false, false⟩].map toSym ∧
      ([Word.one, wZ, ⟨true, false, true⟩, ⟨true, false, false⟩].map fun w => (w.i, w.j)).eraseDups
        = [(false, false), (false, true)] := by decide

/-! ## 3. The angle -/

open ObeliskV6.Forms.BinaryForm

/-- **The boundary is where `cos² = 1/2` in the trace pairing.** -/
theorem boundary_angle_iff (Q : Form) :
    2 * (Form.pair Q ⟨1, 0, 0⟩ * Form.pair Q ⟨1, 0, 0⟩) =
        Form.pair Q Q * Form.pair ⟨1, 0, 0⟩ ⟨1, 0, 0⟩ ↔ Q.det = 0 := by
  simp only [Form.pair, Form.det]; constructor <;> intro h <;> grind

open ObeliskV6.Sums

theorem S_prod (n : Nat) (f g : Nat → Rat) :
    S n (fun i => S n (fun j => f i * g j)) = S n f * S n g := by
  rw [S_ext (fun i _ => S_mul n (f i) g)]
  rw [show (fun i => f i * S n g) = (fun i => S n g * f i) from funext fun i => by grind, S_mul]
  grind

theorem S_one (n : Nat) : S n (fun _ => (1 : Rat)) = n := by
  induction n with
  | zero => rfl
  | succ k ih => rw [S_succ, ih]; push_cast; grind

theorem S_delta (n : Nat) :
    S n (fun i => S n (fun j => (if i = j then (1 : Rat) else 0) * (if j = i then 1 else 0))) = n := by
  have inner : ∀ i, i < n →
      S n (fun j => (if i = j then (1 : Rat) else 0) * (if j = i then 1 else 0)) = 1 := by
    intro i hi
    have : ∀ m, S m (fun j => (if i = j then (1 : Rat) else 0) * (if j = i then 1 else 0)) =
        if i < m then 1 else 0 := by
      intro m
      induction m with
      | zero => simp [S]
      | succ m ih =>
        rw [S_succ, ih]
        by_cases h : i = m
        · subst h; simp <;> grind
        · have : ¬ m = i := fun e => h e.symm
          by_cases hm : i < m
          · simp [h, this, hm, show i < m + 1 by omega] <;> grind
          · simp [h, this, hm, show ¬ i < m + 1 by omega] <;> grind
    rw [this n]; simp [hi]
  rw [S_ext inner, S_one]

/-- **`cos²(P, I) = 1/n` for every rank-one form `P = λ v vᵀ` in dimension `n`.** -/
theorem rank_one_angle (n : Nat) (lam : Rat) (vv : Nat → Rat) :
    let P : Nat → Nat → Rat := fun i j => lam * vv i * vv j
    let Id : Nat → Nat → Rat := fun i j => if i = j then 1 else 0
    let tr := S n (fun i => P i i)
    let trP2 := S n (fun i => S n (fun j => P i j * P j i))
    let trI2 := S n (fun i => S n (fun j => Id i j * Id j i))
    trI2 = n ∧ trP2 = tr * tr ∧ (n : Rat) * (tr * tr) = trP2 * trI2 := by
  intro P Id tr trP2 trI2
  have h1 : trI2 = n := S_delta n
  have h2 : trP2 = tr * tr := by
    have : trP2 = S n (fun i => S n (fun j => (lam * (vv i * vv i)) * (lam * (vv j * vv j)))) :=
      S_ext fun i _ => S_ext fun j _ => by simp only [P]; grind
    rw [this, S_prod]
    have e : S n (fun i => lam * (vv i * vv i)) = tr := S_ext fun i _ => by simp only [P]; grind
    rw [e]
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]; grind

/-- The projector onto `[u : v]`, `(u, v)ᵀ(u, v)/(u² + v²)`. -/
def proj (u v : Rat) : M2 Rat :=
  ⟨u * u / (u * u + v * v), u * v / (u * u + v * v), u * v / (u * u + v * v),
    v * v / (u * u + v * v)⟩

def trace (M : M2 Rat) : Rat := M.a + M.d

def omegaState : M2 Rat := ⟨1 / 2, 0, 0, 1 / 2⟩

/-- **The two pairs of distinctions are unbiased bases.** -/
theorem distinctions_unbiased :
    let isP := proj 0 1
    let isNot := proj 1 0
    let both := proj 1 1
    let neither := proj (-1) 1
    trace (isP.mul both) = 1 / 2 ∧ trace (isP.mul neither) = 1 / 2 ∧
      trace (isNot.mul both) = 1 / 2 ∧ trace (isNot.mul neither) = 1 / 2 ∧
      trace (isP.mul isNot) = 0 ∧ trace (both.mul neither) = 0 ∧
      trace (isP.mul omegaState) = 1 / 2 ∧ trace (both.mul omegaState) = 1 / 2 := by
  simp only [trace, proj, M2.mul, omegaState]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

/-- **A match of numbers.** `cos²(P, I) = 1/n` equals `1/d_m²` for `TY(ℤ/n)`, `n = 2, …, 5`. -/
theorem angle_matches_ty_number :
    (1 : Rat) / 2 = 1 / (ObeliskV6.Fusion.ty2.outcomes 2 2 : Rat) ∧
      (1 : Rat) / 3 = 1 / (ObeliskV6.Fusion.ty3.outcomes 3 3 : Rat) ∧
      (1 : Rat) / 4 = 1 / (ObeliskV6.Fusion.ty4.outcomes 4 4 : Rat) ∧
      (1 : Rat) / 5 = 1 / (ObeliskV6.Fusion.ty5.outcomes 5 5 : Rat) := by
  obtain ⟨a, b, c, d⟩ := ObeliskV6.Fusion.ty_unbiased
  exact ⟨a.symm, b.symm, c.symm, d.symm⟩

/-- The former name of `angle_matches_ty_number`, kept for one contract version. -/
@[deprecated angle_matches_ty_number (since := "2026-12-10")] theorem angle_is_dimension :
    (1 : Rat) / 2 = 1 / (ObeliskV6.Fusion.ty2.outcomes 2 2 : Rat) ∧
      (1 : Rat) / 3 = 1 / (ObeliskV6.Fusion.ty3.outcomes 3 3 : Rat) ∧
      (1 : Rat) / 4 = 1 / (ObeliskV6.Fusion.ty4.outcomes 4 4 : Rat) ∧
      (1 : Rat) / 5 = 1 / (ObeliskV6.Fusion.ty5.outcomes 5 5 : Rat) :=
  angle_matches_ty_number

end ObeliskV6.Bridges.SignedWords
