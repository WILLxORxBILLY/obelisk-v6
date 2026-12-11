import ObeliskV6.Cocycles.Cyclic

/-!
# Join: the coherence sign on the cone, the quaternion lift and the lens-space pairing

Lean core only. Joins the derivation's cone (two fields, the discriminant of a binary form) to the
associator sign of the mirror's defect (`Cocycles.Cyclic`, the class `abc` on `ℤ/2`). The setting is
the configuration space of a pair of points of the complex projective line: the two fields' root
lines. **Exchange** `F` swaps the two points. **Conjugation** `c` conjugates both. `F` and `c`
commute and generate `K = ℤ/2 × ℤ/2`. Where the two points coincide (the diagonal) the
configuration meets the cone.

**1. The ordering sign.** On a conjugation-invariant unordered pair `{u, v}` with `u ≠ v` (the
roots of a real quadratic), conjugation either fixes the ordered pair (both points real:
`real_pair_fixed`) or exchanges it (a conjugate pair `(u, ū)`: `conj_pair_swapped`; conversely
`fixed_iff_real`, `swapped_iff_conj`). (On an arbitrary ordered complex pair, conjugation need do
neither, e.g. `(i, 2i) ↦ (−i, −2i)`.) Which one happens is read off the discriminant of the monic
quadratic with those roots: positive for a distinct real pair (`real_pair_disc`), negative for a
non-real conjugate pair (`conj_pair_disc`). So the exterior of the cone is the real-pair side and
the interior is the conjugate-pair side.
The ordering line is the sign line of the ordered double cover, on which `F` acts by `−1`. On it,
conjugation acts at a point it fixes by the character of the element of `K` that fixes the ordered
pair: `c` outside and `cF` inside. A character `χ` of `K` with `χ(F) = −1` is fixed up to
`χ(c) = ±1`. `ordering_ratio`: for both choices, the inside eigenvalue over the outside one is `−1`.
`ordering_line`: the lift from the ordered cover (`χ(c) = +1`) gives `+1` outside and `−1` inside.
So the cone separates two opposite actions of one symmetry on one line. That relative sign does not
depend on the remaining choice.

**2. The quaternion lift.** At a real point of the diagonal, in the coordinates
`(m₁, m₂, δ₁, δ₂)` (mean and difference, real and imaginary parts), `F` reverses `δ₁, δ₂`, `c`
reverses `m₂, δ₂`, and `Fc` reverses `m₂, δ₁`. Each is a rotation by `π` in a coordinate plane, and
lifts to the product of the plane's two Clifford generators (`e_i² = −1`; `bmul` is the product of
basis blades of the Clifford algebra on four generators). `quaternion_lift`: `F̂ = e₃e₄` and
`ĉ = e₂e₄` square to `−1`, anticommute, and their product squares to `−1`. These are the relations of
the quaternion group `Q₈`. `planes_anticommute_iff`: two coordinate-plane rotations' lifts
anticommute exactly when the planes share one direction. The derivation's harmonic exchanges
(`Forms.HarmonicQuadruple`) give instead the dihedral group, with lifts squaring to `+1, +1`.
`w2_tangent`: the second Stiefel–Whitney class of the four tangent lines, whose characters are
`0, b, a, a + b` (`a` for exchange, `b` for conjugation), is `a² + ab + b²`. `w2_irreducible`: it
is not a product of two linear forms over `𝔽₂`. `w2_restrictions`: it is nonzero on each of the
three cyclic subgroups, matching each lift squaring to `−1`. The dihedral class `ab` is zero on the
two generators (`dihedral_restrictions`).

**3. The lens-space pairing.** The diagonal of `ℂP¹ × ℂP¹` descends to the conic in
`ℂP² = Sym²(ℂP¹)`, whose normal disc bundle has intersection lattice `[4]`. Its boundary, the
normal link, is the circle bundle of Euler number `4`: the lens space `L(4, 1)`. That lattice gives
the discriminant group `ℤ/4`. On it the linking form is `b(x, y) = xy/4` (`lk`, in units of `1/4`)
and the even lattice's quadratic form is `q(x) = x²/8` (`qf`, in units of `1/8`).
* `qf_refines`: `q` refines `b`.
* `lk_nondegenerate`: `b` is nondegenerate.
* `central_fermion`: `q(2) = 1/2`. The central winding `2` has twist `−1`, so it cannot be condensed
  in one field.
* `doubled_boson`: in the field and its mirror (`q ⊕ −q`), `(2, 2)` has twist `+1`.
* `central_character`: the character of `2` under the linking form is `x ↦ (−1)^x`. This is the
  holonomy of the ordering line around the normal link.
* `two_extensions`: it extends to `ℤ/4 ⋊ ℤ/2` (winding and reflection) in exactly two ways,
  `c ↦ ±1`. §1 picks one at a real reference point.

**4. The cubic class.** The residual coherence choice is the class `abc` on `ℤ/2`
(`Cocycles.Cyclic.lemma5_not_coboundary_Q`: not a coboundary over `ℚ/ℤ`).
* `cubic_neutral`: it is trivial whenever one degree is even. Stacking it therefore leaves the
  neutral sector and its condensate unchanged.
* `cubic_odd`: it is `−1` on three odd defects. So stacking it flips the sign of the odd recoupling
  `F^{σσσ}_σ`, and with it the Frobenius–Schur sign.

The symmetric form `p(a)p(b)p(c)`, with `p` the total parity of the two fields' reversals
(`symCubic`):
* is a 3-cocycle (`symCubic_cocycle`);
* is invariant under exchanging the fields (`symCubic_exchange`);
* is the nontrivial class on each single reversal (`symCubic_single`);
* is trivial on the simultaneous reversal (`symCubic_diagonal`).

So exact symmetry of the two fields does not by itself force the sign.

**5. Where the sign lives (derivation, with cited steps; not proved here).** Let
`𝒴 = EG ×_G (ℂP¹ × ℂP¹)` with `G = ℤ/2` exchanging the factors. Let `𝒰` be its part off the diagonal
`D`, which is homotopy equivalent to `ℝP²`. The diagonal has an equivariantly oriented normal plane,
on which `F` acts by `−1`.
* The Thom isomorphism gives `H³(𝒴, 𝒰; U(1)) ≅ H¹_G(D; U(1)) ≅ ℤ/2`.
* Since `H²` and `H³` of `ℝP²` with `U(1)` coefficients vanish, this is all of `H³(𝒴; U(1))`.
* The self-intersection formula with `c₁^G(N_D) = 2h + u` identifies the Gysin image of the sign
  character `ℓ` with `(−1)^{a³}`.

Hence, for a closed 3-manifold `M` with an equivariant configuration `f` transverse to the diagonal
and `Z = f⁻¹(D)`: `(−1)^{∫_M a³} = (−1)^{∫_Z a}`. The cubic response is the sign holonomy of the
exchange background along the curve where the family meets the cone. `ℝP³` detects it with `−1`.
The topology here (the Thom isomorphism, the Gysin map, the self-intersection formula) is textbook
and is not yet in `Cited/`. The finite pieces above are exact. This module records the
localisation as a derivation, not a theorem. OPEN.md lists the citation as the next step.
-/
namespace ObeliskV6.Bridges.ConeSign

theorem sq_pos' (x : Rat) (hx : x ≠ 0) : 0 < x * x := by
  by_cases h : 0 < x
  · exact Rat.mul_pos h h
  · have h' : 0 < -x := by grind
    have := Rat.mul_pos h' h'
    have e : -x * -x = x * x := by grind
    rw [e] at this; exact this

/-! ## 1. The ordering sign -/

/-- A point `x + iy` of an affine chart of the projective line. -/
abbrev Pt := Rat × Rat

def conj (u : Pt) : Pt := (u.1, -u.2)
/-- Conjugation of an ordered pair. -/
def cPair (p : Pt × Pt) : Pt × Pt := (conj p.1, conj p.2)
/-- Exchange of an ordered pair. -/
def fPair (p : Pt × Pt) : Pt × Pt := (p.2, p.1)

theorem real_pair_fixed (x y : Rat) : cPair ((x, 0), (y, 0)) = ((x, 0), (y, 0)) := by
  simp [cPair, conj]

theorem conj_pair_swapped (u : Pt) : cPair (u, conj u) = fPair (u, conj u) := by
  simp [cPair, fPair, conj]

/-- A pair fixed by conjugation is real; a pair conjugation exchanges is a conjugate pair. -/
theorem fixed_iff_real (u v : Pt) : cPair (u, v) = (u, v) ↔ u.2 = 0 ∧ v.2 = 0 := by
  obtain ⟨u1, u2⟩ := u; obtain ⟨v1, v2⟩ := v
  simp only [cPair, conj, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨-, h1⟩, ⟨-, h2⟩⟩; constructor <;> grind
  · rintro ⟨h1, h2⟩; simp [h1, h2]

theorem swapped_iff_conj (u v : Pt) : cPair (u, v) = fPair (u, v) ↔ v = conj u := by
  obtain ⟨u1, u2⟩ := u; obtain ⟨v1, v2⟩ := v
  simp only [cPair, fPair, conj, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨h1, h2⟩, -⟩; exact ⟨h1.symm, by grind⟩
  · rintro ⟨rfl, rfl⟩; simp

/-- Discriminant `s² − 4p` of `z² − s z + p` with roots `x₁, x₂` real: `(x₁ − x₂)²`. -/
theorem real_pair_disc (x₁ x₂ : Rat) (h : x₁ ≠ x₂) :
    0 < (x₁ + x₂) * (x₁ + x₂) - 4 * (x₁ * x₂) := by
  have : (x₁ + x₂) * (x₁ + x₂) - 4 * (x₁ * x₂) = (x₁ - x₂) * (x₁ - x₂) := by grind
  rw [this]
  exact sq_pos' _ (fun e => h (by grind))

/-- Roots `x ± iy`, `y ≠ 0`: `z² − 2x z + (x² + y²)` has discriminant `−4y² < 0`. -/
theorem conj_pair_disc (x y : Rat) (h : y ≠ 0) :
    (2 * x) * (2 * x) - 4 * (x * x + y * y) < 0 := by
  have : (2 * x) * (2 * x) - 4 * (x * x + y * y) = -(4 * (y * y)) := by grind
  rw [this]
  have hy := sq_pos' y h
  grind

/-- `K = ⟨F, c⟩`: (exchange bit, conjugation bit). -/
abbrev K := Bool × Bool

/-- The character of `K` with `χ(F) = s`, `χ(c) = t`. -/
def chi (s t : Int) (g : K) : Int := (if g.1 then s else 1) * (if g.2 then t else 1)

/-- Outside the fixing element is `c`; inside it is `cF`. -/
def outside : K := (false, true)
def inside : K := (true, true)

theorem ordering_ratio (t : Int) (ht : t = 1 ∨ t = -1) :
    chi (-1) t inside = -(chi (-1) t outside) := by
  rcases ht with rfl | rfl <;> decide

theorem ordering_line : chi (-1) 1 outside = 1 ∧ chi (-1) 1 inside = -1 := by decide

/-! ## 2. The quaternion lift -/

/-- Sign of the blade product `e_A e_B` (bit masks of four generators, `e_i² = −1`). -/
def bsign (A B : Nat) : Int :=
  let s := (List.range 4).foldl
    (fun acc i => if A.testBit i then acc + (List.range i).countP (fun j => B.testBit j) else acc) 0
  let t := (List.range 4).countP (fun i => A.testBit i && B.testBit i)
  if (s + t) % 2 = 0 then 1 else -1

/-- Product of signed blades. -/
def bmul (x y : Int × Nat) : Int × Nat := (x.1 * y.1 * bsign x.2 y.2, x.2 ^^^ y.2)

/-- `F̂ = e₃e₄`, `ĉ = e₂e₄` (generators `e₁ … e₄` are bits `0 … 3`). -/
def Fhat : Int × Nat := bmul (1, 4) (1, 8)
def chat : Int × Nat := bmul (1, 2) (1, 8)

theorem quaternion_lift :
    bmul Fhat Fhat = (-1, 0) ∧ bmul chat chat = (-1, 0) ∧
    bmul Fhat chat = ((-1) * (bmul chat Fhat).1, (bmul chat Fhat).2) ∧
    bmul (bmul Fhat chat) (bmul Fhat chat) = (-1, 0) ∧
    (bmul Fhat chat).2 = 6 := by
  decide

/-- The six coordinate planes, as masks with two bits. -/
def planes : List Nat := [3, 5, 6, 9, 10, 12]

def shared (P Q : Nat) : Nat := (List.range 4).countP (fun i => P.testBit i && Q.testBit i)

theorem planes_anticommute_iff :
    ∀ P ∈ planes, ∀ Q ∈ planes,
      (bmul (1, P) (1, Q) = ((-1) * (bmul (1, Q) (1, P)).1, (bmul (1, Q) (1, P)).2) ↔
        shared P Q = 1) := by
  decide

/-- A quadratic polynomial over `𝔽₂` in `a, b`: coefficients of `(a², ab, b²)`. -/
abbrev Quad2 := Bool × Bool × Bool
/-- A linear form `p₁ a + p₂ b`. -/
abbrev Lin2 := Bool × Bool

def lmul (p q : Lin2) : Quad2 := (p.1 && q.1, xor (p.1 && q.2) (p.2 && q.1), p.2 && q.2)
def qadd (x y : Quad2) : Quad2 := (xor x.1 y.1, xor x.2.1 y.2.1, xor x.2.2 y.2.2)

/-- The second elementary symmetric polynomial of a list of linear forms. -/
def e2 : List Lin2 → Quad2
  | [] => (false, false, false)
  | p :: ps => qadd (e2 ps) (ps.foldl (fun acc q => qadd acc (lmul p q)) (false, false, false))

/-- The characters of the four tangent lines: `0, b, a, a + b`. -/
def tangent : List Lin2 := [(false, false), (false, true), (true, false), (true, true)]

theorem w2_tangent : e2 tangent = (true, true, true) := by decide

theorem w2_irreducible : ∀ p₁ p₂ q₁ q₂ : Bool, lmul (p₁, p₂) (q₁, q₂) ≠ (true, true, true) := by
  decide

/-- Restriction to the cyclic subgroup generated by `x ∈ 𝔽₂²`. -/
def restrict (f : Quad2) (x : Lin2) : Bool :=
  xor (xor (f.1 && x.1) (f.2.1 && x.1 && x.2)) (f.2.2 && x.2)

theorem w2_restrictions :
    restrict (true, true, true) (true, false) = true ∧
    restrict (true, true, true) (false, true) = true ∧
    restrict (true, true, true) (true, true) = true := by decide

theorem dihedral_restrictions :
    restrict (false, true, false) (true, false) = false ∧
    restrict (false, true, false) (false, true) = false ∧
    restrict (false, true, false) (true, true) = true := by decide

/-! ## 3. The lens-space pairing -/

/-- Linking form of `L(4,1)` in units of `1/4`. -/
def lk (x y : Fin 4) : Nat := (x.val * y.val) % 4
/-- Quadratic form of the lattice `[4]` in units of `1/8`. -/
def qf (x : Fin 4) : Nat := (x.val * x.val) % 8

theorem qf_refines : ∀ x y : Fin 4, (qf (x + y) + 16 - qf x - qf y) % 8 = (2 * lk x y) % 8 := by
  decide

theorem lk_nondegenerate : ∀ x : Fin 4, (∀ y : Fin 4, lk x y = 0) → x = 0 := by decide

theorem central_fermion : qf 2 = 4 := by decide

theorem doubled_boson : (qf 2 + (8 - qf 2)) % 8 = 0 := by decide

theorem central_character : ∀ x : Fin 4, lk 2 x = 2 * (x.val % 2) := by decide

/-- `ℤ/4 ⋊ ℤ/2`: `(k, s)·(k', s') = (k + (−1)^s k', s + s')`. -/
def dmul (g h : Fin 4 × Bool) : Fin 4 × Bool :=
  (g.1 + (if g.2 then -h.1 else h.1), xor g.2 h.2)

/-- The extension `(k, s) ↦ (−1)^k t^s`. -/
def ext (t : Int) (g : Fin 4 × Bool) : Int :=
  (if g.1.val % 2 = 0 then 1 else -1) * (if g.2 then t else 1)

theorem two_extensions :
    (∀ k s k' s', ext 1 (dmul (k, s) (k', s')) = ext 1 (k, s) * ext 1 (k', s')) ∧
    (∀ k s k' s', ext (-1) (dmul (k, s) (k', s')) = ext (-1) (k, s) * ext (-1) (k', s')) := by
  decide

/-! ## 4. The cubic class -/

/-- `abc` on `ℤ/2`, as a bit. -/
def cubic (a b c : Bool) : Bool := a && b && c

theorem cubic_neutral : ∀ a b c : Bool, (a = false ∨ b = false ∨ c = false) → cubic a b c = false := by
  decide

theorem cubic_odd : cubic true true true = true := rfl

/-- Total parity of the two fields' reversal degrees. -/
def par (x : Bool × Bool) : Bool := xor x.1 x.2
def vadd (x y : Bool × Bool) : Bool × Bool := (xor x.1 y.1, xor x.2 y.2)
def symCubic (x y z : Bool × Bool) : Bool := par x && par y && par z

theorem symCubic_cocycle : ∀ w₁ w₂ x₁ x₂ y₁ y₂ z₁ z₂ : Bool,
    let w := (w₁, w₂); let x := (x₁, x₂); let y := (y₁, y₂); let z := (z₁, z₂)
    xor (xor (symCubic x y z) (symCubic w (vadd x y) z))
      (xor (symCubic w x y) (xor (symCubic (vadd w x) y z) (symCubic w x (vadd y z)))) = false := by
  decide

theorem symCubic_exchange : ∀ x₁ x₂ y₁ y₂ z₁ z₂ : Bool,
    symCubic (x₂, x₁) (y₂, y₁) (z₂, z₁) = symCubic (x₁, x₂) (y₁, y₂) (z₁, z₂) := by decide

theorem symCubic_single : ∀ a b c : Bool,
    symCubic (a, false) (b, false) (c, false) = cubic a b c ∧
    symCubic (false, a) (false, b) (false, c) = cubic a b c := by decide

theorem symCubic_diagonal : ∀ a b c : Bool, symCubic (a, a) (b, b) (c, c) = false := by decide

end ObeliskV6.Bridges.ConeSign
