import ObeliskV6.Forms.JointPorts

/-!
# Forms — the cyclotomic transport, the Kummer carry, and the phase–carry identity

Lean core only. Finite identities under the arithmetic reading of the harmonic frame; no Galois
cohomology library is assumed. Each section states exactly what is kernel-checked; the cohomological
and arithmetic interpretations are named, and cited where used.

**1. Cyclotomic transport** (`i_sq`, `h_sq`, `sigma3`, `sigma5`, `sigma7`, `chi8_decomposition`).
In any commutative ring with `ζ⁴ = −1` (a primitive eighth root of unity when `2` is invertible),
`i = ζ²` and `h = ζ + ζ⁻¹ = ζ − ζ³` satisfy `i² = −1`, `h² = 2`. The exponent maps `ζ ↦ ζᵏ`
(`k = 3, 5, 7`) act by: `k = 7`: `i ↦ −i`, `h ↦ h`; `k = 5`: `i ↦ i`, `h ↦ −h`; `k = 3`: both
flip. On `(ℤ/8)ˣ`, `k ≡ (−1)^b 5^s (mod 8)` with `b = 1` exactly when `i` flips and `s = 1` exactly
when `h` (that is `√2`) flips (`chi8_decomposition`, checked on all four units).

**2. The Kummer carry** (`carry_mod8`, `carry_parity`, `carry_lift_change`). Let `b, s : G → {0,1}`
and `χ(g) = (−1)^{b g}(1 + 4 s g)` (`= (−1)^b 5^s`). If `K` is a `χ`-twisted cocycle mod `8`,
`K(gh) ≡ K(g) + χ(g) K(h)`, its twisted coboundary under the sign action alone,
`d_b K (g, h) = (−1)^{b g} K(h) − K(gh) + K(g)`, is divisible by `4`, and the carry
`W = d_b K / 4` satisfies `W ≡ s(g) K(h) (mod 2)`: **with the lift `K` itself, `W mod 2` is exactly
`s ∪ a`**, `a = K mod 2`. Another lift `K + 4m` changes `W` by `d_b m` (`carry_lift_change`), a
coboundary. (Reading `W mod 2` as the mod-two Euler class of the normal representation is a further
theorem, not formalised here.)

**3. Phase–carry cancellation** (`leibniz`, `phase_carry`). For any `f, c : G → ℚ` and a sign
`ε`, the twisted coboundary of the cup product obeys Leibniz,
`d_ε (f ∪ c) = d_ε f ∪ c − f ∪ d c` (a ring identity; no group axiom is used), hence
`d_ε((f ∪ c)/8) = (W ∪ c − f ∪ Y)/2` with `W = d_ε f / 4`, `Y = d c / 4`. On
`E = ℤ/4 ⋊ ℤ/4` with `f = Ĩ` (the twisted first coordinate, lifted to `0..3`) and `c = j̃` (the
second coordinate), `W` and `Y` are integer-valued (`E_I_carry`, `E_j_carry`, checked on all `256`
pairs), so `W ∪ j̃/2` and `Ĩ ∪ Y/2` are `½`-integer cochains whose difference is the twisted
coboundary of `Ĩ ∪ j̃/8`; modulo one they depend only on `W mod 2` (the carry `w`), `j̃ mod 2`
(`= b`, the twist), `Ĩ mod 2` (`a`) and `Y mod 2` (`y`), which is the identification of the sign
representatives of `w ∪ b` and `a ∪ y` (that each is a cocycle mod one is the cocycle condition,
not re-proved here).

**4. Norm cancellation** (`minus_one_two_splits`, `two_minus_one_splits`). Over every field with
`2 ≠ 0`, `(−1, 2)` splits: an operation with square `2` anticommutes with `A_{−1}` (`2 = 1² + 1²`),
and one with square `−1` anticommutes with `A_2` (`−1 = 1² − 2·1²`), by `JointPorts.joint_iff_norm`.

**Hypotheses of `joint_iff_norm`.** It is a matrix identity for `A_d = [[0, d], [1, 0]]` with `d ≠ 0`
and any `e` (including `e = 0`, a nilpotent partner). Its reading as "the quaternion algebra `(d, e)`
splits" is for `d, e ≠ 0` (a central simple algebra), and that reading is cited (Lam, ch. III), not
formalised.

**Not formalised, cited.** The identification `H²(Γ_k; μ₄) ≅ Br(k)[4]`; that `[d] ∪ [e]` is the
quaternion class; the valuation detection of `(2, t)` over `𝔽₁₁(t)` and of `[t][u][−1]` over
`𝔽₁₁((u))((t))` (residue maps; Serre, *Local Fields*; Garibaldi–Merkurjev–Serre, *Cohomological
Invariants in Galois Cohomology*); the relative and reference bridge of the problem statement.
-/
namespace ObeliskV6.Forms.CyclotomicCarry

open Lean.Grind

/-! ## 1. Cyclotomic transport -/

section Cyclo
variable {R : Type} [CommRing R] (ζ : R)

def iz : R := ζ * ζ
def hz : R := ζ - ζ * ζ * ζ

theorem i_sq (h4 : ζ * ζ * ζ * ζ = -1) : iz ζ * iz ζ = -1 := by
  simp only [iz]; grind

theorem h_sq (h4 : ζ * ζ * ζ * ζ = -1) : hz ζ * hz ζ = 2 := by
  simp only [hz]; grind

/-- `ζ ↦ ζ³` flips both. -/
theorem sigma3 (h4 : ζ * ζ * ζ * ζ = -1) :
    iz (ζ * ζ * ζ) = -iz ζ ∧ hz (ζ * ζ * ζ) = -hz ζ := by
  simp only [iz, hz]; constructor <;> grind

/-- `ζ ↦ ζ⁵` keeps `i` and flips `√2`. -/
theorem sigma5 (h4 : ζ * ζ * ζ * ζ = -1) :
    iz (ζ * ζ * ζ * ζ * ζ) = iz ζ ∧ hz (ζ * ζ * ζ * ζ * ζ) = -hz ζ := by
  simp only [iz, hz]; constructor <;> grind

/-- `ζ ↦ ζ⁷` flips `i` and keeps `√2`. -/
theorem sigma7 (h4 : ζ * ζ * ζ * ζ = -1) :
    iz (ζ * ζ * ζ * ζ * ζ * ζ * ζ) = -iz ζ ∧ hz (ζ * ζ * ζ * ζ * ζ * ζ * ζ) = hz ζ := by
  simp only [iz, hz]; constructor <;> grind

end Cyclo

/-- `b k`: does `ζ ↦ ζᵏ` flip `i`? `s k`: does it flip `√2`? (Read off `sigma3/5/7`.) -/
def flipI (k : Nat) : Nat := if k % 8 = 3 ∨ k % 8 = 7 then 1 else 0
def flipH (k : Nat) : Nat := if k % 8 = 3 ∨ k % 8 = 5 then 1 else 0

/-- **`χ₈ = (−1)^b 5^s`** on the four units of `ℤ/8`. -/
theorem chi8_decomposition :
    ∀ k ∈ ([1, 3, 5, 7] : List Nat), (k : Int) % 8 = ((-1 : Int) ^ flipI k * 5 ^ flipH k) % 8 := by
  decide

/-! ## 2. The Kummer carry -/

section Carry
variable {G : Type} [Mul G] (b s : G → Int)

def sgn (g : G) : Int := 1 - 2 * b g
def chi (g : G) : Int := sgn b g * (1 + 4 * s g)

/-- Twisted coboundary of a 1-cochain under the sign action. -/
def db (K : G → Int) (g h : G) : Int := sgn b g * K h - K (g * h) + K g

/-- **The carry.** For a `χ`-twisted mod-8 cocycle `K`, `d_b K − 4 s(g) K(h)` is divisible by `8`. -/
theorem carry_mod8 (hb : ∀ g, b g = 0 ∨ b g = 1) (hs : ∀ g, s g = 0 ∨ s g = 1) (K : G → Int)
    (hK : ∀ g h, (K (g * h) - K g - chi b s g * K h) % 8 = 0) (g h : G) :
    (db b K g h - 4 * s g * K h) % 8 = 0 := by
  have e := hK g h
  rcases hb g with h1 | h1 <;> rcases hs g with h2 | h2 <;>
    simp only [db, chi, sgn, h1, h2] at e ⊢ <;> omega

/-- **`W = d_b K / 4` is an integer with `W ≡ s(g) a(h) (mod 2)`.** -/
theorem carry_parity (hb : ∀ g, b g = 0 ∨ b g = 1) (hs : ∀ g, s g = 0 ∨ s g = 1) (K : G → Int)
    (hK : ∀ g h, (K (g * h) - K g - chi b s g * K h) % 8 = 0) (g h : G) :
    db b K g h % 4 = 0 ∧ (db b K g h / 4 - s g * K h) % 2 = 0 := by
  have h8 := carry_mod8 b s hb hs K hK g h
  have e : 4 * s g * K h = 4 * (s g * K h) := by grind
  rw [e] at h8
  generalize s g * K h = P at h8 ⊢
  constructor <;> omega

/-- **Another lift changes the carry by a coboundary.** -/
theorem carry_lift_change (K m : G → Int) (g h : G) :
    db b (fun x => K x + 4 * m x) g h = db b K g h + 4 * db b m g h := by
  simp only [db]; grind

end Carry

/-! ## 3. Phase–carry cancellation -/

section Leibniz
variable {G : Type} [Mul G] (ε : G → Rat)

def d1 (f : G → Rat) (g h : G) : Rat := ε g * f h - f (g * h) + f g
def d1u (c : G → Rat) (g h : G) : Rat := c h - c (g * h) + c g
def d2 (C : G → G → Rat) (g h k : G) : Rat := ε g * C h k - C (g * h) k + C g (h * k) - C g h
def cup11 (f c : G → Rat) (g h : G) : Rat := f g * c h
def cup21 (W : G → G → Rat) (c : G → Rat) (g h k : G) : Rat := W g h * c k
def cup12 (f : G → Rat) (Y : G → G → Rat) (g h k : G) : Rat := f g * Y h k

/-- **Leibniz.** `d_ε(f ∪ c) = d_ε f ∪ c − f ∪ d c`. -/
theorem leibniz (f c : G → Rat) (g h k : G) :
    d2 ε (cup11 f c) g h k = cup21 (d1 ε f) c g h k - cup12 f (d1u c) g h k := by
  simp only [d2, cup11, cup21, cup12, d1, d1u]; grind

/-- **`d_ε((f ∪ c)/8) = (W ∪ c − f ∪ Y)/2`**, `W = d_ε f / 4`, `Y = d c / 4`. -/
theorem phase_carry (f c : G → Rat) (g h k : G) :
    d2 ε (fun x y => cup11 f c x y / 8) g h k =
      (cup21 (fun x y => d1 ε f x y / 4) c g h k - cup12 f (fun x y => d1u c x y / 4) g h k) / 2 := by
  simp only [d2, cup11, cup21, cup12, d1, d1u]; grind

end Leibniz

/-- `E = ℤ/4 ⋊ ℤ/4`: `(x, y)(x', y') = (x + (−1)^y x', y + y')`. -/
structure E where
  x : Fin 4
  y : Fin 4
  deriving DecidableEq

instance : Mul E := ⟨fun g h => ⟨if g.y.val % 2 = 0 then g.x + h.x else g.x - h.x, g.y + h.y⟩⟩

def Iz (g : E) : Int := g.x.val
def jz (g : E) : Int := g.y.val
def bE (g : E) : Int := g.y.val % 2

/-- **The twisted first coordinate's carry is an integer**: `4 ∣ d_b Ĩ` on all `256` pairs. -/
theorem E_I_carry : ∀ a b c d : Fin 4,
    (sgn bE ⟨a, b⟩ * Iz ⟨c, d⟩ - Iz (⟨a, b⟩ * ⟨c, d⟩ : E) + Iz ⟨a, b⟩) % 4 = 0 := by
  decide

/-- **The second coordinate's carry is an integer**: `4 ∣ d j̃`. -/
theorem E_j_carry : ∀ a b c d : Fin 4,
    (jz ⟨c, d⟩ - jz (⟨a, b⟩ * ⟨c, d⟩ : E) + jz ⟨a, b⟩) % 4 = 0 := by
  decide

/-! ## 4. Norm cancellation -/

open ObeliskV6.Forms.JointPorts in
/-- **`(−1, 2)` splits over every field**: an operation with square `2` anticommutes with
`A_{−1}`, since `2 = 1² + 1²`. -/
theorem minus_one_two_splits {F : Type} [Field F] :
    ∃ B : Mat F, (Ad (-1 : F)).mul B = (B.mul (Ad (-1))).neg ∧ B.mul B = Mat.scal 2 :=
  (joint_iff_norm (-1 : F) 2 (by intro h; have : (1 : F) = 0 := by grind
                                 exact Field.zero_ne_one this.symm)).mpr ⟨1, 1, by grind⟩

open ObeliskV6.Forms.JointPorts in
/-- And `(2, −1)`: an operation with square `−1` anticommutes with `A_2`, `−1 = 1² − 2·1²`. -/
theorem two_minus_one_splits {F : Type} [Field F] (h2 : (2 : F) ≠ 0) :
    ∃ B : Mat F, (Ad (2 : F)).mul B = (B.mul (Ad 2)).neg ∧ B.mul B = Mat.scal (-1) :=
  (joint_iff_norm (2 : F) (-1) h2).mpr ⟨1, 1, by grind⟩

end ObeliskV6.Forms.CyclotomicCarry
