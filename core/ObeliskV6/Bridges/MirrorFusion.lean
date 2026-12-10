import Obelisk.Readings.MeridianSymmetry
import ObeliskV6.Fusion.Rings

/-!
# Join: the mirror on the half-turn quotient is the dimension-2 line of `Rep(D₄)`

Lean core only. Joins `Obelisk.Readings.MeridianSymmetry` (the eight signed permutations of the
signed meridian plane) to `ObeliskV6.Fusion.Rings` (the fusion ring `tyKlein` of `Rep(D₄)`,
Tambara–Yamagami over `ℤ/2 × ℤ/2`).

**The objects.** Functions `f : Plane → ℤ` on the signed meridian plane. The half-turn `sy`,
`(x, y) ↦ (x, −y)`, is the one `MeridianSymmetry` shows is not normal. A function is
*half-turn-even* when `f ∘ sy = f`: these are the functions on the meridian half-plane, the
quotient by the half-turn. `T g f = f ∘ g` pulls back along a symmetry `g`.

The mirror is the diagonal reflection `s1`, `(x, y) ↦ (y, x)`. It does not commute with the
half-turn (`MeridianSymmetry.sy_s1_fail_to_commute`), so it does not descend to the quotient as a
map. What descends is its double coset `⟨sy⟩ s1 ⟨sy⟩`, read as the operator that sums over its
two branches:

  `L f = f ∘ s1 + f ∘ (s1 sy)`,  so `(L f)(x, y) = f(y, x) + f(−y, x)`.

**Proved (every half-turn-even `f`, every point):**
* `mirror_square`: `L (L f) = 2 (f + f ∘ sx)`, that is, `L² = 2(1 + T_{sx})`. This is the
  fusion rule `m ⊗ m = 1 + a + b + ab` of `Rep(D₄)` with `b = T_{sy}` acting as `1` on the
  quotient and `a = T_{sx}`, `ab = T_c` both acting as `T_{sx}`.
* `mirror_absorbs`: `T_{sx} L = L T_{sx} = L`, the rule `a ⊗ m = m ⊗ a = m`.
* `rep_D4`: the whole ring. Send `0, 1, 2, 3, 4` to `1, T_{sx}, T_{sy}, T_c, L`. For every pair
  of labels `i, j`, `ρ i (ρ j f) = Σ_k N_{ij}^k ρ k f` with `N` the structure constants of
  `Fusion.tyKlein`. So `ρ` is a representation of the `Rep(D₄)` fusion ring on the half-turn-even
  functions; the swap of the two fields produces a fusion ring with a non-invertible object.
* `rho_even`: each `ρ i` keeps a function half-turn-even.
* `mirror_not_invertible`: `L` has no inverse among these operators in the ring: `m ⊗ m` has
  four outcomes (`Fusion.tyKlein_line`), against one for an invertible label.
* `one_branch_below_A`: at a point `(x, y)` with `y ≠ 0`, exactly one of the two branches
  `(y, x)` and `(−y, x)` has positive first coordinate (depth below the plane through `A`). The
  body stops at `A`, so on it the mirror picks one branch and is single-valued; continued past
  `A` both branches count and the mirror is the dimension-2 line.

**Source.** v3 `inbox/v5-carryover-20261204/research/seat-07-report.md`, T4 (5 Dec 2026):
"On half-turn-even f, L f = f∘s₁ + f∘(s₁s_y) satisfies L² = 2(1 + T_{s_x}) exactly". The fusion
rule `m ⊗ m = 1 ⊕ a ⊕ b ⊕ ab` of `Rep(D₈)` is Bhardwaj–Tachikawa, arXiv:1704.02330 §3, as read
in that report. The count that makes `L` dimension 2 (both double-coset indices equal 2) is
`MeridianSymmetry.mirror_line_index`.
-/
namespace ObeliskV6.Bridges.MirrorFusion

open Obelisk.MeridianSymmetry
open ObeliskV6.Fusion

/-- Pull back along a symmetry: `(T g f) p = f (g p)`. -/
def T (g : Sym) (f : Plane → Int) : Plane → Int := fun p => f (act g p)

/-- `f` is unchanged by the half-turn `sy`: a function on the meridian half-plane. -/
def HalfTurnEven (f : Plane → Int) : Prop := ∀ p, f (act sy p) = f p

/-- The mirror on the half-turn quotient: the sum over the double coset `⟨sy⟩ s1 ⟨sy⟩`. -/
def L (f : Plane → Int) : Plane → Int := fun p => f (act s1 p) + f (act (s1.mul sy) p)

theorem L_apply (f : Plane → Int) (x y : Int) : L f ⟨x, y⟩ = f ⟨y, x⟩ + f ⟨-y, x⟩ := rfl

theorem even_apply {f : Plane → Int} (hf : HalfTurnEven f) (a b : Int) : f ⟨a, -b⟩ = f ⟨a, b⟩ :=
  hf ⟨a, b⟩

/-- **The mirror's fusion rule.** `L² = 2(1 + T_{sx})` on half-turn-even functions. -/
theorem mirror_square (f : Plane → Int) (hf : HalfTurnEven f) (p : Plane) :
    L (L f) p = 2 * (f p + T sx f p) := by
  obtain ⟨x, y⟩ := p
  have h1 := even_apply hf x y
  have h2 := even_apply hf (-x) y
  show f ⟨x, y⟩ + f ⟨-x, y⟩ + (f ⟨x, -y⟩ + f ⟨-x, -y⟩) = 2 * (f ⟨x, y⟩ + f ⟨-x, y⟩)
  omega

/-- `a ⊗ m = m ⊗ a = m`, with `a = T_{sx}`. -/
theorem mirror_absorbs (f : Plane → Int) (hf : HalfTurnEven f) (p : Plane) :
    T sx (L f) p = L f p ∧ L (T sx f) p = L f p := by
  obtain ⟨x, y⟩ := p
  have h1 := even_apply hf y x
  have h2 := even_apply hf (-y) x
  constructor
  · show f ⟨y, -x⟩ + f ⟨-y, -x⟩ = f ⟨y, x⟩ + f ⟨-y, x⟩
    omega
  · show f ⟨-y, x⟩ + f ⟨-(-y), x⟩ = f ⟨y, x⟩ + f ⟨-y, x⟩
    rw [Int.neg_neg]
    omega

/-- The representation: `0, 1, 2, 3, 4 ↦ 1, T_{sx}, T_{sy}, T_c, L`. -/
def rho : Nat → (Plane → Int) → (Plane → Int)
  | 0 => fun f => f
  | 1 => T sx
  | 2 => T sy
  | 3 => T c
  | _ => L

/-- `Σ_{k < 5} N_{ij}^k (ρ k f) p` with the structure constants of `Rep(D₄)`. -/
def fuse (i j : Nat) (f : Plane → Int) (p : Plane) : Int :=
  (tyKlein.N i j 0 : Int) * rho 0 f p + (tyKlein.N i j 1 : Int) * rho 1 f p +
    (tyKlein.N i j 2 : Int) * rho 2 f p + (tyKlein.N i j 3 : Int) * rho 3 f p +
    (tyKlein.N i j 4 : Int) * rho 4 f p

theorem rho_even (i : Nat) (f : Plane → Int) (hf : HalfTurnEven f) : HalfTurnEven (rho i f) := by
  intro ⟨x, y⟩
  match i with
  | 0 => exact hf ⟨x, y⟩
  | 1 =>
    show f ⟨-x, -y⟩ = f ⟨-x, y⟩
    exact even_apply hf (-x) y
  | 2 =>
    show f ⟨x, -(-y)⟩ = f ⟨x, -y⟩
    rw [Int.neg_neg, even_apply hf x y]
  | 3 =>
    show f ⟨-x, -(-y)⟩ = f ⟨-x, -y⟩
    rw [Int.neg_neg, even_apply hf (-x) y]
  | _ + 4 =>
    show f ⟨-y, x⟩ + f ⟨-(-y), x⟩ = f ⟨y, x⟩ + f ⟨-y, x⟩
    rw [Int.neg_neg]
    omega

/-- **`Rep(D₄)` acts on the half-turn quotient.** For all labels `i, j < 5`,
`ρ i ∘ ρ j = Σ_k N_{ij}^k ρ k` on half-turn-even functions. -/
theorem rep_D4 (f : Plane → Int) (hf : HalfTurnEven f) (p : Plane) :
    ∀ i, i < 5 → ∀ j, j < 5 → rho i (rho j f) p = fuse i j f p := by
  obtain ⟨x, y⟩ := p
  have e1 := even_apply hf x y
  have e2 := even_apply hf (-x) y
  have e3 := even_apply hf y x
  have e4 := even_apply hf (-y) x
  have e5 := even_apply hf x (-y)
  have e6 := even_apply hf (-x) (-y)
  have e7 := even_apply hf y (-x)
  have e8 := even_apply hf (-y) (-x)
  intro i hi j hj
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  rcases hi' with rfl | rfl | rfl | rfl | rfl <;> rcases hj' with rfl | rfl | rfl | rfl | rfl <;>
    simp [rho, fuse, T, L, act, smul, Sym.mul, Sign.mul, sx, sy, c, s1, tyKlein,
      FusionRing.ofChecks, tyKleinTable, Int.neg_neg] at * <;> omega

/-- The line `m = 4` of `Rep(D₄)` is not invertible, and `m ⊗ m` has four outcomes. -/
theorem mirror_not_invertible : ¬ tyKlein.Invertible 4 ∧ tyKlein.outcomes 4 4 = 4 :=
  ⟨tyKlein_line.2.1, tyKlein_line.2.2.2.2.2.2.2⟩

/-- At `(x, y)` with `y ≠ 0`, exactly one branch of the mirror, `(y, x)` or `(−y, x)`, lies below
the plane through `A` (positive first coordinate). -/
theorem one_branch_below_A (x y : Int) (hy : y ≠ 0) :
    ((act s1 ⟨x, y⟩).x > 0 ∧ ¬ (act (s1.mul sy) ⟨x, y⟩).x > 0) ∨
      (¬ (act s1 ⟨x, y⟩).x > 0 ∧ (act (s1.mul sy) ⟨x, y⟩).x > 0) := by
  show (y > 0 ∧ ¬ -y > 0) ∨ (¬ y > 0 ∧ -y > 0)
  omega

end ObeliskV6.Bridges.MirrorFusion
