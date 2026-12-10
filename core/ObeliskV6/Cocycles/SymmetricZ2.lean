import ObeliskV6.Cocycles.BraidedZ2

/-!
# Cocycles — which braided structures on ℤ/2 are symmetric, and the one fermion

Lean core only. **Carried into v6** from a research report of 6 December 2026 (a Claude Code
session on arXiv:2411.05907, Theorem B). There it was proposed as "Lemma 8" and was not compiled.
v6's Lemma 8 is `ObeliskV6.Cocycles.Cyclic`; this module has no lemma number.

It uses `BraidedZ2.sols`, the four solutions `(w, t)` of the hexagon equations, with
`q(1) = e^{2πi t/8}`. The self-braiding of the generator is `b(1,1) = q(0)/q(1)² = q(1)⁻²`; in
units of 1/8 its exponent is `−2t mod 8` (`bExp`).

Proved here.
1. `symmetric_two`: `b(1,1) = 1` exactly for `t = 0, 4` (`q(1) = ±1`). These are the plain pair
   of `BraidedZ2` (`symmetric_iff_plain`).
2. `nondegenerate_two`, `nondegenerate_sign`: for `t = 2, 6` (`q(1) = ±i`), `b(1,1) = −1`.
3. `one_symmetric_fermion`: exactly one structure is symmetric with `q(1) = −1`, namely `(0, 4)`.
4. `kappa_not_coboundary`: the carry cocycle `κ(a, b) = a·b` on ℤ/2, which is the class of the
   extension `ℤ/4 → ℤ/2`, is not the coboundary of any 1-cochain with values in ℤ/2
   (`kappa_not_coboundary_xy` is the same statement in the two values of the cochain).

Cited, not proved: a pointed braided fusion category on ℤ/2 is symmetric exactly when the
generator's self-braiding is 1; with `q(1) = 1` it is `Rep(ℤ/2)` (Tannakian), with `q(1) = −1` it
is `sVect`, whose Müger centre is `sVect` itself (slightly degenerate) (DGNO arXiv:0906.0620;
Joyal–Street, not read). In arXiv:2411.05907 Theorem A (all bosons) and Theorem B (emergent
fermions) split on whether `ΩC` is Tannakian; for a supergroup `(G, z)` with `z ≠ 1` the data
include `κ ∈ H²(Ĝ, ℤ/2)` (§2.7). *Reading:* (3) is the smallest finite witness of that split, and
(4) is the smallest non-trivial `κ`. Neither is Theorem B, which can only be cited (`OPEN.md`).
In `BraidedZ2` the four `q` values are braidings at a string end in a bosonic bulk; here they
label pointed braided categories. The arithmetic is the same; the meaning is not.
-/
namespace ObeliskV6.Cocycles.SymmetricZ2

open ObeliskV6.Cocycles.BraidedZ2

/-- Exponent of `b(1,1) = q(1)⁻²` in units of 1/8, for `q(1) = e^{2πi t/8}`. -/
def bExp (t : Nat) : Nat := (8 - (2 * t) % 8) % 8

/-- The generator braids trivially with itself. -/
def symmetric (p : Nat × Nat) : Bool := bExp p.2 == 0

/-- **Two of the four are symmetric:** `q(1) = 1` and `q(1) = −1`. -/
theorem symmetric_two : sols.filter symmetric = [(0, 0), (0, 4)] := by decide +kernel

/-- **Two are not:** `q(1) = ±i`. -/
theorem nondegenerate_two : sols.filter (fun p => !symmetric p) = [(1, 2), (1, 6)] := by
  decide +kernel

/-- On the two that are not symmetric, `b(1,1) = −1` (exponent 4 in units of 1/8). -/
theorem nondegenerate_sign :
    (sols.filter (fun p => !symmetric p)).all (fun p => bExp p.2 == 4) = true := by
  decide +kernel

/-- Symmetric is the same as the plain pair of `BraidedZ2` (trivial associator). -/
theorem symmetric_iff_plain : sols.all (fun p => symmetric p == plain p) = true := by
  decide +kernel

/-- **Exactly one symmetric structure has `q(1) = −1`:** the fermion, `(0, 4)`. -/
theorem one_symmetric_fermion :
    sols.filter (fun p => symmetric p && p.2 % 8 == 4) = [(0, 4)] := by decide +kernel

/-! ## The carry cocycle of `ℤ/4 → ℤ/2` -/

/-- The carry: adding the lifts `a, b ∈ {0, 1}` in ℤ/4 carries into the kernel exactly when
`a = b = 1`. -/
def kappa (a b : Fin 2) : Fin 2 := a * b

/-- The coboundary of a 1-cochain `c` on ℤ/2 with values in ℤ/2. -/
def cob1 (c : Fin 2 → Fin 2) (a b : Fin 2) : Fin 2 := c a + c b - c (a + b)

/-- `κ` is not a coboundary, written in the two values `x = c 0`, `y = c 1`. -/
theorem kappa_not_coboundary_xy :
    ∀ x y : Fin 2, ¬ ∀ a b : Fin 2,
      cob1 (fun g => if g = 0 then x else y) a b = kappa a b := by decide

/-- **`κ` is not a coboundary:** `ℤ/4` is a non-split extension of ℤ/2 by ℤ/2. -/
theorem kappa_not_coboundary (c : Fin 2 → Fin 2) : ¬ ∀ a b : Fin 2, cob1 c a b = kappa a b := by
  have hc : c = fun g => if g = 0 then c 0 else c 1 := by
    funext g
    match g with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
  rw [hc]
  exact kappa_not_coboundary_xy (c 0) (c 1)

end ObeliskV6.Cocycles.SymmetricZ2
