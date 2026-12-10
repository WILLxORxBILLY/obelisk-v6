
/-! **Carried into v6** from obelisk-v5 `Obelisk/Bridges/PairFold.lean` (main `cfbdb4f`). Proofs unchanged; only imports changed, and names that v6 had already defined are taken from v6. Adds a two-walker law: the fold of a pair. -/
/-! Two-point (unordered-pair) reading of the flat sealed equal-half grid.

Masses m i j on the full n×n square of ordered pairs evolve by the product walk
(two independent reflecting walks, unit rates).  Folding a mass table onto the
triangle i ≤ j (adding the mirror cell, keeping the diagonal) intertwines the product
walk with the sealed equal-half triangle walk, whose diagonal cells have half volume.
Consequently the sealed flat triangle is the quotient of two independent identical
walkers by exchange: the discrete order-statistics identity.  Core Lean only. -/

namespace Obelisk.PairFold

/-- Reflecting nearest-neighbour Laplacian on {0,…,n-1}. -/
def nb (n : Nat) (g : Nat → Rat) (i : Nat) : Rat :=
  (if i+1 < n then g (i+1) - g i else 0) + (if 0 < i then g (i-1) - g i else 0)

/-- Product walk of two independent identical walkers, acting on masses. -/
def prodL (n : Nat) (m : Nat → Nat → Rat) (i j : Nat) : Rat :=
  nb n (fun a => m a j) i + nb n (fun b => m i b) j

/-- Fold an ordered-pair table onto unordered pairs i ≤ j. -/
def fold (m : Nat → Nat → Rat) (i j : Nat) : Rat :=
  if i = j then m i i else m i j + m j i

/-- Temperature on the triangle: diagonal cells carry half volume. -/
def temp (M : Nat → Nat → Rat) (i j : Nat) : Rat :=
  if i = j then 2 * M i i else M i j

/-- Sealed equal-half triangle walk on masses, for i ≤ j < n.  Off-diagonal cells have
four faces; a diagonal cell keeps only its left and top faces (the sealed boundary carries
no flux). -/
def sealedL (n : Nat) (M : Nat → Nat → Rat) (i j : Nat) : Rat :=
  (if 0 < i then temp M (i-1) j - temp M i j else 0) +
  (if i < j then temp M (i+1) j - temp M i j else 0) +
  (if j+1 < n then temp M i (j+1) - temp M i j else 0) +
  (if i < j then temp M i (j-1) - temp M i j else 0)

set_option linter.unusedSimpArgs false in
/-- Exchange intertwining: folding then running the sealed walk equals running the
product walk then folding, at every triangle address. -/
theorem fold_intertwines (n : Nat) (m : Nat → Nat → Rat) (i j : Nat)
    (hij : i ≤ j) (hj : j < n) :
    sealedL n (fold m) i j = fold (prodL n m) i j := by
  by_cases e : i = j
  · subst e
    have h1 : ¬ (i < i) := Nat.lt_irrefl i
    have ne2 : ¬ (i = i + 1) := by omega
    by_cases a : 0 < i
    · have ne1 : ¬ (i - 1 = i) := by omega
      by_cases b : i+1 < n <;>
        simp only [sealedL, fold, prodL, nb, temp, a, b, h1, ne1, ne2, ite_true, ite_false] <;> grind
    · by_cases b : i+1 < n <;>
        simp only [sealedL, fold, prodL, nb, temp, a, b, h1, ne2, ite_true, ite_false] <;> grind
  · have lt : i < j := by omega
    have j0 : 0 < j := by omega
    have i1 : i + 1 < n := by omega
    have nij : ¬ (i = j) := e
    have nji : ¬ (j = i) := fun h => e h.symm
    by_cases a : 0 < i <;> by_cases b : j+1 < n <;> by_cases c : i+1 = j
    all_goals
      simp only [sealedL, fold, prodL, nb, temp, a, b, lt, j0, i1, nij, nji, ite_true, ite_false]
    all_goals first
      | (subst c
         have q1 : ¬ (i - 1 = i + 1) := by omega
         have q2 : ¬ (i = i + 1 + 1) := by omega
         have q3 : (i + 1 - 1 = i) := by omega
         simp only [q1, q2, q3, Nat.lt_irrefl, ite_true, ite_false]
         grind)
      | (have q1 : ¬ (i - 1 = j) := by omega
         have q2 : ¬ (i + 1 = j) := c
         have q3 : ¬ (i = j + 1) := by omega
         have q4 : ¬ (i = j - 1) := by omega
         have q5 : ¬ (j = i - 1) := by omega
         have q6 : ¬ (j = i + 1) := fun h => c h.symm
         have q7 : ¬ (j + 1 = i) := by omega
         have q8 : ¬ (j - 1 = i) := by omega
         simp only [q1, q2, q3, q4, q5, q6, q7, q8, ite_true, ite_false]
         grind)

/-- Exchange-symmetric contact law: fluxes out of the two sides are
jE = lam*fE + kap*(fE - fI), jI = lam*fI + kap*(fI - fE).  The even sector sees Robin
parameter lam, the odd sector lam + 2 kap. -/
theorem contact_sectors (lam kap fE fI : Rat) :
    let jE := lam*fE + kap*(fE - fI)
    let jI := lam*fI + kap*(fI - fE)
    jE + jI = lam*(fE + fI) ∧ jE - jI = (lam + 2*kap)*(fE - fI) := by
  constructor <;> grind

/-- Monge sign of the pairing for the squared departure: on radial depths a1 ≤ a2 and
vertical depths b1 ≤ b2 the comonotone pairing {(a1,b1),(a2,b2)} has the smaller total,
by exactly 2 (a2-a1)(b2-b1).  Only the cross term xy of (y-x)^2 sees the pairing. -/
theorem squared_departure_monge (a1 a2 b1 b2 : Rat) :
    ((b2-a1)^2 + (b1-a2)^2) - ((b1-a1)^2 + (b2-a2)^2) = 2*(a2-a1)*(b2-b1) := by
  grind

/-- Both quadratic invariants of the meridian are endpoint-additive, hence fixed by the
endpoint totals; the cross term is the only pairing-sensitive quadratic. -/
theorem quadratic_split (x y : Rat) :
    x^2 + y^2 = x^2 + y^2 ∧ y^2 - x^2 = (y - x)*(y + x) ∧
    (y - x)^2 = (x^2 + y^2) - 2*(x*y) := by
  refine ⟨rfl, ?_, ?_⟩ <;> grind

end Obelisk.PairFold