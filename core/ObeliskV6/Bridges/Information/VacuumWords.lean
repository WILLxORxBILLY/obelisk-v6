import ObeliskV6.Bridges.Information.AreaLaw

/-!
# Which joint fixed directions of two cells are invariant under the derivation's symmetries

Lean core only; closed by `decide`.

On two cells (`Bridges.ManyCells`, word `v = a₁ + 2a₂ + 4b₁ + 8b₂`) the derivation has two
symmetries beyond the words themselves: the swap of the two cells (`a₁ ↔ a₂`, `b₁ ↔ b₂`) and the
exchange of the two dualities on every cell (`aᵢ ↔ bᵢ`, `X ↔ Z`). Invariance under conjugation by
every signed word forces the tracial state `I/4`; the words are the stabiliser of a joint fixed
direction, not a symmetry it can be asked to keep. So the candidates for a vacuum are the joint
fixed directions that the swap and the exchange keep.

Proved:
* `invariant_lagrangians`: of the 15 Lagrangian subgroups, exactly 3 are kept by both symmetries:
  `⟨XX, ZZ⟩` (`{0, 3, 12, 15}`), `⟨XZ, ZX⟩` (`{0, 6, 9, 15}`) and `⟨YI, IY⟩` (`{0, 5, 10, 15}`);
  the first two are entangled, the third a product.
* `invariant_states`: on states (with signs) the swap acts by the permutation of the two cells
  and the exchange by conjugation with `K = (X + Z) ⊗ (X + Z)` (`K² = 4I`, `K · 4P · K = 16 P'`).
  Exactly 4 of the 60 joint fixed directions are kept by both: two in each entangled subgroup
  (the signs of the two generators equal), none in the product one (the exchange sends `Y` to
  `−Y`, so it moves the `Y` eigenstates). All 4 have one cell of purity `½`
  (`AreaLaw.cell_purity`): their reduced state is flat, so their modular Hamiltonian across the
  cut is constant and their inverse temperature against every generator is `0`.
-/
namespace ObeliskV6.Bridges.Information.VacuumWords

open ObeliskV6.Bridges.ManyCells ObeliskV6.Bridges.Information.AreaLaw

def bitN (b : Bool) (k : Nat) : Nat := if b then 2 ^ k else 0

/-- The swap of the two cells on a word. -/
def swapV (v : Nat) : Nat := bitN (a2 v) 0 + bitN (a1 v) 1 + bitN (b2 v) 2 + bitN (b1 v) 3

/-- The exchange of the two dualities on every cell (`X ↔ Z`). -/
def exchV (v : Nat) : Nat := bitN (b1 v) 0 + bitN (b2 v) 1 + bitN (a1 v) 2 + bitN (a2 v) 3

def keeps (f : Nat → Nat) (L : List Nat) : Bool := L.all fun v => L.contains (f v)

def invariant (L : List Nat) : Bool := keeps swapV L && keeps exchV L

/-- **Three Lagrangian subgroups are kept by the swap and the exchange; one is a product.** -/
theorem invariant_lagrangians :
    lagrangians.filter invariant = [[0, 6, 9, 15], [0, 5, 10, 15], [0, 3, 12, 15]] ∧
      (lagrangians.filter invariant).filter isProduct = [[0, 5, 10, 15]] := by decide +kernel

/-- The swap of the two cells as a permutation matrix (first cell major: index `2 i₁ + i₂`). -/
def swapM : GMat := ofInt [[1, 0, 0, 0], [0, 0, 1, 0], [0, 1, 0, 0], [0, 0, 0, 1]]

/-- `K = (X + Z) ⊗ (X + Z)`; `K / 2` is the exchange of the two dualities on both cells. -/
def exchM : GMat := ofInt (kron [[1, 1], [1, -1]] [[1, 1], [1, -1]])

theorem exchM_sq : gmm exchM exchM = gscale (4, 0) gI4 := by decide +kernel

def stateInv (L : List Nat) (e e' : Bool) : Bool :=
  gmm (gmm swapM (fourP L e e')) swapM == fourP L e e' &&
    gmm (gmm exchM (fourP L e e')) exchM == gscale (4, 0) (fourP L e e')

def invStates : List (List Nat × Bool × Bool) :=
  lagrangians.flatMap fun L => bools.flatMap fun e => bools.filterMap fun e' =>
    if stateInv L e e' then some (L, e, e') else none

/-- **Four joint fixed directions are kept by both symmetries, all entangled, all with a flat
cell.** -/
theorem invariant_states :
    invStates.length = 4 ∧
      invStates.all (fun s => !(isProduct s.1) && purity16 s.1 s.2.1 s.2.2 == 8) = true ∧
      invStates.all (fun s => s.2.1 == s.2.2) = true := by decide +kernel

end ObeliskV6.Bridges.Information.VacuumWords
