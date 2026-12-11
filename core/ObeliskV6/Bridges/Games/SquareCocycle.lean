import ObeliskV6.Bridges.Games.LagrangianSquare
import ObeliskV6.Cited.DijkgraafWitten

/-!
# Games — the magic square's defect is a cohomology class, counted by discrete torsion

Lean core only. The two-cell words `W v` (`ObeliskV6.Bridges.ManyCells`, `v ∈ V = (ℤ/2)⁴`, bits
`a₁ a₂ b₁ b₂`) multiply by `W v · W w = (−1)^{β(v, w)} W (v + w)` (`ManyCells.kron_rule`) with
`β(v, w) = b₁(v) a₁(w) + b₂(v) a₂(w)` (`signN`).

**The stated choice:** the ordered Pauli word cochain `β = ManyCells.signN` representing the sign
extension `[β] ∈ H²((ℤ/2)⁴, ℤ/2)`; section 3 proves the six-boundary pairing `⟨[β], z⟩ = −1` is
independent of re-signing the words by any `ε : V → ℤ/2` (`gauge_invariant`).

**1. The word cocycle.** `beta_cocycle`: `β` is a 2-cocycle on `V` with values in `ℤ/2`; its
antisymmetrisation is the symplectic form (`beta_antisym`) and its diagonal is the topological spin
`q` (`beta_diag`). So `[β]` is the class of the sign extension of `V` (the real two-cell words), and
`beta_nontrivial`: it is not a coboundary (a coboundary vanishes on the diagonal; the fermion `XZ ⊗ I`
has `β = 1` there).

**2. Gapped boundaries split it.** `split_on_bosonic`: on each of the six bosonic Lagrangian
subgroups `L` (`LagrangianSquare.bosonic`, the gapped boundaries) `β|_L` is a coboundary:
some `ε_L : L → ℤ/2` has `β(x, y) = ε_L(x) + ε_L(y) + ε_L(x + y)` on `L`; condensing `L` is
choosing such a splitting. `fermionic_not_split`: on the nine fermionic Lagrangians it is not.

**3. The defect is a pairing, independent of every sign choice.** A boundary `L = ⟨v, w⟩` carries
`s(L) = (−1)^{β(v, w)}` (`sign_is_beta`; the product `W v W w W (v + w)`). Re-signing the words by
any `ε : V → ℤ/2` multiplies `s(L)` by `(−1)^{ε(v) + ε(w) + ε(v + w)}`; `gauge_invariant`: since every
boson lies on exactly two boundaries, the product over the six is unchanged. The six triples
`[v_L | w_L]` form a 2-cycle mod 2 (`cycle`: every boson occurs an even number of times on the
boundary), and the defect is the pairing `⟨[β], z⟩ = −1` (`sign_product`).

**4. Ostrik's labels and the torsion.** By Ostrik's classification (`ObeliskV6.Cited.DijkgraafWitten`:
module categories over `Vec_{ℤ/2 × ℤ/2}` are pairs `(H, ψ)`, `ψ ∈ H²(H, U(1))`), the gapped boundaries
of `D(ℤ/2 × ℤ/2)` are the pairs `(H, ψ)`: `H` one of the five subgroups, `ψ` trivial unless `H` is the
whole group, where `H²(ℤ/2 × ℤ/2, U(1)) = ℤ/2` (`torsion_class`: `ψ(x, y) = (−1)^{x₁ y₂}` is a
cocycle with nontrivial commutator, so not a coboundary). For a boundary `L`, `H_L` is its `X`-part
and, when `H_L` is everything, `L` is the graph of a symmetric map `φ` whose off-diagonal entry is
the class of `ψ` (`ostrik_labels`: the six boundaries realise the six pairs, each once).
**`defect_is_torsion`: a boundary carries `−I` exactly when its `ψ` is the nontrivial class; so the
classical defect of the square is `(−1)` to the number of gapped boundaries with nontrivial discrete
torsion, and exactly one boundary has it.**
-/

namespace ObeliskV6.Bridges.Games.SquareCocycle

open ObeliskV6.Bridges.ManyCells ObeliskV6.Bridges.Games.MagicSquare
  ObeliskV6.Bridges.Games.LagrangianSquare

/-- `β(v, w)`, the word cocycle. -/
def beta (v w : Nat) : Bool := signN v w

/-- **`β` is a 2-cocycle**: `β(w, u) + β(v + w, u) + β(v, w + u) + β(v, w) = 0`. -/
theorem beta_cocycle : (List.range 16).all (fun v => (List.range 16).all fun w =>
    (List.range 16).all fun u =>
      !(xor (xor (beta w u) (beta (addN v w) u)) (xor (beta v (addN w u)) (beta v w)))) = true := by
  decide +kernel

/-- Its antisymmetrisation is the symplectic form. -/
theorem beta_antisym : (List.range 16).all (fun v => (List.range 16).all fun w =>
    xor (beta v w) (beta w v) == sympN v w) = true := by decide +kernel

/-- Its diagonal is the topological spin. -/
theorem beta_diag : (List.range 16).all (fun v => beta v v == qN v) = true := by decide +kernel

/-- **`[β]` is not trivial**: a normalised coboundary vanishes on the diagonal, `β(XZ⊗I, XZ⊗I) = 1`. -/
theorem beta_nontrivial : beta 5 5 = true := by decide

/-- A splitting of `β` on `L = [0, x, y, z]`: signs `e₁ e₂ e₃` on `x, y, z` (and `0` on `0`). -/
def splits (L : List Nat) (e : Nat) : Bool :=
  let eps : Nat → Bool := fun v =>
    if v == L.getD 1 0 then bt e 0 else if v == L.getD 2 0 then bt e 1
    else if v == L.getD 3 0 then bt e 2 else false
  L.all fun x => L.all fun y => beta x y == xor (xor (eps x) (eps y)) (eps (addN x y))

/-- **Every gapped boundary splits `β`.** -/
theorem split_on_bosonic : bosonic.all (fun L => (List.range 8).any (splits L)) = true := by
  decide +kernel

/-- **No fermionic Lagrangian does.** -/
theorem fermionic_not_split :
    (lagrangians.filter fun S => S.any qN).all (fun L => !((List.range 8).any (splits L))) = true := by
  decide +kernel

/-- **The sign a boundary carries is `(−1)^{β(v, w)}`.** -/
theorem sign_is_beta :
    bosonic.all (fun L => boundarySign L == (if beta (L.getD 1 0) (L.getD 2 0) then -1 else 1)) = true := by
  decide +kernel

/-- The nonzero elements of the six boundaries, with multiplicity. -/
def lineElems : List Nat := bosonic.flatMap fun L => L.filter (· != 0)

/-- **The six boundaries form a 2-cycle mod 2**: their elements are every boson exactly twice. -/
theorem cycle : lineElems.isPerm (bosons ++ bosons) = true := by decide +kernel

theorem countP_append_self (l : List Nat) (p : Nat → Bool) : (l ++ l).countP p % 2 = 0 := by
  rw [List.countP_append]; omega

/-- **Gauge invariance**: for every re-signing `ε` of the words, the total change of the six signs,
`Σ_L ε(v) + ε(w) + ε(v + w)`, is even. -/
theorem gauge_invariant (ε : Nat → Bool) : lineElems.countP ε % 2 = 0 := by
  have hp : lineElems.Perm (bosons ++ bosons) := List.isPerm_iff.mp cycle
  rw [hp.countP_eq]
  exact countP_append_self _ _

/-! ## Ostrik's labels -/

/-- The `X`-part `(a₁, a₂)` of a word, as `a₁ + 2 a₂`. -/
def xPart (v : Nat) : Nat := (if a1 v then 1 else 0) + (if a2 v then 2 else 0)

/-- `H_L`: the `X`-parts of `L`, sorted and without repeats. -/
def hOf (L : List Nat) : List Nat := isort (dedupL (L.map xPart))

/-- The torsion of `L` when `H_L` is the whole group: `L` is the graph of `φ`, and `φ(e₁)₂` (the `Z₂`
bit of the element with `X`-part `(1, 0)`) is the off-diagonal entry. -/
def torsion (L : List Nat) : Bool :=
  (hOf L).length == 4 && ((L.filter fun v => xPart v == 1).any fun v => b2 v)

/-- **The six boundaries realise Ostrik's six pairs `(H, ψ)`**: `H` runs over the five subgroups of
`ℤ/2 × ℤ/2`, the whole group twice, with trivial and nontrivial `ψ`. -/
theorem ostrik_labels :
    (bosonic.map fun L => (hOf L, torsion L)).eraseDups.length = 6 ∧
      (bosonic.map hOf).eraseDups.length = 5 ∧
      (bosonic.filter fun L => (hOf L).length == 4).length = 2 ∧
      (bosonic.filter torsion).length = 1 := by
  decide +kernel

/-- `ψ(x, y) = (−1)^{x₁ y₂}` on `ℤ/2 × ℤ/2` (as `x = x₁ + 2x₂`) is a 2-cocycle whose commutator
`x₁ y₂ + x₂ y₁` is not zero, so it is not a coboundary: the nontrivial class of
`H²(ℤ/2 × ℤ/2, U(1)) = ℤ/2`. -/
def psi (x y : Nat) : Bool := (x % 2 == 1) && (y / 2 % 2 == 1)

theorem torsion_class :
    (List.range 4).all (fun x => (List.range 4).all fun y => (List.range 4).all fun z =>
      !(xor (xor (psi y z) (psi (x ^^^ y) z)) (xor (psi x (y ^^^ z)) (psi x y)))) = true ∧
      xor (psi 1 2) (psi 2 1) = true := by
  decide +kernel

/-- **The defect sits on the torsion**: a boundary carries `−I` exactly when its `ψ` is the nontrivial
class. -/
theorem defect_is_torsion : bosonic.all (fun L => (boundarySign L == -1) == torsion L) = true := by
  decide +kernel

end ObeliskV6.Bridges.Games.SquareCocycle
