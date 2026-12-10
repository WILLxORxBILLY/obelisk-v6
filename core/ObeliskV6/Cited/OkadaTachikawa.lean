import ObeliskV6.Fusion.KramersWannier

/-!
# Cited — Okada, Tachikawa, *Non-invertible symmetries act locally by quantum operations*,
# Phys. Rev. Lett. 133 (2024) 191602 (arXiv:2403.20062v2, 7 Nov 2024)

Lean core only. Rules of the layer as in `ObeliskV6/Cited/ENO.lean`: a cited fact is a
`def … : Prop`, never an `axiom`; a theorem that uses it takes it as a hypothesis; instances the
kernel can check are checked.

## The quotations (read from arxiv.org/abs/2403.20062 and its HTML, v2, on 2026-12-10)

**Abstract.** Non-invertible symmetries "act on local operators by quantum operations, i.e.
completely positive maps between density matrices".

**§II, after eq. (2)** (`𝒳(O) = V† π_{XX̄}(O) V`): "which is precisely a Stinespring representation
of a completely positive map."

**§III, eq. (16)** and its footnote: the Kramers–Wannier defect acts on the Ising Hamiltonian
locally, sending the transverse term `X_i` to the bond term `Z_{i−1} Z_i` and the bond term to the
transverse one, "as expected for a local action of Kramers–Wannier duality" (normalised by `√2`).

## What the Lean statement does not capture

Lean has no density matrices, no complete positivity and no Stinespring dilation here. The
counting content used is the operator form of the local action on the periodic chain of `N`
sites, with the defect matrix `Fusion.KramersWannier.D` (the factor `2^{−N/2}` removed):
`D · X_j = Z_{j−1} Z_j · D` and `D · Z_j Z_{j+1} = X_j · D`. That this intertwining defines a
completely positive, non-invertible map on local operators is the citation. The kernel checks the
instances `N = 3, 4` (`ObeliskV6.Bridges.Information.FoldDefect`).
-/
namespace ObeliskV6.Cited.OkadaTachikawa

open ObeliskV6.Fusion.KramersWannier

/-- `X_j`: flip bit `j`. -/
def Xop (j s' s : Nat) : Int := if s' = s ^^^ 2 ^ j then 1 else 0

/-- `Z_j`: the sign `(−1)^{s_j}` on the diagonal. -/
def Zop (j s' s : Nat) : Int := if s' = s then 1 - 2 * (bit s j : Int) else 0

/-- `Z_a Z_b`. -/
def ZZ (a b s' s : Nat) : Int := if s' = s then (1 - 2 * (bit s a : Int)) * (1 - 2 * (bit s b : Int)) else 0

/-- **Okada–Tachikawa, §III, eq. (16)**, operator form on `N` sites: the Kramers–Wannier defect
carries each transverse term to the bond term on its left, and each bond term to a transverse
term. -/
def LocalAction (N : Nat) : Prop :=
  ∀ j, j < N →
    allEq (2 ^ N) (mul (2 ^ N) (D N) (Xop j)) (mul (2 ^ N) (ZZ ((j + N - 1) % N) j) (D N)) = true ∧
    allEq (2 ^ N) (mul (2 ^ N) (D N) (ZZ j ((j + 1) % N))) (mul (2 ^ N) (Xop j) (D N)) = true

end ObeliskV6.Cited.OkadaTachikawa
