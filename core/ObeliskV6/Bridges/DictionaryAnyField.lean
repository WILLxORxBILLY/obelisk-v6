import ObeliskV6.Bridges.SymmetryDictionary
import ObeliskV6.Bridges.QuaternionDomainWall

/-!
# Bridges — the dictionary over any field, and the two routes to the `Q₈` obstruction

Lean core only. Continues `Bridges.SymmetryDictionary`.

**Spin lift against Galois realisation.** `ConeSign.quaternion_lift`'s `Q₈` is the spin lift of
exchange and conjugation in the Clifford algebra `Cl(0, 4)` over `ℝ`: it always exists. What depends
on the field is only its realisation as a Galois group `Gal(L/k) = Q₈` with the derived dictionary
`x ↔ [t]` (exchange, the port class) and `y ↔ [−1]` (conjugation, `J`'s port class). By Witt
(cited, `Cited.QuaternionEmbedding`) and `(t, t) = (t, −1)` (`SymmetryDictionary.tt_iff_tm1`, the
norm statement), that realisation needs exactly `(−1, −1) = 0`: the field has level `≤ 2`, `−1` a sum
of two squares (`SymmetryDictionary.hamilton_iff`). No ordered field qualifies
(`ordered_no_hamilton`); `𝔽₁₁` does (`f11_hamilton`).

**The restated field-to-`β` statement.** Over any field `k` of level `≤ 2` with `t` a non-square,
`β = ((−1, t) + (−1, −1)) ∪ [−1] = (−1, t) ∪ [−1]`: `QuaternionFieldAnomaly.beta_symbols` with `y`
read as `[−1]`. Over `𝔽₁₁(t)`, `[2] = [−1]` (`f11_two_eq_minus_one`), so the chain's
`((2, t) + (2, 2)) ∪ [2]` is this statement; its constant `(2, 2)` is `(−1, −1)`, split.

**Two routes, one conclusion** (`two_routes`): the residue computation of
`QuaternionDomainWall.obstruction_residues` (the obstruction's residues vanish over `𝔽₁₁(t)`) and the
field-independent route (the obstruction is `(−1, −1)`, and `−1 = 3² + 1²` in `𝔽₁₁`) both give the
vanishing that Witt's criterion needs.
-/
namespace ObeliskV6.Bridges.DictionaryAnyField

open ObeliskV6.Bridges.SymmetryDictionary

/-- **Two routes to the vanishing of the `Q₈` obstruction over `𝔽₁₁(t)`.** -/
theorem two_routes :
    ObeliskV6.Cited.QuaternionEmbedding.classSign ObeliskV6.Cited.QuaternionEmbedding.obstruction = 1 ∧
      ((3 : Fin 11) * 3 + 1 * 1) = -1 ∧ ((3 : Fin 11) * 3) = (2 : Fin 11) * (-1) :=
  ⟨ObeliskV6.Bridges.QuaternionDomainWall.obstruction_residues, f11_hamilton, f11_two_eq_minus_one⟩

end ObeliskV6.Bridges.DictionaryAnyField
