import ObeliskV6.Bridges.SymmetryDictionary
import ObeliskV6.Bridges.QuaternionDomainWall

/-!
# Bridges — the dictionary over any field, and the two routes to the `Q₈` obstruction

Lean core only. Continues `Bridges.SymmetryDictionary`.

**Spin lift against Galois realisation.** `ConeSign.quaternion_lift`'s `Q₈` is the spin lift of
exchange and conjugation in the Clifford algebra `Cl(0, 4)` over `ℝ`: it always exists. What depends
on the field is its realisation as a Galois group `Gal(L/k) = Q₈` over a biquadratic subfield
`k(√t, √(−1))/k` with the dictionary `x ↔ [t]` (exchange, the port class) and `y ↔ [−1]`
(conjugation, `J`'s port class). By Witt (cited, `Cited.QuaternionEmbedding`) and
`(t, t) = (t, −1)` (`SymmetryDictionary.tt_iff_tm1`, the norm statement), that realisation
requires **all three** of:
1. `char k ≠ 2`;
2. **quadratic independence of the defining square classes** `[t], [−1], [−t] ≠ [1]` so
   `k(√t, √(−1))/k` is genuinely biquadratic (a finite field such as `𝔽₁₁` satisfies `−1 = 3² + 1²`
   yet has only cyclic extensions and admits no `Q₈`-Galois extension);
3. **level strictly equal to `2`**: `(−1, −1) = 0` (`−1` is a sum of two squares,
   `SymmetryDictionary.hamilton_iff`), while `−1` is *not* a square (already implied by (2); level
   `1` fields such as `𝔽₅(t)` or `ℂ(t)` collapse `k(√(−1)) = k` and fail).
No ordered field qualifies (`ordered_no_hamilton`); `𝔽₁₁(t)` qualifies (`f11_hamilton` gives
`−1 = 3² + 1²` in `𝔽₁₁`, and `[t], [−1], [−t]` are independent in `𝔽₁₁(t)`).

**The restated finite-group `β` statement.** Over any field `k` satisfying (1)–(3) above, the
cohomology class on the **finite group** `Q₈` is `β = [x ∪ x ∪ y / 2] ∈ H³(Q₈, ℚ/ℤ)` (and
formally `((−1, t) + (−1, −1)) ∪ [−1] = (−1, t) ∪ [−1]` in `H*(Q₈)` under `y ↔ [−1]`). Over
`𝔽₁₁(t)`, `[2] = [−1]` (`f11_two_eq_minus_one`), matching `QuaternionFieldAnomaly.beta_symbols`.
Note that inflation `q* : H³(Q₈, ℤ/2) → H³(𝔽₁₁(t), ℤ/2)` sends `β` to `0` because the global
function field `𝔽₁₁(t)` has 2-cohomological dimension `2` (`H³(𝔽₁₁(t), ℤ/2) = 0`); `β` is a
nonzero class on the finite quotient `Q₈`, not a nonzero degree-3 Galois symbol over `𝔽₁₁(t)`.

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
