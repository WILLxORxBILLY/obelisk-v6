import ObeliskV6.Forms.Orthogonal
import ObeliskV6.Fusion.Ising
import ObeliskV6.Cited.ENO

/-!
# Bridges — the grade-1 component of the Ising ring sits at the exchange (Lemma 3, part 5)

Lean core only. This module was part 5 of `lemmas/Lemma3.lean` (`N_sits_at_exchange`).

Statement. Let `c1` satisfy the cited hypothesis `Cited.ENO.GradeOneClass c1 k`, with `k` the
number of basis elements in grade 1 of the Ising fusion ring (`k = 1`: `N` alone,
`Fusion.Ising.grade_counts`). Then `c1` is the exchange `(a,b) ↦ (b,a)`, the element of
`O(ℤ/2 ⊕ ℤ/2, q)` that swaps the two Lagrangian subgroups
(`Forms.Orthogonal.exchange_swaps_lagrangians`).

What changed from Lemma 3. The old theorem took three hypotheses: `cN ∈ symmetries`, and two
values of an unspecified function `simples` (2 on the identity, 1 on `cN`). ENO Prop. 10.8 gives
that function: the number of simple objects is `|K|`, which Lean computes (`kerCount`). So the
value on the identity is now a kernel check (`kerCount_values`), and one hypothesis is left. It is
one `def` in `ObeliskV6.Cited.ENO`, with its quotations.

How much is proved. The proof is a case split on the two elements of `O(ℤ/2 ⊕ ℤ/2, q)`. The Ising
rules enter only through the count 1 of grade 1. The hypothesis is not empty:
`exchange_satisfies` shows the exchange satisfies it.

Cited, not proved (all in the hypothesis): the Ising fusion category is a faithful `ℤ/2`-extension
of `Vec_{ℤ/2}` whose grade-1 component has one simple object (ENO Ex. 9.4, Tambara–Yamagami); that
component is an invertible bimodule category (ENO Section 6); its class is in `O(A ⊕ A*)`
(Cor. 1.2); its number of simple objects is `|K|` (Prop. 10.8).

*Reading:* the non-invertible basis element `N` corresponds to the exchange of the two Lagrangian
subgroups of `(ℤ/2 ⊕ ℤ/2, ab/2)`.

**Limit of the reading.** This file is about the exchange as a symmetry of `(ℤ/2 ⊕ ℤ/2, ab/2)`.
`Bridges.Exchange` shows that, under its chosen labelling, the same exchange acts on grid points
as the swap of the two fields. It does not follow that `N` is a defect between the two fields:
a map that exchanges two sides can be folded, but it cannot be gauged on one side, and a duality
defect made by half-gauging a `ℤ/2` lives in two dimensions (cited: Shao, TASI lectures,
arXiv:2308.00747). Here the only two-dimensional setting is one meridian. Also cited: in the
`2+1`-dimensional bulk the exchange wall itself is invertible; the quantum dimension `√2` belongs
to its endpoints (Bombin, PRL 105, 030403 (2010)) and to the line it becomes on a `1+1`-dimensional
boundary.
-/
namespace ObeliskV6.Bridges.IsingExchange

open ObeliskV6.Forms.Orthogonal ObeliskV6.Fusion.Ising

/-- **`N` sits at the exchange**, given the cited hypothesis. -/
theorem N_sits_at_exchange (c1 : (Nat × Nat) × (Nat × Nat))
    (h : ObeliskV6.Cited.ENO.GradeOneClass c1 (grade true).length) : c1 = exchangeRel := by
  obtain ⟨hmem, hk⟩ := h
  have h1 : (grade true).length = 1 := by decide
  rw [h1] at hk
  rw [bulk_symmetries] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h
  · exact h
  · subst h
    exact absurd hk (by decide)

/-- The hypothesis can be satisfied: the exchange satisfies it. -/
theorem exchange_satisfies :
    ObeliskV6.Cited.ENO.GradeOneClass exchangeRel (grade true).length := by
  refine ⟨?_, by decide⟩
  rw [bulk_symmetries]
  exact List.mem_cons_self

end ObeliskV6.Bridges.IsingExchange
