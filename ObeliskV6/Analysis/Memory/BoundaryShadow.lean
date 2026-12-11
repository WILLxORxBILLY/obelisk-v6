import Mathlib
import ObeliskV6.Analysis.Memory.HadamardSylvester
import ObeliskV6.Bridges.BoundaryCharacters

/-!
# Join: the minimal classical model of seven dualities is the boundary group's character table

Mathlib, over `ℝ`. Joins `Analysis.Memory.HadamardSylvester` (the memory side: an eight-state model
holding seven dualities at full contrast is the character table of `(ℤ/2)³`) with
`Bridges.BoundaryCharacters` (the sandwich side: the characters of the boundary group
`G = Q₈ × ⟨nappe⟩` of `C = 2Vect^ω_G` are the eight maps `g ↦ u · ab(g)`).

**Proved.**
* `minimal_model_is_boundary_shadow`: for every eight-state model `V` holding the fourteen
  preparations of seven dualities at full contrast, oriented by its first state (`εₖ = V₀ₖ`), there
  are a bijection `e` from the states to `(ℤ/2)³` (the first state to `0`) and elements `gₖ` of the
  boundary group, one for each duality, with distinct nonzero images in the abelianization, such
  that `Vⱼₖ εₖ = χ_{e j}(gₖ)`, where `χ_u(g) = (−1)^{u · ab(g)}`. Each `χ_{e j}` is a character of
  `G`, and every character of `G` is `χ_{e j}` for exactly one state `j`.

So the states of the cheapest classical model are the eight one-dimensional representations of the
boundary group, which are its invertible charges, and the dualities are seven fluxes, one in each
nontrivial class of `G/[G, G]`. The twist `ω` has zero slant along the trivial flux
(`BoundaryCharacters.twist_misses_charges`), so it does not touch these charges; it sits on the
nappe's flux sector (`QuaternionBoundaries.slant_om`). The one non-abelian irreducible
representation of `Q₈`, of dimension `2` (`4 · 1² + 2² = 8`), is where the three dualities `i, j, k`
act as anticommuting operators (`ConeSign.quaternion_lift`); this module does not formalize it.
-/

namespace ObeliskV6.Analysis.Memory.BoundaryShadow

open ObeliskV6.Analysis.Memory.HadamardStates ObeliskV6.Analysis.Memory.HadamardSylvester
open ObeliskV6.Bridges.BoundaryCharacters ObeliskV6.Bridges.QuaternionFourClass

/-- `χ(u, x)` is the sign of the dot product. -/
theorem chi_eq_dot (u x : Bool × Bool × Bool) : chi u x = if dot3 u x then -1 else 1 := by
  obtain ⟨u1, u2, u3⟩ := u
  obtain ⟨x1, x2, x3⟩ := x
  cases u1 <;> cases u2 <;> cases u3 <;> cases x1 <;> cases x2 <;> cases x3 <;>
    norm_num [chi, dot3]

/-- **The minimal model of seven dualities is the boundary group's character table.** -/
theorem minimal_model_is_boundary_shadow {V : Fin 8 → Fin 7 → ℝ} (hV : HoldsFull V) :
    ∃ (e : Fin 8 ≃ Bool × Bool × Bool) (g : Fin 7 → G),
      Function.Injective (fun k => ab (g k)) ∧ (∀ k, ab (g k) ≠ (false, false, false)) ∧
        e 0 = (false, false, false) ∧
        (∀ j k, V j k * V 0 k = if dot3 (e j) (ab (g k)) then -1 else 1) ∧
        (∀ j, IsChar fun x => dot3 (e j) (ab x)) ∧
        ∀ χ : G → Bool, IsChar χ → ∃! j, χ = fun x => dot3 (e j) (ab x) := by
  obtain ⟨e, σ, hinj, hnz, he0, htab⟩ := minimal_model_seven hV
  have hrep : ∀ k, ∃ x : G, ab x = σ k := fun k => by
    obtain ⟨a, b, c⟩ := σ k
    exact ab_onto a b c
  choose g hg using hrep
  refine ⟨e, g, ?_, ?_, he0, ?_, fun j => chars_from_ab (e j), ?_⟩
  · intro k k' h
    exact hinj (by simpa [hg] using h)
  · intro k; rw [hg]; exact hnz k
  · intro j k; rw [htab, hg, chi_eq_dot]
  · intro χ hχ
    refine ⟨e.symm (χ 1, χ 2, χ tt), ?_, ?_⟩
    · funext x
      rw [Equiv.apply_symm_apply]
      exact char_classification χ hχ x
    · intro j hj
      have h1 : χ 1 = dot3 (e j) (ab 1) := congrFun hj 1
      have h2 : χ 2 = dot3 (e j) (ab 2) := congrFun hj 2
      have h3 : χ tt = dot3 (e j) (ab tt) := congrFun hj tt
      have hab1 : ab 1 = (true, false, false) := by decide
      have hab2 : ab 2 = (false, true, false) := by decide
      have hab3 : ab tt = (false, false, true) := by decide
      rw [Equiv.eq_symm_apply, h1, h2, h3, hab1, hab2, hab3]
      obtain ⟨u1, u2, u3⟩ := e j
      cases u1 <;> cases u2 <;> cases u3 <;> rfl

end ObeliskV6.Analysis.Memory.BoundaryShadow
