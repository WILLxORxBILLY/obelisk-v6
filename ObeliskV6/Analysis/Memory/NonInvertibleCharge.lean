import Mathlib
import ObeliskV6.Analysis.Memory.HadamardToric
import ObeliskV6.Bridges.ConeBoundaryGroup

/-!
# Join: the non-invertible charge of the cone's `Q₈` and the minimal classical model

Mathlib, over `ℝ` for the last theorem; everything before it is exact, over the Gaussian integers
written as pairs of integers, and checked by `decide`. Joins `Bridges.ConeSign.quaternion_lift`
(the spin lift of the cone's exchange `F` and conjugation `c` is `Q₈`) to
`Analysis.Memory.HadamardToric.minimal_model_is_toric` (a four-state model holding three
dualities at full contrast is the toric code's braiding table).

`Q₈` has five irreducible representations: four of dimension `1` and one of dimension `2`, and
`4 · 1² + 2² = 8`. The `2`-dimensional one, `ρ`, is the non-invertible charge: `ρ ⊗ ρ` is not
one charge but the sum of the four `1`-dimensional ones. In `ρ` the three units `i, j, k` act as
matrices whose multiples by `√−1` are three anticommuting dualities: the quantum model of three
dualities, on a space of dimension `2`. In a `1`-dimensional representation the central `−1` acts
as `+1`, so `i, j, k` commute there and cannot anticommute.

**Proved.**
* `rho_hom`, `rho_faithful`, `rho_minus`: `ρ` (`i ↦ diag(√−1, −√−1)`, `j ↦ [[0, 1], [−1, 0]]`)
  is a faithful representation of `QuaternionClass.mul`, and the central `−1` acts as `−I`.
* `quantum_dualities`: `Dᵤ = √−1 · ρ(u)` for `u = i, j, k` are traceless involutions that
  anticommute pairwise.
* `blades_are_units`, `cone_rep`, `cone_rep_faithful`: the blades `F̂`, `ĉ`, `F̂ĉ` of
  `ConeSign.quaternion_lift` read as `i`, `j`, `k`, and `ρ` composed with that reading is a
  faithful `2`-dimensional representation of the cone's extension.
* `lin_hom`, `lin_minus`, `lin_injective`, `one_dim_classification`: the four maps
  `χₐ(g) = M(a, unit of g)`, `M` the toric code's mutual braiding and `a ∈ {1, e, m, f}`, are
  homomorphisms `Q₈ → {±1}`, send the central `−1` to `+1`, are distinct, and are every
  homomorphism `Q₈ → {±1}`.
* `lin_is_boundary_char`: `χₐ` is the character `g ↦ (−1)^{u · ab(g)}` of the boundary group
  `G = Q₈ × ⟨nappe⟩` with `u = 0, (0,1,0), (1,0,0), (1,1,0)` for `1, e, m, f`
  (`Bridges.BoundaryCharacters`): the four characters that ignore the nappe.
* `rho_rho`, `lin_rho`, `orthogonality`, `dimensions`: the fusion rules of `Rep(Q₈)` on
  characters. `ρ ⊗ ρ = χ₁ + χₑ + χₘ + χ_f`, `χₐ ⊗ ρ = ρ`; the five characters are orthonormal
  for `⟨φ, ψ⟩ = (1/8) Σ_g φ(g) ψ(g)`; and `Σₐ χₐ(1)² + χ_ρ(1)² = 8 = |Q₈|`.
* `minimal_model_is_one_dim_irreps`: for every four-state model `V` holding three dualities at
  full contrast, oriented by its first state, there is a bijection `ℓ` from the states to the four
  `1`-dimensional representations of `Q₈` (the first state to the trivial one) with
  `Vⱼₖ εₖ = χ_{ℓ j}(uₖ)`, `uₖ = i, j, k`; and every homomorphism `Q₈ → {±1}` is `χ_{ℓ j}` for
  exactly one state `j`.
* `charge_join`: the same model, read through `ρ`: the three dualities are `i, j, k` acting in
  `ρ` as three anticommuting dualities (the quantum model), and the four states are the fusion
  channels of the non-invertible charge with itself: `χ_ρ(g)² = Σⱼ χ_{ℓ j}(g)` for every
  `g ∈ Q₈`.

So the cheapest classical model of the three quantum dualities is `ρ ⊗ ρ`: the classical states are
the four invertible charges into which the one non-invertible charge fuses with itself.
-/

namespace ObeliskV6.Analysis.Memory.NonInvertibleCharge

open ObeliskV6.Bridges.QuaternionClass
open ObeliskV6.Bridges.QuaternionFourClass (ι)
open ObeliskV6.Bridges.BoundaryCharacters (ab dot3)
open ObeliskV6.Bridges.ConeSign (bmul Fhat chat quaternion_lift)
open ObeliskV6.Bridges.ConeBoundaryGroup (toQ ofBlade toQ_hom cone_lift_reads)
open ObeliskV6.Bridges.RefinementTable (coneLift emul beta)
open ObeliskV6.Analysis.Memory.HadamardStates (HoldsFull)
open ObeliskV6.Analysis.Memory.HadamardToric (anyon pairBit braid minimal_model_is_toric)

/-! ## The `2`-dimensional representation -/

/-- A Gaussian integer `x + y√−1`, as `(x, y)`. -/
abbrev GI := Int × Int

def gmul (x y : GI) : GI := (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1)
def gadd (x y : GI) : GI := (x.1 + y.1, x.2 + y.2)
def gneg (x : GI) : GI := (-x.1, -x.2)
/-- Multiplication by `√−1`. -/
def gI (x : GI) : GI := (-x.2, x.1)

/-- A `2 × 2` Gaussian-integer matrix `[[a, b], [c, d]]`, as `(a, b, c, d)`. -/
abbrev Mat := GI × GI × GI × GI

def mm (A B : Mat) : Mat :=
  (gadd (gmul A.1 B.1) (gmul A.2.1 B.2.2.1), gadd (gmul A.1 B.2.1) (gmul A.2.1 B.2.2.2),
    gadd (gmul A.2.2.1 B.1) (gmul A.2.2.2 B.2.2.1),
    gadd (gmul A.2.2.1 B.2.1) (gmul A.2.2.2 B.2.2.2))

def mneg (A : Mat) : Mat := (gneg A.1, gneg A.2.1, gneg A.2.2.1, gneg A.2.2.2)
def mI (A : Mat) : Mat := (gI A.1, gI A.2.1, gI A.2.2.1, gI A.2.2.2)
def trace (A : Mat) : GI := gadd A.1 A.2.2.2

def one : Mat := ((1, 0), (0, 0), (0, 0), (1, 0))

/-- `ρ` on the units `1, i, j, k`. -/
def unitMat : Nat → Mat
  | 0 => one
  | 1 => ((0, 1), (0, 0), (0, 0), (0, -1))
  | 2 => ((0, 0), (1, 0), (-1, 0), (0, 0))
  | _ => ((0, 0), (0, 1), (0, 1), (0, 0))

/-- **The `2`-dimensional representation of `Q₈`**, in the encoding `4s + u`. -/
def rho (g : Q) : Mat := if g.val / 4 = 1 then mneg (unitMat (g.val % 4)) else unitMat (g.val % 4)

theorem rho_hom : ∀ a b : Q, rho (mul a b) = mm (rho a) (rho b) := by decide +kernel

theorem rho_faithful : ∀ a b : Q, rho a = rho b → a = b := by decide +kernel

theorem rho_minus : rho 4 = mneg one ∧ rho 0 = one := by decide

/-- The quantum duality of the unit `u`: `√−1 · ρ(u)`. -/
def D (k : Fin 3) : Mat := mI (rho ⟨k.val + 1, by omega⟩)

/-- **The three quantum dualities.** In `ρ`, `√−1 · i`, `√−1 · j`, `√−1 · k` are traceless
involutions that anticommute pairwise. -/
theorem quantum_dualities :
    (∀ k, mm (D k) (D k) = one) ∧ (∀ k, trace (D k) = (0, 0)) ∧
      ∀ k l, k ≠ l → mm (D k) (D l) = mneg (mm (D l) (D k)) := by
  decide +kernel

/-- The blades of `ConeSign.quaternion_lift` read as `i`, `j`, `k`. -/
theorem blades_are_units :
    ofBlade Fhat = 1 ∧ ofBlade chat = 2 ∧ ofBlade (bmul Fhat chat) = 3 := by
  decide

/-- **`ρ` represents the cone's extension through its quaternion lift.** -/
theorem cone_rep (x y : Bool × ObeliskV6.Cocycles.Z2xZ2.G) :
    rho (ofBlade (coneLift (emul (beta (true, true)) x y))) =
      mm (rho (ofBlade (coneLift x))) (rho (ofBlade (coneLift y))) := by
  obtain ⟨s, a1, a2⟩ := x
  obtain ⟨t, b1, b2⟩ := y
  rw [cone_lift_reads, cone_lift_reads, cone_lift_reads, ← toQ_hom, rho_hom]

theorem cone_rep_faithful :
    ∀ s a1 a2 t b1 b2 : Bool,
      rho (ofBlade (coneLift (s, (a1, a2)))) = rho (ofBlade (coneLift (t, (b1, b2)))) →
        s = t ∧ a1 = b1 ∧ a2 = b2 := by
  decide +kernel

/-! ## The four `1`-dimensional representations -/

/-- The unit of `g = ±u`, as an anyon label: `1 ↦ none`, `i, j, k ↦ e, m, f`. -/
def unitOf (g : Q) : Option (Fin 3) :=
  if g.val % 4 = 0 then none else if g.val % 4 = 1 then some 0
  else if g.val % 4 = 2 then some 1 else some 2

/-- `χₐ(g) = M(a, unit of g)`: the mutual braiding of `a` with the unit of `g`. -/
def lin (a : Option (Fin 3)) (g : Q) : Int :=
  if pairBit (anyon a) (anyon (unitOf g)) = 0 then 1 else -1

/-- A homomorphism `Q₈ → {±1}`. -/
def IsLin (χ : Q → Int) : Prop := (∀ g h, χ (mul g h) = χ g * χ h) ∧ ∀ g, χ g = 1 ∨ χ g = -1

theorem lin_hom : ∀ a g h, lin a (mul g h) = lin a g * lin a h := by decide +kernel

theorem lin_minus : ∀ a, lin a 4 = 1 := by decide +kernel

theorem lin_injective : ∀ a b, lin a = lin b → a = b := by decide +kernel

theorem lin_isLin (a : Option (Fin 3)) : IsLin (lin a) :=
  ⟨lin_hom a, by revert a; decide +kernel⟩

/-- **Every homomorphism `Q₈ → {±1}` is one of the four `χₐ`.** -/
theorem one_dim_classification (χ : Q → Int) (hχ : IsLin χ) : ∃! a, χ = lin a := by
  obtain ⟨hm, hs⟩ := hχ
  have m11 : mul 1 1 = 4 := by decide
  have m12 : mul 1 2 = 3 := by decide
  have m00 : mul 0 0 = 0 := by decide
  have m4 : ∀ u : Fin 4, mul 4 ⟨u.val, by omega⟩ = ⟨u.val + 4, by omega⟩ := by decide
  have h0 : χ 0 = 1 := by
    have := hm 0 0; rw [m00] at this
    rcases hs 0 with h | h
    · exact h
    · rw [h] at this; norm_num at this
  have h4 : χ 4 = 1 := by
    have := hm 1 1; rw [m11] at this
    rcases hs 1 with h | h <;> rw [h] at this <;> simpa using this
  have h3 : χ 3 = χ 1 * χ 2 := by have := hm 1 2; rwa [m12] at this
  have hup : ∀ u : Fin 4, χ ⟨u.val + 4, by omega⟩ = χ ⟨u.val, by omega⟩ := by
    intro u; have := hm 4 ⟨u.val, by omega⟩; rw [m4, h4, _root_.one_mul] at this; exact this
  have hval : ∀ g : Q, χ g =
      if g.val % 4 = 0 then 1 else if g.val % 4 = 1 then χ 1
      else if g.val % 4 = 2 then χ 2 else χ 1 * χ 2 := by
    intro g
    fin_cases g
    · simpa using h0
    · simp
    · simp
    · simpa using h3
    · simpa using h4
    · simpa using hup 1
    · simpa using hup 2
    · refine (hup 3).trans ?_; simpa using h3
  have key : ∀ a, (∀ g : Q, lin a g = if g.val % 4 = 0 then 1 else if g.val % 4 = 1 then lin a 1
      else if g.val % 4 = 2 then lin a 2 else lin a 1 * lin a 2) := by decide +kernel
  have hex : ∃ a, χ 1 = lin a 1 ∧ χ 2 = lin a 2 := by
    rcases hs 1 with h1 | h1 <;> rcases hs 2 with h2 | h2
    · exact ⟨none, by rw [h1]; decide, by rw [h2]; decide⟩
    · exact ⟨some 0, by rw [h1]; decide, by rw [h2]; decide⟩
    · exact ⟨some 1, by rw [h1]; decide, by rw [h2]; decide⟩
    · exact ⟨some 2, by rw [h1]; decide, by rw [h2]; decide⟩
  obtain ⟨a, ha1, ha2⟩ := hex
  refine ⟨a, ?_, fun b hb => ?_⟩
  · funext g; rw [hval g, key a g, ha1, ha2]
  · have hab : lin b = lin a := by
      rw [← hb]; funext g; rw [hval g, key a g, ha1, ha2]
    exact lin_injective b a hab

/-- The anyon `a`'s vector `u` in the abelianization of the boundary group. -/
def uOf : Option (Fin 3) → Bool × Bool × Bool
  | none => (false, false, false)
  | some k => ![(false, true, false), (true, false, false), (true, true, false)] k

/-- **The `1`-dimensional representations are the characters of the boundary group that ignore
the nappe.** -/
theorem lin_is_boundary_char :
    ∀ a g, lin a g = if dot3 (uOf a) (ab (ι g)) then -1 else 1 := by
  decide +kernel

/-! ## Fusion of the charges -/

/-- The character of `ρ`: the real part of its trace (the imaginary part is `0`). -/
def rhoChar (g : Q) : Int := (trace (rho g)).1

theorem trace_real : ∀ g, (trace (rho g)).2 = 0 := by decide +kernel

/-- **`ρ ⊗ ρ = χ₁ ⊕ χₑ ⊕ χₘ ⊕ χ_f`**, on characters. -/
theorem rho_rho :
    ∀ g, rhoChar g * rhoChar g = lin none g + lin (some 0) g + lin (some 1) g + lin (some 2) g := by
  decide +kernel

/-- **`χₐ ⊗ ρ = ρ`**, on characters. -/
theorem lin_rho : ∀ a g, lin a g * rhoChar g = rhoChar g := by decide +kernel

/-- `8 ⟨φ, ψ⟩ = Σ_g φ(g) ψ(g)` (the characters are real). -/
def inner8 (φ ψ : Q → Int) : Int := ((List.finRange 8).map fun g => φ g * ψ g).sum

/-- **The five characters are orthonormal.** -/
theorem orthogonality :
    inner8 rhoChar rhoChar = 8 ∧ (∀ a, inner8 (lin a) rhoChar = 0) ∧
      ∀ a b, inner8 (lin a) (lin b) = if a = b then 8 else 0 := by
  decide +kernel

/-- **`4 · 1² + 2² = 8`.** -/
theorem dimensions :
    (∀ a, lin a 0 = 1) ∧ rhoChar 0 = 2 ∧
      lin none 0 ^ 2 + lin (some 0) 0 ^ 2 + lin (some 1) 0 ^ 2 + lin (some 2) 0 ^ 2 +
        rhoChar 0 ^ 2 = 8 := by
  decide +kernel

/-! ## The join -/

/-- The unit `i, j, k` named by a duality. -/
def unitQ (k : Fin 3) : Q := ⟨k.val + 1, by omega⟩

theorem unitOf_unitQ : ∀ k, unitOf (unitQ k) = some k := by decide

theorem lin_unit_braid (a : Option (Fin 3)) (k : Fin 3) :
    ((lin a (unitQ k) : Int) : ℝ) = braid (anyon a) (anyon (some k)) := by
  simp only [lin, braid, unitOf_unitQ]
  split_ifs <;> norm_num

/-- **The minimal classical model of three dualities is the four `1`-dimensional representations
of `Q₈`.** -/
theorem minimal_model_is_one_dim_irreps {V : Fin 4 → Fin 3 → ℝ} (hV : HoldsFull V) :
    ∃ ℓ : Fin 4 → Option (Fin 3), Function.Bijective ℓ ∧ ℓ 0 = none ∧
      (∀ j k, V j k * V 0 k = (lin (ℓ j) (unitQ k) : ℝ)) ∧ (∀ j, IsLin (lin (ℓ j))) ∧
        ∀ χ : Q → Int, IsLin χ → ∃! j, χ = lin (ℓ j) := by
  obtain ⟨ℓ, hbij, h0, htab, -⟩ := minimal_model_is_toric hV
  refine ⟨ℓ, hbij, h0, fun j k => by rw [htab, lin_unit_braid], fun j => lin_isLin _, ?_⟩
  intro χ hχ
  obtain ⟨a, rfl, ha⟩ := one_dim_classification χ hχ
  obtain ⟨j, hj⟩ := hbij.2 a
  refine ⟨j, show lin a = lin (ℓ j) by rw [hj], fun j' hj' => hbij.1 ?_⟩
  have hj'' : lin a = lin (ℓ j') := hj'
  rw [hj]
  exact lin_injective _ _ hj''.symm

/-- **The join.** For every four-state model holding three dualities at full contrast, the three
dualities are `i, j, k` of `Q₈`, which in its `2`-dimensional representation `ρ` act as three
anticommuting dualities, and the four states are the `1`-dimensional representations into which
the non-invertible charge `ρ` fuses with itself: `χ_ρ(g)² = Σⱼ χ_{ℓ j}(g)`. -/
theorem charge_join {V : Fin 4 → Fin 3 → ℝ} (hV : HoldsFull V) :
    ∃ ℓ : Fin 4 → Option (Fin 3), Function.Bijective ℓ ∧ ℓ 0 = none ∧
      (∀ j k, V j k * V 0 k = (lin (ℓ j) (unitQ k) : ℝ)) ∧
      (∀ k, mm (mI (rho (unitQ k))) (mI (rho (unitQ k))) = one) ∧
      (∀ k l, k ≠ l → mm (mI (rho (unitQ k))) (mI (rho (unitQ l))) =
        mneg (mm (mI (rho (unitQ l))) (mI (rho (unitQ k))))) ∧
      ∀ g, rhoChar g * rhoChar g = ∑ j, lin (ℓ j) g := by
  obtain ⟨ℓ, hbij, h0, htab, -, -⟩ := minimal_model_is_one_dim_irreps hV
  obtain ⟨hsq, -, hanti⟩ := quantum_dualities
  refine ⟨ℓ, hbij, h0, htab, hsq, hanti, fun g => ?_⟩
  rw [hbij.sum_comp (fun a => lin a g), Fintype.sum_option, Fin.sum_univ_three, rho_rho g]
  ring

end ObeliskV6.Analysis.Memory.NonInvertibleCharge
