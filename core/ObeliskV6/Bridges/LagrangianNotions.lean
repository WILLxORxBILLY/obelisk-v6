import ObeliskV6.Forms.LagrangianPorts
import ObeliskV6.Forms.Hyperbolic
import ObeliskV6.Bridges.ManyCells
import ObeliskV6.Bridges.Games.LagrangianSquare

/-!
# Join: the three Lagrangian notions are instances of one definition

Lean core only. Joins `Forms.LagrangianPorts.Lagrangian` (lines over a field `F`),
`Forms.Hyperbolic.lagrangians` (subgroups of `ℤ/n ⊕ ℤ/n` for `q(a, b) = ab/n`), and
`Bridges.ManyCells.lagrangians` / `Bridges.Games.LagrangianSquare.bosonic` (two-cell Pauli words on
`(ℤ/2)⁴`).

**One definition.** For a quadratic vanishing predicate `q : α → Prop` and a symmetric orthogonality
relation `b : α → α → Prop`, a subset `L : α → Prop` is Lagrangian (`IsLagrangian q b L`) when `q`
holds on `L` and `L` equals its `b`-orthogonal complement (`L = L^⊥`). On a finite carrier list `U`,
`isLagrangianOn U q b L` is the boolean form of the same two clauses.

**Proved.**
* `lagrangianPorts_iff`: over any field `F`, for `(u, v) ≠ (0, 0)`,
  `LagrangianPorts.Lagrangian A B C u v` holds iff the line `u v' − v u' = 0` satisfies
  `IsLagrangian` for `bil A B C`.
* `hyperbolic_satisfies`, `hyperbolic_from_all_subsets`: on `ℤ/n ⊕ ℤ/n` with `q = isoQ n` and
  `b((a₁, b₁), (a₂, b₂)) = (n ∣ a₁ b₂ + b₁ a₂)`, every member of `Hyperbolic.lagrangians n`
  (`n = 1, …, 7`) satisfies `isLagrangianOn`; and for `n = 1, 2, 3`, filtering all `2^{n²}` subsets
  of `allPairs n` by `isLagrangianOn` alone (without asking subgroup closure or size `n`) yields
  `Hyperbolic.lagrangians n` in the same order.
* `manyCells_satisfies`, `manyCells_characterised`: on `(ℤ/2)⁴` with trivial spin predicate and
  `!sympN` orthogonality, the `4`-element subsets satisfying `isLagrangianOn` (without asking
  subgroup closure) are the `15` symplectic Lagrangians of `ManyCells.lagrangians`.
* `bosonic_satisfies`, `bosonic_characterised`: adding the quadratic spin predicate `!qN` picks out
  the `6` bosonic gapped boundaries of `LagrangianSquare.bosonic`.
-/

namespace ObeliskV6.Bridges.LagrangianNotions

open ObeliskV6.Forms
open ObeliskV6.Bridges.ManyCells
open ObeliskV6.Bridges.Games

/-- One Lagrangian predicate: `q` holds on `L`, and `L` equals its `b`-orthogonal complement. -/
def IsLagrangian {α : Type} (q : α → Prop) (b : α → α → Prop) (L : α → Prop) : Prop :=
  (∀ x, L x → q x) ∧ (∀ y, L y ↔ ∀ x, L x → b x y)

/-- Finite boolean form of `IsLagrangian` on carrier list `U`. -/
def isLagrangianOn {α : Type} [BEq α] (U : List α) (q : α → Bool) (b : α → α → Bool)
    (L : List α) : Bool :=
  (L.all q) && (U.all fun y => L.contains y == (L.all fun x => b x y))

/-! ## 1. Lines over any field (`Forms.LagrangianPorts`) -/

section FieldLine

variable {F : Type} [Lean.Grind.Field F]

/-- The projective line through `(u, v)` as a predicate on `F × F`. -/
def lineOf (u v : F) (p : F × F) : Prop := u * p.2 - v * p.1 = 0

private theorem line_scale {u v x y : F} (hp : u ≠ 0 ∨ v ≠ 0) (hxy : lineOf u v (x, y)) :
    ∃ k : F, x = k * u ∧ y = k * v := by
  simp only [lineOf] at hxy
  rcases hp with hu | hv
  · refine ⟨x / u, by grind, ?_⟩
    have : u * (y - (x / u) * v) = 0 := by grind
    grind
  · refine ⟨y / v, ?_, by grind⟩
    have : v * (x - (y / v) * u) = 0 := by grind
    grind

/-- **`LagrangianPorts.Lagrangian` is `IsLagrangian` on the line through `(u, v)`.** -/
theorem lagrangianPorts_iff (A B C u v : F) (hp : u ≠ 0 ∨ v ≠ 0) :
    LagrangianPorts.Lagrangian A B C u v ↔
      IsLagrangian
        (fun p => LagrangianPorts.bil A B C p.1 p.2 p.1 p.2 = 0)
        (fun p p' => LagrangianPorts.bil A B C p.1 p.2 p'.1 p'.2 = 0)
        (lineOf u v) := by
  have huv : lineOf u v (u, v) := by simp [lineOf]; grind
  constructor
  · rintro ⟨hiso, horth⟩
    refine ⟨fun p hL => ?_, fun p' => ⟨fun hL' p hL => ?_, fun hall => ?_⟩⟩
    · obtain ⟨k, hx, hy⟩ := line_scale hp hL
      simp only [LagrangianPorts.bil] at hiso ⊢
      rw [hx, hy]
      have : A * (k * u * (k * u)) + B * (k * u * (k * v) + k * v * (k * u)) + C * (k * v * (k * v))
          = (k * k) * (A * (u * u) + B * (u * v + v * u) + C * (v * v)) := by grind
      rw [this, hiso]; grind
    · obtain ⟨k, hx, hy⟩ := line_scale hp hL
      obtain ⟨k', hx', hy'⟩ := line_scale hp hL'
      simp only [LagrangianPorts.bil] at hiso ⊢
      rw [hx, hy, hx', hy']
      have : A * (k * u * (k' * u)) + B * (k * u * (k' * v) + k * v * (k' * u)) + C * (k * v * (k' * v))
          = (k * k') * (A * (u * u) + B * (u * v + v * u) + C * (v * v)) := by grind
      rw [this, hiso]; grind
    · exact horth p'.1 p'.2 (hall (u, v) huv)
  · rintro ⟨hq, horth⟩
    refine ⟨hq (u, v) huv, fun u' v' hb => (horth (u', v')).mpr ?_⟩
    intro p hL
    obtain ⟨k, hx, hy⟩ := line_scale hp hL
    simp only [LagrangianPorts.bil] at hb ⊢
    rw [hx, hy]
    have : A * (k * u * u') + B * (k * u * v' + k * v * u') + C * (k * v * v')
        = k * (A * (u * u') + B * (u * v' + v * u') + C * (v * v')) := by grind
    rw [this, hb]; grind

end FieldLine

/-! ## 2. Hyperbolic `ℤ/n ⊕ ℤ/n` (`Forms.Hyperbolic`) -/

/-- Polarized orthogonality of `q(a, b) = ab/n` on `ℤ/n ⊕ ℤ/n`: `n ∣ a₁ b₂ + b₁ a₂`. -/
def hypOrth (n : Nat) (x y : Nat × Nat) : Bool :=
  (x.1 * y.2 + x.2 * y.1) % n == 0

/-- Every subgroup in `Hyperbolic.lagrangians n` (`n = 1, …, 7`) satisfies `isLagrangianOn`. -/
theorem hyperbolic_satisfies :
    [1, 2, 3, 4, 5, 6, 7].all (fun n =>
      (Hyperbolic.lagrangians n).all
        (isLagrangianOn (allPairs n) (isoQ n) (hypOrth n))) = true := by
  decide +kernel

/-- Without asking subgroup closure or size `n`, filtering all subsets of `allPairs n` (`n = 1, 2, 3`)
by `isLagrangianOn` reproduces `Hyperbolic.lagrangians n` verbatim. -/
theorem hyperbolic_from_all_subsets :
    [1, 2, 3].all (fun n =>
      (subs (allPairs n)).filter (isLagrangianOn (allPairs n) (isoQ n) (hypOrth n)) ==
        Hyperbolic.lagrangians n) = true := by
  decide +kernel

/-- For `n = 1, …, 5`, filtering `n`-element subsets of `allPairs n` (without `isSub`) by
`isLagrangianOn` reproduces `Hyperbolic.lagrangians n`. -/
theorem hyperbolic_from_choose :
    [1, 2, 3, 4, 5].all (fun n =>
      (choose n (allPairs n)).filter (isLagrangianOn (allPairs n) (isoQ n) (hypOrth n)) ==
        Hyperbolic.lagrangians n) = true := by
  decide +kernel

/-! ## 3. Two-cell Pauli words (`Bridges.ManyCells` and `LagrangianSquare`) -/

/-- Symplectic orthogonality on `(ℤ/2)⁴`. -/
def cellOrth (v w : Nat) : Bool := !(sympN v w)

/-- Bosonic spin condition `q(v) = 0` on `(ℤ/2)⁴`. -/
def cellSpinZero (v : Nat) : Bool := !(qN v)

/-- Every subgroup in `ManyCells.lagrangians` (all 15) satisfies `isLagrangianOn` for `cellOrth`. -/
theorem manyCells_satisfies :
    ManyCells.lagrangians.all (isLagrangianOn (List.range 16) (fun _ => true) cellOrth) = true := by
  decide +kernel

/-- Without asking subgroup closure, the `4`-element subsets of `(ℤ/2)⁴` satisfying `isLagrangianOn`
for `cellOrth` are a permutation of the `15` subgroups of `ManyCells.lagrangians`. -/
theorem manyCells_characterised :
    ((choose 4 (List.range 16)).filter
      (isLagrangianOn (List.range 16) (fun _ => true) cellOrth)).isPerm ManyCells.lagrangians =
        true := by
  decide +kernel

/-- Every gapped boundary in `LagrangianSquare.bosonic` (all 6) satisfies `isLagrangianOn` with
quadratic spin `!qN`. -/
theorem bosonic_satisfies :
    LagrangianSquare.bosonic.all (isLagrangianOn (List.range 16) cellSpinZero cellOrth) = true := by
  decide +kernel

/-- Adding the quadratic spin predicate `!qN` to `isLagrangianOn` picks out exactly the `6` bosonic
gapped boundaries of `LagrangianSquare.bosonic`. -/
theorem bosonic_characterised :
    ((choose 4 (List.range 16)).filter
      (isLagrangianOn (List.range 16) cellSpinZero cellOrth)).isPerm LagrangianSquare.bosonic =
        true := by
  decide +kernel

end ObeliskV6.Bridges.LagrangianNotions
