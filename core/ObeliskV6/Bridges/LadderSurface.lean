import ObeliskV6.Bridges.LadderBoundaries
import ObeliskV6.Cited.HigherDefects

/-!
# Join: adding a non-invertible object to the boundary's degree-5 datum

Lean core only. Continues `Bridges.LadderFive` and `Bridges.LadderBoundaries`: the pointed datum
`(ℤ/2 × ℤ/2, c₁/2)`, `c₁ = ω ⌣ Sq¹ω`, carried only by the projective pair of dualities. Cited
facts are in `Cited.HigherDefects` (Bhardwaj–Tachikawa §5.6; Shao §6.2; Roumpedakis–Seifnashri–Shao).

**One level down, the duality object exists.** The pointed data `(ℤ/2 × ℤ/2, ω)` become
non-pointed by one object `m` of dimension 2 with `m ⊗ m = Σ a` (`Fusion.tyKlein`, realised on
the mirror by `Bridges.MirrorFusion.rep_D4`). The requirement of the Tambara–Yamagami
classification is a symmetric nondegenerate bicharacter: `chi_symmetric`, `chi_bicharacter`,
`chi_nondegenerate`: the commutator sign of `ω`, `χ(a, b) = (−1)^{ω(a,b) + ω(b,a)}`, is one
(it is exactly the sign by which `W(a)` and `W(b)` anticommute). So `ω` itself supplies the
bicharacter `TY(ℤ/2 × ℤ/2, χ_ω, ±1/2)` needs (`ty_requirement_holds`).

**One level up, the analogue fails, and what is true.** In a fusion 3-category the objects are
3-dimensional defects of a `3+1`-dimensional theory, and `(ℤ/2 × ℤ/2, c₁/2)` is a 0-form
symmetry with that anomaly. Shao's condition (6.8) for a half-gauging interface to be a single
duality defect is `q = (d − 2)/2`; for `q = 0`, `d = 4` it fails
(`Cited.HigherDefects.zero_form_in_four`), and it holds for a 1-form symmetry
(`one_form_in_four`). So no Tambara–Yamagami-type duality object is added to this datum as it
stands; it needs the same group as a **1-form** symmetry, where the bicharacter `χ_ω` is exactly
what identifies `ℤ/2 × ℤ/2` with its dual (`chi_nondegenerate`).

What can be added as it stands are **condensation defects**: higher gauging of a subgroup on a
codimension-1 submanifold (`higherGaugingAllowed 1 0`), possible exactly for the subgroups on
which the anomaly vanishes. `c₁/2` vanishes on each of `⟨X⟩`, `⟨Z⟩`, `⟨XZ⟩`
(`LadderBoundaries.carried_by_pair`) and not on the whole group, so the non-pointed objects are
three condensation defects `𝒞_X, 𝒞_Z, 𝒞_XZ`, one for each boundary, and the whole group cannot be
condensed. Each satisfies `𝒞 × 𝒞 = (a 2+1d TQFT) × 𝒞` (Roumpedakis–Seifnashri–Shao, cited); it is
twice a projector, as `C² = 2C` (`Fusion.Convolution.C_sq`) one level down.

**Which boundaries the symmetries exchange.** `swap_preserves`, `shear_preserves`,
`cycle_preserves`: every automorphism of `ℤ/2 × ℤ/2` preserves the class: `(φ*c₁ − c₁)/2 =
δ(B/4)` modulo integers with explicit `B`. The swap `X ↔ Z` (the mirror) even does so mod 2;
it exchanges `⟨X⟩` and `⟨Z⟩` and fixes `⟨XZ⟩` (`swap_on_boundaries`). The order-3 automorphism
`X → Z → XZ` also preserves the class and moves all three. So the class does not single out the
interior element `XZ`; the mirror does: it is the symmetry of the derivation that fixes it.

**Dimension and rung.** The condensation defect of a `ℤ/2` has dimension `|ℤ/2| = 2` and realises
no rung (`𝒞 × 𝒞` is not a sum of invertibles). The duality object one level down, `m` of
`Rep(D₄)`, has dimension 2 and sits on rung 4 (`Bridges.Ladder.rung_rings`); the `n = 3` rung
(`Forms.TracelessThree`, `TY(ℤ/3)`, dimension `√3`) is not reached by a group of order 4.
-/
namespace ObeliskV6.Bridges.LadderSurface

open ObeliskV6.Cocycles.Z2xZ2
open ObeliskV6.Bridges.LadderFive

/-! ## The bicharacter one level down -/

/-- `χ(a, b) = ω(a,b) + ω(b,a) mod 2`: `1` when `W(a)` and `W(b)` anticommute. -/
def chi (a b : G) : Int := (om a b + om b a) % 2

theorem chi_symmetric : allG.all (fun a => allG.all fun b => chi a b == chi b a) = true := by
  decide

theorem chi_bicharacter :
    allG.all (fun a => allG.all fun b => allG.all fun c =>
      chi (add a b) c == (chi a c + chi b c) % 2 && chi a (add b c) == (chi a b + chi a c) % 2)
      = true := by
  decide

theorem chi_nondegenerate :
    allG.all (fun a => a == zero || allG.any (fun b => chi a b == 1)) = true := by
  decide

/-- The Tambara–Yamagami requirement holds for `χ_ω`. -/
def tyRequirement : Prop :=
  (allG.all (fun a => allG.all fun b => chi a b == chi b a) = true) ∧
  (allG.all (fun a => a == zero || allG.any (fun b => chi a b == 1)) = true)

theorem ty_requirement_holds : tyRequirement := ⟨chi_symmetric, chi_nondegenerate⟩

/-- Under the cited classification, `TY(ℤ/2 × ℤ/2, χ_ω, τ)` exists for both signs of `τ`. -/
theorem ty_exists (exists_ : Bool → Prop)
    (h : ObeliskV6.Cited.HigherDefects.TYClassification tyRequirement exists_) :
    ∀ ε, exists_ ε :=
  h ty_requirement_holds

/-! ## Automorphisms preserve the class -/

def swap (a : G) : G := (a.2, a.1)
def shear (a : G) : G := (a.1, xor a.1 a.2)
def cycle (a : G) : G :=
  match a with
  | (false, false) => (false, false)
  | (false, true) => (true, false)
  | (true, false) => (true, true)
  | (true, true) => (false, true)

/-- `x₁^i x₂^{4−i}` as a product of coordinates: the first `i` arguments by `x₁`, the rest by `x₂`. -/
def mono (i : Nat) (a b c d : G) : Int :=
  let xs := [a, b, c, d]
  if (xs.take i).all (fun t => t.1) && (xs.drop i).all (fun t => t.2) then 1 else 0

def monoSum (mask : Nat) (a b c d : G) : Int :=
  ((List.range 5).filter (fun i => mask.testBit i)).foldl (fun s i => s + mono i a b c d) 0 % 2

def corr (mask : Nat) (l : List (G × G × G × G)) (a b c d : G) : Int :=
  monoSum mask a b c d + 2 * (if l.contains (a, b, c, d) then 1 else 0)

/-- `(φ*c₁ − c₁)/2 = δ(B/4)` modulo integers: `2(φ*c₁ − c₁) − δB ≡ 0 mod 4`. -/
def preserves (φ : G → G) (B : G → G → G → G → Int) : Bool :=
  allG.all fun a => allG.all fun b => allG.all fun c => allG.all fun d => allG.all fun e =>
    (2 * (c1 (φ a) (φ b) (φ c) (φ d) (φ e) - c1 a b c d e) - cob5I B a b c d e) % 4 == 0

/-- The correction `B₁` for `swap` (support). -/
def swapB1 : List (G × G × G × G) :=
  [((true, false), (false, true), (false, true), (true, true)),
   ((true, false), (false, true), (true, true), (false, true)),
   ((true, false), (false, true), (true, true), (true, false)),
   ((true, false), (false, true), (true, true), (true, true)),
   ((true, false), (true, false), (false, true), (true, true)),
   ((true, false), (true, false), (true, true), (true, true)),
   ((true, false), (true, true), (false, true), (true, false)),
   ((true, false), (true, true), (false, true), (true, true)),
   ((true, false), (true, true), (true, false), (false, true)),
   ((true, false), (true, true), (true, false), (true, true)),
   ((true, true), (false, true), (false, true), (true, false)),
   ((true, true), (false, true), (true, false), (true, false)),
   ((true, true), (false, true), (true, false), (true, true)),
   ((true, true), (false, true), (true, true), (false, true)),
   ((true, true), (false, true), (true, true), (true, false)),
   ((true, true), (false, true), (true, true), (true, true)),
   ((true, true), (true, false), (false, true), (true, true)),
   ((true, true), (true, false), (true, true), (true, true)),
   ((true, true), (true, true), (true, false), (false, true)),
   ((true, true), (true, true), (true, false), (true, false))]
def swapMask : Nat := 0

/-- The correction `B₁` for `shear` (support). -/
def shearB1 : List (G × G × G × G) :=
  [((true, false), (true, false), (false, true), (true, true)),
   ((true, false), (true, false), (true, false), (true, true)),
   ((true, false), (true, true), (false, true), (true, false)),
   ((true, false), (true, true), (true, false), (false, true)),
   ((true, false), (true, true), (true, true), (false, true)),
   ((true, false), (true, true), (true, true), (true, false)),
   ((true, true), (true, false), (false, true), (true, true)),
   ((true, true), (true, false), (true, false), (true, true)),
   ((true, true), (true, true), (false, true), (true, false)),
   ((true, true), (true, true), (true, false), (false, true)),
   ((true, true), (true, true), (true, true), (false, true)),
   ((true, true), (true, true), (true, true), (true, false))]
def shearMask : Nat := 8

/-- The correction `B₁` for `cycle` (support). -/
def cycleB1 : List (G × G × G × G) :=
  [((true, false), (false, true), (false, true), (true, true)),
   ((true, false), (false, true), (true, true), (false, true)),
   ((true, false), (true, false), (true, false), (true, true)),
   ((true, false), (true, false), (true, true), (false, true)),
   ((true, false), (true, true), (false, true), (true, false)),
   ((true, false), (true, true), (true, false), (false, true)),
   ((true, false), (true, true), (true, true), (false, true)),
   ((true, false), (true, true), (true, true), (true, false)),
   ((true, true), (false, true), (false, true), (true, false)),
   ((true, true), (false, true), (true, true), (false, true)),
   ((true, true), (false, true), (true, true), (true, false)),
   ((true, true), (false, true), (true, true), (true, true)),
   ((true, true), (true, false), (false, true), (true, false)),
   ((true, true), (true, false), (false, true), (true, true)),
   ((true, true), (true, false), (true, false), (true, true)),
   ((true, true), (true, false), (true, true), (false, true)),
   ((true, true), (true, false), (true, true), (true, false)),
   ((true, true), (true, false), (true, true), (true, true)),
   ((true, true), (true, true), (false, true), (true, false)),
   ((true, true), (true, true), (true, false), (false, true)),
   ((true, true), (true, true), (true, true), (false, true)),
   ((true, true), (true, true), (true, true), (true, false))]
def cycleMask : Nat := 8


theorem swap_preserves : preserves swap (corr swapMask swapB1) = true := by decide +kernel
theorem shear_preserves : preserves shear (corr shearMask shearB1) = true := by decide +kernel
theorem cycle_preserves : preserves cycle (corr cycleMask cycleB1) = true := by decide +kernel

/-- The swap exchanges `⟨X⟩` and `⟨Z⟩` and fixes `⟨XZ⟩`; the 3-cycle moves all three. -/
theorem swap_on_boundaries :
    swap LadderBoundaries.gX = LadderBoundaries.gZ ∧ swap LadderBoundaries.gZ = LadderBoundaries.gX ∧
    swap LadderBoundaries.gXZ = LadderBoundaries.gXZ ∧
    cycle LadderBoundaries.gX = LadderBoundaries.gZ ∧ cycle LadderBoundaries.gZ = LadderBoundaries.gXZ ∧
    cycle LadderBoundaries.gXZ = LadderBoundaries.gX := by
  decide

end ObeliskV6.Bridges.LadderSurface
