import ObeliskV6.Bridges.LadderSurface
import ObeliskV6.Forms.Bilinear
import ObeliskV6.Forms.Hyperbolic
import ObeliskV6.Cited.OneFormDefects

/-!
# Join: the signed words as the surfaces of a ℤ/2 1-form symmetry's sandwich

Lean core only. Joins `Bridges.SignedWords` / `Bridges.LadderSurface` (the group `ℤ/2 × ℤ/2` of
the words `X^{a₂} Z^{a₁}` with sign `ω(a, b) = a₁b₂`) to `Forms.Bilinear`, `Forms.Hyperbolic` and
the cited facts of `Cited.OneFormDefects`.

**The choice this file makes.** Read `ℤ/2 × ℤ/2` as the group of surface operators of the
Symmetry TFT of a ℤ/2 1-form symmetry in `3+1` dimensions (cited: a ℤ/2 1-form gauge theory in
`4+1` dimensions, Kaidi–Ohmori–Zheng arXiv:2209.11062 §1.4): `X` the electric surface, `Z` the
magnetic one, `XZ` the dyonic one. Their linking sign is the commutator sign `χ = ω(a,b) + ω(b,a)`
(`LadderSurface.chi`): `X` and `Z` "commute as swaps, anticommute as matrices". The identification
of the words with those surfaces is this file's choice; everything below is exact under it.

**What `ω` gives here: a quadratic function.** `q(a) = ω(a, a)`, in units of `1/2`: the sign of
`W(a)²` (`XZ` squares to `−1`). `q_refines`: `q(a + b) − q(a) − q(b) = χ(a, b)`, so `q` is a
quadratic refinement of the linking pairing; this is the kind of datum the duality fusion rule
carries as `(−1)^{Q(Σ)}` (Kaidi–Ohmori–Zheng arXiv:2111.01141 eq. (5)). `q` is not zero:
`q(X) = q(Z) = 0`, `q(XZ) = 1/2`.

**The three boundaries (global forms).**
* `chi_lagrangians`: the subgroups of order 2 isotropic for `χ` are exactly `⟨X⟩`, `⟨Z⟩`, `⟨XZ⟩`
  (each squares to the order of the group): the three anomaly-free subgroups of
  `LadderSurface`, and the three pairs of directions of the octahedron of `Forms.ComplexChange`
  (the ports of `Z`, `X`, `Y = iXZ`).
* `quadratic_lagrangians`: those on which `q` also vanishes are only `⟨X⟩` and `⟨Z⟩`; `⟨XZ⟩`,
  where `q = 1/2`, is the spin one. `matches_forms`: in the coordinates of `Forms.Hyperbolic` and
  `Forms.Bilinear` these are `Hyperbolic.lagrangians 2` (two) and `Bilinear.spinLagrangians 2`
  (the diagonal), and the `χ`-Lagrangians are the three of `Bilinear.count_Z2_bilinear`.
* Cited (`ThreeGlobalForms`, `SpinDependence`): su(2) has the three forms `SU(2)`, `SO(3)₊`,
  `SO(3)₋`, and spin structure enters through the `θ` periodicity. Reading, not proved: `⟨X⟩`,
  `⟨Z⟩`, `⟨XZ⟩` are those three, the dyonic one needing a spin structure exactly as `q(XZ) = 1/2`
  says.

**Duality and triality.**
* `swap_preserves_both`: the mirror `X ↔ Z` preserves `χ` and `q`; it exchanges `⟨X⟩ ↔ ⟨Z⟩` and
  fixes `⟨XZ⟩`. It is the duality: the self-duality under gauging the electric symmetry.
* `cycle_preserves_chi_not_q`: the 3-cycle `X → Z → XZ` preserves `χ` and not `q` (it carries
  `Z`, with `q = 0`, to `XZ`, with `q = 1/2`). So the triality permutes the three boundaries of the
  linking pairing, and is a symmetry of the full datum only where `q` is invisible: on spin
  manifolds (cited `SpinDependence`).
* `s3_relations`: on the three boundaries the swap has order 2, the cycle order 3, and
  `swap ∘ cycle ∘ swap = cycle²`: they generate the six permutations. Cited (`DualitySquare`,
  `TrialityCube`, Choi–Córdova–Hsin–Lam–Shao eqs. (1.4), (3.11)): `𝒟₂ × 𝒟̄₂ = 𝒞₀`,
  `𝒟₃³ = U(1)₂ 𝒞₀`; on the set of boundaries these act as the swap and the cycle. The term count
  of `𝒟₂ × 𝒟̄₂` on a closed 3-manifold is `Fusion.TermCount.terms_N2` (1, 1, 2, 2, 8 on
  `S³, L(3,1), ℝP³, S¹ × S², T³`).

**Where the degree-5 class sits.** In this 1-form reading the datum the derivation's `ω` supplies
is the pair `(χ, q)` on the surfaces, not the class `c₁/2` on `BG` of `LadderFive`: `c₁/2` belongs
to the 0-form reading. `q` vanishes on `⟨X⟩` and `⟨Z⟩`, which is what allows gauging the electric
or the magnetic symmetry, and so the duality. No map between `c₁/2` and `q` is claimed here; both
are built from `ω` (`c₁ = ω ⌣ Sq¹ω`, `q` the diagonal of `ω`).

**The parallel, one level down.**

| | 1+1 dimensions | 3+1 dimensions |
|---|---|---|
| group | 0-form `ℤ/2 × ℤ/2` | 1-form `ℤ/2` (surfaces `ℤ/2 × ℤ/2`) |
| datum from `ω` | bicharacter `χ_ω` | linking `χ_ω` with refinement `q` |
| non-invertible object | duality line `m`, `TY(ℤ/2², χ_ω, ±1/2)` (`LadderSurface.ty_exists`) | duality surface `𝒟₂`, `𝒟₂ × 𝒟̄₂ = 𝒞₀` |
| its square | `m ⊗ m = Σ_a a` (`Fusion.tyKlein`) | sum over `H₂(M₃, ℤ/2)` (`TermCount`) |
| boundaries | — | `⟨X⟩`, `⟨Z⟩` (and `⟨XZ⟩` with spin) |
-/
namespace ObeliskV6.Bridges.OneFormSandwich

open ObeliskV6.Cocycles.Z2xZ2
open ObeliskV6.Bridges.LadderFive
open ObeliskV6.Bridges.LadderSurface

/-- `q(a) = ω(a, a)` in units of `1/2`: the sign of `W(a)²`. -/
def qf (a : G) : Int := om a a % 2

theorem q_values : qf LadderBoundaries.gX = 0 ∧ qf LadderBoundaries.gZ = 0 ∧
    qf LadderBoundaries.gXZ = 1 := by
  decide

theorem q_refines :
    allG.all (fun a => allG.all fun b => (qf (add a b) - qf a - qf b - chi a b) % 2 == 0) = true := by
  decide

/-- Generators of the order-2 subgroups isotropic for `χ`. -/
def chiLagr : List G := allG.filter (fun u => u != zero && chi u u == 0)

/-- Those on which `q` vanishes as well. -/
def quadLagr : List G := allG.filter (fun u => u != zero && chi u u == 0 && qf u == 0)

theorem chi_lagrangians :
    chiLagr = [LadderBoundaries.gX, LadderBoundaries.gZ, LadderBoundaries.gXZ] ∧
    allG.length = 2 * 2 := by
  decide

theorem quadratic_lagrangians : quadLagr = [LadderBoundaries.gX, LadderBoundaries.gZ] := by decide

/-- Coordinates of `Forms`: `a ↦ (a₁, a₂)`. -/
def toN (a : G) : Nat × Nat := ((if a.1 then 1 else 0), (if a.2 then 1 else 0))

theorem matches_forms :
    ObeliskV6.Forms.Hyperbolic.lagrangians 2 =
        [[(0, 0), toN LadderBoundaries.gX], [(0, 0), toN LadderBoundaries.gZ]] ∧
      ObeliskV6.Forms.Bilinear.spinLagrangians 2 = [[(0, 0), toN LadderBoundaries.gXZ]] ∧
      allG.all (fun a => allG.all fun b =>
        ObeliskV6.Forms.Bilinear.bil2 (toN a) (toN b) == (chi a b == 0)) = true ∧
      ObeliskV6.Forms.Bilinear.bilinearIsotropic2.length = chiLagr.length := by
  decide +kernel

theorem swap_preserves_both :
    allG.all (fun a => allG.all fun b => chi (swap a) (swap b) == chi a b) = true ∧
    allG.all (fun a => qf (swap a) == qf a) = true := by
  decide

theorem cycle_preserves_chi_not_q :
    allG.all (fun a => allG.all fun b => chi (cycle a) (cycle b) == chi a b) = true ∧
    qf (cycle LadderBoundaries.gZ) ≠ qf LadderBoundaries.gZ := by
  decide

theorem s3_relations :
    allG.all (fun a => swap (swap a) == a) = true ∧
    allG.all (fun a => cycle (cycle (cycle a)) == a) = true ∧
    cycle (cycle LadderBoundaries.gX) ≠ LadderBoundaries.gX ∧
    allG.all (fun a => swap (cycle (swap a)) == cycle (cycle a)) = true := by
  decide

end ObeliskV6.Bridges.OneFormSandwich
