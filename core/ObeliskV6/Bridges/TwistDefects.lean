import ObeliskV6.Bridges.ToricAction
import ObeliskV6.Bridges.Ladder
import ObeliskV6.Fusion.Dimensions
import ObeliskV6.Cited.TwistDefects

/-!
# Join: the mirror's twist defects on the derivation's toric code

Lean core only. Continues `Bridges.ToricAction` (the mirror `ρ = e ↔ m` on the toric code
`e = X`, `m = Z`, `f = XZ`), with Bombin's fusion of twist defects (`Cited.TwistDefects`).

**1. The extension's fusion ring.** Labels `0 = 1`, `1 = e`, `2 = m`, `3 = f`, `4 = σ₊`, `5 = σ₋`.
The untwisted sector is the toric code (`xor`, the metric group of `ToricDatum`); the twisted
sector of the mirror has **two** simple defects, `σ₊` and `σ₋`, one for each anyon the mirror fixes
(`1` and `f`). `twist_is_bombin`: the table is Bombin's eq. (6): `σ± × σ± = 1 + f`,
`σ± × σ∓ = e + m`, `σ± × f = σ±`, `σ± × e = σ± × m = σ∓`. `twistRing`: it is a fusion ring
(associative, based, rigid, by `decide`). `twist_is_ising_times_vec2`: as a fusion ring it is the product of the
Ising ring and `Vec(ℤ/2)` (`σ₊ = (N, 0)`, `σ₋ = (N, 1)`, `f = (η, 0)`, `e = (1, 1)`, `m = (η, 1)`).

So the sum of all four signed-word classes is not `σ × σ` for one `σ`: it is
`σ₊ × σ₊ + σ₊ × σ₋ = (1 + f) + (e + m)` (`four_classes_split`). A single twisted object `σ` with
`σ × σ = 1 + e + m + f` would have dimension `2`: that is the `Rep(D₄)` line `m` of
`Bridges.MirrorFusion` (`tyKlein`), one dimension lower.

**2. The angle.** `twist_dim`: the dimension character is `1` on the four anyons and `√2` on `σ±`
(`d_σ² = d_1 + d_f = 2`), and the global dimension is `8 = 2 · 4`. `twist_rung`: `σ±` realise rung 2
(`σ × σ` is a sum of two invertibles), as Ising's `N` does (`Bridges.Ladder.rung_rings`). So
`cos² = 1/2 = 1/d_σ²` holds exactly for the twist defect and for the `1+1` Ising duality line, both
of dimension `√2`; not for the mirror's `Rep(D₄)` line (dimension 2, rung 4, `cos² = 1/4`), and not
for the `3+1` duality surface (`Bridges.SpinBoundary.surface_ratio`).

**3. Gauging.** Gauging the mirror (equivariantising this extension) gives `Ising ⊠ Ising‾` when
the defects' Frobenius–Schur indicator is `κ_σ = 1`, and `SU(2)₂ ⊠ SU(2)₂‾` when it is `−1`. This
is cited from Barkeshli–Bonderson–Cheng–Wang §XI.I.2, quoted in `Cited.TwistDefects.GaugedMirror`.
`Bridges.GaugedMirror` names the nine gauged anyons in the derivation's words and finds the
Lagrangians that survive. What is exact here: the extension's global dimension `8` is
`|ℤ/2| · dim(toric code)`.

**4. On the ladder.** The mirror is non-invertible at three levels, with three different objects:
in `1+1` the duality line of `TY(ℤ/2 × ℤ/2)` (dimension 2) and Ising's `N` (dimension `√2`); in
`2+1` the twist defects `σ±` of the toric code (dimension `√2`, this module); in `3+1` the
duality surface of the 1-form symmetry (`Bridges.OneFormSandwich`), whose square is a sum over
`H₂(M₃, ℤ/2)` and has no manifold-independent dimension.

**Prior work.** The twist defects, their fusion `σ × σ = 1 + f` and their dimension `√2` are
Bombin, "Topological order with a twist: Ising anyons from an abelian model", Phys. Rev. Lett.
105 (2010) 030403, arXiv:1004.1838 (`Cited.TwistDefects`). Barkeshli–Jian–Qi, "Genons, twist
defects, and projective non-Abelian braiding statistics", Phys. Rev. B 87 (2013) 045130,
arXiv:1208.4834, treat the same defects in the `ℤ/N` states (§III, with dimension `√N`).
The general theory of such extensions (`G`-crossed braided categories) is Barkeshli–Bonderson–
Cheng–Wang, "Symmetry fractionalization, defects, and gauging of topological phases", Phys. Rev. B
100 (2019) 115147, arXiv:1410.4540. Gapped domain walls in lattice models are
Kitaev–Kong, Commun. Math. Phys. 313 (2012) 351, arXiv:1104.5047. The table and the product
decomposition are known. The checks by `decide` are what this module adds.
-/
namespace ObeliskV6.Bridges.TwistDefects

open ObeliskV6.Fusion

/-! ## 1. The extension's fusion ring -/

def twistN (a b c : Nat) : Nat :=
  if a < 4 ∧ b < 4 then (if c = a ^^^ b then 1 else 0)
  else if a < 4 then (if c = (if a = 0 ∨ a = 3 then b else 9 - b) then 1 else 0)
  else if b < 4 then (if c = (if b = 0 ∨ b = 3 then a else 9 - a) then 1 else 0)
  else if a = b then (if c = 0 ∨ c = 3 then 1 else 0)
  else (if c = 1 ∨ c = 2 then 1 else 0)

def twistTable : Table where
  size := 6
  N := twistN
  dual a := a

def twistRing : FusionRing :=
  .ofChecks twistTable (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem twist_is_bombin : ObeliskV6.Cited.TwistDefects.TwistFusion twistRing.N := by
  unfold ObeliskV6.Cited.TwistDefects.TwistFusion
  decide

/-- Labels of `Ising ⊠ Vec(ℤ/2)`: the Ising label and the `ℤ/2` label. -/
def toProd : Nat → Nat × Nat
  | 0 => (0, 0)
  | 1 => (0, 1)
  | 2 => (1, 1)
  | 3 => (1, 0)
  | 4 => (2, 0)
  | _ => (2, 1)

theorem twist_is_ising_times_vec2 :
    ∀ a, a < 6 → ∀ b, b < 6 → ∀ c, c < 6 →
      twistRing.N a b c =
        ising.N (toProd a).1 (toProd b).1 (toProd c).1 * vec2.N (toProd a).2 (toProd b).2 (toProd c).2 := by
  decide

theorem four_classes_split :
    (twistRing.N 4 4 0 + twistRing.N 4 5 0 = 1) ∧ (twistRing.N 4 4 1 + twistRing.N 4 5 1 = 1) ∧
    (twistRing.N 4 4 2 + twistRing.N 4 5 2 = 1) ∧ (twistRing.N 4 4 3 + twistRing.N 4 5 3 = 1) ∧
    twistRing.N 4 4 1 = 0 ∧ twistRing.N 4 5 0 = 0 := by
  decide

/-! ## 2. The angle -/

/-- `σ±` have dimension `√2`; the anyons `1`. -/
def twistDim : Nat → Quad 2 0 := fun a => if a ≥ 4 then ⟨0, 1⟩ else ⟨1, 0⟩

theorem twist_dim : IsCharacter twistRing twistDim = true ∧ globalDim twistRing twistDim = ⟨8, 0⟩ := by
  decide

theorem twist_rung : Ladder.Rung twistRing 4 2 = true ∧ Ladder.Rung twistRing 5 2 = true ∧
    Ladder.Rung tyKlein 4 4 = true := by
  decide

end ObeliskV6.Bridges.TwistDefects
