import ObeliskV6.Bridges.TwistDefects

/-!
# Join: the twist defects map onto the Ising duality line

Lean core only. Joins `Bridges.TwistDefects` (the six labels `1, e, m, f, σ₊, σ₋` of the mirror's
extension of the toric code) to `Fusion.Rings.ising` and `Fusion.Ising` (the `1+1` Ising ring
`1, η, N`, whose `N` is the Kramers–Wannier duality line).

**The map.** Forget the `ℤ/2` label of `Ising ⊠ Vec(ℤ/2)` (`Bridges.TwistDefects.toProd`):
`1, e ↦ 1`, `f, m ↦ η`, `σ₊, σ₋ ↦ N`. `onto_ising`: it is a homomorphism of fusion rings: for every
pair of labels `a, b` and every Ising label `k`, the outcomes of `a × b` lying over `k` number
`N^k_{p(a) p(b)}`. `onto_fusion_ising`: in the encoding of `Fusion.Ising`, `p(σ±)` is the duality
line `N`, and `p(f)` is `η`, with `N ⊗ N = 1 + η` the image of `σ± × σ± = 1 + f`.
`dim_preserved`: the dimension character of the twisted ring is the Ising character composed with
`p`: `d_σ = d_N = √2`, `d_f = d_η = 1`.

What the homomorphism carries is the dimension `d_σ = √2`. The number `cos² = 1/2` (a rank-one
form against the identity on two states) is a separate, elementary number that equals `1/d_σ²`.
**The relation is a pattern of the `ℤ/N` family, not special to `N = 2`.** The `e ↔ m` twist defect
of the `ℤ/N` toric code has `d_σ² = N` (Barkeshli–Jian–Qi §III, below). A rank-one form against the
identity on `N` states has `cos² = 1/N`. So `d_σ² = 1/cos²` holds for every `N`. The shared source
is the size of the space the defect acts on (in Tambara–Yamagami form, `d² = |A|`), not anything
particular to two states.

**Prior work.** The defect data are Bombin, Phys. Rev. Lett. 105 (2010) 030403, arXiv:1004.1838.
That the toric code with twists has the fusion rules and dimensions of Ising is stated there.
The `ℤ/N` defects with `d = √N` are Barkeshli–Jian–Qi, Phys. Rev. B 87 (2013) 045130,
arXiv:1208.4834, §III. The extensions in general are Barkeshli–Bonderson–Cheng–Wang, Phys. Rev. B
100 (2019) 115147, arXiv:1410.4540. Forgetting the `ℤ/2` label is a routine map once the
extension's ring is known. No source was found that links the defect's dimension to the angle
`cos²`, and by the paragraph above that link belongs to the whole family.

Not cited, and not used here: that gauging the mirror gives `Ising × Ising‾` (see
`Cited.TwistDefects`; Teo–Hughes–Fradkin arXiv:1503.06812 state in their abstract that they
"explicitly demonstrate the gauging of the Z_2-symmetric toric code", without the identification).
-/
namespace ObeliskV6.Bridges.TwistIsing

open ObeliskV6.Fusion
open ObeliskV6.Bridges.TwistDefects

/-- Forget the `ℤ/2` label. -/
def p (a : Nat) : Nat := (toProd a).1

/-- `Σ_{c < 6, p(c) = k} N^c_{ab}`. -/
def overK (a b k : Nat) : Nat :=
  ((List.range 6).filter (fun c => p c == k)).foldl (fun s c => s + twistRing.N a b c) 0

theorem onto_ising :
    ∀ a, a < 6 → ∀ b, b < 6 → ∀ k, k < 3 → overK a b k = ising.N (p a) (p b) k := by
  decide

theorem onto_fusion_ising :
    p 4 = isingLabel .N ∧ p 5 = isingLabel .N ∧ p 3 = isingLabel .eta ∧ p 0 = isingLabel .one ∧
    ObeliskV6.Fusion.Ising.fus .N .N .one = 1 ∧ ObeliskV6.Fusion.Ising.fus .N .N .eta = 1 := by
  decide

theorem dim_preserved :
    ∀ a, a < 6 → twistDim a = isingDim (p a) := by
  decide

end ObeliskV6.Bridges.TwistIsing
