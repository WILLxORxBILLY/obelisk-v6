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

So `cos² = 1/2 = 1/d_σ²` is carried to the Ising duality line by a ring homomorphism, not by a
coincidence of numbers: the derivation's rank-one angle against the identity is the dimension of
the twist defect, and the twist defect's image under forgetting the `ℤ/2` charge is Kramers–Wannier's
line.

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
