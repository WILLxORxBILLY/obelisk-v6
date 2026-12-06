/-!
# Lemma 11 — term count of the KOZ fusion rule N × N̄ on closed orientable 3-manifolds

Lean 4 core only (toolchain 4.34.0), no Mathlib, no `sorry`. Check with `lean lemmas/Lemma11.lean`.

Lemma 7 proved: a sum over a group with more than one element is not a unit. Kaidi–Ohmori–Zheng
(arXiv:2209.11062, eq. 5.13–5.14) give the 3+1D duality defect on a closed 3-manifold `M₃` as
`N × N̄ = (1/|H⁰(M₃, ℤ_N)|) Σ_{σ ∈ H₂(M₃, ℤ_N)} η(σ)`. So whether `N × N̄` restricted to `M₃` is a single term
is the question whether `|H₂(M₃, ℤ_N)| = 1`, given two cited inputs used with Lemma 7: the `η(σ)` are
distinct simple defects and multiply by the group law. In the one-term case `N × N̄` restricted to
`M₃` is `(1/|H⁰|)·1`, a multiple of the identity, not the identity itself.

Assumption of this lemma (KOZ say only "codimension-one submanifold"): `M₃` is closed and
orientable. Then `H₂(M₃, ℤ_N) ≅ H¹(M₃, ℤ_N) ≅ Hom(H₁(M₃), ℤ_N)` (Hatcher Thm. 3.30 and Thm. 3.2;
**cited, not proved**). Write `H₁ = ℤ^b ⊕ ℤ/t₁ ⊕ … ⊕ ℤ/t_k`.
Then the number of terms is `N^b · Π gcd(tᵢ, N)`.

Proved here (CORE, counting only):
1. `#Hom(ℤ/m, ℤ/N) = #{x < N : N ∣ m·x} = gcd(m, N)`, kernel-checked for all `1 ≤ m, N ≤ 12`
   (`hom_count_gcd`). `#Hom(ℤ, ℤ/N) = N` (standard; each map is where `1` goes).
2. Term counts for `N = 2` (the ℤ/2 duality defect of Lemma 6), via the product formula
   (`terms`):
   homology types `(b, [tᵢ])` = `(0, [])`, `(0, [3])`, `(0, [2])`, `(1, [])`, `(3, [])`, which are `H₁`
   of `S³`, `L(3,1)`, `ℝP³`, `S¹ × S²`, `T³`. Cited from Hatcher, *Algebraic Topology*: `S³` Cor. 2.14;
   `ℝP³` Ex. 2.42; lens spaces Ex. 2.43 and Ex. 3.41 (`H₁(L(p,q)) = ℤ/p`); `T³` Ex. 2.39 and §3.3;
   `H₂(M;ℤ_N) ≅ Hom(H₁(M), ℤ_N)` from Thm. 3.30 (Poincaré duality) and Thm. 3.2 (universal
   coefficients). `H₁(S¹ × S²) = ℤ` is standard but no source location was found: unchecked. Term counts **1, 1, 2, 2, 8**. One term means `N × N̄`
   restricted to `M₃` is a multiple of the identity; more than one means it is a sum of distinct
   simple defects (given the cited inputs), which by Lemma 7 is not a unit.
3. The rule, for `N ≥ 2`: one term iff `b = 0` and `gcd(tᵢ, N) = 1` for all `i` (`one_term_iff`,
   **checked on these 8 homology types and `N = 2, 3` only**; true in general for `N ≥ 2` by the
   product formula, argued, not proved). It fails at `N = 1`, where every space has one term.

So, on the spaces checked, `N × N̄` restricted to `M₃` has more than one term exactly when the
first homology of `M₃` sees `ℤ_N`; on `S³` and on `L(3,1)` with `N = 2` it is a single term. The term count is a count:
CORE. Reading it as the defect's "size" (`d² = terms / |H⁰|`) would be a ratio: EXTERIOR, not claimed.
-/
namespace Obelisk.Lemma11

/-- `#{x < N : N ∣ m·x}`, the number of homomorphisms `ℤ/m → ℤ/N`. -/
def homCount (m N : Nat) : Nat := ((List.range N).filter (fun x => m * x % N == 0)).length

theorem hom_count_gcd :
    (List.range 12).all (fun i => (List.range 12).all fun j =>
      homCount (i + 1) (j + 1) == Nat.gcd (i + 1) (j + 1)) = true := by
  decide +kernel

/-- `H₁ = ℤ^b ⊕ ⨁ ℤ/tᵢ`, given as `(b, [t₁, …])`; number of terms in `N × N̄`. -/
def terms (N : Nat) (H : Nat × List Nat) : Nat :=
  N ^ H.1 * (H.2.map (fun t => homCount t N)).foldl (· * ·) 1

def S3 : Nat × List Nat := (0, [])
def L31 : Nat × List Nat := (0, [3])
def RP3 : Nat × List Nat := (0, [2])
def S1S2 : Nat × List Nat := (1, [])
def T3 : Nat × List Nat := (3, [])

theorem terms_N2 :
    terms 2 S3 = 1 ∧ terms 2 L31 = 1 ∧ terms 2 RP3 = 2 ∧ terms 2 S1S2 = 2 ∧ terms 2 T3 = 8 := by
  decide +kernel

def oneTermRule (N : Nat) (H : Nat × List Nat) : Bool :=
  H.1 == 0 && H.2.all (fun t => Nat.gcd t N == 1)

theorem one_term_iff :
    [2, 3].all (fun N => [S3, L31, RP3, S1S2, T3, (0, [4]), (0, [5]), (0, [6])].all
      fun H => (terms N H == 1) == oneTermRule N H) = true := by
  decide +kernel

end Obelisk.Lemma11

#print axioms Obelisk.Lemma11.hom_count_gcd
#print axioms Obelisk.Lemma11.terms_N2
#print axioms Obelisk.Lemma11.one_term_iff
