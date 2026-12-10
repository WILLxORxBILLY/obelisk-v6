/-!
# Cited — Zhang, Sierra, Molina-Vilaplana, *Entropic order parameters and topological holography*,
# JHEP06(2026)083 (arXiv:2512.24225)

Lean core only. The layer `Cited` holds facts taken from papers, as Lean statements (rules in
`ObeliskV6/Cited/ENO.lean`): a cited fact is a `def … : Prop`, never an `axiom`; a theorem that
uses it takes it as a hypothesis.

The quotations below were read from the journal text (JHEP06(2026)083, 28 pages; local extraction
`obelisk-v5/.arkenos/research/zhang-sierra-molina/paper.txt`) on 2026-12-09.

## The quotations

**§2, eq. (2.6)–(2.7)** (definitions). "for any subalgebra N of M, a conditional expectation is a
positive linear map E : M → N satisfying the conditions E(𝕀) = 𝕀, E(n₁ m n₂) = n₁ E(m) n₂,
∀ m ∈ M and n₁, n₂ ∈ N." "If the conditional expectation preserves the trace, i.e.
Tr(E(m)) = Tr(m) ∀ m ∈ M, it is readily proved that [3, 5] S(φ | φ ∘ E) = S(φ ∘ E) − S(φ)."

**§2, after eq. (2.10).** "the relative entropies S(v_k | v_k ∘ E) serve as the entropic order
parameter signalling spontaneous symmetry breaking." "The second simplest case is when E is
trace-preserving, for which it is clear that C_{k,0} = N⁻¹ (N is the number of vacua); from (2.7)
it follows that S(v_k | v_k ∘ E) = log N, which is the same for each vacuum. This is the case of an
invertible symmetry".

**§4, eqs. (4.2)–(4.4).** "The conditional expectation acts as E : v_x ↦ |𝕊_{1x}|² · I_1 =
d_x² / dim(M) · I_1, (4.2) where d_x is the quantum dimension of the simple object x, and
dim(M) = Σ_x d_x² is the total quantum dimension of M." "the result is
S(v_x | v_x ∘ E) = log (dim(M) / d_x²), (4.4) which in general depends on the vacuum v_x, since
the quantum dimensions associated with different vacua can differ."

**§4.1, eq. (4.9)** (Rep(S₃) completely broken). "S_τ(v_{1+} | v_{1+} ∘ E_τ) =
S_τ(v_{1−} | v_{1−} ∘ E_τ) = log 6, S_τ(v_2 | v_2 ∘ E_τ) = log 3/2."

**§4.2, eq. (4.18)** (Ising). "S_I(v_1 | v_1 ∘ E_I) = S_I(v_η | v_η ∘ E_I) = log 4,
S_I(v_N | v_N ∘ E_I) = log 2." "With d_1 = d_η = 1, d_N = √2 and dim(Ising) = 4, it is evident
that this result agrees with the general formula (4.4)."

## What the Lean statement does not capture

Lean has no algebra of operators, no state, no conditional expectation and no logarithm in this
layer. `Eq_4_4` is the counting content of eq. (4.4): it names the *exponential* of the entropic
order parameter, `e a = exp S(v_a | v_a ∘ E)`, for the labels `a = 0, …, size − 1` of a fusion ring
(as in `ObeliskV6.Fusion.Rings`), and states that it is `dim(M) / d_a²`, with
`dim(M) = Σ_a d_a²` and `d_a²` a natural number (true for the rings used here: Ising, `d² ∈ {1, 2}`;
Rep(S₃), `d² ∈ {1, 4}`; any pointed ring, `d² = 1`). The step from the regular module category to
the formula is the citation. The logarithm is taken in
`ObeliskV6/Analysis/Information/EntropicOrder.lean`.
-/
namespace ObeliskV6.Cited.ZSMV

/-- **JHEP06(2026)083, eq. (4.4)**, counting form: on the labels `a < size`, `e a` (the
exponential of the entropic order parameter of the vacuum labelled `a`) is `dim(M) / d_a²`. -/
def Eq_4_4 (size : Nat) (dsq : Nat → Nat) (e : Nat → Rat) : Prop :=
  ∀ a, a < size → e a = ((((List.range size).map dsq).sum : Nat) : Rat) / ((dsq a : Nat) : Rat)

end ObeliskV6.Cited.ZSMV
