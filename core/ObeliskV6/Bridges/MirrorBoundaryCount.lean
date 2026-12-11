import ObeliskV6.Bridges.MirrorGappedBoundaries
import ObeliskV6.Bridges.SwapGappedBoundaries

/-!
# The minimal gapped boundaries of the mirror theory: fourteen

Lean core only. Counts the boundary conditions `(H, ψ)` of the `D₈` theory with
`π̃ = pt/2` (`MirrorTwoCategory.pt`): a subgroup `H ≤ D₈` and a 3-cochain `ψ` on `H` with
`dψ = π̃|_H`, up to the equivalence of Décoppet–Yu Lemma 3.4.3 (conjugation by `g ∈ D₈`, twisted by
the 3-cochain `Ω_g` of conjugation, and change of `ψ` by a coboundary). Cochains take values in
`ℚ/ℤ ⊂ k×`, written as rationals modulo integers.

**Proved.**
* `reps_trivialise`: 23 explicit trivialisations `psiQ p` on the eight anomaly-free subgroups
  (`MirrorGappedBoundaries.freeMasks`): one on `{e}`, two on each of the five lines, four on
  `C₄ = ⟨X·m⟩`, eight on the mirror Klein group `⟨XZ, m⟩`. Each is `β/2` (`MirrorGappedBoundaries.beta`)
  plus a combination of the cocycles `η` (`eta8`).
* `complete`: every rational trivialisation `ψ` of `π̃` on an anomaly-free subgroup is cohomologous
  modulo integers to one of the 23. This is `H³(H; ℚ/ℤ)` computed on the nose for `ℤ/2`, `ℤ/4` and
  `ℤ/2 × ℤ/2`: for every triple `e`, `e − s(∂e)` is an integral sum of `∂₄`-boundaries and of the
  loops `σ_h = Σ_k [h | h^k | h]` (`eqCert`, checked by `certOK`), and `o·σ_h` is an integral
  `∂₄`-boundary (`torsCert`), so a cocycle with integral loop sums is a coboundary.
* `glued`: nine of the 23 are equivalent to another one (`glue`, with explicit `g` and 2-cochain).
* `separated`: the fourteen in `classReps` are pairwise inequivalent. Witness: the loop sum
  `Σ_k χ(h, h^k, h)`, which every coboundary annihilates (`ev_loop_cob`), is not an integer.
* `omega_relation`: `Om8` satisfies `dΩ_g = π − Ad*_g π` mod 1 for every `g`.
* `by_class`: over the six conjugacy classes of anomaly-free subgroups
  (`SwapGappedBoundaries.six_classes`, representatives `1, 3, 9, 17, 105, 153`), the 23
  trivialisations fall `1, 4, 2, 4, 4, 8` and the fourteen boundaries `1, 1, 2, 2, 2, 6`.
* `boundary_count`: under the cited classification (`MinimalBoundaryClassification`), the minimal
  gapped boundaries form a set of exactly **14**. By subgroup class: `{e}` 1; `⟨X⟩ ~ ⟨Z⟩` 1 (the two
  choices of `ψ` are exchanged by conjugation by `X`, through `Ω_X`); `⟨XZ⟩` 2; `⟨m⟩ ~ ⟨XZ·m⟩` 2;
  `C₄` 2 (of four, paired by the mirror); `⟨XZ, m⟩` 6 (of eight). `K` and `D₈` carry none
  (`MirrorGappedBoundaries.K_obstructed`, `D8_obstructed`).

**Cited** (`MinimalBoundaryClassification`, a hypothesis, never an axiom). Décoppet–Yu, "Fiber
2-Functors and Tambara-Yamagami Fusion 2-Categories", arXiv:2306.08117v2, read 2026-12-11.
Lemma 3.1.4: "Let A be a connected rigid algebra in 2Vect^π_G. Then, the finite semisimple
2-category Mod_{2Vect^π_G}(A) is of the form ⊞_{i=1}^n 2Vect if and only if A is equivalent to an
algebra of the form Vect^ψ_H for some subgroup H ⊆ G and ψ ∈ C³_gp(H; k×) such that dψ = π|_H."
Lemma 3.4.3: "The connected rigid algebras Vect^{ψ1}_{H1} and Vect^{ψ2}_{H2} in 2Vect^π_G are Morita
equivalent, that is, have equivalent module 2-categories of modules, if and only if there exists
g ∈ G such that Ad_g(H1) = H2 and (Ad*_g ψ2)/(ψ1 · Ω_g|_{H1}) is a 3-coboundary for H1, where
Ω_g(g1, g2, g3) := π(Ad_g(g1), Ad_g(g2), g, g3) π(g, g1, g2, g3) / (π(Ad_g(g1), Ad_g(g2), Ad_g(g3), g)
π(Ad_g(g1), g, g2, g3))". Proof of Lemma 3.4.3: "The key point being the relation
dΩ_g = π/Ad*_g π." Décoppet–Yu, "Gauging noninvertible defects", arXiv:2211.08436v2, §2.3: "The
tensor unit of the boundary can be identified with a separable algebra A in C, and we denote it as
Mod_C(A)". Example 3.1.7 of 2306.08117: `Z(2Vect^π_G)` is the Drinfeld centre, the `D₈` theory here.

**Scope of the citation.** "Minimal" means: the boundary's 2-category of modules is a sum of copies of
`2Vect`, i.e. no `2+1`d topological order is stacked on it (Lemma 3.1.4). Boundaries with a stacked
`2+1`d theory exist on any `3+1`d theory and are not counted. Cochains are taken in `ℚ/ℤ`, the
roots of unity in `k×`, which carry all of `H*(H; k×)` for finite `H`. Lean has no 2-categories:
`MinimalBoundaryClassification Bd` says that `Bd` (the set of minimal boundaries up to equivalence) is
the quotient of the trivialising pairs by `PairEquiv`, which is the content of the two lemmas.

**Checked against the source.** `Om8` is `Ω_g` verbatim, in units of `1/8`; with this repository's
coboundary `d4` it satisfies the relation `dΩ_g = π − Ad*_g π` of the source mod 1, for every
`g ∈ D₈` (`omega_relation`).

**Reading against `MirrorGappedBoundaries` and `SwapGappedBoundaries`.** The eight anomaly-free
subgroups form six conjugacy classes (`SwapGappedBoundaries.six_classes`); the choice of `ψ` on each
turns six supports into fourteen boundaries. The `H³`-torsor of choices is what this module adds:
`{e}` 1 of 1, each line class 2 choices (`⟨X⟩` keeps 1), `C₄` 4 (keeps 2), `⟨XZ, m⟩` 8 (keeps 6).
-/
namespace ObeliskV6.Bridges.MirrorBoundaryCount

open ObeliskV6.Bridges.MirrorExtension
open ObeliskV6.Bridges.MirrorTwoCategory (pt conj)
open ObeliskV6.Bridges.MirrorGappedBoundaries (L memM conjM freeMasks subMasks beta cob4Q)

abbrev T3 := D × D × D
abbrev T4 := D × D × D × D

/-- The element with bit index `n` (`4t + 2k₁ + k₂`). -/
def el (n : Nat) : D := ((n.testBit 1, n.testBit 0), n.testBit 2)
/-- Triple with code `64a + 8b + c`. -/
def el3 (n : Nat) : T3 := (el (n / 64), el (n / 8 % 8), el (n % 8))
/-- Quadruple with code `512a + 64b + 8c + d`. -/
def el4 (n : Nat) : T4 := (el (n / 512), el (n / 64 % 8), el (n / 8 % 8), el (n % 8))

/-! ## Cochains, trivialisations and the equivalence -/

/-- Rational 2-cochain coboundary. -/
def cob3Q (f : D → D → Rat) (a b c : D) : Rat := f b c - f (mul a b) c + f a (mul b c) - f a b

/-- `ψ` trivialises `π̃ = pt/2` on `L m` modulo integers. -/
def Trivialises (m : Nat) (ψ : D → D → D → Rat) : Prop :=
  ∀ a ∈ L m, ∀ b ∈ L m, ∀ c ∈ L m, ∀ d ∈ L m, ∃ n : Int,
    (pt a b c d : Rat) / 2 - cob4Q ψ a b c d = n

/-- `χ` is a coboundary on `L m` modulo integers. -/
def CohomOn (m : Nat) (χ : D → D → D → Rat) : Prop :=
  ∃ f : D → D → Rat, ∀ a ∈ L m, ∀ b ∈ L m, ∀ c ∈ L m, ∃ n : Int, χ a b c - cob3Q f a b c = n

/-- Décoppet–Yu's `Ω_g`, in units of `1/8`. -/
def Om8 (g a b c : D) : Int :=
  4 * (pt (conj g a) (conj g b) g c + pt g a b c - pt (conj g a) (conj g b) (conj g c) g
    - pt (conj g a) g b c)

def Omega (g a b c : D) : Rat := (Om8 g a b c : Rat) / 8

/-- Décoppet–Yu Lemma 3.4.3: `(L m₁, ψ₁) ~ (L m₂, ψ₂)`. -/
def PairEquiv (m₁ : Nat) (ψ₁ : D → D → D → Rat) (m₂ : Nat) (ψ₂ : D → D → D → Rat) : Prop :=
  ∃ g : D, conjM g m₁ = m₂ ∧
    CohomOn m₁ (fun a b c => ψ₂ (conj g a) (conj g b) (conj g c) - ψ₁ a b c - Omega g a b c)

/-- **Cited** (Décoppet–Yu, arXiv:2306.08117, Lemmas 3.1.4 and 3.4.3, with arXiv:2211.08436 §2.3
for boundaries as module 2-categories). The minimal gapped boundaries `Bd` of the `D₈` theory are
the trivialising pairs modulo `PairEquiv`. -/
def MinimalBoundaryClassification (Bd : Type) : Prop :=
  ∃ ofPair : Nat → (D → D → D → Rat) → Bd,
    (∀ b : Bd, ∃ m ψ, m ∈ subMasks ∧ Trivialises m ψ ∧ ofPair m ψ = b) ∧
    (∀ m₁ ψ₁ m₂ ψ₂, m₁ ∈ subMasks → m₂ ∈ subMasks → Trivialises m₁ ψ₁ → Trivialises m₂ ψ₂ →
      (ofPair m₁ ψ₁ = ofPair m₂ ψ₂ ↔ PairEquiv m₁ ψ₁ m₂ ψ₂))

/-! ## The 23 trivialisations -/

/-- The loop generators `h` of `H³` on each subgroup. -/
def hsOf : Nat → List D
  | 3 => [el 1] | 5 => [el 2] | 9 => [el 3] | 17 => [el 4] | 129 => [el 7]
  | 105 => [el 5] | 153 => [el 3, el 4, el 7] | _ => []

/-- `{h^k}`. -/
def pw (h : D) : List D :=
  if h = one then [one] else if mul h h = one then [one, h]
  else [one, h, mul h h, mul (mul h h) h]

/-- Logarithm on `C₄ = ⟨el 5⟩`. -/
def lg4 (y : D) : Int :=
  if y = one then 0 else if y = el 5 then 1 else if y = mul (el 5) (el 5) then 2 else 3

def bi (b : Bool) : Int := if b then 1 else 0

/-- Coordinates on `⟨XZ, m⟩` with basis `el 3 = XZ`, `el 4 = m`. -/
def k1 (y : D) : Int := bi (y == el 3 || y == el 7)
def k2 (y : D) : Int := bi (y == el 4 || y == el 7)

/-- The cocycles `η_j`, in units of `1/8`, dual to the loops of `hsOf`. -/
def eta8 (m j : Nat) (a b c : D) : Int :=
  match m with
  | 105 => 2 * lg4 a * ((lg4 b + lg4 c) / 4)
  | 153 =>
    match j with
    | 0 => 4 * (k1 a * k1 b * k1 c + k1 a * k2 b * k2 c)
    | 1 => 4 * (k2 a * k2 b * k2 c + k1 a * k2 b * k2 c)
    | _ => 4 * (k1 a * k2 b * k2 c)
  | _ =>
    match hsOf m with
    | [h] => if a = h ∧ b = h ∧ c = h then 4 else 0
    | _ => 0

def comb (m : Nat) : List Nat → Nat → D → D → D → Int
  | [], _, _, _, _ => 0
  | k :: ks, j, a, b, c => (k : Int) * eta8 m j a b c + comb m ks (j + 1) a b c

/-- A trivialisation, in units of `1/8`. -/
def psi8 (p : Nat × List Nat) (a b c : D) : Int := 4 * beta p.1 a b c + comb p.1 p.2 0 a b c

def psiQ (p : Nat × List Nat) (a b c : D) : Rat := (psi8 p a b c : Rat) / 8

/-- Common denominator of the section `s` on each anomaly-free subgroup. -/
def den : Nat → Int
  | 1 => 1
  | 3 => 1
  | 5 => 1
  | 9 => 1
  | 17 => 1
  | 105 => 1
  | 129 => 1
  | 153 => 2
  | _ => 1

/-- The section `s` of `∂₃` (times `den`), on pairs: `(pair, 3-chain)`. -/
def sCert : Nat → List (Nat × List (Int × Nat))
  | 1 => []
  | 3 => [(1, [(1, 1)]),
      (8, [(-1, 64)])]
  | 5 => [(2, [(1, 2)]),
      (16, [(-1, 128)])]
  | 9 => [(3, [(1, 3)]),
      (24, [(-1, 192)])]
  | 17 => [(4, [(1, 4)]),
      (32, [(-1, 256)])]
  | 105 => [(3, [(1, 3)]),
      (5, [(1, 5)]),
      (6, [(1, 6)]),
      (24, [(-1, 192)]),
      (30, [(1, 5), (1, 221)]),
      (40, [(-1, 320)]),
      (43, [(1, 365)]),
      (46, [(-1, 237), (1, 349), (1, 365)]),
      (48, [(-1, 232), (-1, 320)]),
      (51, [(1, 5), (1, 221), (-1, 235), (1, 365)]),
      (53, [(-1, 237)]),
      (54, [(-1, 192), (-1, 237), (-1, 238), (1, 349), (1, 365)])]
  | 129 => [(7, [(1, 7)]),
      (56, [(-1, 448)])]
  | 153 => [(3, [(2, 3)]),
      (4, [(2, 4)]),
      (7, [(2, 7)]),
      (24, [(-2, 192)]),
      (31, [(2, 4), (2, 220)]),
      (32, [(-2, 256)]),
      (35, [(-1, 4), (-1, 220), (1, 227), (-1, 256), (-1, 283)]),
      (39, [(-1, 4), (-2, 192), (-1, 220), (1, 227), (-2, 228), (-1, 256), (-1, 283), (2, 284)]),
      (56, [(-2, 224), (-2, 256)]),
      (59, [(1, 4), (1, 220), (-1, 227), (-1, 256), (-1, 283)]),
      (60, [(-2, 192), (-2, 228)]),
      (63, [(-1, 4), (-2, 192), (-1, 220), (1, 227), (-2, 228), (-2, 231), (-1, 256), (-1, 283), (2, 284)])]
  | _ => []

def eqC1 : List (Nat × List (Int × Nat) × List (Int × Nat)) := [(0, [(1, 0)], [])]

def eqC3 : List (Nat × List (Int × Nat) × List (Int × Nat)) := [(0, [(1, 0)], []),
    (1, [], []),
    (8, [(1, 8)], []),
    (9, [(1, 0), (1, 9)], []),
    (64, [], []),
    (65, [(-1, 513)], []),
    (72, [(1, 0), (1, 576)], []),
    (73, [(1, 513)], [(1, 1)])]

def eqC5 : List (Nat × List (Int × Nat) × List (Int × Nat)) := [(0, [(1, 0)], []),
    (2, [], []),
    (16, [(1, 16)], []),
    (18, [(1, 0), (1, 18)], []),
    (128, [], []),
    (130, [(-1, 1026)], []),
    (144, [(1, 0), (1, 1152)], []),
    (146, [(1, 1026)], [(1, 2)])]

def eqC9 : List (Nat × List (Int × Nat) × List (Int × Nat)) := [(0, [(1, 0)], []),
    (3, [], []),
    (24, [(1, 24)], []),
    (27, [(1, 0), (1, 27)], []),
    (192, [], []),
    (195, [(-1, 1539)], []),
    (216, [(1, 0), (1, 1728)], []),
    (219, [(1, 1539)], [(1, 3)])]

def eqC17 : List (Nat × List (Int × Nat) × List (Int × Nat)) := [(0, [(1, 0)], []),
    (4, [], []),
    (32, [(1, 32)], []),
    (36, [(1, 0), (1, 36)], []),
    (256, [], []),
    (260, [(-1, 2052)], []),
    (288, [(1, 0), (1, 2304)], []),
    (292, [(1, 2052)], [(1, 4)])]

def eqC105 : List (Nat × List (Int × Nat) × List (Int × Nat)) := [(0, [(1, 0)], []),
    (3, [], []),
    (5, [], []),
    (6, [], []),
    (24, [(1, 24)], []),
    (27, [(1, 0), (1, 27)], []),
    (29, [(1, 29)], []),
    (30, [(1, 30)], []),
    (40, [(1, 40)], []),
    (43, [(1, 43)], []),
    (45, [(1, 45)], []),
    (46, [(1, 0), (1, 46)], []),
    (48, [(1, 48)], []),
    (51, [(1, 51)], []),
    (53, [(1, 0), (1, 53)], []),
    (54, [(1, 54)], []),
    (192, [], []),
    (195, [(-1, 1539)], []),
    (197, [(-1, 1541)], []),
    (198, [(-1, 1542)], []),
    (216, [(1, 0), (1, 1728)], []),
    (219, [(-1, 45), (-1, 1773), (-1, 1856), (1, 1885), (1, 1901), (-1, 1902), (1, 2565), (1, 2752), (-1, 2781), (-1, 2797), (1, 2798), (-1, 2909), (-1, 2910), (-2, 2925)], [(2, 5)]),
    (221, [], []),
    (222, [(-1, 29), (-1, 45), (-1, 1541), (-1, 1757), (-1, 1773), (-1, 1856), (1, 1885), (1, 1901), (-1, 1902), (1, 2565), (1, 2752), (-1, 2781), (-1, 2797), (1, 2798), (-1, 2909), (-1, 2910), (-2, 2925)], [(2, 5)]),
    (232, [], []),
    (235, [], []),
    (237, [], []),
    (238, [], []),
    (240, [(1, 40), (1, 1768)], []),
    (243, [(-1, 29), (1, 43), (-1, 45), (-1, 1541), (-1, 1757), (1, 1771), (-1, 1773), (-1, 1856), (1, 1885), (1, 1901), (-1, 1902), (1, 2565), (1, 2752), (-1, 2781), (-1, 2797), (1, 2798), (-1, 2909), (-1, 2910), (-2, 2925)], [(2, 5)]),
    (245, [(-1, 1856), (1, 1885), (1, 1901), (-1, 1902), (1, 2565), (1, 2752), (-1, 2781), (-1, 2797), (1, 2798), (-1, 2909), (-1, 2910), (-2, 2925)], [(2, 5)]),
    (246, [(2, 0), (1, 46), (1, 1728), (1, 1774)], []),
    (320, [], []),
    (323, [(-1, 2563)], []),
    (325, [(-1, 2565)], []),
    (326, [(-1, 2566)], []),
    (344, [(-1, 1856), (1, 2752)], []),
    (347, [(2, 0), (1, 27), (2, 45), (1, 1539), (1, 1728), (1, 1755), (2, 1773), (2, 1856), (-2, 1885), (-1, 1901), (2, 1902), (-1, 2565), (-2, 2752), (2, 2781), (1, 2797), (-2, 2798), (2, 2909), (2, 2910), (4, 2925)], [(-3, 5)]),
    (349, [], []),
    (350, [(2, 0), (1, 27), (2, 45), (1, 1539), (1, 1728), (1, 1755), (2, 1773), (3, 1856), (-2, 1885), (-2, 1901), (3, 1902), (-3, 2565), (-3, 2752), (2, 2781), (2, 2797), (-3, 2798), (3, 2909), (3, 2910), (6, 2925)], [(-5, 5)]),
    (360, [(1, 2880)], []),
    (363, [(-1, 2925)], []),
    (365, [], []),
    (366, [(2, 0), (1, 27), (2, 45), (1, 1539), (1, 1728), (1, 1755), (2, 1773), (2, 1856), (-2, 1885), (-2, 1901), (2, 1902), (-1, 2565), (-2, 2752), (2, 2781), (2, 2797), (-2, 2798), (1, 2909), (2, 2910), (3, 2925)], [(-3, 5)]),
    (368, [(1, 0), (1, 1728), (-1, 1896), (1, 2792), (1, 2880)], []),
    (371, [(2, 0), (1, 27), (1, 45), (1, 1539), (1, 1728), (1, 1755), (1, 1773), (2, 1856), (-1, 1885), (-1, 1899), (-1, 1901), (2, 1902), (-2, 2565), (-2, 2752), (1, 2781), (1, 2795), (1, 2797), (-2, 2798), (2, 2909), (2, 2910), (3, 2925)], [(-3, 5)]),
    (373, [(2, 0), (1, 27), (2, 45), (1, 1539), (1, 1728), (1, 1755), (2, 1773), (2, 1856), (-2, 1885), (-2, 1901), (2, 1902), (-1, 2565), (-2, 2752), (2, 2781), (2, 2797), (-2, 2798), (2, 2909), (2, 2910), (4, 2925)], [(-3, 5)]),
    (374, [(-2, 0), (-1, 27), (-1, 29), (-3, 45), (-1, 1539), (-1, 1541), (-1, 1728), (-1, 1755), (-1, 1757), (-3, 1773), (-4, 1856), (3, 1885), (3, 1901), (-4, 1902), (4, 2565), (4, 2752), (-3, 2781), (-3, 2797), (4, 2798), (-4, 2909), (-3, 2910), (-7, 2925)], [(7, 5)]),
    (384, [(-1, 1856)], []),
    (387, [(-1, 1859), (-1, 2563)], []),
    (389, [(-1, 1861), (-1, 2565)], []),
    (390, [(-1, 1862), (-1, 2566)], []),
    (408, [(1, 40), (1, 1768), (-1, 1856), (-1, 1880), (1, 2752)], []),
    (411, [(2, 0), (1, 27), (-1, 29), (1, 43), (1, 45), (1, 1539), (-1, 1541), (1, 1728), (1, 1755), (-1, 1757), (1, 1771), (1, 1773), (1, 1856), (-1, 1883), (-1, 1885), (1, 1902), (-1, 2752), (1, 2781), (-1, 2798), (1, 2909), (1, 2910), (2, 2925)], [(-1, 5)]),
    (413, [(-1, 1856), (1, 1901), (-1, 1902), (1, 2565), (1, 2752), (-1, 2781), (-1, 2797), (1, 2798), (-1, 2909), (-1, 2910), (-2, 2925)], [(2, 5)]),
    (414, [(4, 0), (1, 27), (2, 45), (1, 46), (1, 1539), (2, 1728), (1, 1755), (2, 1773), (1, 1774), (3, 1856), (-2, 1885), (-1, 1886), (-2, 1901), (3, 1902), (-3, 2565), (-3, 2752), (2, 2781), (2, 2797), (-3, 2798), (3, 2909), (3, 2910), (6, 2925)], [(-5, 5)]),
    (424, [(1, 0), (1, 1728), (-1, 1896), (1, 2880)], []),
    (427, [(-1, 45), (-1, 1773), (-1, 1856), (1, 1885), (-1, 1899), (1, 1901), (-1, 1902), (1, 2565), (1, 2752), (-1, 2781), (-1, 2797), (1, 2798), (-1, 2909), (-1, 2910), (-3, 2925)], [(2, 5)]),
    (429, [(-1, 1901)], []),
    (430, [(2, 0), (1, 27), (-1, 29), (1, 45), (1, 1539), (-1, 1541), (1, 1728), (1, 1755), (-1, 1757), (1, 1773), (1, 1856), (-1, 1885), (-1, 1901), (-1, 2752), (1, 2781), (1, 2797), (-1, 2798), (1, 2910), (1, 2925)], [(-1, 5)]),
    (432, [(1, 0), (1, 1728), (-1, 1896), (-1, 1904), (1, 2792), (1, 2880)], []),
    (435, [(2, 0), (1, 27), (1, 45), (1, 1728), (1, 1755), (1, 1773), (2, 1856), (-1, 1885), (-1, 1899), (-1, 1901), (2, 1902), (-1, 1907), (-2, 2565), (-2, 2752), (1, 2781), (1, 2795), (1, 2797), (-2, 2798), (2, 2909), (2, 2910), (3, 2925)], [(-3, 5)]),
    (437, [(2, 0), (1, 27), (2, 45), (1, 1539), (-1, 1541), (1, 1728), (1, 1755), (2, 1773), (2, 1856), (-2, 1885), (-2, 1901), (2, 1902), (-1, 1909), (-1, 2565), (-2, 2752), (2, 2781), (2, 2797), (-2, 2798), (2, 2909), (2, 2910), (4, 2925)], [(-3, 5)]),
    (438, [(-2, 0), (-1, 27), (-1, 29), (-3, 45), (-1, 1539), (-1, 1541), (-1, 1542), (-1, 1728), (-1, 1755), (-1, 1757), (-3, 1773), (-4, 1856), (3, 1885), (3, 1901), (-4, 1902), (-1, 1910), (4, 2565), (4, 2752), (-3, 2781), (-3, 2797), (4, 2798), (-4, 2909), (-3, 2910), (-7, 2925)], [(7, 5)])]

def eqC129 : List (Nat × List (Int × Nat) × List (Int × Nat)) := [(0, [(1, 0)], []),
    (7, [], []),
    (56, [(1, 56)], []),
    (63, [(1, 0), (1, 63)], []),
    (448, [], []),
    (455, [(-1, 3591)], []),
    (504, [(1, 0), (1, 4032)], []),
    (511, [(1, 3591)], [(1, 7)])]

def eqC153 : List (Nat × List (Int × Nat) × List (Int × Nat)) := [(0, [(1, 0)], []),
    (3, [], []),
    (4, [], []),
    (7, [], []),
    (24, [(1, 24)], []),
    (27, [(1, 0), (1, 27)], []),
    (28, [(1, 28)], []),
    (31, [(1, 31)], []),
    (32, [(1, 32)], []),
    (35, [(1, 35)], []),
    (36, [(1, 0), (1, 36)], []),
    (39, [(1, 39)], []),
    (56, [(1, 56)], []),
    (59, [(1, 59)], []),
    (60, [(1, 60)], []),
    (63, [(1, 0), (1, 63)], []),
    (192, [], []),
    (195, [(-1, 1539)], []),
    (196, [(-1, 1540)], []),
    (199, [(-1, 1543)], []),
    (216, [(1, 0), (1, 1728)], []),
    (219, [(1, 1539)], [(1, 3)]),
    (220, [], []),
    (223, [(-1, 28), (1, 1539), (-1, 1540), (-1, 1756)], [(1, 3)]),
    (224, [], []),
    (227, [], []),
    (228, [], []),
    (231, [], []),
    (248, [(1, 32), (1, 1760)], []),
    (251, [(-1, 28), (1, 35), (1, 1539), (-1, 1540), (-1, 1756), (1, 1763)], [(1, 3)]),
    (252, [(2, 0), (1, 36), (1, 1728), (1, 1764)], []),
    (255, [(1, 39), (1, 1539), (1, 1767)], [(1, 3)]),
    (256, [], []),
    (259, [(-1, 2051)], []),
    (260, [(-1, 2052)], []),
    (263, [(-1, 2055)], []),
    (280, [(-1, 1792), (1, 2240)], []),
    (283, [], []),
    (284, [], []),
    (287, [(-2, 0), (-1, 36), (-1, 1728), (-1, 1764), (1, 1820), (-1, 2052), (-1, 2268)], []),
    (288, [(1, 0), (1, 2304)], []),
    (291, [(2, 28), (-1, 1539), (2, 1540), (1, 1543), (1, 1756), (1, 1792), (1, 1799), (1, 1828), (1, 1831), (1, 1855), (-1, 2052), (1, 2055), (-1, 2240), (-1, 2276), (-1, 2279), (1, 2332)], [(-1, 3), (-1, 4), (1, 7)]),
    (292, [(1, 2052)], [(1, 4)]),
    (295, [(1, 28), (-1, 1539), (1, 1540), (1, 1543), (1, 1756), (1, 1799), (1, 1831), (1, 1855), (1, 2055), (-1, 2279)], [(-1, 3), (1, 7)]),
    (312, [(1, 0), (-1, 1824), (1, 2272), (1, 2304)], []),
    (315, [(-2, 0), (2, 28), (-1, 36), (-2, 1539), (2, 1540), (1, 1543), (-1, 1728), (1, 1756), (-1, 1764), (1, 1792), (1, 1799), (1, 1820), (-1, 1827), (1, 1828), (1, 1831), (1, 1855), (-2, 2052), (1, 2055), (-1, 2240), (-1, 2268), (1, 2275), (-1, 2276), (-1, 2279), (1, 2332)], [(-1, 3), (-1, 4), (1, 7)]),
    (316, [(-1, 1540), (-1, 1792), (-1, 1828), (1, 2052), (1, 2240), (1, 2276)], [(1, 4)]),
    (319, [(1, 28), (-1, 1539), (1, 1540), (1, 1756), (1, 1799), (1, 1855), (1, 2055)], [(-1, 3), (1, 7)]),
    (448, [(-1, 1792)], []),
    (451, [(-1, 1795), (-1, 2051)], []),
    (452, [(-1, 1796), (-1, 2052)], []),
    (455, [(-1, 1799), (-1, 2055)], []),
    (472, [(1, 32), (1, 1760), (-1, 1792), (-1, 1816), (1, 2240)], []),
    (475, [(-1, 28), (1, 35), (1, 1539), (-1, 1540), (-1, 1756), (1, 1763), (-1, 1819)], [(1, 3)]),
    (476, [(2, 0), (1, 36), (1, 1728), (1, 1764), (-1, 1820)], []),
    (479, [(-2, 0), (-1, 36), (1, 39), (1, 1539), (-1, 1728), (-1, 1764), (1, 1767), (1, 1820), (-1, 1823), (-1, 2052), (-1, 2268)], [(1, 3)]),
    (480, [(1, 0), (-1, 1824), (1, 2304)], []),
    (483, [(2, 28), (-2, 1539), (2, 1540), (1, 1543), (1, 1756), (1, 1792), (1, 1799), (-1, 1827), (1, 1828), (1, 1831), (1, 1855), (-1, 2052), (1, 2055), (-1, 2240), (-1, 2276), (-1, 2279), (1, 2332)], [(-1, 3), (-1, 4), (1, 7)]),
    (484, [(-1, 1540), (-1, 1828), (1, 2052)], [(1, 4)]),
    (487, [(1, 28), (-1, 1539), (1, 1540), (1, 1756), (1, 1799), (1, 1855), (1, 2055), (-1, 2279)], [(-1, 3), (1, 7)]),
    (504, [(2, 0), (1, 1728), (-1, 1824), (-1, 1848), (1, 2272), (1, 2304)], []),
    (507, [(-2, 0), (2, 28), (-1, 36), (-1, 1539), (2, 1540), (1, 1543), (-1, 1728), (1, 1756), (-1, 1764), (1, 1792), (1, 1799), (1, 1820), (-1, 1827), (1, 1828), (1, 1831), (-1, 1851), (1, 1855), (-2, 2052), (1, 2055), (-1, 2240), (-1, 2268), (1, 2275), (-1, 2276), (-1, 2279), (1, 2332)], [(-1, 4), (1, 7)]),
    (508, [(-1, 1540), (-1, 1792), (-1, 1828), (-1, 1852), (1, 2052), (1, 2240), (1, 2276)], [(1, 4)]),
    (511, [(1, 1799), (1, 2055)], [(1, 7)])]

/-- For each triple `e` (code `64a + 8b + c`): `e − s(∂₃e) = Σ k·∂₄q + Σ k·σ_h`, the `q`s (code `512a + 64b + 8c + d`) and the `h`s. -/
def eqCert : Nat → List (Nat × List (Int × Nat) × List (Int × Nat))
  | 1 => eqC1
  | 3 => eqC3
  | 5 => eqC5
  | 9 => eqC9
  | 17 => eqC17
  | 105 => eqC105
  | 129 => eqC129
  | 153 => eqC153
  | _ => []

/-- `o·σ_h = ∂₄ y`: `(h, o, y)`. -/
def torsCert : Nat → List (Nat × Nat × List (Int × Nat))
  | 1 => []
  | 3 => [(1, 2, [(2, 0), (1, 9), (-1, 513), (1, 576), (1, 585)])]
  | 5 => [(2, 2, [(2, 0), (1, 18), (-1, 1026), (1, 1152), (1, 1170)])]
  | 9 => [(3, 2, [(2, 0), (1, 27), (-1, 1539), (1, 1728), (1, 1755)])]
  | 17 => [(4, 2, [(2, 0), (1, 36), (-1, 2052), (1, 2304), (1, 2340)])]
  | 105 => [(5, 4, [(2, 0), (1, 27), (2, 45), (1, 1539), (1, 1728), (1, 1755), (2, 1773), (2, 1856), (-2, 1885), (-2, 1901), (2, 1902), (-2, 2565), (-2, 2752), (2, 2781), (2, 2797), (-2, 2798), (2, 2909), (2, 2910), (4, 2925)])]
  | 129 => [(7, 2, [(2, 0), (1, 63), (-1, 3591), (1, 4032), (1, 4095)])]
  | 153 => [(3, 2, [(2, 0), (1, 27), (-1, 1539), (1, 1728), (1, 1755)]), (4, 2, [(2, 0), (1, 36), (-1, 2052), (1, 2304), (1, 2340)]), (7, 2, [(8, 0), (2, 27), (-4, 28), (2, 36), (2, 1539), (-4, 1540), (-2, 1543), (2, 1728), (1, 1755), (-2, 1756), (1, 1764), (-2, 1792), (-2, 1799), (-1, 1820), (1, 1827), (-2, 1828), (-2, 1831), (-2, 1855), (2, 2052), (-2, 2055), (2, 2240), (1, 2268), (-1, 2275), (2, 2276), (2, 2279), (2, 2304), (1, 2331), (-2, 2332), (1, 2340)])]
  | _ => []

/-- The 23 trivialisations: `(subgroup mask, coefficients on the η basis)`. -/
def reps : List (Nat × List Nat) := [(1, []), (3, [0]), (3, [1]), (5, [0]), (5, [1]), (9, [0]), (9, [1]), (17, [0]), (17, [1]), (105, [0]), (105, [1]), (105, [2]), (105, [3]), (129, [0]), (129, [1]), (153, [0, 0, 0]), (153, [0, 0, 1]), (153, [0, 1, 0]), (153, [0, 1, 1]), (153, [1, 0, 0]), (153, [1, 0, 1]), (153, [1, 1, 0]), (153, [1, 1, 1])]

/-- One representative of each class. -/
def classReps : List (Nat × List Nat) := [(1, []), (3, [0]), (9, [0]), (9, [1]), (17, [0]), (17, [1]), (105, [0]), (105, [1]), (153, [0, 0, 0]), (153, [0, 0, 1]), (153, [0, 1, 1]), (153, [1, 0, 0]), (153, [1, 0, 1]), (153, [1, 1, 1])]

/-- Gluing witnesses `(p, its class representative, g, f)`, `f` in units of `1/8`. -/
def glue : List ((Nat × List Nat) × (Nat × List Nat) × Nat × List (Nat × Int)) := [
    ((3, [1]), (3, [0]), 2, []),
    ((5, [0]), (3, [0]), 4, []),
    ((5, [1]), (3, [0]), 6, []),
    ((129, [0]), (17, [0]), 1, []),
    ((129, [1]), (17, [1]), 1, []),
    ((105, [2]), (105, [0]), 1, [(5, 4), (6, 4), (27, 4), (51, 4), (53, 4), (54, 4)]),
    ((105, [3]), (105, [1]), 1, [(5, 4), (6, 4), (27, 4), (30, 4), (43, 6), (51, 2), (54, 4)]),
    ((153, [0, 1, 0]), (153, [0, 0, 1]), 1, []),
    ((153, [1, 1, 0]), (153, [1, 0, 1]), 1, [(31, 4), (35, 2), (36, 6), (59, 2), (60, 2)])]

/-! ## Integral chains and their evaluation on a cochain -/

def ev (z : D → D → D → Rat) : List (Int × T3) → Rat
  | [] => 0
  | p :: c => (p.1 : Rat) * z p.2.1 p.2.2.1 p.2.2.2 + ev z c

theorem ev_append (z : D → D → D → Rat) (c d : List (Int × T3)) :
    ev z (c ++ d) = ev z c + ev z d := by
  induction c with
  | nil => simp only [List.nil_append, ev]; grind
  | cons p c ih => simp only [List.cons_append, ev, ih]; grind

def negChain (c : List (Int × T3)) : List (Int × T3) := c.map fun p => (-p.1, p.2)

def scale (k : Int) (c : List (Int × T3)) : List (Int × T3) := c.map fun p => (k * p.1, p.2)

theorem ev_neg (z : D → D → D → Rat) (c : List (Int × T3)) : ev z (negChain c) = - ev z c := by
  induction c with
  | nil => simp [negChain, ev]
  | cons p c ih =>
    simp only [negChain, List.map_cons, ev] at ih ⊢
    rw [ih]; push_cast; grind

theorem ev_scale (z : D → D → D → Rat) (k : Int) (c : List (Int × T3)) :
    ev z (scale k c) = k * ev z c := by
  induction c with
  | nil => simp [scale, ev]
  | cons p c ih =>
    simp only [scale, List.map_cons, ev] at ih ⊢
    rw [ih]; push_cast; grind

theorem ev_sub (z w : D → D → D → Rat) (c : List (Int × T3)) :
    ev (fun a b d => z a b d - w a b d) c = ev z c - ev w c := by
  induction c with
  | nil => simp only [ev]; grind
  | cons p c ih => simp only [ev, ih]; grind

/-- Insert a term, merging it with a term on the same triple. -/
def ins (p : Int × T3) : List (Int × T3) → List (Int × T3)
  | [] => [p]
  | q :: c => if q.2 = p.2 then (q.1 + p.1, q.2) :: c else q :: ins p c

theorem ev_ins (z : D → D → D → Rat) (p : Int × T3) (c : List (Int × T3)) :
    ev z (ins p c) = (p.1 : Rat) * z p.2.1 p.2.2.1 p.2.2.2 + ev z c := by
  induction c with
  | nil => simp [ins, ev]
  | cons q c ih =>
    obtain ⟨k, t⟩ := q
    obtain ⟨k', t'⟩ := p
    simp only [ins]
    split
    · next h =>
      have h' : t = t' := h
      subst h'
      simp only [ev]; push_cast; grind
    · simp only [ev, ih]; grind

/-- Collect like terms. -/
def collect : List (Int × T3) → List (Int × T3)
  | [] => []
  | p :: c => ins p (collect c)

theorem ev_collect (z : D → D → D → Rat) (c : List (Int × T3)) : ev z (collect c) = ev z c := by
  induction c with
  | nil => rfl
  | cons p c ih => simp only [collect, ev_ins, ih, ev]

theorem ev_of_zero (z : D → D → D → Rat) (c : List (Int × T3))
    (h : c.all (fun p => p.1 == 0) = true) : ev z c = 0 := by
  induction c with
  | nil => rfl
  | cons p c ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    simp only [ev, h.1, ih h.2]; push_cast; grind

/-- `∂₄` of a quadruple. -/
def bd4 (q : T4) : List (Int × T3) :=
  [(1, (q.2.1, q.2.2.1, q.2.2.2)), (-1, (mul q.1 q.2.1, q.2.2.1, q.2.2.2)),
   (1, (q.1, mul q.2.1 q.2.2.1, q.2.2.2)), (-1, (q.1, q.2.1, mul q.2.2.1 q.2.2.2)),
   (1, (q.1, q.2.1, q.2.2.1))]

theorem ev_bd4 (z : D → D → D → Rat) (a b c d : D) :
    ev z (bd4 (a, b, c, d)) = cob4Q z a b c d := by
  simp only [ev, bd4, cob4Q]; push_cast; grind

/-- The loop `σ_h = Σ_k [h | h^k | h]`. -/
def loopChain (h : D) : List (Int × T3) := (pw h).map fun y => (1, (h, y, h))

/-- **Every coboundary has zero loop sum.** -/
theorem ev_loop_cob (f : D → D → Rat) (h : D) : ev (cob3Q f) (loopChain h) = 0 := by
  obtain ⟨⟨a, b⟩, t⟩ := h
  cases a <;> cases b <;> cases t <;>
    simp [loopChain, pw, ev, cob3Q, mul, one, ObeliskV6.Cocycles.Z2xZ2.add, ObeliskV6.Cocycles.Z2xZ2.zero, sw] <;>
    grind

theorem ev_flat_int {α : Type} (z : D → D → D → Rat) (ch : α → List (Int × T3))
    (Q : List (Int × α)) (h : ∀ r ∈ Q, ∃ n : Int, ev z (ch r.2) = n) :
    ∃ n : Int, ev z (Q.flatMap fun r => scale r.1 (ch r.2)) = n := by
  induction Q with
  | nil => exact ⟨0, by simp [ev]⟩
  | cons r Q ih =>
    obtain ⟨n₁, h₁⟩ := h r (by simp)
    obtain ⟨n₂, h₂⟩ := ih (fun r' hr' => h r' (by simp [hr']))
    refine ⟨r.1 * n₁ + n₂, ?_⟩
    rw [List.flatMap_cons, ev_append, ev_scale, h₁, h₂]; push_cast; grind

theorem ev_loop_int (z : D → D → D → Rat) (h : D) (l : List D)
    (hl : ∀ y ∈ l, ∃ n : Int, z h y h = n) :
    ∃ n : Int, ev z (l.map fun y => (1, (h, y, h))) = n := by
  induction l with
  | nil => exact ⟨0, by simp [ev]⟩
  | cons y l ih =>
    obtain ⟨n₁, h₁⟩ := hl y (by simp)
    obtain ⟨n₂, h₂⟩ := ih (fun y' hy' => hl y' (by simp [hy']))
    refine ⟨n₁ + n₂, ?_⟩
    simp only [List.map_cons, ev, h₁, h₂]; push_cast; grind

theorem mem_L {m : Nat} {x : D} : x ∈ L m ↔ memM m x = true := by
  simp only [L, List.mem_filter]
  have : x ∈ allD := by simpa using allD_complete x
  exact ⟨fun h => h.2, fun h => ⟨this, h⟩⟩

/-- **The loop sum of a coboundary on `L m` is an integer.** -/
theorem loop_int_of_cohom (m : Nat) (χ : D → D → D → Rat) (h : D)
    (hh : ∀ y ∈ pw h, h ∈ L m ∧ y ∈ L m) (hc : CohomOn m χ) :
    ∃ n : Int, ev χ (loopChain h) = n := by
  obtain ⟨f, hf⟩ := hc
  obtain ⟨n, hn⟩ := ev_loop_int (fun a b c => χ a b c - cob3Q f a b c) h (pw h) (fun y hy =>
    hf h (hh y hy).1 y (hh y hy).2 h (hh y hy).1)
  refine ⟨n, ?_⟩
  have e := ev_sub χ (cob3Q f) (loopChain h)
  rw [ev_loop_cob] at e
  simp only [loopChain] at e ⊢
  rw [← hn, e]; grind

/-! ## The certificates for `H³(H; ℚ/ℤ)` -/


def qChain (Q : List (Int × Nat)) : List (Int × T3) :=
  Q.flatMap fun r => scale r.1 (bd4 (el4 r.2))

def rChain (R : List (Int × Nat)) : List (Int × T3) := R.flatMap fun r => scale r.1 (loopChain (el r.2))

def slook (m : Nat) (a b : D) : List (Int × T3) :=
  match (sCert m).find? (fun r => el (r.1 / 8) == a && el (r.1 % 8) == b) with
  | some r => r.2.map fun p => (p.1, el3 p.2)
  | none => []

/-- `s(∂₃ e)`, times `den`. -/
def sBd (m : Nat) (e : T3) : List (Int × T3) :=
  slook m e.2.1 e.2.2 ++ negChain (slook m (mul e.1 e.2.1) e.2.2) ++ slook m e.1 (mul e.2.1 e.2.2) ++
    negChain (slook m e.1 e.2.1)

def eqFor (m : Nat) (e : T3) : List (Int × Nat) × List (Int × Nat) :=
  match (eqCert m).find? (fun r => el3 r.1 == e) with
  | some r => (r.2.1, r.2.2)
  | none => ([], [])

/-- `den·e − s(∂₃e) − den·Σ k ∂₄q − den·Σ k σ_h`, which must vanish. -/
def big (m : Nat) (e : T3) : List (Int × T3) :=
  (den m, e) :: (negChain (sBd m e) ++ negChain (scale (den m) (qChain (eqFor m e).1)) ++
    negChain (scale (den m) (rChain (eqFor m e).2)))

def triplesOf (m : Nat) : List T3 :=
  (L m).flatMap fun a => (L m).flatMap fun b => (L m).map fun c => (a, b, c)

def quadIn (m : Nat) (q : Nat) : Bool :=
  memM m (el4 q).1 && memM m (el4 q).2.1 && memM m (el4 q).2.2.1 && memM m (el4 q).2.2.2

def torsOrd (m : Nat) (h : D) : Nat :=
  match (torsCert m).find? (fun r => el r.1 == h) with
  | some r => r.2.1
  | none => 0

def torsChain (m : Nat) (h : D) : List (Int × Nat) :=
  match (torsCert m).find? (fun r => el r.1 == h) with
  | some r => r.2.2
  | none => []

def certOK (m : Nat) : Bool :=
  decide (0 < den m) &&
  (triplesOf m).all (fun e => (collect (big m e)).all (fun p => p.1 == 0) &&
    (eqFor m e).1.all (fun r => quadIn m r.2) && (eqFor m e).2.all (fun r => (hsOf m).contains (el r.2))) &&
  (hsOf m).all (fun h => (torsOrd m h == 2 || torsOrd m h == 4) &&
    (collect (scale (torsOrd m h) (loopChain h) ++ negChain (qChain (torsChain m h)))).all (fun p => p.1 == 0) &&
    (torsChain m h).all (fun r => quadIn m r.2) &&
    (pw h).all (fun y => memM m h && memM m y))

/-- **The certificates check** on all eight anomaly-free subgroups. -/
theorem certs : freeMasks.all certOK = true := by decide +kernel

theorem dz_chain (m : Nat) (z : D → D → D → Rat)
    (hd : ∀ a ∈ L m, ∀ b ∈ L m, ∀ c ∈ L m, ∀ d ∈ L m, ∃ n : Int, cob4Q z a b c d = n)
    (Q : List (Int × Nat)) (hQ : Q.all (fun r => quadIn m r.2) = true) :
    ∃ n : Int, ev z (qChain Q) = n := by
  unfold qChain
  refine ev_flat_int z (fun q => bd4 (el4 q)) Q ?_
  intro r hr
  have hq := (List.all_eq_true.mp hQ) r hr
  simp only [quadIn, Bool.and_eq_true] at hq
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hq
  rw [show el4 r.2 = ((el4 r.2).1, (el4 r.2).2.1, (el4 r.2).2.2.1, (el4 r.2).2.2.2) from rfl, ev_bd4]
  exact hd _ (mem_L.mpr h1) _ (mem_L.mpr h2) _ (mem_L.mpr h3) _ (mem_L.mpr h4)

/-- **A cocycle with integral loop sums is a coboundary** (on each anomaly-free subgroup). -/
theorem cohom_of_cert (m : Nat) (hc : certOK m = true) (z : D → D → D → Rat)
    (hd : ∀ a ∈ L m, ∀ b ∈ L m, ∀ c ∈ L m, ∀ d ∈ L m, ∃ n : Int, cob4Q z a b c d = n)
    (hi : ∀ h ∈ hsOf m, ∃ n : Int, ev z (loopChain h) = n) : CohomOn m z := by
  simp only [certOK, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨hden, htr⟩, -⟩ := hc
  refine ⟨fun a b => ev z (slook m a b) / (den m : Rat), ?_⟩
  intro a ha b hb c hc'
  have he : (a, b, c) ∈ triplesOf m := by
    simp only [triplesOf, List.mem_flatMap, List.mem_map]
    exact ⟨a, ha, b, hb, c, hc', rfl⟩
  have h1 := (List.all_eq_true.mp htr) _ he
  simp only [Bool.and_eq_true] at h1
  obtain ⟨⟨hz, hq⟩, hr⟩ := h1
  have e0 := ev_of_zero z _ hz
  rw [ev_collect] at e0
  simp only [big, ev, ev_append, ev_neg, ev_scale, sBd] at e0
  obtain ⟨nq, hnq⟩ := dz_chain m z hd _ hq
  obtain ⟨nr, hnr⟩ : ∃ n : Int, ev z (rChain (eqFor m (a, b, c)).2) = n := by
    unfold rChain
    refine ev_flat_int z (fun q => loopChain (el q)) _ ?_
    intro r hr'
    exact hi _ (List.contains_iff_mem.mp ((List.all_eq_true.mp hr) r hr'))
  rw [hnq, hnr] at e0
  refine ⟨nq + nr, ?_⟩
  have hd0 : (den m : Rat) ≠ 0 := by
    have : (0 : Int) < den m := hden
    exact_mod_cast (Int.ne_of_gt this)
  simp only [cob3Q]
  push_cast
  grind


theorem loops_rational (m : Nat) (hc : certOK m = true) (z : D → D → D → Rat)
    (hd : ∀ a ∈ L m, ∀ b ∈ L m, ∀ c ∈ L m, ∀ d ∈ L m, ∃ n : Int, cob4Q z a b c d = n)
    (h : D) (hh : h ∈ hsOf m) :
    (torsOrd m h = 2 ∨ torsOrd m h = 4) ∧ ∃ N : Int, (torsOrd m h : Rat) * ev z (loopChain h) = N := by
  simp only [certOK, Bool.and_eq_true] at hc
  have h1 := (List.all_eq_true.mp hc.2) h hh
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h1
  obtain ⟨⟨⟨ho, hz⟩, hq⟩, -⟩ := h1
  refine ⟨ho, ?_⟩
  obtain ⟨n, hn⟩ := dz_chain m z hd _ hq
  refine ⟨n, ?_⟩
  have e0 := ev_of_zero z _ hz
  rw [ev_collect, ev_append, ev_scale, ev_neg, hn] at e0
  push_cast at e0 ⊢
  grind

/-! ## The 23 trivialisations, their gluing and their separation -/

def d4Q (F : D → D → D → Int) (a b c d : D) : Int := MirrorExtension.d4 F a b c d

/-- The base points `(m, [])`: `β/2` alone. -/
def bases : List (Nat × List Nat) := freeMasks.map fun m => (m, [])

def trivOK (p : Nat × List Nat) : Bool :=
  (L p.1).all fun a => (L p.1).all fun b => (L p.1).all fun c => (L p.1).all fun d =>
    (4 * pt a b c d - d4 (psi8 p) a b c d) % 8 == 0

theorem triv_checks : (reps ++ bases).all trivOK = true := by decide +kernel

theorem cob4Q_div8 (F : D → D → D → Int) (a b c d : D) :
    cob4Q (fun x y w => (F x y w : Rat) / 8) a b c d = (d4 F a b c d : Rat) / 8 := by
  simp only [cob4Q, d4]; push_cast; grind

theorem trivialises_of (p : Nat × List Nat) (hp : trivOK p = true) : Trivialises p.1 (psiQ p) := by
  intro a ha b hb c hc d hd
  have h := hp
  simp only [trivOK, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero (h a ha b hb c hc d hd)
  refine ⟨k, ?_⟩
  have e : ((4 * pt a b c d - d4 (psi8 p) a b c d : Int) : Rat) = ((8 * k : Int) : Rat) := by
    rw [hk]
  show _ - cob4Q (fun x y w => (psi8 p x y w : Rat) / 8) a b c d = _
  rw [cob4Q_div8]
  push_cast at e ⊢
  grind

/-- **The 23 trivialise `π̃`.** -/
theorem reps_trivialise : ∀ p ∈ reps, Trivialises p.1 (psiQ p) := fun p hp =>
  trivialises_of p ((List.all_eq_true.mp triv_checks) p (List.mem_append_left _ hp))

theorem bases_trivialise : ∀ p ∈ bases, Trivialises p.1 (psiQ p) := fun p hp =>
  trivialises_of p ((List.all_eq_true.mp triv_checks) p (List.mem_append_right _ hp))

/-- `χ = Ad*_g ψ₂ − ψ₁ − Ω_g`, in units of `1/8`. -/
def chi8 (p q : Nat × List Nat) (g a b c : D) : Int :=
  psi8 q (conj g a) (conj g b) (conj g c) - psi8 p a b c - Om8 g a b c

def fLook (tbl : List (Nat × Int)) (a b : D) : Int :=
  match tbl.find? (fun r => el (r.1 / 8) == a && el (r.1 % 8) == b) with
  | some r => r.2
  | none => 0

def glueOK (r : (Nat × List Nat) × (Nat × List Nat) × Nat × List (Nat × Int)) : Bool :=
  conjM (el r.2.2.1) r.1.1 == r.2.1.1 &&
  ((L r.1.1).all fun a => (L r.1.1).all fun b => (L r.1.1).all fun c =>
    (chi8 r.1 r.2.1 (el r.2.2.1) a b c - d3 (fLook r.2.2.2) a b c) % 8 == 0)

theorem glue_checks : glue.all glueOK = true := by decide +kernel

/-- **Gluing**: each listed pair is equivalent. -/
theorem glued : ∀ r ∈ glue, PairEquiv r.1.1 (psiQ r.1) r.2.1.1 (psiQ r.2.1) := by
  intro r hr
  have h := (List.all_eq_true.mp glue_checks) r hr
  simp only [glueOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  refine ⟨el r.2.2.1, h.1, fun a b => (fLook r.2.2.2 a b : Rat) / 8, ?_⟩
  intro a ha b hb c hc
  obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero (h.2 a ha b hb c hc)
  refine ⟨k, ?_⟩
  have e : ((chi8 r.1 r.2.1 (el r.2.2.1) a b c - d3 (fLook r.2.2.2) a b c : Int) : Rat) =
      ((8 * k : Int) : Rat) := by rw [hk]
  simp only [chi8, d3] at e
  simp only [psiQ, Omega, cob3Q]
  push_cast at e ⊢
  grind

/-- Loop sum in units of `1/8`. -/
def loop8 (F : D → D → D → Int) (h : D) : Int := ((pw h).map fun y => F h y h).sum

theorem ev_div8_loop (F : D → D → D → Int) (h : D) :
    ev (fun a b c => (F a b c : Rat) / 8) (loopChain h) = (loop8 F h : Rat) / 8 := by
  simp only [loopChain, loop8]
  induction pw h with
  | nil => simp only [List.map_nil, ev, List.sum_nil]; grind
  | cons y l ih => simp only [List.map_cons, ev, List.sum_cons, ih]; push_cast; grind

def sepOK (p q : Nat × List Nat) : Bool :=
  allD.all fun g => conjM g p.1 != q.1 || (hsOf p.1).any fun h =>
    (pw h).all (fun y => memM p.1 h && memM p.1 y) && loop8 (chi8 p q g) h % 8 != 0

theorem sep_checks : classReps.Pairwise (fun p q => sepOK p q = true ∧ sepOK q p = true) := by
  decide +kernel

theorem not_equiv (p q : Nat × List Nat) (hs : sepOK p q = true) :
    ¬ PairEquiv p.1 (psiQ p) q.1 (psiQ q) := by
  rintro ⟨g, hg, hc⟩
  have hgD : g ∈ allD := by simpa using allD_complete g
  have h := (List.all_eq_true.mp hs) g hgD
  simp only [hg, bne_self_eq_false, Bool.false_or, List.any_eq_true, Bool.and_eq_true,
    List.all_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨h0, _, hpw, hne⟩ := h
  obtain ⟨n, hn⟩ := loop_int_of_cohom p.1 _ h0
    (fun y hy => ⟨mem_L.mpr (hpw y hy).1, mem_L.mpr (hpw y hy).2⟩) hc
  have e : (fun a b c => psiQ q (conj g a) (conj g b) (conj g c) - psiQ p a b c - Omega g a b c) =
      (fun a b c => (chi8 p q g a b c : Rat) / 8) := by
    funext a b c; simp only [psiQ, Omega, chi8]; push_cast; grind
  rw [e, ev_div8_loop] at hn
  apply hne
  have : (loop8 (chi8 p q g) h0 : Rat) = ((8 * n : Int) : Rat) := by push_cast; grind
  have := Rat.intCast_inj.mp this
  omega


/-- **Separation**: the fourteen class representatives are pairwise inequivalent, both ways. -/
theorem separated : classReps.Pairwise (fun p q => ¬ PairEquiv p.1 (psiQ p) q.1 (psiQ q) ∧
    ¬ PairEquiv q.1 (psiQ q) p.1 (psiQ p)) :=
  sep_checks.imp fun h => ⟨not_equiv _ _ h.1, not_equiv _ _ h.2⟩

/-- `Om8` satisfies the relation of Décoppet–Yu's proof, `dΩ_g = π − Ad*_g π`, modulo 1, on all of
`D₈` and for every `g`. -/
theorem omega_relation : allD.all (fun g => allD.all fun a => allD.all fun b => allD.all fun c =>
    allD.all fun d => (d4 (Om8 g) a b c d - 4 * pt a b c d +
      4 * pt (conj g a) (conj g b) (conj g c) (conj g d)) % 8 == 0) = true := by decide +kernel

/-! ## Completeness: every trivialisation is one of the 23 up to a coboundary -/

def repsOf (m : Nat) : List (Nat × List Nat) := reps.filter fun p => p.1 == m

def vecs : Nat → List (List Int)
  | 0 => [[]]
  | k + 1 => (List.range 8).flatMap fun (r : Nat) => (vecs k).map fun w => (r : Int) :: w

def agree (F : D → Int → Bool) : List D → List Int → Bool
  | [], [] => true
  | h :: hs, x :: w => F h x && agree F hs w
  | _, _ => false

/-- Loop sum of `psi8 p − psi8 (m, [])`. -/
def loopD (p : Nat × List Nat) (h : D) : Int :=
  loop8 (fun a b c => psi8 p a b c - psi8 (p.1, []) a b c) h

def pickOK (m : Nat) : Bool :=
  (vecs (hsOf m).length).all fun w =>
    !(agree (fun h x => ((torsOrd m h : Int) * x) % 8 == 0) (hsOf m) w) ||
    (repsOf m).any fun p => agree (fun h x => (x + loopD p h) % 8 == 0) (hsOf m) w

theorem pick_checks : freeMasks.all pickOK = true := by decide +kernel

theorem agree_map (F : D → Int → Bool) (g : D → Int) (hs : List D) :
    agree F hs (hs.map g) = true ↔ ∀ h ∈ hs, F h (g h) = true := by
  induction hs with
  | nil => simp [agree]
  | cons h hs ih => simp [agree, ih]

theorem mem_vecs (w : List Int) (hw : ∀ x ∈ w, 0 ≤ x ∧ x < 8) : w ∈ vecs w.length := by
  induction w with
  | nil => simp [vecs]
  | cons x w ih =>
    simp only [List.length_cons, vecs, List.mem_flatMap, List.mem_range, List.mem_map]
    have hx := hw x (by simp)
    refine ⟨x.toNat, by omega, w, ih (fun y hy => hw y (by simp [hy])), ?_⟩
    simp only [List.cons.injEq, and_true]; omega

theorem cob4Q_sub (φ ψ : D → D → D → Rat) (a b c d : D) :
    cob4Q (fun x y w => φ x y w - ψ x y w) a b c d = cob4Q φ a b c d - cob4Q ψ a b c d := by
  simp only [cob4Q]; grind

theorem dz_of_triv (m : Nat) (φ ψ : D → D → D → Rat) (hφ : Trivialises m φ) (hψ : Trivialises m ψ) :
    ∀ a ∈ L m, ∀ b ∈ L m, ∀ c ∈ L m, ∀ d ∈ L m, ∃ n : Int,
      cob4Q (fun x y w => φ x y w - ψ x y w) a b c d = n := by
  intro a ha b hb c hc d hd
  obtain ⟨n₁, h₁⟩ := hφ a ha b hb c hc d hd
  obtain ⟨n₂, h₂⟩ := hψ a ha b hb c hc d hd
  refine ⟨n₂ - n₁, ?_⟩
  rw [cob4Q_sub]; push_cast; grind

/-- **Completeness.** Every trivialisation of `π̃` on an anomaly-free subgroup differs from one
of the 23 by a coboundary modulo integers. -/
theorem complete (m : Nat) (hm : m ∈ freeMasks) (ψ : D → D → D → Rat) (hψ : Trivialises m ψ) :
    ∃ p ∈ reps, p.1 = m ∧ CohomOn m (fun a b c => psiQ p a b c - ψ a b c) := by
  have hc : certOK m = true := (List.all_eq_true.mp certs) m hm
  have hp0 : Trivialises m (psiQ (m, [])) :=
    bases_trivialise (m, []) (List.mem_map.mpr ⟨m, hm, rfl⟩)
  have hd0 := dz_of_triv m _ ψ hp0 hψ
  have hW : ∀ h : D, ∃ W : Int, h ∈ hsOf m →
      (torsOrd m h = 2 ∨ torsOrd m h = 4) ∧
      (8 : Rat) * ev (fun a b c => psiQ (m, []) a b c - ψ a b c) (loopChain h) = W ∧
      ((torsOrd m h : Int) * W) % 8 = 0 := by
    intro h
    by_cases hh : h ∈ hsOf m
    · obtain ⟨ho, N, hN⟩ := loops_rational m hc _ hd0 h hh
      rcases ho with ho | ho
      · refine ⟨4 * N, fun _ => ⟨Or.inl ho, ?_, ?_⟩⟩
        · rw [ho] at hN; push_cast at hN ⊢; grind
        · rw [ho]; omega
      · refine ⟨2 * N, fun _ => ⟨Or.inr ho, ?_, ?_⟩⟩
        · rw [ho] at hN; push_cast at hN ⊢; grind
        · rw [ho]; omega
    · exact ⟨0, fun h' => absurd h' hh⟩
  let Wf : D → Int := fun h => Classical.choose (hW h)
  have hWf : ∀ h, h ∈ hsOf m → (torsOrd m h = 2 ∨ torsOrd m h = 4) ∧
      (8 : Rat) * ev (fun a b c => psiQ (m, []) a b c - ψ a b c) (loopChain h) = Wf h ∧
      ((torsOrd m h : Int) * Wf h) % 8 = 0 := fun h => Classical.choose_spec (hW h)
  have hpick := (List.all_eq_true.mp pick_checks) m hm
  have hwv : (hsOf m).map (fun h => Wf h % 8) ∈ vecs (hsOf m).length := by
    have := mem_vecs ((hsOf m).map (fun h => Wf h % 8)) (by
      intro x hx
      obtain ⟨h, -, rfl⟩ := List.mem_map.mp hx
      omega)
    simpa using this
  have h1 := (List.all_eq_true.mp hpick) _ hwv
  have hcon : agree (fun h x => ((torsOrd m h : Int) * x) % 8 == 0) (hsOf m)
      ((hsOf m).map (fun h => Wf h % 8)) = true := by
    rw [agree_map]
    intro h hh
    obtain ⟨ho, -, hW⟩ := hWf h hh
    simp only [beq_iff_eq]
    rcases ho with ho | ho <;> rw [ho] at hW ⊢ <;> push_cast at hW ⊢ <;> omega
  rw [hcon] at h1
  simp only [Bool.not_true, Bool.false_or, List.any_eq_true] at h1
  obtain ⟨p, hp, hag⟩ := h1
  rw [agree_map] at hag
  have hpr : p ∈ reps := (List.mem_filter.mp hp).1
  have hpm : p.1 = m := by simpa using (List.mem_filter.mp hp).2
  refine ⟨p, hpr, hpm, ?_⟩
  have hpt : Trivialises m (psiQ p) := hpm ▸ reps_trivialise p hpr
  apply cohom_of_cert m hc _ (dz_of_triv m _ ψ hpt hψ)
  intro h hh
  obtain ⟨-, hev, -⟩ := hWf h hh
  have hk := hag h hh
  simp only [beq_iff_eq] at hk
  obtain ⟨k, hk'⟩ := Int.dvd_of_emod_eq_zero (show (Wf h + loopD p h) % 8 = 0 by omega)
  refine ⟨k, ?_⟩
  have e1 := ev_sub (psiQ p) ψ (loopChain h)
  have e2 := ev_sub (psiQ (m, [])) ψ (loopChain h)
  have e3 := ev_sub (psiQ p) (psiQ (m, [])) (loopChain h)
  have e4 : (fun a b c => psiQ p a b c - psiQ (m, []) a b c) =
      (fun a b c => ((psi8 p a b c - psi8 (p.1, []) a b c : Int) : Rat) / 8) := by
    funext a b c; rw [hpm]; simp only [psiQ]; push_cast; grind
  rw [e4, ev_div8_loop] at e3
  have e5 : ((Wf h + loopD p h : Int) : Rat) = ((8 * k : Int) : Rat) := by rw [hk']
  simp only [loopD] at e5
  push_cast at e5
  rw [e1]
  grind

/-! ## The count -/

theorem conj_one (x : D) : conj one x = x := by
  obtain ⟨⟨a, b⟩, t⟩ := x
  cases a <;> cases b <;> cases t <;> rfl

theorem om_one_check : allD.all (fun a => allD.all fun b => allD.all fun c => Om8 one a b c == 0) = true := by
  decide

theorem omega_one (a b c : D) : Omega one a b c = 0 := by
  have ha : a ∈ allD := by simpa using allD_complete a
  have hb : b ∈ allD := by simpa using allD_complete b
  have hc : c ∈ allD := by simpa using allD_complete c
  have h := om_one_check
  simp only [List.all_eq_true, beq_iff_eq] at h
  simp only [Omega, h a ha b hb c hc]; grind

theorem conjM_one : freeMasks.all (fun m => conjM one m == m) = true := by decide

theorem data_checks :
    reps.all (fun p => subMasks.contains p.1) = true ∧
    reps.all (fun p => classReps.contains p || glue.any fun r => r.1 == p) = true ∧
    glue.all (fun r => classReps.contains r.2.1 && reps.contains r.1 && reps.contains r.2.1) = true ∧
    classReps.all reps.contains = true := by decide

/-- **From subgroup classes to boundaries.** Over the six classes of `six_classes`, the 23
trivialisations number `1, 4, 2, 4, 4, 8` (the `H³`-torsor on each support of the class) and the
fourteen class representatives `1, 1, 2, 2, 2, 6`. -/
theorem by_class :
    (freeMasks.map MirrorGappedBoundaries.rep).eraseDups = [1, 3, 9, 17, 105, 153] ∧
    [1, 3, 9, 17, 105, 153].map (fun c => (reps.filter fun p =>
      MirrorGappedBoundaries.rep p.1 == c).length) = [1, 4, 2, 4, 4, 8] ∧
    [1, 3, 9, 17, 105, 153].map (fun c => (classReps.filter fun p =>
      MirrorGappedBoundaries.rep p.1 == c).length) = [1, 1, 2, 2, 2, 6] :=
  ⟨SwapGappedBoundaries.six_classes, by decide +kernel, by decide +kernel⟩

/-- **Fourteen minimal gapped boundaries.** Under the cited classification, the minimal gapped
boundaries of the `D₈` theory with `π̃` form a set of exactly fourteen elements: the images of
`classReps`. -/
theorem boundary_count (Bd : Type) (hB : MinimalBoundaryClassification Bd) :
    ∃ l : List Bd, l.length = 14 ∧ l.Nodup ∧ ∀ b : Bd, b ∈ l := by
  obtain ⟨ofPair, hsurj, hiff⟩ := hB
  obtain ⟨d1, d2, d3', d4'⟩ := data_checks
  have hsub : ∀ p ∈ reps, p.1 ∈ subMasks := fun p hp => by
    simpa using (List.all_eq_true.mp d1) p hp
  have hcr : ∀ p ∈ classReps, p ∈ reps := fun p hp => by
    simpa using (List.all_eq_true.mp d4') p hp
  refine ⟨classReps.map fun r => ofPair r.1 (psiQ r), by simp [classReps], ?_, ?_⟩
  · unfold List.Nodup
    rw [List.pairwise_map]
    refine sep_checks.imp_of_mem ?_
    intro a b ha hb hab heq
    have hra := hcr a ha
    have hrb := hcr b hb
    exact not_equiv a b hab.1 ((hiff _ _ _ _ (hsub a hra) (hsub b hrb) (reps_trivialise a hra)
      (reps_trivialise b hrb)).mp heq)
  · intro b
    obtain ⟨m, ψ, hm, hψ, rfl⟩ := hsurj b
    have hmf : m ∈ freeMasks := by
      simp only [subMasks, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h | h | h | h | h | h | h | h | h | h <;> subst h <;>
        first
        | decide
        | (exfalso; exact MirrorGappedBoundaries.K_obstructed ⟨ψ, fun a b c d ha hb hc hd =>
              hψ a (mem_L.mpr ha) b (mem_L.mpr hb) c (mem_L.mpr hc) d (mem_L.mpr hd)⟩)
        | (exfalso; exact MirrorGappedBoundaries.D8_obstructed ⟨ψ, fun a b c d ha hb hc hd =>
              hψ a (mem_L.mpr ha) b (mem_L.mpr hb) c (mem_L.mpr hc) d (mem_L.mpr hd)⟩)
    obtain ⟨p, hp, hpm, hcoh⟩ := complete m hmf ψ hψ
    have hE : PairEquiv m ψ p.1 (psiQ p) := by
      refine ⟨one, ?_, ?_⟩
      · rw [hpm]; simpa using (List.all_eq_true.mp conjM_one) m hmf
      · have e : (fun a b c => psiQ p (conj one a) (conj one b) (conj one c) - ψ a b c -
            Omega one a b c) = (fun a b c => psiQ p a b c - ψ a b c) := by
          funext a b c; rw [conj_one, conj_one, conj_one, omega_one]; grind
        rw [e]; exact hcoh
    have hsp : ofPair m ψ = ofPair p.1 (psiQ p) :=
      (hiff _ _ _ _ hm (hsub p hp) hψ (reps_trivialise p hp)).mpr hE
    rw [hsp, List.mem_map]
    have h2 := (List.all_eq_true.mp d2) p hp
    simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at h2
    rcases h2 with h2 | ⟨r, hr, hrp⟩
    · exact ⟨p, by simpa using h2, rfl⟩
    · have h3 := (List.all_eq_true.mp d3') r hr
      simp only [Bool.and_eq_true] at h3
      obtain ⟨⟨hrc, hr1⟩, hr2⟩ := h3
      have hr1' : r.1 ∈ reps := by simpa using hr1
      have hr2' : r.2.1 ∈ reps := by simpa using hr2
      refine ⟨r.2.1, by simpa using hrc, ?_⟩
      have hg := glued r hr
      rw [hrp] at hg hr1'
      exact ((hiff _ _ _ _ (hsub p hp) (hsub _ hr2') (reps_trivialise p hp)
        (reps_trivialise _ hr2')).mpr hg).symm

end ObeliskV6.Bridges.MirrorBoundaryCount
