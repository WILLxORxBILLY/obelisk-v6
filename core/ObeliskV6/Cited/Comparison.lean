import ObeliskV6.Cited.PointedMorita

/-!
# Cited — group cohomology does not depend on the free resolution (degree 4, `ℚ/ℤ`)

Lean core only. Rules of the layer as in `Cited.ENO`: a cited fact is a `def … : Prop`, never an
`axiom`; a theorem that uses it takes it as a hypothesis.

## The source

**K. S. Brown, *Cohomology of Groups*, GTM 87 (Springer, 1982).** Ch. I §5: the bar resolution
of `ℤ` over `ℤG` (the free `ℤG`-module on the symbols `[g₁| … |gₖ]`, with the boundary
`∂[g₁| … |gₖ] = g₁[g₂| … |gₖ] + Σᵢ (−1)ⁱ [ … |gᵢgᵢ₊₁| … ] + (−1)ᵏ [g₁| … |gₖ₋₁]`). Ch. I §7: the
fundamental lemma of homological algebra (a map of `H₀` between a projective complex and an
acyclic one extends to a chain map, unique up to homotopy; so a chain map over the identity of `ℤ`
between two projective resolutions is a homotopy equivalence). Ch. III §1: `H*(G, M)` is the
cohomology of `Hom_G(F, M)` for any projective resolution `F` of `ℤ`, independent of `F`. The
section numbers are those of the book; the statement below was not copied from a scan of it.

## What is stated

The degree-`4` case with trivial coefficients `ℚ/ℤ`, for one chain map `φ : P → B` from a free
resolution `P` (given by finite data) to the bar resolution `B`: if a bar `4`-cocycle `f` pulls back
along `φ` to a coboundary of `P` (mod `ℤ`), then `f` is a coboundary (mod `ℤ`). That is, `φ*` is
injective on `H⁴(G; ℚ/ℤ)`.

The data, for a finite group on `Fin n` with product `mul` and unit `e`:
* `P_k` is free on `r k` generators `e_0, …, e_{r k − 1}`, with `r 0 = 1` and augmentation
  `ε(e_0) = 1`. A chain of `P` is a list of terms `(c, g, i)` standing for `c · g · e_i`.
  `D k j` is `d(e_j)` for the `j`-th generator of `P_{k+1}`; `d` extends `ℤG`-linearly (`dP`).
* `P` is a resolution: `ε ∘ d = 0`, `d ∘ d = 0`, and a `ℤ`-linear contracting homotopy `σ`
  through `P₃`, given on the `ℤ`-basis `g · e_j` by `S k g j ∈ P_{k+1}`, with `σ₋₁(1) = e_0`:
  `dσ + σ₋₁ε = id` on `P₀` and `dσ + σd = id` on `P₁, P₂, P₃`.
* A chain of `B` is a list of terms `(c, g, [g₁, …, gₖ])` standing for `c · g[g₁| … |gₖ]`; `dB` is
  Brown's boundary above. `Φ k j ∈ B_k` is `φ(e_j)`; `φ` extends `ℤG`-linearly (`phiP`).
  `φ(e_0) = [ ]` in degree `0`, and `∂φ = φd` through degree `4`.
* Two chains are equal when every rational functional of the basis takes the same value on them
  (`EqP`, `EqB`): equality of the formal sums.
* A cochain with trivial coefficients is evaluated on `c · g[g₁| … |g₄]` as `c · f(g₁, …, g₄)`
  (`ev4`); on `P₄` it is the vector `(ev4 f (Φ 4 j))_j`, and the coboundary of `η` on `P₃` is
  `j ↦ Σ c · η i` over the terms `(c, g, i)` of `d(e_j)`.

The proof (Brown I.7) builds `ψ : B → P` over the identity with `σ` and a homotopy
`h : id_B ≃ φψ` with the bar contraction `g[g₁| … ] ↦ [g|g₁| … ]`, both through degree `4`; then
`f − ψ*φ*f = δ(h*f) + h*(δf)`, and `h*(δf)` is integral.
-/
namespace ObeliskV6.Cited.Comparison

open ObeliskV6.Cited.PointedMorita

variable {n : Nat}

/-- A chain of a free `ℤG`-module: `(c, g, i)` is `c · g · e_i`. -/
abbrev PChain (n : Nat) := List (Int × Fin n × Nat)

/-- A chain of the bar resolution: `(c, g, [g₁, …, gₖ])` is `c · g[g₁| … |gₖ]`. -/
abbrev BChain (n : Nat) := List (Int × Fin n × List (Fin n))

/-- A rational functional on the `ℤ`-basis `g · e_i`, evaluated on a chain. -/
def evalP (F : Fin n → Nat → Rat) (x : PChain n) : Rat :=
  (x.map fun t => (t.1 : Rat) * F t.2.1 t.2.2).sum

/-- Equal chains of `P`. -/
def EqP (x y : PChain n) : Prop := ∀ F : Fin n → Nat → Rat, evalP F x = evalP F y

/-- A rational functional on the `ℤ`-basis `g[g₁| … |gₖ]`, evaluated on a chain. -/
def evalB (F : Fin n → List (Fin n) → Rat) (x : BChain n) : Rat :=
  (x.map fun t => (t.1 : Rat) * F t.2.1 t.2.2).sum

/-- Equal chains of `B`. -/
def EqB (x y : BChain n) : Prop := ∀ F : Fin n → List (Fin n) → Rat, evalB F x = evalB F y

/-- `c · g · y` for a chain `y` of `P`. -/
def actP (mul : Fin n → Fin n → Fin n) (c : Int) (g : Fin n) (y : PChain n) : PChain n :=
  y.map fun s => (c * s.1, mul g s.2.1, s.2.2)

/-- The differential `P_{k+1} → P_k`, extended `ℤG`-linearly from `d(e_j) = D k j`. -/
def dP (mul : Fin n → Fin n → Fin n) (D : Nat → Nat → PChain n) (k : Nat) (x : PChain n) :
    PChain n :=
  x.flatMap fun t => actP mul t.1 t.2.1 (D k t.2.2)

/-- The contracting homotopy `P_k → P_{k+1}`, extended `ℤ`-linearly from `σ(g · e_j) = S k g j`. -/
def sigP (S : Nat → Fin n → Nat → PChain n) (k : Nat) (x : PChain n) : PChain n :=
  x.flatMap fun t => (S k t.2.1 t.2.2).map fun s => (t.1 * s.1, s.2)

/-- The faces of `[g₁| … |gₖ]` after the first: `Σᵢ (−1)ⁱ [ … |gᵢgᵢ₊₁| … ] + (−1)ᵏ [g₁| … |gₖ₋₁]`. -/
def bdTail (mul : Fin n → Fin n → Fin n) : List (Fin n) → List (Int × List (Fin n))
  | [] => []
  | [_] => [(-1, [])]
  | a :: b :: rest => (-1, mul a b :: rest) :: (bdTail mul (b :: rest)).map fun s => (-s.1, a :: s.2)

/-- The bar boundary (Brown I.5), extended `ℤG`-linearly. -/
def dB (mul : Fin n → Fin n → Fin n) (x : BChain n) : BChain n :=
  x.flatMap fun t => match t.2.2 with
    | [] => []
    | a :: rest =>
      (t.1, mul t.2.1 a, rest) :: (bdTail mul (a :: rest)).map fun s => (t.1 * s.1, t.2.1, s.2)

/-- `c · g · y` for a chain `y` of `B`. -/
def actB (mul : Fin n → Fin n → Fin n) (c : Int) (g : Fin n) (y : BChain n) : BChain n :=
  y.map fun s => (c * s.1, mul g s.2.1, s.2.2)

/-- A chain map on one degree, extended `ℤG`-linearly from `φ(e_i) = Φk i`. -/
def phiP (mul : Fin n → Fin n → Fin n) (Φk : Nat → BChain n) (x : PChain n) : BChain n :=
  x.flatMap fun t => actB mul t.1 t.2.1 (Φk t.2.2)

/-- A 4-cochain read on a symbol `[g₁|g₂|g₃|g₄]`, `0` on symbols of other lengths. -/
def f4 (f : Fin n → Fin n → Fin n → Fin n → Rat) : List (Fin n) → Rat
  | [a, b, c, d] => f a b c d
  | _ => 0

/-- A 4-cochain with trivial coefficients, evaluated on a bar chain. -/
def ev4 (f : Fin n → Fin n → Fin n → Fin n → Rat) (x : BChain n) : Rat :=
  evalB (fun _ t => f4 f t) x

/-- **Brown, *Cohomology of Groups*, I.5, I.7 and III.1, in degree `4` with coefficients `ℚ/ℤ`:**
for a free resolution `P` with a contracting homotopy through `P₃` and a chain map `φ : P → B` over
the identity through degree `4`, a bar 4-cocycle whose pullback is a coboundary of `P` is a
coboundary. -/
def ComparisonH4 (mul : Fin n → Fin n → Fin n) (e : Fin n) : Prop :=
  ∀ (r : Nat → Nat) (D : Nat → Nat → PChain n) (S : Nat → Fin n → Nat → PChain n)
    (Φ : Nat → Nat → BChain n),
    -- a group
    (∀ a b c, mul (mul a b) c = mul a (mul b c)) → (∀ a, mul e a = a ∧ mul a e = a) →
    (∀ a, ∃ b, mul a b = e ∧ mul b a = e) →
    -- a free complex with augmentation
    r 0 = 1 → (∀ k j, j < r (k + 1) → ∀ t ∈ D k j, t.2.2 < r k) →
    (∀ j, j < r 1 → evalP (fun _ _ => 1) (D 0 j) = 0) →
    (∀ k j, j < r (k + 2) → EqP (dP mul D k (D (k + 1) j)) []) →
    -- a contracting homotopy through `P₃`
    (∀ k g j, j < r k → ∀ t ∈ S k g j, t.2.2 < r (k + 1)) →
    (∀ g, EqP (dP mul D 0 (S 0 g 0) ++ [(1, e, 0)]) [(1, g, 0)]) →
    (∀ k g j, k < 3 → j < r (k + 1) →
      EqP (dP mul D (k + 1) (S (k + 1) g j) ++ sigP S k (dP mul D k [(1, g, j)])) [(1, g, j)]) →
    -- a chain map over the identity of `ℤ`, through degree `4`
    EqB (Φ 0 0) [(1, e, [])] → (∀ k j, j < r k → ∀ t ∈ Φ k j, t.2.2.length = k) →
    (∀ k j, k < 4 → j < r (k + 1) → EqB (dB mul (Φ (k + 1) j)) (phiP mul (Φ k) (D k j))) →
    -- the pullback of a cocycle is a coboundary mod `ℤ`, so the cocycle is one
    ∀ f, CocycleQZ mul f →
      (∃ η : Nat → Rat, ∀ j, j < r 4 →
        ∃ m : Int, ev4 f (Φ 4 j) - evalP (fun _ i => η i) (D 3 j) = m) →
      TrivialOn mul (fun _ => true) f

end ObeliskV6.Cited.Comparison
