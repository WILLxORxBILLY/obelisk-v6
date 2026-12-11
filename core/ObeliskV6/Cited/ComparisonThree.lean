import ObeliskV6.Cited.Comparison

/-!
# Cited — group cohomology does not depend on the free resolution (degree 3, `ℚ/ℤ`)

Lean core only. Rules of the layer as in `Cited.ENO`: a cited fact is a `def … : Prop`, never an
`axiom`; a theorem that uses it takes it as a hypothesis.

## The source

**K. S. Brown, *Cohomology of Groups*, GTM 87 (Springer, 1982).** Ch. I §5 (the bar resolution),
Ch. I §7 (the fundamental lemma: a chain map over the identity of `ℤ` between two projective
resolutions is a homotopy equivalence), Ch. III §1 (`H*(G, M)` is the cohomology of `Hom_G(F, M)`
for any projective resolution `F` of `ℤ`). The same source as `Cited.Comparison`, which states the
degree-`4` case; this file states the degree-`3` case. The section numbers are those of the book;
the statement below was not copied from a scan of it.

## What is stated

The degree-`3` case with trivial coefficients `ℚ/ℤ`, for one chain map `φ : P → B` from a free
resolution `P` (finite data, in the conventions of `Cited.Comparison`) to the bar resolution `B`: if
a bar `3`-cocycle `f` (mod `ℤ`) pulls back along `φ` to a coboundary of `P` (mod `ℤ`), then `f` is
a coboundary (mod `ℤ`). That is, `φ*` is injective on `H³(G; ℚ/ℤ)`.

The hypotheses are those of `Cited.Comparison.ComparisonH4` one degree lower: a contracting
homotopy through `P₂` and a chain map through degree `3`. The proof (Brown I.7) builds
`ψ : B → P` over the identity with `σ` and a homotopy `h : id_B ≃ φψ` with the bar contraction,
both through degree `3`; then `f − ψ*φ*f = δ(h*f) + h*(δf)`, and `h*(δf)` is integral.
-/
namespace ObeliskV6.Cited.ComparisonThree

open ObeliskV6.Cited.PointedMorita
open ObeliskV6.Cited.Comparison

variable {n : Nat}

/-- A 3-cochain read on a symbol `[g₁|g₂|g₃]`, `0` on symbols of other lengths. -/
def f3 (f : Fin n → Fin n → Fin n → Rat) : List (Fin n) → Rat
  | [a, b, c] => f a b c
  | _ => 0

/-- A 3-cochain with trivial coefficients, evaluated on a bar chain. -/
def ev3 (f : Fin n → Fin n → Fin n → Rat) (x : BChain n) : Rat :=
  evalB (fun _ t => f3 f t) x

/-- The coboundary of a 2-cochain with trivial coefficients. -/
def cob2 (mul : Fin n → Fin n → Fin n) (η : Fin n → Fin n → Rat) (g h k : Fin n) : Rat :=
  η h k - η (mul g h) k + η g (mul h k) - η g h

/-- **Brown, *Cohomology of Groups*, I.5, I.7 and III.1, in degree `3` with coefficients `ℚ/ℤ`:**
for a free resolution `P` with a contracting homotopy through `P₂` and a chain map `φ : P → B` over
the identity through degree `3`, a bar 3-cocycle whose pullback is a coboundary of `P` is a
coboundary. -/
def ComparisonH3 (mul : Fin n → Fin n → Fin n) (e : Fin n) : Prop :=
  ∀ (r : Nat → Nat) (D : Nat → Nat → PChain n) (S : Nat → Fin n → Nat → PChain n)
    (Φ : Nat → Nat → BChain n),
    -- a group
    (∀ a b c, mul (mul a b) c = mul a (mul b c)) → (∀ a, mul e a = a ∧ mul a e = a) →
    (∀ a, ∃ b, mul a b = e ∧ mul b a = e) →
    -- a free complex with augmentation
    r 0 = 1 → (∀ k j, j < r (k + 1) → ∀ t ∈ D k j, t.2.2 < r k) →
    (∀ j, j < r 1 → evalP (fun _ _ => 1) (D 0 j) = 0) →
    (∀ k j, j < r (k + 2) → EqP (dP mul D k (D (k + 1) j)) []) →
    -- a contracting homotopy through `P₂`
    (∀ k g j, j < r k → ∀ t ∈ S k g j, t.2.2 < r (k + 1)) →
    (∀ g, EqP (dP mul D 0 (S 0 g 0) ++ [(1, e, 0)]) [(1, g, 0)]) →
    (∀ k g j, k < 2 → j < r (k + 1) →
      EqP (dP mul D (k + 1) (S (k + 1) g j) ++ sigP S k (dP mul D k [(1, g, j)])) [(1, g, j)]) →
    -- a chain map over the identity of `ℤ`, through degree `3`
    EqB (Φ 0 0) [(1, e, [])] → (∀ k j, j < r k → ∀ t ∈ Φ k j, t.2.2.length = k) →
    (∀ k j, k < 3 → j < r (k + 1) → EqB (dB mul (Φ (k + 1) j)) (phiP mul (Φ k) (D k j))) →
    -- the pullback of a cocycle is a coboundary mod `ℤ`, so the cocycle is one
    ∀ f : Fin n → Fin n → Fin n → Rat, (∀ g h k l, ∃ z : Int, cob3 mul f g h k l = z) →
      (∃ η : Nat → Rat, ∀ j, j < r 3 →
        ∃ m : Int, ev3 f (Φ 3 j) - evalP (fun _ i => η i) (D 2 j) = m) →
      ∃ η : Fin n → Fin n → Rat, ∀ g h k, ∃ m : Int, f g h k - cob2 mul η g h k = m

end ObeliskV6.Cited.ComparisonThree
