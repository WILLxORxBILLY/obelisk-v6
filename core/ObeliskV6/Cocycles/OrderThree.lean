/-!
# Cocycles — what pairwise data cannot see on three sites

Lean core only. **Carried into v6** from `order3-contextuality-holonomy.md` (a v3-era synthesis,
found in Will's Mac Downloads on 7 December 2026; archived on obelisk-v5 branch
`archive/mac-folders-20261207`, path `tree/Downloads/`). That note lists six "order-3" results
and marks them proved; none had been compiled. Three are finite facts and are proved here.

Proved here (ESTABLISHED LITERATURE in each case; these are the finite cores):
1. `pairwise_kernel`, `parity_in_kernel`: an integer weight on `{0,1}³` whose three pairwise
   marginals all vanish is a multiple of the parity vector `(−1)^{a+b+c}`, and the parity vector
   has vanishing pairwise marginals. So the pairwise-marginal map has a kernel of dimension one.
   (The linear algebra behind Abramsky–Brandenburger sheaf contextuality, 2011.)
2. `xor_pairwise_blind`, `xor_triple_differs`: the uniform weight on the eight triples and the
   weight on the four even-parity triples (`c = a xor b`) have equal pairwise marginals and
   differ on a triple. Pairwise statistics cannot tell three independent fair bits from a XOR
   triple.
3. `chi_gauge_invariant`, `tree_gauges_trivial`, `frustrated_not_trivial`: on a 3-cycle with
   signed edges, the product of the three signs is unchanged by every one of the 8 vertex flips;
   any two edges (a tree) can be flipped to `+1`; a cycle with sign product `−1` cannot.
   (Toulouse frustration, 1977.)

Not proved here, from the same note: the double-commutator holonomy term, the connected
information `κ₃ = 1` bit (that needs logarithms, so it would belong in `Analysis`), and the
minimum stabiliser weight 3 of planar surface codes.

Not adopted: the note's "experimental mandate" (every `lab/` test must work at order ≥ 3) was a
v3-era proposal. It is recorded in `OPEN.md`, not ruled. How these facts bear on
`Obelisk.Readings.SetpointPairing` (where one-body records are equal) is open.
-/

namespace ObeliskV6.Cocycles.OrderThree

/-- The parity sign `(−1)^{a+b+c}` of a triple of bits. -/
def par (a b c : Bool) : Int := if (a ^^ b ^^ c) then -1 else 1

/-- An integer weight on three bits with zero pairwise marginals is a multiple of the parity. -/
theorem pairwise_kernel (f : Bool → Bool → Bool → Int)
    (h12 : ∀ a b, f a b false + f a b true = 0)
    (h13 : ∀ a c, f a false c + f a true c = 0)
    (h23 : ∀ b c, f false b c + f true b c = 0) :
    ∀ a b c, f a b c = par a b c * f false false false := by
  have e1 := h12 false false; have e2 := h12 false true
  have e3 := h12 true false;  have e4 := h12 true true
  have e5 := h13 false false; have e6 := h13 false true
  have e7 := h13 true false;  have e8 := h13 true true
  have e9 := h23 false false; have e10 := h23 false true
  have e11 := h23 true false; have e12 := h23 true true
  intro a b c
  cases a <;> cases b <;> cases c <;> simp [par] <;> omega

/-- The parity vector has zero pairwise marginals. -/
theorem parity_in_kernel :
    (∀ a b, par a b false + par a b true = 0) ∧
    (∀ a c, par a false c + par a true c = 0) ∧
    (∀ b c, par false b c + par true b c = 0) := by decide

/-- Uniform weight on the eight triples. -/
def uniform (_ _ _ : Bool) : Nat := 1
/-- Weight 2 on the four triples with `c = a xor b`, 0 elsewhere. -/
def xorW (a b c : Bool) : Nat := if c == (a ^^ b) then 2 else 0

/-- The two weights have the same three pairwise marginals. -/
theorem xor_pairwise_blind :
    (∀ a b, uniform a b false + uniform a b true = xorW a b false + xorW a b true) ∧
    (∀ a c, uniform a false c + uniform a true c = xorW a false c + xorW a true c) ∧
    (∀ b c, uniform false b c + uniform true b c = xorW false b c + xorW true b c) := by decide

/-- They differ on a triple. -/
theorem xor_triple_differs : uniform false false true ≠ xorW false false true := by decide

/-- Edge signs as bits (`true` = −1); the cycle sign is their xor. -/
def chi (c12 c23 c31 : Bool) : Bool := c12 ^^ c23 ^^ c31

/-- A vertex flip `g` changes the sign of edge `ij` by `g i xor g j`. -/
def flip (gi gj c : Bool) : Bool := c ^^ gi ^^ gj

theorem chi_gauge_invariant : ∀ g1 g2 g3 c12 c23 c31 : Bool,
    chi (flip g1 g2 c12) (flip g2 g3 c23) (flip g3 g1 c31) = chi c12 c23 c31 := by decide

theorem tree_gauges_trivial : ∀ c12 c23 : Bool, ∃ g1 g2 g3 : Bool,
    flip g1 g2 c12 = false ∧ flip g2 g3 c23 = false := by decide

theorem frustrated_not_trivial : ∀ c12 c23 c31 : Bool, chi c12 c23 c31 = true →
    ¬ ∃ g1 g2 g3 : Bool, flip g1 g2 c12 = false ∧ flip g2 g3 c23 = false ∧
      flip g3 g1 c31 = false := by decide

end ObeliskV6.Cocycles.OrderThree
