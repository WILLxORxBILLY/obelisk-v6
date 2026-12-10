import ObeliskV6.Bridges.WindingReversal
import ObeliskV6.Cited.TwistDefects

/-!
# Join: the gauged mirror's nine anyons in the derivation's words, and the Lagrangians that survive

Lean core only. Under `Cited.TwistDefects.GaugedMirror` (Barkeshli–Bonderson–Cheng–Wang
§XI.I.2, quoted there), gauging the mirror `e ↔ m` of the toric code with `κ_σ = 1` gives
`Ising ⊠ Ising‾`. This module names its nine anyons `(a, b)`, `a, b ∈ {1, ψ, σ}` (`0, 1, 2`), in
the derivation's words, and finds the condensable sets that survive. Twists are in units of
`1/16`: `h(1) = 0`, `h(ψ) = 8`, `h(σ) = 1` on the left, negated on the right (`tw`). Dimensions are
in `ℤ[√2]`, as `(integer part, √2 part)` (`dimP`).

**1. Back to the toric code (the gauge charge condensed).** `(ψ, ψ)` is the boson `gaugeCharge`.
* `unconfined_iff`: `(a, b)` braids trivially with it exactly when `a` and `b` are both `σ` or
  both not `σ`.
* `toWord`: on the unconfined anyons other than `(σ, σ)`, fusing with the gauge charge identifies
  `(1, 1) ~ (ψ, ψ)` with the vacuum and `(1, ψ) ~ (ψ, 1)` with the interior word `XZ` (the fermion
  `f`). `toWord_twist`: the twist is the toric code's `q` of that word.
* `σσ_fixed`: `(σ, σ)` is fixed by the gauge charge, has twist `0` and dimension `2`. It is the sum
  of the two exterior words `X`, `Z` (`e`, `m`, both bosons). The mirror exchanges them, so after
  gauging they are one anyon. Splitting it back into `X` and `Z` is the ungauging. This is the
  fixed-point splitting that fusion rules alone do not show, and it is stated here, not derived.
* `defects`: the confined anyons are the four with exactly one `σ`, in two classes under the gauge
  charge, `{(σ, 1), (σ, ψ)}` and `{(1, σ), (ψ, σ)}`. Each class has dimension `√2`, and their twists
  are `±e^{±iπ/8}`. These are the twist defects `σ±` of `Bridges.TwistDefects`, as in the quoted
  identification `(I_L, σ_R) = (σ+, +)`, `(σ_L, I_R) = (σ−, +)`.

**2. Which Lagrangians survive.** A Lagrangian algebra of a modular category contains the vacuum
and consists of bosons. Its multiplicity vector `n` is a modular invariant: `S n = n` and
`T n = n`. Here `S = S^Ising ⊗ S^Ising` (real), with `4S` having entries in `ℤ[√2]` (`S4`).
* `bosonic_lagrangian_unique`: among all `2⁹` multiplicity-free vectors, exactly one contains the
  vacuum, consists of bosons and is fixed by `S`: `{(1, 1), (ψ, ψ), (σ, σ)}`.

The support of a Lagrangian algebra need not be closed under fusion: `(σ, σ) × (σ, σ)` contains
`(1, ψ)`. Among the invertible anyons, where closure is the right test:
* `fermionic_lagrangian_unique`: exactly one set of invertible anyons contains the vacuum, is
  closed under fusion, has twists in `{0, 1/2}` with at least one fermion, and has total dimension
  `4`. It is `{(1, 1), (ψ, ψ), (1, ψ), (ψ, 1)}`.

In the derivation's words, the toric code has two bosonic Lagrangians, `⟨X⟩` and `⟨Z⟩`
(`OneFormSandwich.quadratic_lagrangians`), and one spin Lagrangian, `⟨XZ⟩`. The mirror exchanges
the first two and fixes the third (`WindingReversal.rev_is_em`). After gauging:
* the bosonic Lagrangian lies over `(σ, σ) = X + Z`. Neither `⟨X⟩` nor `⟨Z⟩` survives alone; the
  pair survives as one boundary, the one the mirror cannot tell apart.
* the fermionic one lies over `(1, ψ) = XZ`. The spin boundary, which the mirror fixes, survives as
  itself.

What is exact here: the twists, the dimensions, the `S`-matrix test and the search over all `512`
sets. These are necessary conditions. That the bosonic set carries a Lagrangian algebra (the
diagonal one) is standard and is not cited here. The identification of each anyon with a word goes
through the quoted correspondence of the gauged anyons with defects and charges.
-/
namespace ObeliskV6.Bridges.GaugedMirror

open ObeliskV6.Cocycles.Z2xZ2
open ObeliskV6.Bridges.OneFormSandwich

/-- Ising labels: `0 = 1`, `1 = ψ`, `2 = σ`. -/
abbrev I3 := Fin 3

/-- Ising fusion: the outcomes of `a × b`. -/
def ifuse (a b : I3) : List I3 :=
  match a.val, b.val with
  | 0, _ => [b]
  | _, 0 => [a]
  | 1, 1 => [0]
  | 1, 2 => [2]
  | 2, 1 => [2]
  | _, _ => [0, 1]

/-- Left twist, units of `1/16`. -/
def h (a : I3) : Nat := if a.val = 0 then 0 else if a.val = 1 then 8 else 1

abbrev P := I3 × I3

def tw (p : P) : Nat := (h p.1 + 16 - h p.2) % 16

/-- Number of `σ`'s; the dimension is `√2` to that power. -/
def nsig (p : P) : Nat := (if p.1.val = 2 then 1 else 0) + (if p.2.val = 2 then 1 else 0)

/-- Dimension in `ℤ[√2]` as (integer part, `√2` part). -/
def dimP (p : P) : Nat × Nat := if nsig p = 0 then (1, 0) else if nsig p = 1 then (0, 1) else (2, 0)

def all9 : List P := [0, 1, 2].flatMap fun (a : I3) => [0, 1, 2].map fun (b : I3) => (a, b)

def pfuse (p q : P) : List P := (ifuse p.1 q.1).flatMap fun a => (ifuse p.2 q.2).map fun b => (a, b)

/-! ## 1. Back to the toric code -/

def gaugeCharge : P := (1, 1)

/-- Monodromy of `ψ` with `a` on one side: `−1` exactly for `σ`. -/
def unconfined (p : P) : Bool := (p.1.val == 2) == (p.2.val == 2)

theorem gaugeCharge_boson : tw gaugeCharge = 0 := by decide

theorem unconfined_iff : ∀ p ∈ all9,
    unconfined p = ((p.1.val == 2 && p.2.val == 2) || (p.1.val != 2 && p.2.val != 2)) := by decide

/-- The word over an unconfined anyon other than `(σ, σ)`. -/
def toWord (p : P) : G := if p.1 == p.2 then zero else LadderBoundaries.gXZ

theorem toWord_twist : ∀ p ∈ all9, unconfined p → nsig p = 0 → tw p = 8 * (qf (toWord p)).toNat := by
  decide

theorem gauge_identifies : pfuse (0, 0) gaugeCharge = [(1, 1)] ∧ pfuse (0, 1) gaugeCharge = [(1, 0)] := by
  decide

theorem σσ_fixed : pfuse (2, 2) gaugeCharge = [(2, 2)] ∧ tw (2, 2) = 0 ∧ dimP (2, 2) = (2, 0) := by
  decide

theorem defects :
    (all9.filter (fun p => !unconfined p)) = [(0, 2), (1, 2), (2, 0), (2, 1)] ∧
    pfuse (2, 0) gaugeCharge = [(2, 1)] ∧ pfuse (0, 2) gaugeCharge = [(1, 2)] ∧
    dimP (2, 0) = (0, 1) ∧ dimP (0, 2) = (0, 1) ∧
    tw (2, 0) = 1 ∧ tw (2, 1) = 9 ∧ tw (0, 2) = 15 ∧ tw (1, 2) = 7 := by
  decide

/-! ## 2. Which Lagrangians survive -/

/-- The subset of `all9` picked by a 9-bit mask. -/
def subsetOf (m : Nat) : List P := (all9.zip (List.range 9)).filterMap
  fun (p, i) => if m.testBit i then some p else none

def closed (s : List P) : Bool := s.all fun p => s.all fun q => (pfuse p q).all (s.contains ·)

def totalDim (s : List P) : Nat × Nat := s.foldl (fun acc p => (acc.1 + (dimP p).1, acc.2 + (dimP p).2)) (0, 0)

/-- `2 S^Ising` in `ℤ[√2]`, as (integer part, `√2` part). -/
def s2 (a b : I3) : Int × Int :=
  match a.val, b.val with
  | 2, 2 => (0, 0)
  | 2, 1 => (0, -1) | 1, 2 => (0, -1)
  | 2, 0 => (0, 1) | 0, 2 => (0, 1)
  | _, _ => (1, 0)

def zmul (x y : Int × Int) : Int × Int := (x.1 * y.1 + 2 * x.2 * y.2, x.1 * y.2 + x.2 * y.1)

/-- `4 S` of `Ising ⊠ Ising‾` (`S^Ising` is real, so the bar does not change it). -/
def S4 (p q : P) : Int × Int := zmul (s2 p.1 q.1) (s2 p.2 q.2)

/-- `S n = n` for the 0/1 vector of `s`. -/
def sInv (s : List P) : Bool := all9.all fun p =>
  let v := s.foldl (fun acc q => (acc.1 + (S4 p q).1, acc.2 + (S4 p q).2)) ((0 : Int), (0 : Int))
  v == (if s.contains p then (4, 0) else (0, 0))

def bosonicCand (s : List P) : Bool := s.contains (0, 0) && s.all (fun p => tw p == 0) && sInv s

def fermionicCand (s : List P) : Bool :=
  s.contains (0, 0) && s.all (fun p => nsig p == 0) && closed s && s.all (fun p => tw p == 0 || tw p == 8) &&
    s.any (fun p => tw p == 8) && totalDim s == (4, 0)

theorem bosonic_lagrangian_unique :
    ((List.range 512).map subsetOf).filter bosonicCand = [[(0, 0), (1, 1), (2, 2)]] := by
  decide +kernel

theorem fermionic_lagrangian_unique :
    ((List.range 512).map subsetOf).filter fermionicCand = [[(0, 0), (0, 1), (1, 0), (1, 1)]] := by
  decide +kernel

end ObeliskV6.Bridges.GaugedMirror
