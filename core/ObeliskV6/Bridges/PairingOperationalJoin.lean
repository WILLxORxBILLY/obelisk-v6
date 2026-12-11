import Obelisk.Readings.Pairing.PairingIsingNormalized
import Obelisk.Readings.Pairing.PairingIsingBasis
import Obelisk.Readings.Pairing.PairingIsingEndpoints
import ObeliskV6.Bridges.PairingLoopSemantics
import ObeliskV6.Bridges.Information.MemoryInvariant

/-!
# Explicit pairing coordinates and the selected local operational model

Checked with Lean 4.36 in the standalone core package.
This module supplies the coordinate definitions and local joins. The all-size
Gram factorization for these definitions is proved in PairingIsingGram.
No guard or WALL registration is performed here.

The stated choice is delta² = 2 with the positive-real interpretation of delta
reserved for an ordered extension. Vacuum paths have odd heights 1, internal
even heights 0 or 2, and both endpoint heights 0. The scaled matching vector is
delta^(number of even left endpoints) times its arc-compatibility indicator.
Its level-m form is delta^(-m) times the ordinary coordinate pairing.

The finite identities below compare that concrete construction with the actual
PairingGram loop tables at two and three cells. The local channel signs join the
existing memory invariant, and their traceless symmetric matrices give an
explicit two-dimensional tangent / three-dimensional Jordan model.

This is a declared local instance. No claim is made that operational axioms
select it uniquely, or that the fixed-vacuum representation is a faithful
realization of the entire diagram category.
-/

namespace ObeliskV6.Bridges.PairingOperationalJoin

open Obelisk.Readings.Pairing.PairingIsing
open Obelisk.Readings.Pairing.PairingIsing.Scalar
open ObeliskV6.Bridges.PairingGram
open ObeliskV6.Forms.HarmonicQuadruple (M2)

open ObeliskV6.Bridges.Information

/-- Even vertex v has an internal bit exactly for 0 < v < m. -/
def evenHeight (m : Nat) (x : Cube (m - 1)) (v : Nat) : Nat :=
  if h : 0 < v ∧ v < m then
    if x ⟨v - 1, by omega⟩ then 2 else 0
  else 0

def pathHeight (m : Nat) (x : Cube (m - 1)) (k : Nat) : Nat :=
  if k % 2 = 0 then evenHeight m x (k / 2) else 1

def arcCompatible (m : Nat) (p : Pairing) (x : Cube (m - 1))
    (i : Nat) : Bool :=
  if i < partner p i then
    pathHeight m x i == pathHeight m x (partner p i + 1) &&
      pathHeight m x (i + 1) == pathHeight m x (partner p i)
  else true

def compatible (m : Nat) (p : Pairing) (x : Cube (m - 1)) : Bool :=
  (List.range p.length).all (arcCompatible m p x)

def evenLeftCount (p : Pairing) : Nat :=
  ((List.range p.length).filter
    (fun i => i < partner p i && i % 2 == 0)).length

/-- Total on lists; matching theorems additionally require valid size and planarity. -/
def pairingState (m : Nat) (p : Pairing) : Cube (m - 1) → Scalar :=
  fun x => if compatible m p x then delta ^ evenLeftCount p else 0

def pairingGram (m : Nat) (p q : Pairing) : Scalar :=
  metricWeight m *
    Endpoint.cubeSum (m - 1) (fun x => pairingState m p x * pairingState m q x)

def coordinateGramTable (m : Nat) (ps : List Pairing) : List (List Scalar) :=
  ps.map fun p => ps.map fun q => pairingGram m p q

def exactLoopGramTable (ps : List Pairing) : List (List Scalar) :=
  ps.map fun p => ps.map fun q => delta ^ loops p q

/-- Vacuum normalization uses no internal bits and no arcs. -/
theorem vacuum_gram : pairingGram 0 [] [] = 1 := by decide +kernel

/-- Exact agreement with the repository's original two-cell table. -/
theorem two_cell_gram :
    coordinateGramTable 2 [p₁, p₂] = exactLoopGramTable [p₁, p₂] := by
  decide +kernel

/-- Exact agreement with every entry of the original three-cell table. -/
theorem three_cell_gram :
    coordinateGramTable 3 (ncPairings 6) =
      exactLoopGramTable (ncPairings 6) := by
  decide +kernel

abbrev Vec := Scalar × Scalar

def local₁ : Vec := (2, 0)
def local₂ : Vec := (delta, delta)

theorem two_cell_coordinates :
    (pairingState 2 p₁ (fun _ => false),
      pairingState 2 p₁ (fun _ => true)) = local₁ ∧
    (pairingState 2 p₂ (fun _ => false),
      pairingState 2 p₂ (fun _ => true)) = local₂ := by
  decide +kernel

def localForm (u v : Vec) : Scalar :=
  metricWeight 2 * (u.1 * v.1 + u.2 * v.2)

theorem local_gram_values :
    localForm local₁ local₁ = 2 ∧
    localForm local₁ local₂ = delta ∧
    localForm local₂ local₂ = 2 := by
  decide +kernel

/-- The two line projectors are rational even though delta is not rational. -/
def projectZ (v : Vec) : Vec := (v.1, 0)
def projectX (v : Vec) : Vec :=
  (ofRat (1 / 2) * (v.1 + v.2), ofRat (1 / 2) * (v.1 + v.2))

def channelZ (v : Vec) : Vec := (v.1, -v.2)
def channelX (v : Vec) : Vec := (v.2, v.1)

/-- The local change of channel basis. -/
def recouple (v : Vec) : Vec :=
  (invDelta * (v.1 + v.2), invDelta * (v.1 - v.2))

theorem recouple_involution (v : Vec) : recouple (recouple v) = v := by
  apply Prod.ext <;> simp only [recouple]
  all_goals
    have h := invDelta_square
    grind

theorem recouple_isometry (u v : Vec) :
    localForm (recouple u) (recouple v) = localForm u v := by
  simp only [localForm, recouple]
  have h := invDelta_square
  grind

theorem recouple_channels (v : Vec) :
    recouple (channelZ (recouple v)) = channelX v := by
  apply Prod.ext <;> simp only [recouple, channelZ, channelX]
  all_goals
    have h := invDelta_square
    grind

theorem local_anticommutator (v : Vec) :
    ((channelZ (channelX v)).1 + (channelX (channelZ v)).1,
      (channelZ (channelX v)).2 + (channelX (channelZ v)).2) = (0, 0) := by
  apply Prod.ext <;> simp only [channelZ, channelX] <;> grind

def Z : M2 Rat := ⟨1, 0, 0, -1⟩
def X : M2 Rat := ⟨0, 1, 1, 0⟩
def PZ : M2 Rat := ⟨1, 0, 0, 0⟩
def PX : M2 Rat := ⟨1 / 2, 1 / 2, 1 / 2, 1 / 2⟩

def matrixAction (A : M2 Rat) (v : Vec) : Vec :=
  (ofRat A.a * v.1 + ofRat A.b * v.2,
    ofRat A.c * v.1 + ofRat A.d * v.2)

theorem rational_sign_actions (v : Vec) :
    matrixAction Z v = channelZ v ∧ matrixAction X v = channelX v := by
  constructor
  all_goals
    apply Prod.ext <;>
      simp only [matrixAction, Z, X, channelZ, channelX,
        ofRat_zero, ofRat_one, ofRat_neg] <;> grind

theorem rational_projector_actions (v : Vec) :
    matrixAction PZ v = projectZ v ∧ matrixAction PX v = projectX v := by
  constructor
  all_goals
    apply Prod.ext <;>
      simp only [matrixAction, PZ, PX, projectZ, projectX,
        ofRat_zero, ofRat_one] <;> grind

theorem channel_signs_from_projectors :
    MemoryInvariant.shift 2 (-1) PZ = Z ∧ MemoryInvariant.shift 2 (-1) PX = X := by
  decide +kernel

theorem channels_are_dualities : MemoryInvariant.IsDuality Z ∧ MemoryInvariant.IsDuality X :=
  ⟨⟨by decide +kernel, by decide +kernel⟩,
    ⟨by decide +kernel, by decide +kernel⟩⟩

/-- The existing invariant, evaluated on the actual local channel signs. -/
theorem channel_memory_ising : MemoryInvariant.g Z X = 0 ∧ MemoryInvariant.inv Z X = 2 := by
  decide +kernel

/-- Polynomial form of I = 4/delta²; no unsupported Scalar division instance. -/
theorem memory_matches_loop_parameter :
    ofRat (MemoryInvariant.inv Z X) * delta * delta = 4 := by
  rw [channel_memory_ising.2, ofRat_two]
  have h := delta_sq
  grind

/-- A declared traceless symmetric tangent chart. -/
def tangent (a b : Rat) : M2 Rat := ⟨a, b, b, -a⟩

theorem tangent_spanned_by_channels (a b : Rat) :
    tangent a b = MemoryInvariant.add (MemoryInvariant.shift a 0 Z) (MemoryInvariant.shift b 0 X) := by
  simp only [tangent, Z, X, MemoryInvariant.add, MemoryInvariant.shift, M2.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem tangent_complete (A : M2 Rat)
    (hSymm : A.b = A.c) (hTrace : MemoryInvariant.trace A = 0) :
    A = tangent A.a A.b := by
  cases A with
  | mk a b c d =>
    simp only [MemoryInvariant.trace] at hTrace
    simp only at hSymm
    simp only [tangent, M2.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

def jordan (A B : M2 Rat) : M2 Rat :=
  MemoryInvariant.shift (1 / 2) 0 (MemoryInvariant.add (A.mul B) (B.mul A))

def observable (t a b : Rat) : M2 Rat := ⟨t + a, b, b, t - a⟩

/-- The selected symmetric 2x2 Jordan model has the explicit spin-factor product. -/
theorem observable_jordan (t a b s c d : Rat) :
    jordan (observable t a b) (observable s c d) =
      observable (t * s + a * c + b * d)
        (t * c + s * a) (t * d + s * b) := by
  simp only [jordan, observable, MemoryInvariant.shift, MemoryInvariant.add, M2.mul, M2.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-!
## The general matching factorization

PairingIsingGram.pairingGram_eq_loop_power proves, for valid noncrossing
partner lists p,q of length 2*m,

  pairingGram m p q = delta ^ PairingGram.loops p q.

The implementation follows the concrete induction below.

1. PairingCapSurgery proves that noncrossing arc interiors are closed,
   compatible paths return across closed endpoint intervals, and a nonempty
   noncrossing matching has an adjacent cup. It also proves endpoint parity.

2. Its actual skip/drop/splice/cap operations delete adjacent endpoints and
   join their old partners when needed. Validity and noncrossing are preserved.

3. PairingCapWeights proves the exact even-left count changes. A shared cup
   contributes [r even]; a nonshared cap contributes [r odd].

4. PairingPathInsertion translates arbitrary-position Boolean insertions into
   the height detours of PairingCapSurgery. It proves every surviving fiber:
   one constrained bit for an even cup; two odd bit choices for a shared cup;
   one odd bit choice for a nonshared cap. Incompatible reduced paths give no
   contribution. The nonshared support proof uses closed-interval return.

5. PairingLoopSemantics proves that the EXISTING counter counts component
   classes. PairingCapLoops then proves that shared deletion removes one
   isolated component, whereas nonshared contraction preserves components.

6. PairingGramStep combines the actual coordinate fiber sums with the weight
   recurrences. PairingGramRecursion supplies checked zero/one-cell bases and
   structural induction. PairingIsingGram performs the final instantiation.

The all-size equality is an exact factorization over Scalar. Under delta's
positive-real interpretation it yields positive semidefinite loop Gram
matrices. The explicit interval-state inverse in PairingIsingBasis is a
separate constructive basis result; identifying those states with actual raw
interval pairings is the remaining step toward an exact rank theorem.

The vacuum representation is not faithful on every rectangular diagram
space. At two endpoints e_1 = delta I, so I - invDelta*e_1 acts by zero although
its bent four-endpoint cup state is nonzero. A faithful tensor realization
must retain the additional endpoint charge sectors.
-/

end ObeliskV6.Bridges.PairingOperationalJoin
