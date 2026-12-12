import ObeliskV6.Bridges.ClassicalCrossing
import ObeliskV6.Bridges.CrossedJunction
import ObeliskV6.Bridges.GaugedMirror
import ObeliskV6.Bridges.JunctionPair
import ObeliskV6.Bridges.MirrorFusion
import ObeliskV6.Bridges.TwistIsing

/-!
# Join: finite labelling uniqueness across `GaugedMirror`, `TwistIsing`, `MirrorFusion`, `ClassicalCrossing`, `CrossedJunction`, and `JunctionPair`

Lean core only. Proves the finite forcing / symmetry-orbit theorems for six further "chosen,
derivable" rows of the forced-or-chosen audit:

**Forced (or forced up to the stated symmetry):**
1. **`GaugedMirror` (`gaugedMirror_bosons_forced`).** Among all `9` simple anyons of
   `Ising ⊠ Ising‾`, `(1, 1) = (ψ, ψ)` (`gaugeCharge`) is the **unique** nontrivial invertible
   boson (`p ≠ (0, 0)`, `nsig p = 0`, `tw p = 0`), `(2, 2) = (σ, σ)` is the **unique**
   non-invertible boson (`nsig p ≠ 0`, `tw p = 0`), and `{(0, 1), (1, 0)}` are the **unique**
   unconfined fermions (`unconfined p = true`, `tw p = 8`). Thus `gaugeCharge`, `(σ, σ)`, and
   `toWord` have zero free labelling choice.
2. **`TwistIsing` (`twistIsing_hom_forced_up_to_em`).** Among all `3⁶ = 729` maps
   `q : Fin 6 → Fin 3` from the `6`-object mirror-twist ring (`1, e, m, f, σ₊, σ₋`) to the
   `3`-object Ising fusion ring (`1, η, N`) sending `0 ↦ 0` and preserving fusion multiplicities
   (`∀ a b k, Σ_{c: q c = k} N^c_{ab} = N^k_{q a, q b}`), there are **exclusively two**:
   `TwistIsing.p` (`{1, e} ↦ 1`, `{m, f} ↦ η`, `{σ₊, σ₋} ↦ N`) and its precomposition with `e ↔ m`
   (`1 ↔ 2`).
3. **`MirrorFusion` (`tyKlein_aut_orbit`).** Among all `5! = 120` permutations of the `5` simple
   objects `{0, 1, 2, 3, 4}` of `Fusion.tyKlein` (`Rep(D₄)`), the fusion-ring automorphisms are
   the `6` permutations fixing `0` (unit) and `4` (the unique non-invertible line `m`) while
   permuting `{1, 2, 3}`; requiring `2` (`sy`) to be the half-turn kernel label leaves **only two**
   automorphisms: the identity and `1 ↔ 3` (`sx ↔ c`, which act identically on `HalfTurnEven`).
4. **`ClassicalCrossing` (`crossing_alternation_forced`).** Among all `4! = 24` placements of the
   four distinctions `[is, both, isNot, neither]` around the four ends of `onPorts _ _ _ _ (cross 1 1)`,
   the evaluation has magnitude `2` (`±2`, the linked bracket product of the two duality pairs) on
   **exact `8`** placements — the dihedral `D₄` orbit of alternating placements — and magnitude `1`
   (`±1`) on the other `16`.
5. **`CrossedJunction` (`crossedJunction_derived_eq_A4`).** In the order-`32` crossed-module group
   `CrossedJunction.G`, the commutator subgroup `[G, G]` is **identically** `A₄ = ⟨f̂⟩` (`4`
   elements), and `P = 2f̂` is the **unique** element of order `2` in `[G, G]`.
6. **`JunctionPair` (`junctionPair_pauli_forced`).** Among the `3` unsigned Pauli directions
   `[Xt, Zt, Jt]` (`Jt = comm Xt Zt` scaled by `1/2`), `{Xt, Zt}` is the **unique** unordered pair
   of exterior (`0 < sq`) anticommuting elements, forced up to `Xt ↔ Zt`.
-/
namespace ObeliskV6.Bridges.MirrorLabellingForced

open Obelisk Obelisk.ExteriorField Obelisk.Distinctions
open ObeliskV6.Fusion ObeliskV6.Fusion.Crossing
open ObeliskV6.Forms.Traceless ObeliskV6.Forms.PortCrossRatio
open ObeliskV6.Bridges

/-! ## 1. `GaugedMirror`: unique invertible boson `(ψ, ψ)`, non-invertible boson `(σ, σ)`, and fermions -/

theorem gaugedMirror_bosons_forced :
    (GaugedMirror.all9.filter fun p =>
      p != (0, 0) && GaugedMirror.nsig p == 0 && GaugedMirror.tw p == 0) =
        [GaugedMirror.gaugeCharge] ∧
    (GaugedMirror.all9.filter fun p =>
      GaugedMirror.nsig p != 0 && GaugedMirror.tw p == 0) = [(2, 2)] ∧
    (GaugedMirror.all9.filter fun p =>
      GaugedMirror.unconfined p && GaugedMirror.tw p == 8) = [(0, 1), (1, 0)] := by
  decide +kernel

/-! ## 2. `TwistIsing`: surjective fusion homomorphism `twistRing → ising` forced up to `e ↔ m` -/

/-- Enumerate all `3⁶ = 729` maps `Nat → Nat` on `{0..5} → {0, 1, 2}`. -/
def allMaps6to3 : List (Nat → Nat) :=
  let L := [0, 1, 2]
  L.flatMap fun a0 => L.flatMap fun a1 => L.flatMap fun a2 =>
  L.flatMap fun a3 => L.flatMap fun a4 => L.map fun a5 =>
    fun x : Nat =>
      match x with
      | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | _ => a5

def isTwistIsingHom (q : Nat → Nat) : Bool :=
  q 0 == 0 &&
  ([0, 1, 2].all fun k => (List.range 6).any fun a => q a == k) &&
  (List.range 6).all (fun a => (List.range 6).all fun b => (List.range 3).all fun k =>
    let lhs := ((List.range 6).filter (fun c => q c == k)).foldl
      (fun s c => s + TwistDefects.twistRing.N a b c) 0
    lhs == ising.N (q a) (q b) k)

def swapEM6 : Nat → Nat
  | 1 => 2
  | 2 => 1
  | x => x

/-- **Among all `729` maps `{0..5} → {0, 1, 2}`, only `TwistIsing.p` and `TwistIsing.p ∘ swapEM6`
are unit-preserving surjective fusion homomorphisms `twistRing → ising`.** -/
theorem twistIsing_hom_forced_up_to_em :
    (allMaps6to3.filter isTwistIsingHom).length = 2 ∧
    allMaps6to3.all (fun q =>
      !isTwistIsingHom q ||
        ((List.range 6).all (fun x => q x == TwistIsing.p x) ||
         (List.range 6).all (fun x => q x == TwistIsing.p (swapEM6 x)))) = true := by
  decide +kernel

/-! ## 3. `MirrorFusion`: `Aut(tyKlein)` fixes `0` and `4` (`m`), leaving `{id, 1 ↔ 3}` once `2 = sy` is fixed -/

def perms5 : List (List Nat) :=
  let L := [0, 1, 2, 3, 4]
  (L.flatMap fun a => L.flatMap fun b => L.flatMap fun c => L.flatMap fun d => L.map fun e =>
    [a, b, c, d, e]).filter (fun xs => decide xs.Nodup)

def isTyKleinAut (π : List Nat) : Bool :=
  let f (x : Nat) := π.getD x 0
  f 0 == 0 &&
  (List.range 5).all (fun i => (List.range 5).all fun j => (List.range 5).all fun k =>
    tyKlein.N (f i) (f j) (f k) == tyKlein.N i j k)

theorem tyKlein_aut_orbit :
    perms5.length = 120 ∧
    (perms5.filter isTyKleinAut).length = 6 ∧
    perms5.all (fun π => !isTyKleinAut π || (π.getD 0 9 == 0 && π.getD 4 9 == 4)) = true ∧
    (perms5.filter fun π => isTyKleinAut π && π.getD 2 9 == 2) =
      [[0, 1, 2, 3, 4], [0, 3, 2, 1, 4]] := by
  decide +kernel

/-! ## 4. `ClassicalCrossing`: alternating distinction placement is the unique `D₄` orbit of value `±2` -/

def distPort : Nat → Port Rat
  | 0 => is
  | 1 => both
  | 2 => isNot
  | _ => neither

def perms4List : List (List Nat) :=
  let L := [0, 1, 2, 3]
  (L.flatMap fun a => L.flatMap fun b => L.flatMap fun c => L.map fun d => [a, b, c, d]).filter
    (fun xs => decide xs.Nodup)

def crossingVal (π : List Nat) : Rat :=
  ClassicalCrossing.onPorts
    (distPort (π.getD 0 0)) (distPort (π.getD 1 0))
    (distPort (π.getD 2 0)) (distPort (π.getD 3 0))
    (Fusion.Crossing.cross 1 1)

/-- Alternating placements (`{0, 2}` and `{1, 3}` alternate around the 4-cycle) are the `8`
elements of the `D₄` orbit of `[is, both, isNot, neither]`, and are **precisely** the placements
giving linked crossing value `±2` (all `16` non-alternating placements give `±1`). -/
theorem crossing_alternation_forced :
    perms4List.length = 24 ∧
    (perms4List.filter fun π => crossingVal π == 2 || crossingVal π == -2).length = 8 ∧
    (perms4List.filter fun π => crossingVal π == 1 || crossingVal π == -1).length = 16 ∧
    perms4List.all (fun π =>
      (crossingVal π == 2 || crossingVal π == -2) ==
        ((π.getD 0 0 % 2 == π.getD 2 0 % 2) && (π.getD 0 0 % 2 != π.getD 1 0 % 2))) = true := by
  decide +kernel

/-! ## 5. `CrossedJunction`: `[G, G] = A₄` and `P = 2f̂` is the unique order-2 commutator element -/

def allCommutatorsCJ : List CrossedJunction.G :=
  ((List.finRange 32).flatMap fun g => (List.finRange 32).map fun h =>
    CrossedJunction.gmul (CrossedJunction.gmul (CrossedJunction.gmul g h)
      (CrossedJunction.ginv g)) (CrossedJunction.ginv h)).eraseDups

theorem crossedJunction_derived_eq_A4 :
    allCommutatorsCJ.length = 4 ∧
    (List.finRange 32).all (fun g =>
      allCommutatorsCJ.contains g == CrossedJunction.inA4 g) = true ∧
    ((List.finRange 32).filter fun g =>
      CrossedJunction.inA4 g && g != CrossedJunction.one &&
        CrossedJunction.gmul g g == CrossedJunction.one) = [CrossedJunction.P] := by
  decide +kernel

/-! ## 6. `JunctionPair`: `{Xt, Zt}` is the unique exterior anticommuting pair among `{Xt, Zt, Jt}` -/

/-- `Jt = [[0, -1], [1, 0]]`, the interior partner (`2 Jt = [Xt, Zt]`, `Jt.sq = -1 < 0`). -/
def Jt : Traceless := ⟨0, -1, 1⟩

def pauliTriple : List Traceless := [Xt, Zt, Jt]

def anticommutesT (A B : Traceless) : Bool :=
  let M1 := A.matrix.mul B.matrix
  let M2 := (B.matrix.mul A.matrix).neg
  M1 == M2

theorem junctionPair_pauli_forced :
    (pauliTriple.flatMap fun A => pauliTriple.filterMap fun B =>
      if decide (0 < A.sq ∧ 0 < B.sq) && anticommutesT A B then some (A, B) else none) =
        [(Xt, Zt), (Zt, Xt)] := by
  decide +kernel

end ObeliskV6.Bridges.MirrorLabellingForced
