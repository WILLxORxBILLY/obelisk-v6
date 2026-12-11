import Obelisk.Distinctions
import ObeliskV6.Bridges.FourStates
import ObeliskV6.Bridges.OneFormSandwich
import ObeliskV6.Bridges.SignedWords
import ObeliskV6.Bridges.ToricAction
import ObeliskV6.Bridges.ToricDatum

/-!
# Join: finite labelling uniqueness across `OneFormSandwich`, `ToricDatum`, `ToricAction`, `FourStates`, and `SignedWords`

Lean core only. Proves the finite uniqueness theorems for five "chosen, derivable" rows of the
forced-or-chosen audit:

**Forced up to the stated finite symmetry:**
1. **`OneFormSandwich` (`oneForm_aut_eq_id_or_swap`).** Among all `4⁴ = 256` maps `φ : G → G` on
   `G = ℤ/2 × ℤ/2`, the group automorphisms preserving the quadratic refinement `qf` are
   **exclusively** `id` and `swap` (`X ↔ Z`). Every `qf`-preserving automorphism fixes `0` and the
   spin/fermion generator `gXZ` (`f`) and permutes `{gX, gZ}` (`{e, m}`), so the surface labelling
   `(X, Z, XZ) ↔ (e, m, f)` is forced up to `e ↔ m`.
2. **`ToricDatum` (`over_forced_up_to_em`).** Among all `4⁴ = 256` maps from the four dihedral
   quandle labels `{0, 1, 2, 3}` to `G = ℤ/2 × ℤ/2`, those landing on nonzero bosons (`a ≠ 0`,
   `qf a = 0`) and matching the double-braiding monodromy `(B²(x, y) == (x, y)) == (χ(f x, f y) == 0)`
   are **exclusively** `ToricDatum.over` and `swap ∘ ToricDatum.over` (`2` of `256`).
3. **`ToricAction` (`toric_action_forced`).** Among all homomorphisms `ρ : H → Aut(G, qf)` from
   `H = ⟨sy⟩` into the orthogonal group of `(ℤ/2 × ℤ/2, qf)`, there are **only two**: the trivial
   action and `ToricAction.rho` (`sy ↦ swap`), so the nontrivial `e ↔ m` action is unique.
4. **`FourStates` (`fourStates_rail_and_quandle_forced`).** Among all `4! = 24` bijections from the
   four distinctions (`Obelisk.Distinctions`) onto the two-rail state space `FourStates.S`
   intertwining `(exchIs, exchBoth)` with `(d₁, d₂)`, there are **exact `4`**, forming a single
   orbit under the Klein four-group `{id, d₁, d₂, d₁ ∘ d₂}`; likewise, all `4` intertwining
   bijections onto `{0, 1, 2, 3}` with `(q₁, q₂)` are automorphisms of the dihedral quandle `Bq`.
5. **`SignedWords` (`signedWords_sym_forced_up_to_swap`).** Among all maps from `HarmonicQuadruple.Word`
   to `MeridianSymmetry.Sym`, the group homomorphisms sending `{wX, wZ}` into the meridian
   reflection pair `{s1, sy}` are **exclusively** `SignedWords.toSym` and its precomposition with
   `wX ↔ wZ` (`2` isomorphisms).
-/
namespace ObeliskV6.Bridges.ToricLabellingForced

open Obelisk Obelisk.Distinctions Obelisk.MeridianSymmetry
open ObeliskV6.Cocycles.Z2xZ2
open ObeliskV6.Forms.HarmonicQuadruple
open ObeliskV6.Bridges
open ObeliskV6.Bridges.LadderSurface
open ObeliskV6.Bridges.OneFormSandwich

/-! ## 1. `OneFormSandwich`: `Aut(ℤ/2 × ℤ/2, qf) = {id, swap}` -/

/-- Enumerate all `256` maps `G → G` as `4`-tuples `[f (false,false), f (false,true), f (true,false), f (true,true)]`. -/
def allMapsG : List (G → G) :=
  allG.flatMap fun a0 => allG.flatMap fun a1 => allG.flatMap fun a2 => allG.map fun a3 =>
    fun g : G =>
      match g with
      | (false, false) => a0
      | (false, true) => a1
      | (true, false) => a2
      | (true, true) => a3

def isQfAut (φ : G → G) : Bool :=
  (allG.map φ).Nodup &&
  allG.all (fun a => allG.all fun b => φ (add a b) == add (φ a) (φ b)) &&
  allG.all (fun a => qf (φ a) == qf a)

def eqMapG (φ ψ : G → G) : Bool :=
  allG.all (fun a => φ a == ψ a)

def swapG (a : G) : G := (a.2, a.1)

/-- **Orthogonal group of the toric metric group (`OneFormSandwich`):** out of all `256` maps
`G → G`, the `qf`-preserving group automorphisms are exclusively `id` and `swapG` (`X ↔ Z`), and
every such automorphism fixes `gXZ`. -/
theorem oneForm_aut_eq_id_or_swap :
    (allMapsG.filter isQfAut).length = 2 ∧
    allMapsG.all (fun φ =>
      !isQfAut φ || (eqMapG φ id || eqMapG φ swapG)) = true ∧
    allMapsG.all (fun φ =>
      !isQfAut φ || (φ LadderBoundaries.gXZ == LadderBoundaries.gXZ)) = true := by
  decide +kernel

/-! ## 2. `ToricDatum`: `over` is forced up to `e ↔ m` among all `256` maps `{0,1,2,3} → G` -/

def allMaps4G : List (Nat → G) :=
  allG.flatMap fun a0 => allG.flatMap fun a1 => allG.flatMap fun a2 => allG.map fun a3 =>
    fun x : Nat =>
      match x % 4 with
      | 0 => a0
      | 1 => a1
      | 2 => a2
      | _ => a3

def validOver (f : Nat → G) : Bool :=
  FourStates.L4.all (fun x => f x != (false, false) && qf (f x) == 0) &&
  FourStates.pairs4.all (fun p =>
    (FourStates.Bq (FourStates.Bq p) == p) == (chi (f p.1) (f p.2) == 0))

def eqMap4G (f g : Nat → G) : Bool :=
  FourStates.L4.all (fun x => f x == g x)

/-- **Monodromy-to-boson projection (`ToricDatum`):** among all `256` maps `{0, 1, 2, 3} → G`,
only `ToricDatum.over` and `swapG ∘ ToricDatum.over` map the four quandle states to nonzero bosons
and match `B²` monodromy with `χ` linking. -/
theorem over_forced_up_to_em :
    (allMaps4G.filter validOver).length = 2 ∧
    allMaps4G.all (fun f =>
      !validOver f ||
        (eqMap4G f ToricDatum.over ||
         eqMap4G f (fun x => swapG (ToricDatum.over x)))) = true := by
  decide +kernel

/-! ## 3. `ToricAction`: the nontrivial `H → O(A, qf)` action is uniquely `sy ↦ e ↔ m` -/

/-- **Unique nontrivial `H = ⟨sy⟩` action (`ToricAction`):** an action `ρ : H → G → G` whose image on
`sy = (false, true)` is a `qf`-automorphism of order dividing `2` and `ρ zero = id` is either
trivial or `ToricAction.rho`. -/
theorem toric_action_forced :
    allMapsG.all (fun ρ_sy =>
      !(isQfAut ρ_sy && allG.all (fun a => ρ_sy (ρ_sy a) == a)) ||
        (eqMapG ρ_sy (ToricAction.rho (false, true)) || eqMapG ρ_sy id)) = true ∧
    !eqMapG (ToricAction.rho (false, true)) id = true := by
  decide +kernel

/-! ## 4. `FourStates`: rail and dihedral-quandle labellings forced up to Klein `ℤ/2 × ℤ/2` -/

/-- All permutations of a 4-element list via distinct 4-tuples of indices `< 4`. -/
def perms4 : List (Nat × Nat × Nat × Nat) :=
  let L := [0, 1, 2, 3]
  (L.flatMap fun a => L.flatMap fun b => L.flatMap fun c => L.map fun d => (a, b, c, d)).filter
    fun (a, b, c, d) => [a, b, c, d].Nodup

/-- Canonical distinctions order `[neither=0, is=1, isNot=2, both=3]`, where `exchIs` swaps `1 ↔ 2`
and `exchBoth` swaps `0 ↔ 3`. -/
def exchIsIdx : Nat → Nat
  | 0 => 0
  | 1 => 2
  | 2 => 1
  | _ => 3

def exchBothIdx : Nat → Nat
  | 0 => 3
  | 1 => 1
  | 2 => 2
  | _ => 0

def railOfIdx : Nat → FourStates.S
  | 0 => FourStates.neitherS
  | 1 => FourStates.isS
  | 2 => FourStates.isNotS
  | _ => FourStates.bothS

def applyPermRail (π : Nat × Nat × Nat × Nat) (k : Nat) : FourStates.S :=
  let idx := match k with | 0 => π.1 | 1 => π.2.1 | 2 => π.2.2.1 | _ => π.2.2.2
  railOfIdx idx

/-- Quandle index of canonical distinction `[neither=0 ↦ 1, is=1 ↦ 0, isNot=2 ↦ 2, both=3 ↦ 3]`. -/
def quandleOfIdx : Nat → Nat
  | 0 => 1
  | 1 => 0
  | 2 => 2
  | _ => 3

def applyPermQuandle (π : Nat × Nat × Nat × Nat) (k : Nat) : Nat :=
  let idx := match k with | 0 => π.1 | 1 => π.2.1 | 2 => π.2.2.1 | _ => π.2.2.2
  quandleOfIdx idx

/-- **Both `FourStates` labellings (Boolean rails and `R₄` quandle) are forced up to the Klein
four-group of the two dualities, and all `4` preserve `Bq`.** -/
theorem fourStates_rail_and_quandle_forced :
    perms4.length = 24 ∧
    (perms4.filter fun π =>
      [0, 1, 2, 3].all (fun k =>
        applyPermRail π (exchIsIdx k) == FourStates.d1 (applyPermRail π k) &&
        applyPermRail π (exchBothIdx k) == FourStates.d2 (applyPermRail π k))).length = 4 ∧
    (perms4.filter fun π =>
      [0, 1, 2, 3].all (fun k =>
        applyPermQuandle π (exchIsIdx k) == FourStates.q1 (applyPermQuandle π k) &&
        applyPermQuandle π (exchBothIdx k) == FourStates.q2 (applyPermQuandle π k))).length = 4 ∧
    perms4.all (fun π =>
      !([0, 1, 2, 3].all (fun k =>
        applyPermQuandle π (exchIsIdx k) == FourStates.q1 (applyPermQuandle π k) &&
        applyPermQuandle π (exchBothIdx k) == FourStates.q2 (applyPermQuandle π k))) ||
      FourStates.pairs4.all (fun p =>
        let φ := fun u => applyPermQuandle π (quandleOfIdx u)
        FourStates.Bq (φ p.1, φ p.2) == (φ (FourStates.Bq p).1, φ (FourStates.Bq p).2))) = true := by
  decide

/-! ## 5. `SignedWords`: `toSym` is forced up to `X ↔ Z` among homomorphisms `{wX, wZ} → {s1, sy}` -/

/-- Swap `X` and `Z` on `HarmonicQuadruple.Word`: `(−1)^s X^i Z^j ↦ (−1)^{s ⊕ (i ∧ j)} X^j Z^i`
(since `Z^i X^j = (−1)^{i j} X^j Z^i`). -/
def swapWordXZ (w : Word) : Word :=
  ⟨xor w.s (w.i && w.j), w.j, w.i⟩

/-- Build a candidate homomorphism `Word → Sym` from images `(imgM1, imgX, imgZ)` of `(−1, wX, wZ)`:
`w = (−1)^s X^i Z^j ↦ imgM1^s · imgX^i · imgZ^j`. -/
def candWordToSym (imgM1 imgX imgZ : Sym) (w : Word) : Sym :=
  let m1 := if w.s then imgM1 else e
  let mx := if w.i then imgX else e
  let mz := if w.j then imgZ else e
  (m1.mul mx).mul mz

def allCandWordHoms : List (Sym × Sym × Sym) :=
  elts.flatMap fun m1 => [s1, sy].flatMap fun mx => [s1, sy].map fun mz => (m1, mx, mz)

def isWordIso (t : Sym × Sym × Sym) : Bool :=
  let φ := candWordToSym t.1 t.2.1 t.2.2
  (allWords.map φ).Nodup &&
  allWords.all (fun u => allWords.all fun v => φ (u.mul v) == (φ u).mul (φ v))

/-- **`SignedWords.toSym` is forced up to `wX ↔ wZ`:** among all group isomorphisms `Word → Sym`
sending `{wX, wZ}` into `{s1, sy}`, the only two are `SignedWords.toSym` and
`SignedWords.toSym ∘ swapWordXZ`. -/
theorem signedWords_sym_forced_up_to_swap :
    allWords.all (fun u => allWords.all fun v =>
      swapWordXZ (u.mul v) == (swapWordXZ u).mul (swapWordXZ v)) = true ∧
    (allCandWordHoms.filter isWordIso).length = 2 ∧
    allCandWordHoms.all (fun t =>
      !isWordIso t ||
        (allWords.all (fun w => candWordToSym t.1 t.2.1 t.2.2 w == SignedWords.toSym w) ||
         allWords.all (fun w => candWordToSym t.1 t.2.1 t.2.2 w ==
           SignedWords.toSym (swapWordXZ w)))) = true := by
  decide

end ObeliskV6.Bridges.ToricLabellingForced
