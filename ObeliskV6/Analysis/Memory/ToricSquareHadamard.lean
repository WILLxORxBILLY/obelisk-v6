import ObeliskV6.Analysis.Memory.HadamardToric
import ObeliskV6.Analysis.Memory.ToricAnyonMemory
import ObeliskV6.Bridges.Games.LagrangianSquare
import ObeliskV6.Bridges.ToricGenerators
import ObeliskV6.Fusion.Crossing

/-!
# Join: the Hadamard toric model's supports in the magic square, Hopf spin signs, and holonomy monodromy

Mathlib, over `ℝ`, `ℚ`, and `ℚ(i)`. Joins `Analysis.Memory.HadamardToric` (`minimal_model_is_toric`,
`anyon`, `braid`, `trivialWith`) to `Bridges.Games.SquareCocycle` / `LagrangianSquare` (`beta`,
`bosonic`), `Fusion.Crossing` (`Two`, `cross`, `loop`, `close2`, `hopf_boson`, `hopf_fermion`), and
`Bridges.SelfDualHolonomy` / `Bridges.MemoryHolonomy` (`mat`, `app`, `embed`), closing area pairs
`2–5`, `7–10`, and `9–10`.

**The stated choice:** a one-cell anyon pair `(x, y)` of `HadamardToric` (`ℕ × ℕ` mod `2`) embeds
into the two-cell magic square via `packNat x y = pack (x.2 == 1, x.1 == 1) (y.2 == 1, y.1 == 1)`
(`e = (1, 0) ↔ gX`, `m = (0, 1) ↔ gZ`, `f = (1, 1) ↔ gXZ`), and a toric label `a : G` selects the
Kauffman parameter `anyonPhase a = 1` (`qA a = 0`) or `GQ.I` (`qA a = 1`) over `ℚ(i)`.

**Proved.**
* `hadamard_supports_in_magic_square` (`2–5`): for every four-state full-contrast model `HoldsFull V`,
  `minimal_model_is_toric`'s bijection `ℓ` sends the states with trivial `e`-response (`V j 0 = V 0 0`)
  and trivial `m`-response (`V j 1 = V 0 1`) onto `trivialWith e` and `trivialWith m`, whose
  two-cell product squares under `packNat` are the bosonic `SquareCocycle` Lagrangians `[0, 1, 2, 3]`
  and `[0, 4, 8, 12]` (`beta u v = beta v u = false`).
* `crossing_hopf_matches_toric_spin` (`7–10`): over `ℚ(i)`, `anyonPhase a` and its conjugate
  `anyonInv a` satisfy `A · B = 1`, `A² = 1 − 2 · toricDatum.qA a`, and `Fusion.Crossing`'s Hopf
  closure equals `(1 − 2 · toricDatum.qA a) · close2 (loop A B) Two.unit` (`+` two unlinked loops on
  `1, e, m`, `−` two unlinked loops on `f`).
* `holonomy_monodromy_is_toric_braid` (`9–10`): for any pair of bosonic toric anyons
  `a, b : Fin 2` (`e = 0`, `m = 1`), the `SelfDualHolonomy` matrix
  `H = mat (app (embed (bosonDuality a · bosonDuality b)))` satisfies
  `H · H = braid (anyon (some a)) (anyon (some b)) · Ic` (`+I` for `a = b`, `−I` for `a ≠ b`).
-/

namespace ObeliskV6.Analysis.Memory.ToricSquareHadamard

open ObeliskV6.Cocycles.Z2xZ2
open ObeliskV6.Forms.Gauss
open ObeliskV6.Forms.Gauss.GQ (I conj)
open ObeliskV6.Forms.HarmonicQuadruple (M2)
open ObeliskV6.Forms.Hermitian (Ic smulM rq)
open ObeliskV6.Fusion.Crossing hiding braid embed
open ObeliskV6.Bridges.SelfDualHolonomy
open ObeliskV6.Bridges.MemoryHolonomy
open ObeliskV6.Bridges.ToricDatum
open ObeliskV6.Bridges.ToricSquare
open ObeliskV6.Bridges.Games.SquareCocycle
open ObeliskV6.Bridges.Games.LagrangianSquare
open ObeliskV6.Analysis.Memory.HadamardStates
open ObeliskV6.Analysis.Memory.HadamardToric
open ObeliskV6.Analysis.Memory.ToricAnyonMemory

/-! ## 1. Pair `2–5`: `HadamardToric.minimal_model_is_toric` and `SquareCocycle` Lagrangians -/

/-- Convert `HadamardToric`'s `(1, 0) = e, (0, 1) = m, (1, 1) = f` to `Z2xZ2.G` (`gX = (false, true)`). -/
def natToG (p : ℕ × ℕ) : G := (p.2 % 2 == 1, p.1 % 2 == 1)

/-- Pack a pair of one-cell `HadamardToric` labels into a two-cell magic-square word (`0..15`). -/
def packNat (x y : ℕ × ℕ) : Nat := pack (natToG x) (natToG y)

/-- Two-cell product subgroup `S × S` under `packNat`. -/
def prodSquare (S : List (ℕ × ℕ)) : List Nat :=
  S.flatMap fun x => S.map fun y => packNat x y

/-- **Pair `2–5`:** `minimal_model_is_toric` maps the trivial-braiding supports of `e` and `m` onto
`trivialWith (anyon (some 0))` and `trivialWith (anyon (some 1))`, whose two-cell squares are the
bosonic `SquareCocycle` Lagrangians `[0, 1, 2, 3]` and `[0, 4, 8, 12]`. -/
theorem hadamard_supports_in_magic_square {V : Fin 4 → Fin 3 → ℝ} (hV : HoldsFull V) :
    (∃ ℓ : Fin 4 → Option (Fin 3), Function.Bijective ℓ ∧ ℓ 0 = none ∧
      ∀ j k, V j k * V 0 k = 1 ↔ anyon (ℓ j) ∈ trivialWith (anyon (some k))) ∧
      ObeliskV6.Bridges.ManyCells.isort (prodSquare (trivialWith (anyon (some 0)))) = [0, 4, 8, 12] ∧
      ObeliskV6.Bridges.ManyCells.isort (prodSquare (trivialWith (anyon (some 1)))) = [0, 1, 2, 3] ∧
      bosonic.contains (ObeliskV6.Bridges.ManyCells.isort (prodSquare (trivialWith (anyon (some 0))))) = true ∧
      bosonic.contains (ObeliskV6.Bridges.ManyCells.isort (prodSquare (trivialWith (anyon (some 1))))) = true ∧
      (prodSquare (trivialWith (anyon (some 0)))).all
        (fun v => beta v v == false && (prodSquare (trivialWith (anyon (some 0)))).all
          fun w => xor (beta v w) (beta w v) == false) = true := by
  obtain ⟨ℓ, hbij, hℓ0, htab, _⟩ := minimal_model_is_toric hV
  refine ⟨⟨ℓ, hbij, hℓ0, fun j k => ?_⟩, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩
  rw [htab j k]
  have hmem : ∀ o : Option (Fin 3), ∀ c : Fin 3,
      anyon o ∈ trivialWith (anyon (some c)) ↔ pairBit (anyon o) (anyon (some c)) = 0 := by
    intro o c
    cases o with
    | none => fin_cases c <;> decide
    | some a => fin_cases a <;> fin_cases c <;> decide
  rw [hmem (ℓ j) k]
  unfold braid
  split_ifs with hp
  · simp [hp]
  · constructor
    · intro h; norm_num at h
    · intro h; exact absurd h hp

/-! ## 2. Pair `7–10`: `Fusion.Crossing` Hopf sign matches `toricDatum.qA` -/

/-- Kauffman parameter over `ℚ(i)` attached to a toric label: `1` on bosons, `i` on the fermion. -/
def anyonPhase (a : G) : GQ := if toricDatum.qA a == 0 then 1 else I

/-- Inverse Kauffman parameter `B = Ā`. -/
def anyonInv (a : G) : GQ := conj (anyonPhase a)

/-- Topological spin sign `1 − 2 qA(a)` in `ℚ(i)` (`+1` on `1, e, m`, `−1` on `f`). -/
def spinSignGQ (a : G) : GQ := rq (1 - 2 * (toricDatum.qA a : Rat))

/-- **Pair `7–10`:** for every toric anyon `a ∈ ℤ/2 × ℤ/2`, `anyonPhase a` gives a valid Kauffman
pair (`A · B = 1`) whose double crossing and Hopf link carry the exact toric spin sign `1 − 2 qA(a)`. -/
theorem crossing_hopf_matches_toric_spin (a : G) :
    let A := anyonPhase a
    let B := anyonInv a
    A * B = 1 ∧
      A * A = spinSignGQ a ∧
      close2 (loop A B) (Two.mul (loop A B) (cross A B) (cross A B)) =
        spinSignGQ a * close2 (loop A B) Two.unit := by
  obtain ⟨x, y⟩ := a
  have hI : I * I = -1 := GQ.I_sq
  have hIconj : conj I = -I := by ext <;> simp [I]
  have h1conj : conj (1 : GQ) = 1 := by ext <;> simp
  cases x <;> cases y
  · have hq : toricDatum.qA (false, false) = 0 := by decide
    have hAB : anyonPhase (false, false) * anyonInv (false, false) = 1 := by
      simp [anyonPhase, anyonInv, hq, h1conj]; ext <;> simp
    have hAA : anyonPhase (false, false) * anyonPhase (false, false) = 1 := by
      simp [anyonPhase, hq]; ext <;> simp
    have hspin : spinSignGQ (false, false) = 1 := by
      simp [spinSignGQ, hq, rq]; rfl
    refine ⟨hAB, by rw [hAA, hspin], ?_⟩
    rw [hopf_boson hAB hAA, hspin]; ext <;> simp
  · have hq : toricDatum.qA (false, true) = 0 := by decide
    have hAB : anyonPhase (false, true) * anyonInv (false, true) = 1 := by
      simp [anyonPhase, anyonInv, hq, h1conj]; ext <;> simp
    have hAA : anyonPhase (false, true) * anyonPhase (false, true) = 1 := by
      simp [anyonPhase, hq]; ext <;> simp
    have hspin : spinSignGQ (false, true) = 1 := by
      simp [spinSignGQ, hq, rq]; rfl
    refine ⟨hAB, by rw [hAA, hspin], ?_⟩
    rw [hopf_boson hAB hAA, hspin]; ext <;> simp
  · have hq : toricDatum.qA (true, false) = 0 := by decide
    have hAB : anyonPhase (true, false) * anyonInv (true, false) = 1 := by
      simp [anyonPhase, anyonInv, hq, h1conj]; ext <;> simp
    have hAA : anyonPhase (true, false) * anyonPhase (true, false) = 1 := by
      simp [anyonPhase, hq]; ext <;> simp
    have hspin : spinSignGQ (true, false) = 1 := by
      simp [spinSignGQ, hq, rq]; rfl
    refine ⟨hAB, by rw [hAA, hspin], ?_⟩
    rw [hopf_boson hAB hAA, hspin]; ext <;> simp
  · have hq : toricDatum.qA (true, true) = 1 := by decide
    have hAB : anyonPhase (true, true) * anyonInv (true, true) = 1 := by
      simp [anyonPhase, anyonInv, hq, hIconj]; grind
    have hAA : anyonPhase (true, true) * anyonPhase (true, true) = -1 := by
      simp [anyonPhase, hq, hI]
    have hspin : spinSignGQ (true, true) = -1 := by
      simp [spinSignGQ, hq, rq]; ext <;> simp <;> grind
    refine ⟨hAB, by rw [hAA, hspin], ?_⟩
    rw [hopf_fermion hAB hAA, hspin]
    grind

/-! ## 3. Pair `9–10`: double holonomy matrix equals `HadamardToric.braid` -/

/-- Convert `±1 : ℝ` mutual braiding of `e, m` (`Fin 2`) into `ℚ(i)` via the rational pairing bit. -/
def braidRat (a b : Fin 2) : Rat :=
  if pairBit (anyon (some ⟨a.val, by omega⟩)) (anyon (some ⟨b.val, by omega⟩)) = 0 then 1 else -1

/-- **Pair `9–10`:** for any pair of bosonic toric anyons `a, b : Fin 2` (`e = 0, m = 1`), the
`SelfDualHolonomy` matrix `H = mat (app (embed (bosonDuality a · bosonDuality b)))` squares to
`braid(a, b) · Ic`, matching `HadamardToric.braid` over `ℝ`. -/
theorem holonomy_monodromy_is_toric_braid (a b : Fin 2) :
    ((braidRat a b : Rat) : ℝ) =
        braid (anyon (some ⟨a.val, by omega⟩)) (anyon (some ⟨b.val, by omega⟩)) ∧
      let H := mat (app (embed ((bosonDuality a).mul (bosonDuality b))))
      H.mul H = smulM (rq (braidRat a b)) Ic := by
  fin_cases a <;> fin_cases b
  all_goals
    refine ⟨by simp [braidRat, braid, anyon, pairBit], ?_⟩
    dsimp only
    rw [mat_app]
    simp only [bosonDuality, ObeliskV6.Bridges.SpinBoundary.tX, ObeliskV6.Bridges.SpinBoundary.tZ,
      ObeliskV6.Forms.Traceless.Traceless.matrix, embed, M2.mul, smulM, rq, Ic,
      braidRat, anyon, pairBit, M2.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;> simp [GQ.ofRat] <;> grind

end ObeliskV6.Analysis.Memory.ToricSquareHadamard
