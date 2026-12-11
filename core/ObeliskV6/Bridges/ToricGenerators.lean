import ObeliskV6.Bridges.SpinBoundary
import ObeliskV6.Bridges.ToricSquare

/-!
# Join: the traceless words `tX` and `tZ` are the generators of the one- and two-cell toric form

Lean core only. Joins `Forms.Traceless` / `Bridges.SpinBoundary` (`tX`, `tZ`, `tXZ`, `Traceless.sq`)
to `Bridges.ToricDatum` (`toricDatum.qA`) and `Bridges.ToricSquare` (`pack`, `k1`, `k2`, `polar`,
`spin_is_sum`), closing area pair `4–10`.

**The stated choice:** the three nonzero labels `gX = (false, true)`, `gZ = (true, false)`,
`gXZ = (true, true)` of `ℤ/2 × ℤ/2` are mapped to the traceless elements `tX`, `tZ`, `tXZ`
(`anyonWord`, sending `zero = (false, false)` to `⟨0, 0, 0⟩`).

**Proved.**
* `anyonWord_values`: `anyonWord` sends `gX ↦ tX`, `gZ ↦ tZ`, `gXZ ↦ tXZ`.
* `toric_form_from_sq`: for every nonzero `a ∈ ℤ/2 × ℤ/2`,
  `(anyonWord a).sq = 1 − 2 · toricDatum.qA a`. A nonzero label is bosonic (`toricDatum.qA a = 0`)
  iff its traceless word is exterior (`sq = +1`), and fermionic (`toricDatum.qA a = 1`) iff its
  traceless word is interior (`sq = −1`) (`boson_iff_exterior`).
* `polar_iff_anticomm`: for the two bosonic generators `gX, gZ`, `ToricSquare.polar gX gZ = true`
  matches the anticommutation `tX.matrix · tZ.matrix = −(tZ.matrix · tX.matrix)`.
* `two_cell_generators`: the four single-cell words `pack gX zero`, `pack gZ zero`, `pack zero gX`,
  `pack zero gZ` carry `(tX, 0)`, `(tZ, 0)`, `(0, tX)`, `(0, tZ)` under `(anyonWord ∘ k1, anyonWord ∘ k2)`,
  have bosonic square spin `beta v v = false`, and XOR-generate all `16` two-cell words.
-/

namespace ObeliskV6.Bridges.ToricGenerators

open ObeliskV6.Cocycles.Z2xZ2
open ObeliskV6.Forms.HarmonicQuadruple (M2)
open ObeliskV6.Forms.Traceless
open ObeliskV6.Bridges.LadderBoundaries (gX gZ gXZ)
open ObeliskV6.Bridges.SpinBoundary
open ObeliskV6.Bridges.ToricDatum
open ObeliskV6.Bridges.ToricSquare
open ObeliskV6.Bridges.Games.SquareCocycle

/-- Map each element of `ℤ/2 × ℤ/2` to its `Forms.Traceless` matrix. -/
def anyonWord : G → Traceless
  | (false, false) => ⟨0, 0, 0⟩
  | (false, true) => tX
  | (true, false) => tZ
  | (true, true) => tXZ

theorem anyonWord_values :
    anyonWord zero = ⟨0, 0, 0⟩ ∧
      anyonWord gX = tX ∧ anyonWord gZ = tZ ∧ anyonWord gXZ = tXZ :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **For every nonzero toric label `a`, `(anyonWord a).sq = 1 − 2 · toricDatum.qA a`.** -/
theorem toric_form_from_sq (a : G) (ha : a ≠ zero) :
    (anyonWord a).sq = 1 - 2 * (toricDatum.qA a : Rat) := by
  obtain ⟨x, y⟩ := a
  cases x <;> cases y
  · exact absurd rfl ha
  · change tX.sq = 1 - 2 * (toricDatum.qA gX : Rat)
    have hq : toricDatum.qA gX = 0 := by decide
    rw [hq]; simp only [tX, Traceless.sq]; grind
  · change tZ.sq = 1 - 2 * (toricDatum.qA gZ : Rat)
    have hq : toricDatum.qA gZ = 0 := by decide
    rw [hq]; simp only [tZ, Traceless.sq]; grind
  · change tXZ.sq = 1 - 2 * (toricDatum.qA gXZ : Rat)
    have hq : toricDatum.qA gXZ = 1 := by decide
    rw [hq]; simp only [tXZ, Traceless.sq]; grind

/-- **A nonzero toric label is bosonic (`qA = 0`) iff its traceless word is exterior (`sq = 1`),
and fermionic (`qA = 1`) iff its traceless word is interior (`sq = −1`).** -/
theorem boson_iff_exterior (a : G) (ha : a ≠ zero) :
    (toricDatum.qA a = 0 ↔ (anyonWord a).sq = 1) ∧
      (toricDatum.qA a = 1 ↔ (anyonWord a).sq = -1) := by
  rw [toric_form_from_sq a ha]
  obtain ⟨x, y⟩ := a
  cases x <;> cases y
  · exact absurd rfl ha
  · have hq : toricDatum.qA (false, true) = 0 := by decide
    rw [hq]; refine ⟨?_, ?_⟩ <;> constructor <;> intro _ <;> grind
  · have hq : toricDatum.qA (true, false) = 0 := by decide
    rw [hq]; refine ⟨?_, ?_⟩ <;> constructor <;> intro _ <;> grind
  · have hq : toricDatum.qA (true, true) = 1 := by decide
    rw [hq]; refine ⟨?_, ?_⟩ <;> constructor <;> intro _ <;> grind

/-- The one-cell polarization `polar gX gZ = true` is the anticommutation of `tX` and `tZ`. -/
theorem polar_iff_anticomm :
    polar gX gZ = true ∧
      tX.matrix.mul tZ.matrix = (tZ.matrix.mul tX.matrix).neg := by
  refine ⟨by decide, ?_⟩
  simp only [tX, tZ, Traceless.matrix, M2.mul, M2.neg, M2.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- The four two-cell basis generators corresponding to `tX` and `tZ` on cell 1 and cell 2. -/
def genX1 : Nat := pack gX zero
def genZ1 : Nat := pack gZ zero
def genX2 : Nat := pack zero gX
def genZ2 : Nat := pack zero gZ

/-- **The four two-cell words of `tX` and `tZ` are bosonic and XOR-span all `16` square words.** -/
theorem two_cell_generators :
    anyonWord (k1 genX1) = tX ∧ anyonWord (k2 genX1) = ⟨0, 0, 0⟩ ∧
      anyonWord (k1 genZ1) = tZ ∧ anyonWord (k2 genZ1) = ⟨0, 0, 0⟩ ∧
      anyonWord (k1 genX2) = ⟨0, 0, 0⟩ ∧ anyonWord (k2 genX2) = tX ∧
      anyonWord (k1 genZ2) = ⟨0, 0, 0⟩ ∧ anyonWord (k2 genZ2) = tZ ∧
      beta genX1 genX1 = false ∧ beta genZ1 genZ1 = false ∧
      beta genX2 genX2 = false ∧ beta genZ2 genZ2 = false ∧
      ∀ v : Fin 16,
        ((if (k1 v.val).2 then genX1 else 0) ^^^
          (if (k1 v.val).1 then genZ1 else 0) ^^^
          (if (k2 v.val).2 then genX2 else 0) ^^^
          (if (k2 v.val).1 then genZ2 else 0)) = v.val := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    by decide, by decide, by decide, by decide, ?_⟩
  decide

end ObeliskV6.Bridges.ToricGenerators
