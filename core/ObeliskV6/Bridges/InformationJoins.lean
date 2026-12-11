import ObeliskV6.Bridges.BoundaryCharacters
import ObeliskV6.Bridges.ConeQuaternionMemory
import ObeliskV6.Bridges.Information.AreaLaw
import ObeliskV6.Bridges.Information.OneBit
import ObeliskV6.Bridges.ToricGenerators
import ObeliskV6.Forms.SquareClass

/-!
# Join: the one-bit collision threshold across boundary characters, square classes, memory `𝓘`, Gram overlap, and toric anyons

Lean core only, over `ℚ`. Joins `Bridges.Information.OneBit` (`Law`, `Law.C`, `Law.Symmetric`,
`one_bit`, `sharp`) and `Bridges.Information.AreaLaw` (`purity16`) to
`Bridges.BoundaryCharacters` (`ab`, `dot3`), `Forms.SquareClass` (`T.sq`, `IsPort`, `IsSquare`,
`rat_instance`), `Bridges.Information.MemoryInvariant` (`inv`), `Bridges.PairingGram` (`overlapSq`,
`gram`, `ncPairings`), and `Bridges.ToricDatum` / `Bridges.ToricSquare` (`toricDatum`, `pack`),
closing area pairs `1–8`, `2–8`, `3–8`, `6–8`, `7–8`, and `8–10`.

**The stated choice:** a weight `m ∈ [0, 1]` on `{−1, +1}` defines the inversion-symmetric two-point
response law `twoPointLaw m = m δ₋₁ + (1 − m) δ₊₁` (`(−1)⁻¹ = −1`, `(+1)⁻¹ = +1`), and a collision
probability `C` is read as a square class through `bitProbe C = ⟨0, 1, 2C − 1⟩` (the discriminant
`2C − 1` of `OneBit.collision_le_two_point`).

**Proved.**
* `twoPointLaw_collision`: `twoPointLaw m` is inversion-symmetric with collision probability
  `C = m² + (1 − m)² = 1/2 + (2m − 1)² / 2`, strictly above `1/2` (below one bit) iff `m ≠ 1/2`,
  and equal to `1/2` (exactly one bit) iff `m = 1/2`.
* `nappe_bit_selects_area_entropy` (`1–8`, `2–8`): for any `g ∈ G = Q₈ × ⟨nappe⟩`, the nappe
  character bit `c = dot3 (false, false, true) (ab g)` selects between the product Lagrangian
  `[0, 1, 2, 3]` (`purity16 = 16`, `0` bits) and the Bell Lagrangian `[0, 3, 12, 15]`
  (`purity16 = 8`, purity `1/2`: `1` bit).
* `bitProbe_square_class` (`3–8`): `(bitProbe C).sq = 2C − 1`; for `twoPointLaw m` it equals
  `(2m − 1)²` (two rational ports for `m ≠ 1/2`, null at one bit `m = 1/2`, `sharp.C = 1/2`), while
  for any law above one bit (`μ.C < 1/2`), `bitProbe μ.C` has no rational port and escapes the
  diagonal.
* `memory_quarter_collision` (`6–8`): at `m = 𝓘(A, B) / 4`, `(twoPointLaw (𝓘/4)).C = 1/2` iff
  `𝓘(A, B) = 2` (attained by `(tX, tZ)`).
* `gram_overlap_collision` (`7–8`): at `m = overlapSq d = 1/d²` (`d > 0`), `(twoPointLaw m).C = 1`
  (`0` bits) at the two-cell Gram root `d = 1`, and `(twoPointLaw m).C = 1/2` (`1` bit) at the
  three-cell Ising root `d² = 2`.
* `toric_anyon_pair_purity` (`8–10`): pairing the toric bosons `e = gX`, `m = gZ` (`qA = 0`) across
  two cells (`pack gX gX`, `pack gZ gZ` in `[0, 3, 12, 15]`) carries `1` bit (`purity16 = 8`),
  pairing `e` locally on each cell (`[0, 1, 2, 3]`) carries `0` bits (`purity16 = 16`), and the
  fermion `f = gXZ` (`qA = 1`) lies in no bosonic two-cell state.
-/

namespace ObeliskV6.Bridges.InformationJoins

open ObeliskV6.Cocycles.Z2xZ2 hiding G
open ObeliskV6.Forms
open ObeliskV6.Forms.SquareClass
open ObeliskV6.Bridges.QuaternionFourClass
open ObeliskV6.Bridges.BoundaryCharacters
open ObeliskV6.Bridges.SpinBoundary
open ObeliskV6.Bridges.Information.OneBit
open ObeliskV6.Bridges.Information.AreaLaw
open ObeliskV6.Bridges.Information.MemoryInvariant
open ObeliskV6.Bridges.PairingGram
open ObeliskV6.Bridges.ConeQuaternionMemory
open ObeliskV6.Bridges.Games.LagrangianSquare
open ObeliskV6.Bridges.ToricDatum
open ObeliskV6.Bridges.ToricSquare

/-! ## 1. The two-point symmetric response law `m δ₋₁ + (1 − m) δ₊₁` -/

/-- Weight function of `m δ₋₁ + (1 − m) δ₊₁`. -/
def twoPointW (m u : Rat) : Rat :=
  if u = -1 then m else if u = 1 then 1 - m else 0

/-- Two-point response law on `{−1, +1}` for `0 ≤ m ≤ 1`. -/
def twoPointLaw (m : Rat) (hm0 : 0 ≤ m) (hm1 : m ≤ 1) : Law where
  atoms := [-1, 1]
  w := twoPointW m
  nodup := by decide +kernel
  nonneg := fun u => by
    unfold twoPointW
    by_cases h1 : u = -1
    · simp [h1, hm0]
    · by_cases h2 : u = 1
      · simp [h1, h2]; grind
      · simp [h1, h2]
  support := fun u hu => by
    unfold twoPointW
    have h1 : u ≠ -1 := fun e => hu (by subst e; decide +kernel)
    have h2 : u ≠ 1 := fun e => hu (by subst e; decide +kernel)
    simp [h1, h2]
  nonzero := by decide +kernel
  total := by
    simp only [lsum, List.map, List.sum_cons, List.sum_nil, twoPointW]
    simp; grind

theorem twoPointLaw_collision (m : Rat) (hm0 : 0 ≤ m) (hm1 : m ≤ 1) :
    (twoPointLaw m hm0 hm1).Symmetric ∧
      (twoPointLaw m hm0 hm1).C = m * m + (1 - m) * (1 - m) ∧
      ((twoPointLaw m hm0 hm1).C = 1 / 2 ↔ m = 1 / 2) := by
  refine ⟨fun u => ?_, ?_, ?_⟩
  · show twoPointW m u = twoPointW m u⁻¹
    unfold twoPointW
    by_cases h1 : u = -1
    · subst h1
      have hi : (-1 : Rat)⁻¹ = -1 := by decide +kernel
      rw [hi]
    · by_cases h2 : u = 1
      · subst h2
        have hi : (1 : Rat)⁻¹ = 1 := by decide +kernel
        rw [hi]
      · have h3 : u⁻¹ ≠ -1 := fun e => h1 (by rw [← Rat.inv_inv u, e]; decide +kernel)
        have h4 : u⁻¹ ≠ 1 := fun e => h2 (by rw [← Rat.inv_inv u, e]; decide +kernel)
        simp [h1, h2, h3, h4]
  · unfold Law.C twoPointLaw
    simp only [lsum, List.map, List.sum_cons, List.sum_nil, twoPointW]
    simp; grind
  · unfold Law.C twoPointLaw
    simp only [lsum, List.map, List.sum_cons, List.sum_nil, twoPointW]
    simp
    constructor
    · intro h
      have hsq : (2 * m - 1) * (2 * m - 1) = 0 := by grind
      rcases Rat.mul_eq_zero.mp hsq with e | e <;> grind
    · intro h; subst h; grind

/-! ## 2. Pairs `1–8` and `2–8`: boundary character bit selects `0` vs `1` bit in `AreaLaw` -/

/-- Two-cell Lagrangian selected by the nappe character bit of `g ∈ G`: product (`false`) vs Bell (`true`). -/
def nappeLagrangian (g : G) : List Nat :=
  if dot3 (false, false, true) (ab g) then [0, 3, 12, 15] else [0, 1, 2, 3]

/-- **Pairs `1–8` and `2–8`:** the nappe character bit `dot3 (false, false, true) (ab g)` switches
one cell's purity between `1` (`16/16`, `0` bits on `Q₈`) and `1/2` (`8/16`, `1` bit on the nappe coset). -/
theorem nappe_bit_selects_area_entropy (g : G) (e e' : Bool) :
    (purity16 (nappeLagrangian g) e e' : Rat) / 16 =
      if dot3 (false, false, true) (ab g) then 1 / 2 else 1 := by
  unfold nappeLagrangian
  cases h : dot3 (false, false, true) (ab g)
  · simp only [Bool.false_eq_true, ite_false]
    have hp : purity16 [0, 1, 2, 3] e e' = 16 := by revert e e'; decide +kernel
    rw [hp]; grind
  · simp only [ite_true]
    have hp : purity16 [0, 3, 12, 15] e e' = 8 := by revert e e'; decide +kernel
    rw [hp]; grind

/-! ## 3. Pair `3–8`: collision threshold as a square class -/

/-- Traceless matrix `[[0, 1], [2C − 1, 0]]` whose square is `OneBit`'s discriminant `2C − 1`. -/
def bitProbe (C : Rat) : T Rat := ⟨0, 1, 2 * C - 1⟩

/-- **Pair `3–8`:** `(bitProbe C).sq = 2C − 1` is `(2m − 1)²` on `twoPointLaw m`, `0` at `OneBit.sharp`
(`C = 1/2`), and negative (no rational port, diagonal escape) above one bit (`C < 1/2`). -/
theorem bitProbe_square_class :
    (∀ C : Rat, (bitProbe C).sq = 2 * C - 1) ∧
      (bitProbe sharp.C).sq = 0 ∧
      (∀ (m : Rat) (hm0 : 0 ≤ m) (hm1 : m ≤ 1),
        (bitProbe (twoPointLaw m hm0 hm1).C).sq = (2 * m - 1) * (2 * m - 1) ∧
          ∃ u w : Rat, IsPort (bitProbe (twoPointLaw m hm0 hm1).C) u w) ∧
      ∀ μ : Law, μ.C < 1 / 2 →
        (¬ ∃ u w : Rat, IsPort (bitProbe μ.C) u w) ∧
          Diagonal.Escape SameDir (act (bitProbe μ.C)) := by
  refine ⟨fun C => by simp [bitProbe, T.sq]; grind, ?_, ?_, ?_⟩
  · rw [one_bit_sharp.2.1]; simp [bitProbe, T.sq]; grind
  · intro m hm0 hm1
    have hC := (twoPointLaw_collision m hm0 hm1).2.1
    have hsq : (bitProbe (twoPointLaw m hm0 hm1).C).sq = (2 * m - 1) * (2 * m - 1) := by
      rw [hC]; simp [bitProbe, T.sq]; grind
    refine ⟨hsq, ?_⟩
    rw [port_iff_square _ (by decide), hsq]
    exact ⟨2 * m - 1, rfl⟩
  · intro μ hlt
    have hneg : (bitProbe μ.C).sq < 0 := by simp [bitProbe, T.sq]; grind
    exact rat_instance (bitProbe μ.C) hneg

/-! ## 4. Pair `6–8`: `𝓘 = 2` is the exact one-bit midpoint of `0 ≤ 𝓘 ≤ 4` -/

/-- **Pair `6–8`:** on the elliptic interval `0 ≤ 𝓘 ≤ 4`, `twoPointLaw (𝓘 / 4)` hits the one-bit
threshold `C = 1/2` iff `𝓘 = 2`, attained by `(tX, tZ)`. -/
theorem memory_quarter_collision (Ival : Rat) (h0 : 0 ≤ Ival) (h4 : Ival ≤ 4) :
    ((twoPointLaw (Ival / 4) (by grind) (by grind)).C = 1 / 2 ↔ Ival = 2) ∧
      inv tX.matrix tZ.matrix = 2 := by
  refine ⟨?_, q8_memory.2.1⟩
  rw [(twoPointLaw_collision (Ival / 4) (by grind) (by grind)).2.2]
  grind

/-! ## 5. Pair `7–8`: Gram overlap `1/d²` hits `0` bits at `d = 1` and `1` bit at `d² = 2` -/

/-- **Pair `7–8`:** for `d > 0` with `m = overlapSq d ∈ [0, 1]` (`d ≥ 1`), `twoPointLaw m` has
collision `C = 1` (`0` bits) iff `det (gram d [p₁, p₂]) = 0` (`d = 1`), and `C = 1/2` (`1` bit) iff
`d² = 2` (the second root of `det (gram d (ncPairings 6)) = 0`). -/
theorem gram_overlap_collision (d m : Rat) (hd : 0 < d) (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (hm : m = overlapSq d) :
    ((twoPointLaw m hm0 hm1).C = 1 ↔ PairingGram.det (gram d [p₁, p₂]) = 0) ∧
      ((twoPointLaw m hm0 hm1).C = 1 / 2 ↔ d ^ 2 = 2) := by
  have hd0 : d ≠ 0 := Rat.ne_of_gt hd
  have hd2 : d ^ 2 ≠ 0 := by
    intro h
    have : d * d = 0 := by grind
    rcases Rat.mul_eq_zero.mp this with e | e <;> exact hd0 e
  have hC := (twoPointLaw_collision m hm0 hm1).2.1
  have hC_half := (twoPointLaw_collision m hm0 hm1).2.2
  have hov : m = 1 / d ^ 2 := hm.trans (overlapSq_eq d hd0)
  refine ⟨?_, ?_⟩
  · rw [hC, hov, gram_two_det_zero_iff d hd0]
    constructor
    · intro h
      have hfac : (1 / d ^ 2) * (1 - 1 / d ^ 2) = 0 := by grind
      rcases Rat.mul_eq_zero.mp hfac with e | e
      · exfalso; grind
      · have hs : d ^ 2 = 1 := by grind
        have hf : (d - 1) * (d + 1) = 0 := by grind
        rcases Rat.mul_eq_zero.mp hf with r | r
        · left; grind
        · right; grind
    · rintro (rfl | h)
      · grind
      · exfalso; grind
  · rw [hC_half, hov]
    grind

/-! ## 6. Pair `8–10`: toric bosons carry `0` bits locally and `1` bit entangled across the cut -/

/-- **Pair `8–10`:** `toricDatum`'s bosons `e = gX`, `m = gZ` (`qA = 0`) generate `0`-bit product
boundaries `[0, pack gZ 0, pack 0 gZ, pack gZ gZ] = [0, 1, 2, 3]` and
`[0, pack gX 0, pack 0 gX, pack gX gX] = [0, 4, 8, 12]` (`purity16 = 16`) and a `1`-bit entangled
boundary `[0, pack gZ gZ, pack gX gX, pack gXZ gXZ] = [0, 3, 12, 15]` (`purity16 = 8`), while a
single fermion `pack gXZ 0` (`qA = 1`) lies in no bosonic boundary. -/
theorem toric_anyon_pair_purity :
    toricDatum.qA LadderBoundaries.gX = 0 ∧
      toricDatum.qA LadderBoundaries.gZ = 0 ∧
      toricDatum.qA LadderBoundaries.gXZ = 1 ∧
      [0, pack LadderBoundaries.gZ zero, pack zero LadderBoundaries.gZ,
        pack LadderBoundaries.gZ LadderBoundaries.gZ] = [0, 1, 2, 3] ∧
      [0, pack LadderBoundaries.gX zero, pack zero LadderBoundaries.gX,
        pack LadderBoundaries.gX LadderBoundaries.gX] = [0, 4, 8, 12] ∧
      [0, pack LadderBoundaries.gZ LadderBoundaries.gZ,
        pack LadderBoundaries.gX LadderBoundaries.gX,
        pack LadderBoundaries.gXZ LadderBoundaries.gXZ] = [0, 3, 12, 15] ∧
      purity16 [0, 1, 2, 3] false false = 16 ∧
      purity16 [0, 4, 8, 12] false false = 16 ∧
      purity16 [0, 3, 12, 15] false false = 8 ∧
      bosonic.all (fun S => !(S.contains (pack LadderBoundaries.gXZ zero))) = true := by
  decide +kernel

end ObeliskV6.Bridges.InformationJoins
