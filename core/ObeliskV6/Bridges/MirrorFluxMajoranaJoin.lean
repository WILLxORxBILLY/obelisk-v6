import ObeliskV6.Bridges.KleinFluxProbes
import ObeliskV6.Bridges.MirrorGappedBoundaries
import ObeliskV6.Bridges.SwapGappedBoundaries
import ObeliskV6.Bridges.AdaptiveMajorana
import ObeliskV6.Bridges.ConeQuaternionMemory
import ObeliskV6.Bridges.DistinctionGroup
import ObeliskV6.Bridges.MirrorBoundaryCount
import ObeliskV6.Bridges.MirrorConeDefect

/-!
# Join: Klein flux probes, four distinctions, `D₈`/`Gt` gapped boundary conditions, and two-cell Majorana byproduct transport

Lean core only. Joins `Bridges.DistinctionGroup` (`Obelisk.Distinctions` ports `neither`, `is`,
`isNot`, `both` and exchange `exchIs`), the `D₈` and `Gt` mirror-centre modules
(`Bridges.KleinFluxProbes`, `Bridges.MirrorGappedBoundaries`, `Bridges.SwapGappedBoundaries`,
`Bridges.MirrorBoundaryCount`, `Bridges.MirrorConeDefect`), the two-cell Majorana boundary protocol
(`Bridges.AdaptiveMajorana`), and the `Q₈` holonomy memory join (`Bridges.ConeQuaternionMemory`).

**Stated choice:** Identifies the Klein subgroup `K = Bool × Bool` (`Cocycles.Z2xZ2.G`, labelled via
`Bridges.DistinctionGroup.toG` as `neither = (false, false)`, `is = (true, false)`,
`isNot = (false, true)`, `both = (true, true)`) with the two-cell Pauli byproduct group
`AdaptiveMajorana.Action4.byproduct p q` (`X_L^p Z_L^q` acting on `Carrier4` and
`Boundary4 = (t, x, z)`), and the `D₈` mirror generator `m = ((false, false), true)` with both the
distinction exchange `Obelisk.Distinctions.exchIs` and the Majorana exchange `Action4.braidSwap`
(`(1 + g₀ g₂) ρ (1 − g₀ g₂)`, exchanging `p₁ ↔ p₂`).

**Proved.**
1. **Four distinctions ↔ Klein flux classes ↔ Majorana byproducts (`distinction_klein_bijection`,
   `byproduct_add_boundary`, `byproduct_add_carrier`, `klein_probes_read_byproduct_signs`).**
   `fromG` and `DistinctionGroup.toG` form an explicit two-sided bijection between the four
   distinctions (`neither`, `is`, `isNot`, `both`) and `K = Bool × Bool`, factoring through
   `KleinFluxProbes.decode (F _)` on every cohomologous representative (`same`). On both the
   `3`-component boundary state `(t, x, z)` and the `16`-component `4`-Majorana Clifford carrier
   `Carrier4`, composing `byproduct p₁ q₁` with `byproduct p₂ q₂` equals `byproduct` at
   `Z2xZ2.add`, and `KleinFluxProbes.probe` reads the exact `(x, z)` sign flips of `byproduct`.
2. **Mirror conjugation = distinction exchange `exchIs` = Majorana braid swap
   (`mirror_swap_matches_distinction_exchIs`, `braid_intertwines_mirror_conj_boundary`,
   `braid_intertwines_mirror_conj_carrier`).** Conjugating `iota g ∈ D₈` by the `D₈` mirror `m`
   acts as `mirrorSwapK` (`(p, q) ↦ (q, p)`), which coincides on `Obelisk.Distinctions` ports with
   `exchIs` (`is ↔ isNot`, fixing `neither` and `both`) and intertwines `byproduct p q` with
   `byproduct q p` under `braidSwap` / `braidConj` on both `Boundary4` and `Carrier4`. The fixed
   nontrivial element `both = (true, true)` (`X_L Z_L`) lifts in `ConeQuaternionMemory` to
   `tX · tZ = tXZ` (`i · j = k` in `Q₈`) at memory index `2`.
3. **Gapped boundary gluing, full-Klein obstruction, and mirror-defect channel sign
   (`single_pairings_condense_full_klein_obstructed`, `mirror_boundary_count_and_defect_join`,
   `mirror_flux_majorana_witness`).** In `MirrorGappedBoundaries`, `SwapGappedBoundaries`, and
   `MirrorBoundaryCount`, the two single-pairing subgroups `⟨isNot⟩` (mask `3`, `p₁`) and `⟨is⟩`
   (mask `5`, `p₂`) are anomaly-free in `D₈` and `Gt` and glue via `PairEquiv` to a single minimal
   gapped boundary condition `(3, [0])` among the `14` classes, whereas `⟨both⟩` (mask `9`) carries
   two inequivalent classes and the joint Klein group `K` (mask `15`, `Gt` preimage `65535`) is
   obstructed in both `D₈` and `Gt`. Under `MirrorConeDefect`, `diagProbe` recovers the `both`
   quaternion commutator across cohomologous representatives, and two Klein fluxes lie in the same
   `⟨X⟩` double coset of `D □ D = V_[e] ⊞ V_[Z]` iff their Majorana byproducts give the same `x`
   sign on `(1, 1, 1)`.
-/

namespace ObeliskV6.Bridges.MirrorFluxMajoranaJoin

open ObeliskV6.Cocycles.Z2xZ2
open ObeliskV6.Bridges.MirrorExtension
open ObeliskV6.Bridges.MirrorTwoCategory (conj Hset)
open ObeliskV6.Bridges.KleinFluxProbes
open ObeliskV6.Bridges.AdaptiveMajorana
open ObeliskV6.Bridges.ConeQuaternionMemory
open ObeliskV6.Bridges.DistinctionGroup (Name toG toPort onIs dIs)

/-- Inverse of `DistinctionGroup.toG`, mapping the four Klein elements `Bool × Bool` onto the four
distinction names (`neither`, `is`, `isNot`, `both`). -/
def fromG : G → Name
  | (false, false) => .neither
  | (true, false)  => .is
  | (false, true)  => .isNot
  | (true, true)   => .both

/-- **Explicit four-way bijection between `Obelisk.Distinctions` and Klein flux cohomology classes:**
`fromG` and `DistinctionGroup.toG` are mutual inverses, `decode (F (toG n))` recovers `n` on every
cohomologous representative `f` (`same f (F (toG n))`), and `toPort ∘ fromG` enumerates the four
ports `neither`, `is`, `isNot`, `both` of `Obelisk.Distinctions`. -/
theorem distinction_klein_bijection :
    (∀ n : Name, fromG (toG n) = n) ∧
    (∀ g : G, toG (fromG g) = g) ∧
    (∀ n : Name, fromG (decode (F (toG n))) = n) ∧
    (∀ n : Name, ∀ f : Co, same f (F (toG n)) → fromG (decode f) = n) ∧
    (toPort (fromG (false, false)) = Obelisk.Distinctions.neither ∧
      toPort (fromG (true, false)) = Obelisk.Distinctions.is ∧
      toPort (fromG (false, true)) = Obelisk.Distinctions.isNot ∧
      toPort (fromG (true, true)) = Obelisk.Distinctions.both) := by
  refine ⟨?_, ?_, ?_, ?_, ⟨rfl, rfl, rfl, rfl⟩⟩
  · intro n; cases n <;> rfl
  · intro ⟨p, q⟩; cases p <;> cases q <;> rfl
  · intro n; cases n <;> decide
  · intro n f hf
    have hp1 := probe_invariant hf (false, true)
    have hp2 := probe_invariant hf (true, false)
    have hdec : decode f = decode (F (toG n)) := by
      unfold decode
      rw [hp1, hp2]
    rw [hdec]
    cases n <;> decide

/-- Mirror swap on `K = Bool × Bool`: `(p, q) ↦ (q, p)`. -/
def mirrorSwapK (g : G) : G := (g.2, g.1)

/-- `D₈` conjugation by the mirror `m = ((false, false), true)` acts on `iota g` as `mirrorSwapK`. -/
theorem d8_mirror_conj_iota (g : G) :
    conj (zero, true) (iota g) = iota (mirrorSwapK g) := by
  obtain ⟨p, q⟩ := g
  cases p <;> cases q <;> decide

/-- `mirrorSwapK` coincides with `DistinctionGroup.dIs` and `Obelisk.Distinctions.exchIs`: it
exchanges `is ↔ isNot` while fixing `neither` and `both`. -/
theorem mirror_swap_matches_distinction_exchIs (n : Name) :
    mirrorSwapK (toG n) = dIs (toG n) ∧
    fromG (mirrorSwapK (toG n)) = onIs n ∧
    Obelisk.ExteriorField.Coincide
      (Obelisk.Distinctions.exchIs (toPort n))
      (toPort (fromG (mirrorSwapK (toG n)))) := by
  have hex := (ObeliskV6.Bridges.DistinctionGroup.exchange_matches n).1
  have hon : fromG (mirrorSwapK (toG n)) = onIs n := by cases n <;> rfl
  refine ⟨rfl, hon, ?_⟩
  rw [hon]
  exact hex

/-- Composition of `AdaptiveMajorana` byproducts on `Boundary4` is Klein group addition `add`. -/
theorem byproduct_add_boundary (g₁ g₂ : G) (o₁ o₂ : Bool) (b : Boundary4) :
    boundaryStep4 (.byproduct g₁.1 g₁.2) o₁ (boundaryStep4 (.byproduct g₂.1 g₂.2) o₂ b) =
      boundaryStep4 (.byproduct (add g₁ g₂).1 (add g₁ g₂).2) false b := by
  obtain ⟨p1, q1⟩ := g₁
  obtain ⟨p2, q2⟩ := g₂
  obtain ⟨t, x, z⟩ := b
  cases p1 <;> cases q1 <;> cases p2 <;> cases q2 <;>
    simp only [add, boundaryStep4] <;> grind

private def basisRe (K : Fin 16) : Carrier4 :=
  fun L => if L = K then (1, 0) else (0, 0)

private def basisIm (K : Fin 16) : Carrier4 :=
  fun L => if L = K then (0, 1) else (0, 0)

private def basisSum (ψ : Carrier4) : Nat → Carrier4
  | 0 => fun _ => (0, 0)
  | k + 1 =>
    if h : k < 16 then
      addC (basisSum ψ k)
        (addC (scaleC (ψ ⟨k, h⟩).1 (basisRe ⟨k, h⟩))
          (scaleC (ψ ⟨k, h⟩).2 (basisIm ⟨k, h⟩)))
    else basisSum ψ k

private theorem basisSum_eq (ψ : Carrier4) : basisSum ψ 16 = ψ := by
  funext ⟨l, hl⟩
  have hcases :
      l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 ∨ l = 6 ∨ l = 7 ∨
      l = 8 ∨ l = 9 ∨ l = 10 ∨ l = 11 ∨ l = 12 ∨ l = 13 ∨ l = 14 ∨ l = 15 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp [basisSum, basisRe, basisIm, addC, scaleC])

private theorem mulLeftMono_add (re im : Int) (M : Fin 16) (ψ φ : Carrier4) :
    mulLeftMono re im M (addC ψ φ) = addC (mulLeftMono re im M ψ) (mulLeftMono re im M φ) := by
  funext L; dsimp only [mulLeftMono, addC]; rw [Prod.mk.injEq]; constructor <;> grind

private theorem mulLeftMono_scale (re im k : Int) (M : Fin 16) (ψ : Carrier4) :
    mulLeftMono re im M (scaleC k ψ) = scaleC k (mulLeftMono re im M ψ) := by
  funext L; dsimp only [mulLeftMono, scaleC]; rw [Prod.mk.injEq]; constructor <;> grind

private theorem mulRightMono_add (re im : Int) (M : Fin 16) (ψ φ : Carrier4) :
    mulRightMono re im M (addC ψ φ) = addC (mulRightMono re im M ψ) (mulRightMono re im M φ) := by
  funext L; dsimp only [mulRightMono, addC]; rw [Prod.mk.injEq]; constructor <;> grind

private theorem mulRightMono_scale (re im k : Int) (M : Fin 16) (ψ : Carrier4) :
    mulRightMono re im M (scaleC k ψ) = scaleC k (mulRightMono re im M ψ) := by
  funext L; dsimp only [mulRightMono, scaleC]; rw [Prod.mk.injEq]; constructor <;> grind

private theorem byproductConj_add (a b : Bool) (ψ φ : Carrier4) :
    byproductConj a b (addC ψ φ) = addC (byproductConj a b ψ) (byproductConj a b φ) := by
  cases a <;> cases b <;> (
    dsimp only [byproductConj, pauliXConj, pauliZConj]
    try rw [mulLeftMono_add, mulRightMono_add]
    try rw [mulLeftMono_add, mulRightMono_add])

private theorem byproductConj_scale (a b : Bool) (k : Int) (ψ : Carrier4) :
    byproductConj a b (scaleC k ψ) = scaleC k (byproductConj a b ψ) := by
  cases a <;> cases b <;> (
    dsimp only [byproductConj, pauliXConj, pauliZConj]
    try rw [mulLeftMono_scale, mulRightMono_scale]
    try rw [mulLeftMono_scale, mulRightMono_scale])

private theorem braidConj_add (ψ φ : Carrier4) :
    braidConj (addC ψ φ) = addC (braidConj ψ) (braidConj φ) := by
  funext L
  dsimp only [braidConj, addC, mulLeftMono, mulRightMono]
  rw [Prod.mk.injEq]; constructor <;> grind

private theorem braidConj_scale (k : Int) (ψ : Carrier4) :
    braidConj (scaleC k ψ) = scaleC k (braidConj ψ) := by
  funext L
  dsimp only [braidConj, addC, scaleC, mulLeftMono, mulRightMono]
  rw [Prod.mk.injEq]; constructor <;> grind

private theorem eq_of_basis_linear (T U : Carrier4 → Carrier4)
    (hTz : T (fun _ => (0, 0)) = (fun _ => (0, 0)))
    (hUz : U (fun _ => (0, 0)) = (fun _ => (0, 0)))
    (hTa : ∀ ψ φ, T (addC ψ φ) = addC (T ψ) (T φ))
    (hUa : ∀ ψ φ, U (addC ψ φ) = addC (U ψ) (U φ))
    (hTs : ∀ k ψ, T (scaleC k ψ) = scaleC k (T ψ))
    (hUs : ∀ k ψ, U (scaleC k ψ) = scaleC k (U ψ))
    (hRe : ∀ K L : Fin 16, T (basisRe K) L = U (basisRe K) L)
    (hIm : ∀ K L : Fin 16, T (basisIm K) L = U (basisIm K) L)
    (ψ : Carrier4) : T ψ = U ψ := by
  suffices hk : ∀ n : Nat, T (basisSum ψ n) = U (basisSum ψ n) by
    rw [← basisSum_eq ψ]
    exact hk 16
  intro n
  induction n with
  | zero =>
    dsimp only [basisSum]
    rw [hTz, hUz]
  | succ k ih =>
    dsimp only [basisSum]
    split
    · next hk =>
      rw [hTa, hTa, hTs, hTs, hUa, hUa, hUs, hUs, ih]
      have eR : T (basisRe ⟨k, hk⟩) = U (basisRe ⟨k, hk⟩) := funext (hRe ⟨k, hk⟩)
      have eI : T (basisIm ⟨k, hk⟩) = U (basisIm ⟨k, hk⟩) := funext (hIm ⟨k, hk⟩)
      rw [eR, eI]
    · exact ih

private theorem byproductConj_zero (a b : Bool) :
    byproductConj a b (fun _ => (0, 0)) = (fun _ => (0, 0)) := by
  funext L; revert a b L; decide +kernel

private theorem braidConj_zero :
    braidConj (fun _ => (0, 0)) = (fun _ => (0, 0)) := by
  funext L; revert L; decide +kernel

/-- Composition of `AdaptiveMajorana` byproducts on the full `16`-component `4`-Majorana carrier
`Carrier4` is Klein group addition `add`. -/
theorem byproduct_add_carrier (g₁ g₂ : G) (ψ : Carrier4) :
    byproductConj g₁.1 g₁.2 (byproductConj g₂.1 g₂.2 ψ) =
      byproductConj (add g₁ g₂).1 (add g₁ g₂).2 ψ := by
  apply eq_of_basis_linear
    (fun φ => byproductConj g₁.1 g₁.2 (byproductConj g₂.1 g₂.2 φ))
    (fun φ => byproductConj (add g₁ g₂).1 (add g₁ g₂).2 φ)
  · rw [byproductConj_zero, byproductConj_zero]
  · rw [byproductConj_zero]
  · intro a b; rw [byproductConj_add, byproductConj_add]
  · intro a b; rw [byproductConj_add]
  · intro k a; rw [byproductConj_scale, byproductConj_scale]
  · intro k a; rw [byproductConj_scale]
  · obtain ⟨p1, q1⟩ := g₁; obtain ⟨p2, q2⟩ := g₂
    revert p1 q1 p2 q2; decide +kernel
  · obtain ⟨p1, q1⟩ := g₁; obtain ⟨p2, q2⟩ := g₂
    revert p1 q1 p2 q2; decide +kernel

/-- **Two-probe recovery matches Majorana boundary sign flips:**
For every `g = (p, q) ∈ K`, applying `byproduct p q` to `(1, 1, 1)` produces
`(1, 1 − 2 · probe (F g) (true, false), 1 − 2 · probe (F g) (false, true))`, and `decode (F g) = g`
recovers the exact Majorana byproduct from its cohomology class `[F g] ∈ H³(K; ℚ/ℤ)`. -/
theorem klein_probes_read_byproduct_signs (g : G) :
    let kX : G := (true, false)
    let kZ : G := (false, true)
    boundaryStep4 (.byproduct g.1 g.2) false (1, 1, 1) =
      (1, 1 - 2 * probe (F g) kX, 1 - 2 * probe (F g) kZ) ∧
    decode (F g) = g := by
  obtain ⟨p, q⟩ := g
  cases p <;> cases q <;> decide

/-- **Majorana `braidSwap` implements `D₈` mirror conjugation on `Boundary4`:**
`byproduct (mirrorSwapK g) ∘ braidSwap = braidSwap ∘ byproduct g`, exchanging `X_L ↔ Z_L` and
fixing central `X_L Z_L`. -/
theorem braid_intertwines_mirror_conj_boundary (g : G) (b : Boundary4) :
    boundaryStep4 (.byproduct (mirrorSwapK g).1 (mirrorSwapK g).2) false
        (boundaryStep4 .braidSwap false b) =
      boundaryStep4 .braidSwap false (boundaryStep4 (.byproduct g.1 g.2) false b) := by
  obtain ⟨p, q⟩ := g
  obtain ⟨t, x, z⟩ := b
  cases p <;> cases q <;> simp only [mirrorSwapK, boundaryStep4] <;> grind

/-- **Majorana `braidConj` implements `D₈` mirror conjugation on the full `16`-component
`Carrier4`:** `byproductConj q p (braidConj ψ) = braidConj (byproductConj p q ψ)`. -/
theorem braid_intertwines_mirror_conj_carrier (g : G) (ψ : Carrier4) :
    byproductConj (mirrorSwapK g).1 (mirrorSwapK g).2 (braidConj ψ) =
      braidConj (byproductConj g.1 g.2 ψ) := by
  apply eq_of_basis_linear
    (fun φ => byproductConj (mirrorSwapK g).1 (mirrorSwapK g).2 (braidConj φ))
    (fun φ => braidConj (byproductConj g.1 g.2 φ))
  · rw [braidConj_zero, byproductConj_zero]
  · rw [byproductConj_zero, braidConj_zero]
  · intro a b; rw [braidConj_add, byproductConj_add]
  · intro a b; rw [byproductConj_add, braidConj_add]
  · intro k a; rw [braidConj_scale, byproductConj_scale]
  · intro k a; rw [byproductConj_scale, braidConj_scale]
  · obtain ⟨p, q⟩ := g; revert p q; decide +kernel
  · obtain ⟨p, q⟩ := g; revert p q; decide +kernel

/-- **Central `XZ` flux, `Q₈` loop holonomy `k = i · j`, and `D₈`/`Gt` gapped-boundary split:**
1. The central Klein flux `toG .both = (true, true)` is fixed by `mirrorSwapK` (`D₈` mirror
   conjugation), gives both `(true, false)` and `(false, true)` probe readings equal to `1`, and
   corresponds in `ConeQuaternionMemory` to `tX · tZ = tXZ` (`i · j = k`) at memory invariant `2`.
2. In `MirrorGappedBoundaries` and `SwapGappedBoundaries`, the two single-pairing subgroups
   (masks `3` and `5`, corresponding to `p₁` and `p₂`) lie in one `D₈`-conjugacy class
   (`rep 5 = 3`), are anomaly-free in `D₈` and on their full `Gt` preimages (`21845` and `13107`),
   as is `⟨both⟩` (mask `9`, `Gt` preimage `39321`); whereas the joint Klein subgroup `K`
   (mask `15`, `Gt` preimage `65535`) is obstructed in **both** `D₈` and `Gt`. -/
theorem single_pairings_condense_full_klein_obstructed :
    (mirrorSwapK (true, true) = (true, true) ∧
      probe (F (true, true)) (true, false) = 1 ∧
      probe (F (true, true)) (false, true) = 1 ∧
      ObeliskV6.Bridges.SpinBoundary.tX.matrix.mul
        ObeliskV6.Bridges.SpinBoundary.tZ.matrix =
        ObeliskV6.Bridges.SpinBoundary.tXZ.matrix ∧
      ObeliskV6.Bridges.Information.MemoryInvariant.inv
        ObeliskV6.Bridges.SpinBoundary.tX.matrix
        ObeliskV6.Bridges.SpinBoundary.tZ.matrix = 2) ∧
    (ObeliskV6.Bridges.MirrorGappedBoundaries.rep 5 = 3 ∧
      ObeliskV6.Bridges.MirrorGappedBoundaries.freeMasks.contains 3 = true ∧
      ObeliskV6.Bridges.MirrorGappedBoundaries.freeMasks.contains 5 = true ∧
      ObeliskV6.Bridges.MirrorGappedBoundaries.freeMasks.contains 9 = true ∧
      ObeliskV6.Bridges.MirrorGappedBoundaries.freeMasks.contains 15 = false ∧
      ObeliskV6.Bridges.SwapGappedBoundaries.freeMasks.contains
        (ObeliskV6.Bridges.SwapGappedBoundaries.preD 3) = true ∧
      ObeliskV6.Bridges.SwapGappedBoundaries.freeMasks.contains
        (ObeliskV6.Bridges.SwapGappedBoundaries.preD 5) = true ∧
      ObeliskV6.Bridges.SwapGappedBoundaries.freeMasks.contains
        (ObeliskV6.Bridges.SwapGappedBoundaries.preD 9) = true ∧
      ObeliskV6.Bridges.SwapGappedBoundaries.freeMasks.contains
        (ObeliskV6.Bridges.SwapGappedBoundaries.preD 15) = false) := by
  refine ⟨⟨rfl, by decide, by decide, loop_is_k.1, q8_memory.2.1⟩, ?_⟩
  decide +kernel

/-- **Join to `MirrorBoundaryCount` and `MirrorConeDefect`:**
1. All four trivialisations on the two single-pairing subgroups (`(3, [0])`, `(3, [1])`,
   `(5, [0])`, `(5, [1])`) glue under `MirrorBoundaryCount.PairEquiv` to the single representative
   `(3, [0])` among the `14` minimal gapped boundary conditions, whereas the two trivialisations
   `(9, [0])` and `(9, [1])` on the central `both` subgroup remain inequivalent.
2. Under `MirrorConeDefect`, `diagProbe` recovers the diagonal `both` commutator across every
   cohomologous representative (`1` on `is` and `isNot`, `0` on `neither` and `both`), and two
   Klein fluxes `g, h` lie in the same `⟨X⟩` double coset of `D □ D = V_[e] ⊞ V_[Z]` iff their
   Majorana byproducts assign the same `X_L` sign `(boundaryStep4 ... (1, 1, 1)).2.1`. -/
theorem mirror_boundary_count_and_defect_join :
    (ObeliskV6.Bridges.MirrorBoundaryCount.PairEquiv 3
        (ObeliskV6.Bridges.MirrorBoundaryCount.psiQ (3, [1]))
        3 (ObeliskV6.Bridges.MirrorBoundaryCount.psiQ (3, [0])) ∧
      ObeliskV6.Bridges.MirrorBoundaryCount.PairEquiv 5
        (ObeliskV6.Bridges.MirrorBoundaryCount.psiQ (5, [0]))
        3 (ObeliskV6.Bridges.MirrorBoundaryCount.psiQ (3, [0])) ∧
      ObeliskV6.Bridges.MirrorBoundaryCount.PairEquiv 5
        (ObeliskV6.Bridges.MirrorBoundaryCount.psiQ (5, [1]))
        3 (ObeliskV6.Bridges.MirrorBoundaryCount.psiQ (3, [0])) ∧
      ¬ ObeliskV6.Bridges.MirrorBoundaryCount.PairEquiv 9
        (ObeliskV6.Bridges.MirrorBoundaryCount.psiQ (9, [0]))
        9 (ObeliskV6.Bridges.MirrorBoundaryCount.psiQ (9, [1])) ∧
      (∀ Bd : Type, ObeliskV6.Bridges.MirrorBoundaryCount.MinimalBoundaryClassification Bd →
        ∃ l : List Bd, l.length = 14 ∧ l.Nodup ∧ ∀ b : Bd, b ∈ l)) ∧
    ((∀ n : Name, ∀ f : Co, same f (F (toG n)) →
        probe (F (toG n)) (toG .both) = 0 ∧
        ObeliskV6.Bridges.MirrorConeDefect.diagProbe f =
          ObeliskV6.Bridges.LadderSurface.chi (toG n) (toG .both)) ∧
      (∀ g h : G,
        (Hset.any fun h1 => Hset.any fun h2 =>
          mul (mul h1 (iota g)) h2 == iota h) =
        ((boundaryStep4 (.byproduct g.1 g.2) false (1, 1, 1)).2.1 ==
          (boundaryStep4 (.byproduct h.1 h.2) false (1, 1, 1)).2.1))) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ObeliskV6.Bridges.MirrorBoundaryCount.boundary_count⟩, ⟨?_, ?_⟩⟩
  · exact ObeliskV6.Bridges.MirrorBoundaryCount.glued
      ((3, [1]), (3, [0]), 2, []) (by decide)
  · exact ObeliskV6.Bridges.MirrorBoundaryCount.glued
      ((5, [0]), (3, [0]), 4, []) (by decide)
  · exact ObeliskV6.Bridges.MirrorBoundaryCount.glued
      ((5, [1]), (3, [0]), 6, []) (by decide)
  · exact ObeliskV6.Bridges.MirrorBoundaryCount.not_equiv (9, [0]) (9, [1]) (by decide +kernel)
  · intro n f hf
    have hdiag := ObeliskV6.Bridges.MirrorConeDefect.diagonal_commutator_from_sum
      (toG n) f hf false false
    have hchi := (ObeliskV6.Bridges.MirrorConeDefect.chi_from_ordered_probes (toG n) f hf).2.2.2
    exact ⟨hdiag.1, hchi.symm⟩
  · intro ⟨g1, g2⟩ ⟨h1, h2⟩
    cases g1 <;> cases g2 <;> cases h1 <;> cases h2 <;> decide

/-- Unconditional concrete witness verifying the four-distinction Klein flux bijection, two-cell
Majorana `braidSwap` transport `A4 ↦ 2 • C4`, `MirrorBoundaryCount` single-pairing gluing (`1` of
`14` classes from `4` trivialisations), and `MirrorConeDefect` diagonal commutator probes. -/
theorem mirror_flux_majorana_witness :
    ([Name.neither, .is, .isNot, .both].map (fun n => fromG (decode (F (toG n)))) =
      [Name.neither, .is, .isNot, .both]) ∧
    ([Name.neither, .is, .isNot, .both].map (fun n => fromG (mirrorSwapK (toG n))) =
      [Name.neither, .isNot, .is, .both]) ∧
    (carrierStep4 .braidSwap false (ofMSt ObeliskPairing.Majorana.Majorana.A4) =
      scaleC 2 (ofMSt ObeliskPairing.Majorana.Majorana.C4)) ∧
    (ObeliskV6.Bridges.MirrorBoundaryCount.classReps.length = 14 ∧
      (ObeliskV6.Bridges.MirrorBoundaryCount.reps.filter fun p =>
        ObeliskV6.Bridges.MirrorGappedBoundaries.rep p.1 == 3).length = 4 ∧
      (ObeliskV6.Bridges.MirrorBoundaryCount.classReps.filter fun p =>
        ObeliskV6.Bridges.MirrorGappedBoundaries.rep p.1 == 3).length = 1) ∧
    (ObeliskV6.Bridges.MirrorConeDefect.diagProbe (F (toG .neither)) = 0 ∧
      ObeliskV6.Bridges.MirrorConeDefect.diagProbe (F (toG .is)) = 1 ∧
      ObeliskV6.Bridges.MirrorConeDefect.diagProbe (F (toG .isNot)) = 1 ∧
      ObeliskV6.Bridges.MirrorConeDefect.diagProbe (F (toG .both)) = 0) := by
  refine ⟨by decide, by decide, braidSwap_A4_eq_two_C4 false, ?_, ?_⟩
  · decide
  · decide

end ObeliskV6.Bridges.MirrorFluxMajoranaJoin
