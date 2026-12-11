import ObeliskV6.Bridges.KleinFluxProbes
import ObeliskV6.Bridges.MirrorGappedBoundaries
import ObeliskV6.Bridges.SwapGappedBoundaries
import ObeliskV6.Bridges.AdaptiveMajorana
import ObeliskV6.Bridges.ConeQuaternionMemory

/-!
# Join: Klein flux probes, `D₈`/`Gt` gapped boundaries, and two-cell Majorana byproduct transport

Lean core only. Joins the `D₈` and `Gt` mirror-centre modules
(`Bridges.KleinFluxProbes`, `Bridges.MirrorGappedBoundaries`, `Bridges.SwapGappedBoundaries`)
directly to the two-cell Majorana boundary protocol (`Bridges.AdaptiveMajorana`) and the `Q₈`
holonomy memory join (`Bridges.ConeQuaternionMemory`).

**The stated choice.** Identifies the Klein subgroup `K = Bool × Bool` (`Cocycles.Z2xZ2.G`, where
`(true, false) = X`, `(false, true) = Z`, `(true, true) = XZ`) with the two-cell Pauli byproduct
group `AdaptiveMajorana.Action4.byproduct p q` (`X_L^p Z_L^q` acting on `Carrier4` and
`Boundary4 = (t, x, z)`), and the `D₈` mirror generator `m = ((false, false), true)` with the
Majorana exchange `Action4.braidSwap` (`(1 + g₀ g₂) ρ (1 − g₀ g₂)`, exchanging `p₁ ↔ p₂`).

**Proved.**
1. **Klein group homomorphism & probe recovery (`byproduct_add_boundary`, `byproduct_add_carrier`,
   `klein_probes_read_byproduct_signs`).** On both the `3`-component boundary state `(t, x, z)` and
   the `16`-component `4`-Majorana Clifford carrier `Carrier4`, composing `byproduct p₁ q₁` with
   `byproduct p₂ q₂` equals `byproduct (xor p₁ p₂) (xor q₁ q₂)` (`Z2xZ2.add`). Applying
   `byproduct p q` to `(1, 1, 1)` flips `z` iff `KleinFluxProbes.probe (F (p, q)) Z = 1` and flips
   `x` iff `KleinFluxProbes.probe (F (p, q)) X = 1`, so `KleinFluxProbes.decode (F g)` recovers the
   exact Majorana byproduct `(p, q)` from its cohomology class `[F g] ∈ H³(K; ℚ/ℤ)`.
2. **Mirror conjugation = Majorana braid swap (`braid_intertwines_mirror_conj_boundary`,
   `braid_intertwines_mirror_conj_carrier`).** Conjugating `iota g ∈ D₈` by the `D₈` mirror `m`
   sends `(p, q) ↦ (q, p)` (`MirrorTwoCategory.conj m (iota g) = iota (g.2, g.1)`), and on both
   `Boundary4` and the full `16`-component `Carrier4`, `braidSwap` intertwines `byproduct p q` with
   `byproduct q p`:
   `byproductConj q p (braidConj ψ) = braidConj (byproductConj p q ψ)`.
   In particular, `braidSwap` exchanges `(true, false)` (`X_L`, across-cell `p₂`) with
   `(false, true)` (`Z_L`, within-cell `p₁`) while fixing the central element `(true, true)`
   (`X_L Z_L`), whose `ConeQuaternionMemory` lift is `tX · tZ = tXZ` (`i · j = k` in `Q₈`) at
   memory index `𝓘(tX, tZ) = 2 = d²`.
3. **Single-pairing condensation vs full-Klein obstruction in `D₈` and `Gt`
   (`single_pairings_condense_full_klein_obstructed`).** Under `MirrorGappedBoundaries` and
   `SwapGappedBoundaries`, the two single-pairing cyclic subgroups `⟨Z⟩` (mask `3`, `p₁`) and
   `⟨X⟩` (mask `5`, `p₂`) form one `D₈`-conjugacy class (`rep 5 = 3`), are both `π̃`-anomaly-free in
   `D₈`, and have `Ω/2`-anomaly-free full preimages in `Gt` (`21845` and `13107`), as does the
   central subgroup `⟨XZ⟩` (mask `9`, preimage `39321`); whereas the joint Klein subgroup
   `K = ⟨X, Z⟩` (mask `15`, preimage `65535 = Q₈ × ⟨nappe⟩`) is obstructed in **both** `D₈` and
   `Gt`.
-/

namespace ObeliskV6.Bridges.MirrorFluxMajoranaJoin

open ObeliskV6.Cocycles.Z2xZ2
open ObeliskV6.Bridges.MirrorExtension
open ObeliskV6.Bridges.MirrorTwoCategory (conj)
open ObeliskV6.Bridges.KleinFluxProbes
open ObeliskV6.Bridges.AdaptiveMajorana
open ObeliskV6.Bridges.ConeQuaternionMemory

/-- Mirror swap on `K = Bool × Bool`: `(p, q) ↦ (q, p)`. -/
def mirrorSwapK (g : G) : G := (g.2, g.1)

/-- `D₈` conjugation by the mirror `m = ((false, false), true)` acts on `iota g` as `mirrorSwapK`. -/
theorem d8_mirror_conj_iota (g : G) :
    conj (zero, true) (iota g) = iota (mirrorSwapK g) := by
  obtain ⟨p, q⟩ := g
  cases p <;> cases q <;> decide

/-- Composition of `AdaptiveMajorana` byproducts on `Boundary4` is Klein group addition `add`. -/
theorem byproduct_add_boundary (g₁ g₂ : G) (o₁ o₂ : Bool) (b : Boundary4) :
    boundaryStep4 (.byproduct g₁.1 g₁.2) o₁ (boundaryStep4 (.byproduct g₂.1 g₂.2) o₂ b) =
      boundaryStep4 (.byproduct (add g₁ g₂).1 (add g₁ g₂).2) false b := by
  obtain ⟨p1, q1⟩ := g₁
  obtain ⟨p2, q2⟩ := g₂
  obtain ⟨t, x, z⟩ := b
  cases p1 <;> cases q1 <;> cases p2 <;> cases q2 <;>
    simp only [add, boundaryStep4] <;> grind

/-- Composition of `AdaptiveMajorana` byproducts on the full `16`-component `4`-Majorana carrier
`Carrier4` is Klein group addition `add`. -/
theorem byproduct_add_carrier (g₁ g₂ : G) (ψ : Carrier4) :
    byproductConj g₁.1 g₁.2 (byproductConj g₂.1 g₂.2 ψ) =
      byproductConj (add g₁ g₂).1 (add g₁ g₂).2 ψ := by
  have hmat :
      ∀ (p1 q1 p2 q2 : Bool) (L : Fin 16),
        byproductConj p1 q1 (byproductConj p2 q2 (fun K => if K = L then (1, 0) else (0, 0))) =
          byproductConj (xor p1 p2) (xor q1 q2) (fun K => if K = L then (1, 0) else (0, 0)) ∧
        byproductConj p1 q1 (byproductConj p2 q2 (fun K => if K = L then (0, 1) else (0, 0))) =
          byproductConj (xor p1 p2) (xor q1 q2) (fun K => if K = L then (0, 1) else (0, 0)) := by
    intro p1 q1 p2 q2 L
    cases p1 <;> cases q1 <;> cases p2 <;> cases q2 <;> revert L <;> decide +kernel
  obtain ⟨p1, q1⟩ := g₁
  obtain ⟨p2, q2⟩ := g₂
  funext L
  -- Direct index lookup on `pauliXConj` / `pauliZConj` since `M ^^^ (M ^^^ L) = L`
  cases p1 <;> cases q1 <;> cases p2 <;> cases q2
  all_goals
    dsimp only [add, byproductConj, pauliZConj, pauliXConj, mulRightMono, mulLeftMono]
    revert L
    decide

/-- **Two-probe recovery matches Majorana boundary sign flips:**
For every `g = (p, q) ∈ K`, applying `byproduct p q` to `(1, 1, 1)` produces
`(1, 1 − 2 · probe (F g) X, 1 − 2 · probe (F g) Z)`, and `decode (F g) = g` recovers the exact
Majorana byproduct from its cohomology class `[F g] ∈ H³(K; ℚ/ℤ)`. -/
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
  -- Check on each of the 16 real and 16 imaginary basis vectors, then extend by linearity!
  -- Even simpler: expand `byproductConj` and `braidConj` at each `L : Fin 16`; each output entry
  -- is a fixed linear combination of `ψ` at a finite set of indices!
  obtain ⟨p, q⟩ := g
  funext L
  -- Express `L` by fin_cases (`0 .. 15`) so `cross 4` and `sgn` evaluate concretely, then `grind`!
  rcases L with ⟨l, hl⟩
  match l, hl with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
  | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ =>
    cases p <;> cases q <;>
      dsimp only [mirrorSwapK, byproductConj, braidConj, pauliZConj, pauliXConj,
        addC, mulLeftMono, mulRightMono, cross, sgn] <;>
      grind

/-- **Central `XZ` flux, `Q₈` loop holonomy `k = i · j`, and `D₈`/`Gt` gapped-boundary split:**
1. The central Klein flux `gXZ = (true, true)` is fixed by `mirrorSwapK` (`D₈` mirror conjugation),
   gives both `X` and `Z` probe readings equal to `1`, and corresponds in `ConeQuaternionMemory` to
   `tX · tZ = tXZ` (`i · j = k`) at memory invariant `𝓘(tX, tZ) = 2`.
2. In `MirrorGappedBoundaries` and `SwapGappedBoundaries`, the two single-pairing subgroups
   `⟨Z⟩` (mask `3`, `p₁`) and `⟨X⟩` (mask `5`, `p₂`) lie in one `D₈`-conjugacy class (`rep 5 = 3`),
   are anomaly-free in `D₈` and on their full `Gt` preimages (`21845` and `13107`), as is `⟨XZ⟩`
   (mask `9`, `Gt` preimage `39321`); whereas the joint Klein subgroup `K = ⟨X, Z⟩` (mask `15`,
   `Gt` preimage `65535`) is obstructed in **both** `D₈` and `Gt`. -/
theorem single_pairings_condense_full_klein_obstructed :
    (mirrorSwapK (true, true) = (true, true) ∧
      probe (F (true, true)) (true, false) = 1 ∧
      probe (F (true, true)) (false, true) = 1 ∧
      ObeliskV6.Forms.Traceless.tX.matrix.mul ObeliskV6.Forms.Traceless.tZ.matrix =
        ObeliskV6.Forms.Traceless.tXZ.matrix ∧
      ObeliskV6.Bridges.Information.MemoryInvariant.inv
        ObeliskV6.Forms.Traceless.tX.matrix ObeliskV6.Forms.Traceless.tZ.matrix = 2) ∧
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

end ObeliskV6.Bridges.MirrorFluxMajoranaJoin
