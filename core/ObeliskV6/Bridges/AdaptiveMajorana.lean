import Obelisk.Primitives
import Obelisk.Readings.Pairing.Majorana
import ObeliskV6.Forms.AdaptiveProtocol
import ObeliskV6.Fusion.Ising
import ObeliskV6.Bridges.PairingGram

/-!
# Join: two-cell Majorana pairings, the Ising loop overlap, and adaptive byproduct transport

Lean core only. Joins `Obelisk.Primitives` (`IsCell`, `radialSetpoint`, `verticalSetpoint`),
`Bridges.PairingGram` (`p₁`, `p₂`, `loops`, `gram_two_overlap`), `Fusion.Ising` (`dsq`),
`Readings.Pairing.Majorana` (`MSt`, `A4`, `C4`, `ovl`, `cross`, `sgn`, `gprod`, `coefC`), and
`Forms.AdaptiveProtocol` (`Protocol`, `Representation`, `SamePredictions`).

**The stated choice.** Two cells in a row carry four setpoint endpoints `0, 1, 2, 3`, read as four
Majorana modes `g₀, g₁, g₂, g₃` in the parity-`+1` subspace (`-g₀g₁g₂g₃ = +1`), with within-cell
bilinear `Z_L = i g₀g₁` (`PairingGram.p₁`) and nested across-cell bilinear `X_L = i g₁g₂`
(`PairingGram.p₂`).

**Proved.**
1. **Two-cell pairing dictionary (`p1_factors_give_A4`, `p2_factors_give_C4`,
   `ising_loops_eq_majorana_overlap`).** The partner indices of `PairingGram.p₁` and
   `PairingGram.p₂` build `Majorana.A4` and `Majorana.C4` through `Majorana.pairF` and
   `Majorana.gprod 4`, and at `D = Ising.dsq Ising.L.N = 2` the Temperley–Lieb loop ratio
   `D ^ loops p₁ p₂ / D ^ ((loops p₁ p₁ + loops p₂ p₂) / 2)` equals the Majorana state overlap
   `ovl 4 A4 C4 / ovl 4 A4 A4 = 1 / 2` (channel-sign constant `0`), inhabited on pairs of cells
   from `Obelisk.isCell_nonempty`.
2. **Clifford carrier and adaptive protocol representation (`majoranaRep`,
   `majorana_adaptive_law`, `majorana_samePredictions_iff`).** On the `16`-component 4-Majorana
   carrier `Carrier4 = Fin 16 → Int × Int` with multiplication defined from `Majorana.cross 4` and
   `Majorana.sgn`, projective measurements of `p₁` (`measP1`) and `p₂` (`measP2`), the Majorana
   braid `(1 + g₀g₂) ρ (1 - g₀g₂)` exchanging `p₁` and `p₂` (`braidSwap`), and adaptive Pauli
   byproduct corrections `X_L^a Z_L^b` (`byproduct a b`) form an exact
   `AdaptiveProtocol.Representation` onto the `3`-component boundary state `(t, x, z)`. Every
   finite adaptive protocol tree has identical branch/record weights on the 4-Majorana carrier and
   the boundary state, and separating terminal effects identify the predictive quotient with
   `retract4` (quotienting out the `13` unobservable carrier coordinates).
3. **Adaptive byproduct transfer (`adaptive_p1_to_p2_terminal`).** Measuring `measP2` on
   `ofMSt A4` (`p₁`) and applying the outcome-conditioned Pauli byproduct `byproduct false (!o)`
   (`Z_L` when `o = false`) deterministically lands both branches on `2 • ofMSt C4` (`p₂`).
-/

namespace ObeliskV6.Bridges.AdaptiveMajorana

open ObeliskPairing.Majorana.Majorana
open ObeliskV6.Forms.AdaptiveProtocol
open ObeliskV6.Bridges.PairingGram

/-! ## 1. `PairingGram`, `Fusion.Ising`, and `Readings.Pairing.Majorana` on two cells -/

/-- A pair of admissible exterior cells (`Obelisk.IsCell`), whose four setpoints give the four
endpoints `0, 1, 2, 3` of a two-cell row. -/
structure TwoCellRow (Θ : Type) where
  c₀ : Obelisk.Pt Rat Θ
  c₁ : Obelisk.Pt Rat Θ
  cell₀ : Obelisk.IsCell c₀
  cell₁ : Obelisk.IsCell c₁

/-- The four setpoint points `(radial c₀, vertical c₀, radial c₁, vertical c₁)` of a two-cell row. -/
def TwoCellRow.setpoint {Θ : Type} (row : TwoCellRow Θ) : Fin 4 → Obelisk.Pt Rat Θ
  | ⟨0, _⟩ => Obelisk.radialSetpoint row.c₀
  | ⟨1, _⟩ => Obelisk.verticalSetpoint row.c₀
  | ⟨2, _⟩ => Obelisk.radialSetpoint row.c₁
  | ⟨3, _⟩ => Obelisk.verticalSetpoint row.c₁

/-- Two-cell rows exist, witnessed by `Obelisk.sampleCell`, and all four setpoints lie in `C`. -/
theorem twoCellRow_nonempty :
    ∃ row : TwoCellRow Unit, ∀ i : Fin 4, Obelisk.InCone (row.setpoint i) := by
  obtain ⟨c, hc⟩ := Obelisk.isCell_nonempty
  refine ⟨⟨c, c, hc, hc⟩, fun i => ?_⟩
  match i with
  | ⟨0, _⟩ => exact hc.2.1
  | ⟨1, _⟩ => exact hc.2.2
  | ⟨2, _⟩ => exact hc.2.1
  | ⟨3, _⟩ => exact hc.2.2

/-- Within-cell pairing `PairingGram.p₁` builds `Majorana.A4` from its endpoint partners. -/
theorem p1_factors_give_A4 :
    ∀ L : Fin 16,
      gprod 4 (pairF 0 (partner p₁ 0) 1) (pairF 2 (partner p₁ 2) 1) L.val = coefC A4 L.val := by
  decide +kernel

/-- Nested across-cell pairing `PairingGram.p₂` builds `Majorana.C4` from its endpoint partners. -/
theorem p2_factors_give_C4 :
    ∀ L : Fin 16,
      gprod 4 (pairF 0 (partner p₂ 0) 1) (pairF 1 (partner p₂ 1) 1) L.val = coefC C4 L.val := by
  decide +kernel

/-- At `D = Ising.dsq Ising.L.N = 2`, Temperley–Lieb loop counting in `PairingGram` equals the
4-Majorana overlap `ovl 4 A4 C4 / ovl 4 A4 A4 = 1 / 2`, and `gramC` at `d² = 2` is `0`. -/
theorem ising_loops_eq_majorana_overlap :
    let D : Rat := (ObeliskV6.Fusion.Ising.dsq ObeliskV6.Fusion.Ising.L.N : Rat)
    D = 2 ∧
      D ^ loops p₁ p₂ / D ^ ((loops p₁ p₁ + loops p₂ p₂) / 2) =
        ((ovl 4 A4 C4).1 : Rat) / ((ovl 4 A4 A4).1 : Rat) ∧
      ((ovl 4 A4 C4).1 : Rat) / ((ovl 4 A4 A4).1 : Rat) = 1 / 2 ∧
      2 * (D ^ loops p₁ p₂ / D ^ ((loops p₁ p₁ + loops p₂ p₂) / 2)) - 1 = 0 := by
  intro D
  have hD : D = 2 := rfl
  have hloop := gram_two_overlap D (by rw [hD]; decide)
  have hovl : (ovl 4 A4 C4).1 = 2 ∧ (ovl 4 A4 A4).1 = 4 := ⟨angles_45.2.1 ▸ rfl, angles_45.2.2.2.1 ▸ rfl⟩
  rw [hloop, hD, hovl.1, hovl.2]
  refine ⟨rfl, by grind, by grind, by grind⟩

/-! ## 2. The 16-component 4-Majorana Clifford carrier and boundary retraction -/

/-- Full `2⁴ = 16`-component Gaussian-integer coefficient vector `(Re c_L, Im c_L)` on 4 Majoranas. -/
abbrev Carrier4 : Type := Fin 16 → Int × Int

/-- Unnormalized logical boundary state `(t, x, z)`: trace `t`, across-cell `X_L = i g₁g₂` weight
`x`, and within-cell `Z_L = i g₀g₁` weight `z`. -/
abbrev Boundary4 : Type := Int × Int × Int

/-- Read a `Majorana.MSt` list into its 16 basis coefficients. -/
def ofMSt (ψ : MSt) : Carrier4 := fun L => coefC ψ L.val

/-- Embed `(t, x, z)` into the parity-`+1` sector (`-g₀g₁g₂g₃ = +1`) of `Carrier4`. -/
def embed4 (b : Boundary4) (L : Fin 16) : Int × Int :=
  match L.val with
  | 0  => (b.1, 0)
  | 3  => (0, b.2.2)
  | 6  => (0, b.2.1)
  | 9  => (0, b.2.1)
  | 12 => (0, b.2.2)
  | 15 => (-b.1, 0)
  | _  => (0, 0)

/-- Retract any 16-component 4-Majorana state onto `(t, x, z)` by reading `1`, `i g₁g₂`, `i g₀g₁`. -/
def retract4 (ψ : Carrier4) : Boundary4 :=
  ((ψ ⟨0, by decide⟩).1, (ψ ⟨6, by decide⟩).2, (ψ ⟨3, by decide⟩).2)

/-- `embed4 (1, 0, 1)` is `A4` (`p₁`) and `embed4 (1, 1, 0)` is `C4` (`p₂`). -/
theorem embed4_A4_C4 :
    embed4 (1, 0, 1) = ofMSt A4 ∧ embed4 (1, 1, 0) = ofMSt C4 := by
  constructor <;> funext L <;> revert L <;> decide +kernel

/-- On any `MSt`, `retract4 (ofMSt ψ)` agrees with `Majorana.readC` and `Majorana.pairVal`. -/
theorem retract4_ofMSt (ψ : MSt) :
    retract4 (ofMSt ψ) =
      ((readC 4 ψ 0).1, (pairVal 4 1 ψ 6).1, (pairVal 4 1 ψ 3).1) := by
  have hc0 : sgn (cross 4 0 0) = 1 := by decide +kernel
  have hc6 : sgn (cross 4 6 6) = -1 := by decide +kernel
  have hc3 : sgn (cross 4 3 3) = -1 := by decide +kernel
  simp only [retract4, ofMSt, readC, pairVal, hc0, hc6, hc3]
  refine Prod.ext (by grind) (Prod.ext (by grind) (by grind))

/-- Pointwise addition on `Carrier4`. -/
def addC (ψ φ : Carrier4) : Carrier4 :=
  fun L => ((ψ L).1 + (φ L).1, (ψ L).2 + (φ L).2)

/-- Scalar multiplication by an integer on `Carrier4`. -/
def scaleC (k : Int) (ψ : Carrier4) : Carrier4 :=
  fun L => (k * (ψ L).1, k * (ψ L).2)

/-- Left multiplication by `(re + i · im) g^M` in the 4-Majorana Clifford algebra (`cross 4`). -/
def mulLeftMono (re im : Int) (M : Fin 16) (ψ : Carrier4) : Carrier4 :=
  fun L =>
    let K : Fin 16 := ⟨M.val ^^^ L.val, Nat.xor_lt_two_pow (n := 4) M.isLt L.isLt⟩
    let s := sgn (cross 4 M.val K.val)
    let c := ψ K
    (s * (re * c.1 - im * c.2), s * (re * c.2 + im * c.1))

/-- Right multiplication by `(re + i · im) g^M` in the 4-Majorana Clifford algebra (`cross 4`). -/
def mulRightMono (re im : Int) (M : Fin 16) (ψ : Carrier4) : Carrier4 :=
  fun L =>
    let K : Fin 16 := ⟨L.val ^^^ M.val, Nat.xor_lt_two_pow (n := 4) L.isLt M.isLt⟩
    let s := sgn (cross 4 K.val M.val)
    let c := ψ K
    (s * (c.1 * re - c.2 * im), s * (c.1 * im + c.2 * re))

/-- Unnormalized Lüders projection `(1 + i s g^M) ψ (1 + i s g^M)` for a Hermitian bilinear `i g^M`. -/
def projConj (M : Fin 16) (s : Int) (ψ : Carrier4) : Carrier4 :=
  let left := addC ψ (mulLeftMono 0 s M ψ)
  addC left (mulRightMono 0 s M left)

/-- Unnormalized Majorana braid `(1 + g₀g₂) ψ (1 - g₀g₂)` (`M = 5`), exchanging `p₁` and `p₂`. -/
def braidConj (ψ : Carrier4) : Carrier4 :=
  let M : Fin 16 := ⟨5, by decide⟩
  let left := addC ψ (mulLeftMono 1 0 M ψ)
  addC left (mulRightMono (-1) 0 M left)

/-- Conjugation by `Z_L = i g₀g₁` (`(i g^3) ψ (i g^3)`). -/
def pauliZConj (ψ : Carrier4) : Carrier4 :=
  let M : Fin 16 := ⟨3, by decide⟩
  mulRightMono 0 1 M (mulLeftMono 0 1 M ψ)

/-- Conjugation by `X_L = i g₁g₂` (`(i g^6) ψ (i g^6)`). -/
def pauliXConj (ψ : Carrier4) : Carrier4 :=
  let M : Fin 16 := ⟨6, by decide⟩
  mulRightMono 0 1 M (mulLeftMono 0 1 M ψ)

/-- Adaptive Pauli byproduct `X_L^a Z_L^b` on `Carrier4`. -/
def byproductConj (a b : Bool) (ψ : Carrier4) : Carrier4 :=
  match a, b with
  | false, false => ψ
  | false, true  => pauliZConj ψ
  | true,  false => pauliXConj ψ
  | true,  true  => pauliXConj (pauliZConj ψ)

/-! ## 3. Primitive actions and the `AdaptiveProtocol.Representation` instance -/

/-- Primitive actions on the two-cell Majorana boundary:
`measP1` (projective measurement of `p₁` bilinear `Z_L = i g₀g₁`),
`measP2` (projective measurement of `p₂` bilinear `X_L = i g₁g₂`),
`braidSwap` (Majorana braid `(1 + g₀g₂) ρ (1 - g₀g₂)` sending `A4 ↦ 2 · C4`),
and `byproduct a b` (adaptive Pauli correction `X_L^a Z_L^b`). -/
inductive Action4 where
  | measP1 : Action4
  | measP2 : Action4
  | braidSwap : Action4
  | byproduct (a b : Bool) : Action4
  deriving DecidableEq, Repr

/-- Outcome sign `+1` (`true`) or `-1` (`false`). -/
def outSign (o : Bool) : Int := if o then 1 else -1

/-- Boundary step on `(t, x, z)`. -/
def boundaryStep4 (act : Action4) (o : Bool) (b : Boundary4) : Boundary4 :=
  let (t, x, z) := b
  let s := outSign o
  match act with
  | .measP1 => (2 * (t + s * z), 0, 2 * (s * t + z))
  | .measP2 => (2 * (t + s * x), 2 * (s * t + x), 0)
  | .braidSwap => (2 * t, 2 * z, -2 * x)
  | .byproduct false false => (t, x, z)
  | .byproduct false true  => (t, -x, z)
  | .byproduct true  false => (t, x, -z)
  | .byproduct true  true  => (t, -x, -z)

/-- Carrier step on `Carrier4 = Fin 16 → Int × Int`. -/
def carrierStep4 (act : Action4) (o : Bool) (ψ : Carrier4) : Carrier4 :=
  let s := outSign o
  match act with
  | .measP1 => projConj ⟨3, by decide⟩ s ψ
  | .measP2 => projConj ⟨6, by decide⟩ s ψ
  | .braidSwap => braidConj ψ
  | .byproduct a c => byproductConj a c ψ

/-- Three terminal linear effects reading `t`, `x`, and `z`. -/
def boundaryObserve4 (e : Fin 3) (b : Boundary4) : Int :=
  match e with
  | ⟨0, _⟩ => b.1
  | ⟨1, _⟩ => b.2.1
  | ⟨2, _⟩ => b.2.2

/-- Corresponding carrier effects reading `Re c₀`, `Im c₆`, and `Im c₃`. -/
def carrierObserve4 (e : Fin 3) (ψ : Carrier4) : Int :=
  boundaryObserve4 e (retract4 ψ)

theorem retract4_embed4 (b : Boundary4) : retract4 (embed4 b) = b := by
  cases b with
  | mk t xz =>
    cases xz with
    | mk x z => rfl

private theorem addC_Linear_left (re im : Int) (M : Fin 16) (ψ φ : Carrier4) :
    mulLeftMono re im M (addC ψ φ) = addC (mulLeftMono re im M ψ) (mulLeftMono re im M φ) := by
  funext L; dsimp only [mulLeftMono, addC]; rw [Prod.mk.injEq]; constructor <;> grind

private theorem scaleC_Linear_left (re im k : Int) (M : Fin 16) (ψ : Carrier4) :
    mulLeftMono re im M (scaleC k ψ) = scaleC k (mulLeftMono re im M ψ) := by
  funext L; dsimp only [mulLeftMono, scaleC]; rw [Prod.mk.injEq]; constructor <;> grind

private theorem addC_Linear_right (re im : Int) (M : Fin 16) (ψ φ : Carrier4) :
    mulRightMono re im M (addC ψ φ) = addC (mulRightMono re im M ψ) (mulRightMono re im M φ) := by
  funext L; dsimp only [mulRightMono, addC]; rw [Prod.mk.injEq]; constructor <;> grind

private theorem scaleC_Linear_right (re im k : Int) (M : Fin 16) (ψ : Carrier4) :
    mulRightMono re im M (scaleC k ψ) = scaleC k (mulRightMono re im M ψ) := by
  funext L; dsimp only [mulRightMono, scaleC]; rw [Prod.mk.injEq]; constructor <;> grind

private theorem addC_swap4 (a b c d : Carrier4) :
    addC (addC a b) (addC c d) = addC (addC a c) (addC b d) := by
  funext L; dsimp only [addC]; rw [Prod.mk.injEq]; constructor <;> grind

private theorem scaleC_addC (k : Int) (ψ φ : Carrier4) :
    addC (scaleC k ψ) (scaleC k φ) = scaleC k (addC ψ φ) := by
  funext L; dsimp only [addC, scaleC]; rw [Prod.mk.injEq]; constructor <;> grind

private theorem carrierStep4_add (act : Action4) (o : Bool) (ψ φ : Carrier4) :
    carrierStep4 act o (addC ψ φ) = addC (carrierStep4 act o ψ) (carrierStep4 act o φ) := by
  cases act with
  | measP1 | measP2 =>
    dsimp only [carrierStep4, projConj]
    rw [addC_Linear_left, addC_swap4, addC_Linear_right, addC_swap4]
  | braidSwap =>
    dsimp only [carrierStep4, braidConj]
    rw [addC_Linear_left, addC_swap4, addC_Linear_right, addC_swap4]
  | byproduct a c =>
    cases a <;> cases c <;> (
      dsimp only [carrierStep4, byproductConj, pauliXConj, pauliZConj]
      try rw [addC_Linear_left, addC_Linear_right]
      try rw [addC_Linear_left, addC_Linear_right])

private theorem carrierStep4_scale (act : Action4) (o : Bool) (k : Int) (ψ : Carrier4) :
    carrierStep4 act o (scaleC k ψ) = scaleC k (carrierStep4 act o ψ) := by
  cases act with
  | measP1 | measP2 =>
    dsimp only [carrierStep4, projConj]
    rw [scaleC_Linear_left, scaleC_addC, scaleC_Linear_right, scaleC_addC]
  | braidSwap =>
    dsimp only [carrierStep4, braidConj]
    rw [scaleC_Linear_left, scaleC_addC, scaleC_Linear_right, scaleC_addC]
  | byproduct a c =>
    cases a <;> cases c <;> (
      dsimp only [carrierStep4, byproductConj, pauliXConj, pauliZConj]
      try rw [scaleC_Linear_left, scaleC_Linear_right]
      try rw [scaleC_Linear_left, scaleC_Linear_right])

private theorem embed4_decomp (t x z : Int) :
    embed4 (t, x, z) =
      addC (scaleC t (embed4 (1, 0, 0)))
        (addC (scaleC x (embed4 (0, 1, 0))) (scaleC z (embed4 (0, 0, 1)))) := by
  funext ⟨i, hi⟩
  have h16 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
      i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases h16 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (dsimp only [embed4, addC, scaleC]; rw [Prod.mk.injEq]; constructor <;> grind)

private theorem embed4_add (b₁ b₂ : Boundary4) :
    embed4 (b₁.1 + b₂.1, b₁.2.1 + b₂.2.1, b₁.2.2 + b₂.2.2) = addC (embed4 b₁) (embed4 b₂) := by
  funext ⟨i, hi⟩
  have h16 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
      i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases h16 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (dsimp only [embed4, addC]; rw [Prod.mk.injEq]; constructor <;> grind)

private theorem embed4_scale (k : Int) (b : Boundary4) :
    embed4 (k * b.1, k * b.2.1, k * b.2.2) = scaleC k (embed4 b) := by
  funext ⟨i, hi⟩
  have h16 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
      i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases h16 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (dsimp only [embed4, scaleC]; rw [Prod.mk.injEq]; constructor <;> grind)

private theorem embed4_step_basis :
    ∀ (act : Action4) (o : Bool) (L : Fin 16),
      carrierStep4 act o (embed4 (1, 0, 0)) L = embed4 (boundaryStep4 act o (1, 0, 0)) L ∧
      carrierStep4 act o (embed4 (0, 1, 0)) L = embed4 (boundaryStep4 act o (0, 1, 0)) L ∧
      carrierStep4 act o (embed4 (0, 0, 1)) L = embed4 (boundaryStep4 act o (0, 0, 1)) L := by
  intro act o L
  cases act with
  | measP1 | measP2 | braidSwap => revert o L; decide +kernel
  | byproduct a c => revert a c o L; decide +kernel

theorem embed4_step (act : Action4) (o : Bool) (b : Boundary4) :
    carrierStep4 act o (embed4 b) = embed4 (boundaryStep4 act o b) := by
  cases b with
  | mk t xz =>
    cases xz with
    | mk x z =>
      rw [embed4_decomp t x z, carrierStep4_add, carrierStep4_add, carrierStep4_scale,
        carrierStep4_scale, carrierStep4_scale]
      have hT : carrierStep4 act o (embed4 (1, 0, 0)) = embed4 (boundaryStep4 act o (1, 0, 0)) :=
        funext fun L => (embed4_step_basis act o L).1
      have hX : carrierStep4 act o (embed4 (0, 1, 0)) = embed4 (boundaryStep4 act o (0, 1, 0)) :=
        funext fun L => (embed4_step_basis act o L).2.1
      have hZ : carrierStep4 act o (embed4 (0, 0, 1)) = embed4 (boundaryStep4 act o (0, 0, 1)) :=
        funext fun L => (embed4_step_basis act o L).2.2
      rw [hT, hX, hZ, ← embed4_scale, ← embed4_scale, ← embed4_scale, ← embed4_add, ← embed4_add]
      congr 1
      cases act with
      | measP1 | measP2 | braidSwap =>
        cases o <;> (dsimp only [boundaryStep4, outSign]; refine Prod.ext (by grind) (Prod.ext (by grind) (by grind)))
      | byproduct a c =>
        cases a <;> cases c <;>
          (dsimp only [boundaryStep4]; refine Prod.ext (by grind) (Prod.ext (by grind) (by grind)))

private theorem retract4_pauliZConj (ψ : Carrier4) :
    retract4 (pauliZConj ψ) = ((retract4 ψ).1, -(retract4 ψ).2.1, (retract4 ψ).2.2) := by
  dsimp only [retract4, pauliZConj, mulLeftMono, mulRightMono]
  have s : sgn (cross 4 3 0) = 1 ∧ sgn (cross 4 0 3) = 1 ∧ sgn (cross 4 3 3) = -1 ∧
      sgn (cross 4 3 5) = -1 ∧ sgn (cross 4 5 3) = 1 ∧ sgn (cross 4 3 6) = 1 ∧
      sgn (cross 4 6 3) = -1 := by decide +kernel
  simp only [show (3 ^^^ 0) = 3 from rfl, show (0 ^^^ 3) = 3 from rfl,
    show (3 ^^^ 3) = 0 from rfl, show (6 ^^^ 3) = 5 from rfl, show (3 ^^^ 5) = 6 from rfl]
  refine Prod.ext (by grind) (Prod.ext (by grind) (by grind))

private theorem retract4_pauliXConj (ψ : Carrier4) :
    retract4 (pauliXConj ψ) = ((retract4 ψ).1, (retract4 ψ).2.1, -(retract4 ψ).2.2) := by
  dsimp only [retract4, pauliXConj, mulLeftMono, mulRightMono]
  have s : sgn (cross 4 6 0) = 1 ∧ sgn (cross 4 0 6) = 1 ∧ sgn (cross 4 6 6) = -1 ∧
      sgn (cross 4 6 5) = 1 ∧ sgn (cross 4 5 6) = -1 ∧ sgn (cross 4 6 3) = -1 ∧
      sgn (cross 4 3 6) = 1 := by decide +kernel
  simp only [show (6 ^^^ 0) = 6 from rfl, show (0 ^^^ 6) = 6 from rfl,
    show (6 ^^^ 6) = 0 from rfl, show (3 ^^^ 6) = 5 from rfl, show (6 ^^^ 5) = 3 from rfl]
  refine Prod.ext (by grind) (Prod.ext (by grind) (by grind))

set_option linter.unusedSimpArgs false in
theorem retract4_step (act : Action4) (o : Bool) (ψ : Carrier4) :
    retract4 (carrierStep4 act o ψ) = boundaryStep4 act o (retract4 ψ) := by
  cases act with
  | measP1 =>
    cases o <;> (
      dsimp only [retract4, carrierStep4, boundaryStep4, outSign, projConj, addC, mulLeftMono,
        mulRightMono]
      have s30 : sgn (cross 4 3 0) = 1 := by decide +kernel
      have s03 : sgn (cross 4 0 3) = 1 := by decide +kernel
      have s33 : sgn (cross 4 3 3) = -1 := by decide +kernel
      have s35 : sgn (cross 4 3 5) = -1 := by decide +kernel
      have s53 : sgn (cross 4 5 3) = 1 := by decide +kernel
      have s36 : sgn (cross 4 3 6) = 1 := by decide +kernel
      have s63 : sgn (cross 4 6 3) = -1 := by decide +kernel
      simp only [show (3 ^^^ 0) = 3 from rfl, show (0 ^^^ 3) = 3 from rfl,
        show (3 ^^^ 3) = 0 from rfl, show (3 ^^^ 6) = 5 from rfl, show (6 ^^^ 3) = 5 from rfl,
        show (5 ^^^ 3) = 6 from rfl, show (3 ^^^ 5) = 6 from rfl,
        s30, s03, s33, s35, s53, s36, s63]
      refine Prod.ext (by grind) (Prod.ext (by grind) (by grind)))
  | measP2 =>
    cases o <;> (
      dsimp only [retract4, carrierStep4, boundaryStep4, outSign, projConj, addC, mulLeftMono,
        mulRightMono]
      have s60 : sgn (cross 4 6 0) = 1 := by decide +kernel
      have s06 : sgn (cross 4 0 6) = 1 := by decide +kernel
      have s66 : sgn (cross 4 6 6) = -1 := by decide +kernel
      have s65 : sgn (cross 4 6 5) = 1 := by decide +kernel
      have s56 : sgn (cross 4 5 6) = -1 := by decide +kernel
      have s63 : sgn (cross 4 6 3) = -1 := by decide +kernel
      have s36 : sgn (cross 4 3 6) = 1 := by decide +kernel
      simp only [show (6 ^^^ 0) = 6 from rfl, show (0 ^^^ 6) = 6 from rfl,
        show (6 ^^^ 6) = 0 from rfl, show (6 ^^^ 3) = 5 from rfl, show (3 ^^^ 6) = 5 from rfl,
        show (5 ^^^ 6) = 3 from rfl, show (6 ^^^ 5) = 3 from rfl,
        s60, s06, s66, s65, s56, s63, s36]
      refine Prod.ext (by grind) (Prod.ext (by grind) (by grind)))
  | braidSwap =>
    dsimp only [retract4, carrierStep4, boundaryStep4, braidConj, addC, mulLeftMono, mulRightMono]
    have s50 : sgn (cross 4 5 0) = 1 := by decide +kernel
    have s05 : sgn (cross 4 0 5) = 1 := by decide +kernel
    have s55 : sgn (cross 4 5 5) = -1 := by decide +kernel
    have s53 : sgn (cross 4 5 3) = 1 := by decide +kernel
    have s35 : sgn (cross 4 3 5) = -1 := by decide +kernel
    have s56 : sgn (cross 4 5 6) = -1 := by decide +kernel
    have s65 : sgn (cross 4 6 5) = 1 := by decide +kernel
    simp only [show (5 ^^^ 0) = 5 from rfl, show (0 ^^^ 5) = 5 from rfl,
      show (5 ^^^ 5) = 0 from rfl, show (5 ^^^ 6) = 3 from rfl, show (6 ^^^ 5) = 3 from rfl,
      show (5 ^^^ 3) = 6 from rfl, show (3 ^^^ 5) = 6 from rfl,
      s50, s05, s55, s53, s35, s56, s65]
    refine Prod.ext (by grind) (Prod.ext (by grind) (by grind))
  | byproduct a c =>
    cases a <;> cases c <;> (
      dsimp only [carrierStep4, boundaryStep4, byproductConj]
      try rw [retract4_pauliXConj]
      try rw [retract4_pauliZConj])

/-- **Exact operational `AdaptiveProtocol.Representation` of the two-cell 4-Majorana carrier.** -/
def majoranaRep : Representation Boundary4 Carrier4 Action4 Bool (Fin 3) Int where
  boundaryStep := boundaryStep4
  carrierStep := carrierStep4
  boundaryObserve := boundaryObserve4
  carrierObserve := carrierObserve4
  embed := embed4
  retract := retract4
  retract_embed := retract4_embed4
  embed_step := embed4_step
  retract_step := retract4_step
  observe_retract := fun _ _ => rfl

/-- The three terminal effects separate `Boundary4`. -/
theorem boundaryObserve4_separates (left right : Boundary4)
    (h : ∀ e : Fin 3, boundaryObserve4 e left = boundaryObserve4 e right) : left = right := by
  have h0 := h ⟨0, by decide⟩
  have h1 := h ⟨1, by decide⟩
  have h2 := h ⟨2, by decide⟩
  cases left with
  | mk t1 xz1 =>
    cases xz1 with
    | mk x1 z1 =>
      cases right with
      | mk t2 xz2 =>
        cases xz2 with
        | mk x2 z2 =>
          simp only [boundaryObserve4] at h0 h1 h2
          rw [h0, h1, h2]

/-- **Adaptive protocol transport:** every finite history-controlled protocol tree of depth `n`
evaluates to identical record weights on any 16-component 4-Majorana carrier state `ψ` and on its
3-component boundary reduction `retract4 ψ`. -/
theorem majorana_adaptive_law {n : Nat} (protocol : Protocol Action4 Bool (Fin 3) n)
    (record : List Bool) (ψ : Carrier4) :
    majoranaRep.carrierLaw protocol record ψ =
      majoranaRep.boundaryLaw protocol record (retract4 ψ) :=
  majoranaRep.retract_law protocol record ψ

/-- **Predictive quotient:** two 16-component 4-Majorana carrier states agree on all finite
adaptive protocols if and only if they have the same boundary `(t, x, z)` reduction. -/
theorem majorana_samePredictions_iff (ψ φ : Carrier4) :
    majoranaRep.SamePredictions ψ φ ↔ retract4 ψ = retract4 φ :=
  majoranaRep.same_predictions_iff_retract_eq boundaryObserve4_separates ψ φ

/-! ## 4. Majorana braid and adaptive Pauli-byproduct transfer from `p₁` (`A4`) to `p₂` (`C4`) -/

/-- One unitary Majorana braid `braidSwap` maps `ofMSt A4` (`p₁`) to `2 • ofMSt C4` (`p₂`). -/
theorem braidSwap_A4_eq_two_C4 (o : Bool) :
    carrierStep4 .braidSwap o (ofMSt A4) = scaleC 2 (ofMSt C4) := by
  rw [← embed4_A4_C4.1, embed4_step]
  have hb : boundaryStep4 .braidSwap o (1, 0, 1) = (2, 2, 0) := rfl
  rw [hb]
  funext L
  revert L
  decide +kernel

/-- Depth-2 adaptive protocol: measure `p₂` (`measP2`), then apply `Z_L` byproduct (`byproduct
false true`) when outcome is `false` and identity (`byproduct false false`) when `true`. -/
def teleportP1ToP2 (e : Fin 3) : Protocol Action4 Bool (Fin 3) 2 :=
  .branch .measP2 fun o =>
    .branch (.byproduct false (!o)) fun _ =>
      .finish e

/-- **Adaptive byproduct correction:** on both measurement branches `(o = true, false)`, running
`teleportP1ToP2` on `ofMSt A4` (`p₁`) produces terminal carrier state `2 • ofMSt C4` (`p₂`). -/
theorem adaptive_p1_to_p2_terminal (e : Fin 3) (o o' : Bool) :
    terminalState majoranaRep.carrierStep (teleportP1ToP2 e) [o, o'] (ofMSt A4) =
      some (scaleC 2 (ofMSt C4)) := by
  have hterm : terminalState majoranaRep.boundaryStep (teleportP1ToP2 e) [o, o'] (1, 0, 1) =
      some (2, 2, 0) := by
    revert e o o'
    decide +kernel
  have hemb := majoranaRep.embed_terminalState (teleportP1ToP2 e) [o, o'] (1, 0, 1)
  change terminalState majoranaRep.carrierStep (teleportP1ToP2 e) [o, o'] (embed4 (1, 0, 1)) =
    (terminalState majoranaRep.boundaryStep (teleportP1ToP2 e) [o, o'] (1, 0, 1)).map embed4 at hemb
  rw [embed4_A4_C4.1] at hemb
  rw [hemb, hterm]
  simp only [Option.map]
  congr 1
  funext L
  revert L
  decide +kernel

end ObeliskV6.Bridges.AdaptiveMajorana
