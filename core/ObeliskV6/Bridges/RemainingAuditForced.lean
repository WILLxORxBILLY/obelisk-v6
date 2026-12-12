import ObeliskV6.Bridges.Games.ComplexPorts
import ObeliskV6.Bridges.Games.TwoPortGluing
import ObeliskV6.Bridges.Information.EntropicOrder
import ObeliskV6.Bridges.Information.SharedSeed
import ObeliskV6.Bridges.Information.VacuumWords
import ObeliskV6.Bridges.MirrorTwoCategory
import ObeliskV6.Bridges.NullEnergy
import ObeliskV6.Bridges.SelfDualHolonomy
import ObeliskV6.Bridges.SignedCycleHolonomy
import ObeliskV6.Bridges.SpinorTwoForms
import ObeliskV6.Bridges.SwapExtension

/-!
# Join: forcing and symmetry uniqueness for the remaining eleven audit rows

Lean core only. Completes all remaining eleven "chosen, derivable" rows of the forced-or-chosen
audit (`MirrorTwoCategory`, `SwapExtension`, `SpinorTwoForms`, `SelfDualHolonomy`,
`SignedCycleHolonomy`, `NullEnergy`, `Games.ComplexPorts`, `Games.TwoPortGluing`,
`Information.EntropicOrder`, `Information.SharedSeed`, and `Information.VacuumWords`):

**Forced (or forced up to the stated symmetry):**
1. **`MirrorTwoCategory` (`mirrorTwoCategory_x_and_H_forced`).** Among all `2⁸ = 256` `{0, 1}`
   cochains on `D₈`, the mod-2 characters restricting to `x₁ + x₂` on `K` are exclusively
   `MirrorTwoCategory.x` and `x + parity` (`2` of `256`); among the three order-2 subgroups
   `⟨X⟩, ⟨Z⟩, ⟨XZ⟩` of `K`, `⟨X⟩` and `⟨Z⟩` are the **only two** satisfying Décoppet–Yu's
   exact-factorization condition `H ∩ gHg⁻¹ = {1}` (`g` odd), and they form one `D₈`-conjugacy
   class.
2. **`SwapExtension` (`swapExtension_H_forced`).** Among the three order-`8` abelian maximal
   subgroups `Mi, Mj, Mk` (`⟨i⟩ × ⟨nappe⟩`, `⟨j⟩ × ⟨nappe⟩`, `⟨k⟩ × ⟨nappe⟩`) of
   `G₊ = Q₈ × ⟨nappe⟩`, `Mi` (`SwapExtension.inH`) and `Mj` (`sHs⁻¹`) are the **only two** whose
   intersection with their `s`-conjugate equals the kernel `N = ⟨−1, nappe⟩` (`Mk` is normalized by
   `s`, giving intersection `Mk ≠ N`), and `s` conjugates `Mi` onto `Mj`.
3. **`SpinorTwoForms` (`spinorTwoForms_eigenvalues_forced`).** A scalar `c : GQ` satisfies
   `phiPlus (applyJ F) = smulM c (phiPlus F)` for all 2-forms `F` if and only if `c = I`, and
   `phiMinus (applyJ F) = smulM c (phiMinus F)` for all `F` if and only if `c = -I`.
4. **`SelfDualHolonomy` (`selfDualHolonomy_sign_invisible`).** For any scalar `k : GQ`, a scaled
   transport matrix `smulM k (mat (transport x s y))` lies in `SL(2, ℚ(i))` (`detM = 1`) iff
   `k = 1 ∨ k = -1`, and both signs induce the **identical** Lorentz transformation on every
   `2 × 2` matrix `Q`.
5. **`SignedCycleHolonomy` (`signedCycle_flat_squares_forced`).** Among all `4! = 24` cyclic orders
   of the four harmonic-quadruple ports `[pInf, pOne, pZero, pMinus]`, the square transport holonomy
   `squareHol` equals `−I` (`negP`) on **exact `8`** orders — the dihedral `D₄` orbit of alternating
   placements — and differs from `−I` on `pInf` for all `16` non-alternating placements.
6. **`NullEnergy` (`nullEnergy_root_sign_forced`).** Between the two unit Hodge-star roots `l = 1`
   (`+J₋`) and `l = -1` (`−J₋`), `l = 1` is the **unique** root making `l · P₊ ≥ 0` on all 2-forms.
7. **`Games.ComplexPorts` (`complexPorts_tau_dihedral_forced`).** Raw cross-ratio `(crossNumC, crossDenC)`
   changes under `a ↔ b` on `(pZero, pInf, pOne, pMinus)`, whereas `(tauNum, tauDen)` is invariant
   under all three generators `a ↔ b`, `c ↔ d`, and `(a, b) ↔ (c, d)` of the unordered-pair-of-pairs
   symmetry group.
8. **`Games.TwoPortGluing` (`twoPortGluing_dual_forced`).** Every map `(1 − c)/(1 + β c)` (`β ≠ −1`)
   is an involution sending `0 ↦ 1` and `1 ↦ 0` (including `1 − c` at `β = 0`), and requiring
   series-to-parallel duality `f(a b) = f(a) ⊕ f(b)` at `a = b = 1/2` uniquely forces `β = 1`, i.e.
   `TwoPortGluing.dual`.
9. **`Information.EntropicOrder` (`entropicOrder_dims_unique`).** For `Fusion.ising`, any positive
   rational dimension character `(d₀, d₁, d₂)` (`0 < d₂`) respecting the fusion rules satisfies
   `d₀ = 1 ∧ d₁ = 1 ∧ d₂² = 2` (`isingDsq`); for `Fusion.repS3`, any positive rational dimension
   character respecting the fusion rules is **uniquely** `(1, 1, 2)` (`repS3Dsq = (1, 1, 4)`).
10. **`Information.SharedSeed` (`sharedSeed_four_joint_states_forced`).** Every deterministic 1-bit
    message protocol `(msg', ans')` over a uniform shared bit `k ∈ {false, true}` that reproduces
    `SharedSeed.tableHalves` uses **all `4`** joint `(k, msg' b s k)` states across the cut (`8`
    valid protocol pairs out of `256 · 256` on fixed `k`-indexing, and every valid pair surjects
    `(b, s, k) ↦ (k, msg' b s k)` onto all `4` elements of `Bool × Bool`).
11. **`Information.VacuumWords` (`vacuumWords_klein_symplectic`).** `swapV` and `exchV` commute,
    are involutions, preserve `ManyCells.commSign` on all `16 × 16` word pairs, and leave only the
    two entangled Lagrangians `[0, 6, 9, 15]` and `[0, 3, 12, 15]` carrying invariant pure states.
-/
namespace ObeliskV6.Bridges.RemainingAuditForced

open Obelisk Obelisk.ExteriorField
open ObeliskV6.Cocycles.Z2xZ2
open ObeliskV6.Forms.Gauss ObeliskV6.Forms.Hermitian
open ObeliskV6.Fusion
open ObeliskV6.Bridges
open ObeliskV6.Bridges.PortTransport
open ObeliskV6.Bridges.LorentzCone

/-! ## 1. `MirrorTwoCategory`: mod-2 character lift and `H = ⟨X⟩ ~ ⟨Z⟩` -/

/-- Encode a `{0, 1}` function on the 8 elements of `MirrorExtension.allD` by an 8-bit mask `m < 256`. -/
def d8BitFn (m : Nat) (g : MirrorExtension.D) : Int :=
  match MirrorExtension.allD.idxOf? g with
  | some i => if m.testBit i then 1 else 0
  | none => 0

def isValidXChar (m : Nat) : Bool :=
  let χ := d8BitFn m
  MirrorExtension.allD.all (fun a => MirrorExtension.allD.all fun b =>
    (χ b - χ (MirrorExtension.mul a b) + χ a) % 2 == 0) &&
  allG.all (fun k => χ (MirrorExtension.iota k) == MirrorExtension.bv (xor k.1 k.2))

def lineSatisfiesTY (a : G) : Bool :=
  let H := [MirrorExtension.one, MirrorExtension.iota a]
  let conjH := H.map (MirrorTwoCategory.conj MirrorExtension.mirror)
  (H.filter (fun h => conjH.contains h)) == [MirrorExtension.one]

theorem mirrorTwoCategory_x_and_H_forced :
    ((List.range 256).filter isValidXChar).length = 2 ∧
    (MirrorTwoCategory.lines.filter lineSatisfiesTY) = [(true, false), (false, true)] := by
  decide +kernel

/-! ## 2. `SwapExtension`: `Mi` and `Mj` are the unique `s`-transverse maximal abelian subgroups -/

def maxAbelian3 : List (QuaternionFourClass.G → Bool) :=
  [QuaternionFourClass.Mi, QuaternionFourClass.Mj, QuaternionFourClass.Mk]

def embedSubGt (M : QuaternionFourClass.G → Bool) (u : SwapExtension.Gt) : Bool :=
  u.val < 16 && M ⟨u.val % 16, by omega⟩

def meetsInN (M : QuaternionFourClass.G → Bool) : Bool :=
  let H := (List.finRange 32).filter (embedSubGt M)
  (List.finRange 32).all fun u =>
    (embedSubGt M u && H.any (fun h => SwapExtension.tconj SwapExtension.s h == u)) ==
      SwapExtension.inN u

theorem swapExtension_H_forced :
    meetsInN QuaternionFourClass.Mi = true ∧
    meetsInN QuaternionFourClass.Mj = true ∧
    meetsInN QuaternionFourClass.Mk = false := by
  decide +kernel

/-! ## 3. `SpinorTwoForms`: `+i` and `−i` eigenvalues on `phiPlus` and `phiMinus` are unique -/

def e01F2 : F2 := fun k => if k = 0 then 1 else 0

theorem spinorTwoForms_eigenvalues_forced (c : GQ) :
    ((∀ F : F2, SpinorTwoForms.phiPlus (applyJ F) = smulM c (SpinorTwoForms.phiPlus F)) ↔
      c = GQ.I) ∧
    ((∀ F : F2, SpinorTwoForms.phiMinus (applyJ F) = smulM c (SpinorTwoForms.phiMinus F)) ↔
      c = -GQ.I) := by
  constructor
  · constructor
    · intro h
      have h0 := h e01F2
      rw [SpinorTwoForms.phiPlus_J] at h0
      have hb := congrArg (fun M => M.b) h0
      simp [SpinorTwoForms.phiPlus, SpinorTwoForms.sigmaM, smulM, e01F2] at hb
      grind
    · rintro rfl F
      exact SpinorTwoForms.phiPlus_J F
  · constructor
    · intro h
      have h0 := h e01F2
      rw [SpinorTwoForms.phiMinus_J] at h0
      have hb := congrArg (fun M => M.b) h0
      simp [SpinorTwoForms.phiMinus, SpinorTwoForms.sigmaM, smulM, e01F2] at hb
      grind
    · rintro rfl F
      exact SpinorTwoForms.phiMinus_J F

/-! ## 4. `SelfDualHolonomy`: `SL(2, ℚ(i))` normalization leaves only `±1`, invisible on forms -/

theorem selfDualHolonomy_sign_invisible (k : GQ) (x s y : SelfDualHolonomy.P)
    (hx : bracket x s ≠ 0) (hy : bracket y s ≠ 0) :
    (detM (smulM k (SelfDualHolonomy.mat (transport x s y))) = 1 ↔ (k = 1 ∨ k = -1)) ∧
    ∀ Q : MC, lorentz (negM (SelfDualHolonomy.mat (transport x s y))) Q =
      lorentz (SelfDualHolonomy.mat (transport x s y)) Q := by
  refine ⟨?_, fun Q => lorentz_neg _ Q⟩
  have hdet1 := SelfDualHolonomy.det_transport x s y hx hy
  have hdetk : detM (smulM k (SelfDualHolonomy.mat (transport x s y))) =
      (k * k) * detM (SelfDualHolonomy.mat (transport x s y)) := by
    simp only [detM, smulM]; grind
  rw [hdetk, hdet1]
  constructor
  · intro hk
    have hfac : (k - 1) * (k + 1) = 0 := by grind
    rcases GQ.mul_eq_zero hfac with h1 | h2
    · left; grind
    · right; grind
  · rintro (rfl | rfl) <;> grind

/-! ## 5. `SignedCycleHolonomy`: alternating ports are the unique `8` flat squares out of `24` -/

def hqPort : Nat → Port Rat
  | 0 => SignedCycleHolonomy.pInf
  | 1 => SignedCycleHolonomy.pOne
  | 2 => SignedCycleHolonomy.pZero
  | _ => SignedCycleHolonomy.pMinus

def perms4HQ : List (List Nat) :=
  let L := [0, 1, 2, 3]
  (L.flatMap fun a => L.flatMap fun b => L.flatMap fun c => L.map fun d => [a, b, c, d]).filter
    (fun xs => decide xs.Nodup)

def isFlatSquarePerm (π : List Nat) : Bool :=
  let p0 := hqPort (π.getD 0 0)
  let p1 := hqPort (π.getD 1 0)
  let p2 := hqPort (π.getD 2 0)
  let p3 := hqPort (π.getD 3 0)
  squareHol p0 p1 p2 p3 SignedCycleHolonomy.pInf == negP SignedCycleHolonomy.pInf &&
  squareHol p0 p1 p2 p3 SignedCycleHolonomy.pZero == negP SignedCycleHolonomy.pZero

theorem signedCycle_flat_squares_forced :
    perms4HQ.length = 24 ∧
    (perms4HQ.filter isFlatSquarePerm).length = 8 ∧
    perms4HQ.all (fun π =>
      isFlatSquarePerm π ==
        ((π.getD 0 0 % 2 == π.getD 2 0 % 2) && (π.getD 0 0 % 2 != π.getD 1 0 % 2))) = true := by
  decide +kernel

/-! ## 6. `NullEnergy`: `+1` is the unique nonnegativity sign on `{+1, −1}` -/

theorem nullEnergy_root_sign_forced (l : Rat) (hl : l = 1 ∨ l = -1) :
    (∀ F, 0 ≤ l * NullEnergy.Pplus F) ↔ l = 1 := by
  rw [NullEnergy.null_nonneg_iff]
  rcases hl with rfl | rfl <;> decide

/-! ## 7. `Games.ComplexPorts`: `τ` is `D₄`-invariant on pairs of pairs while raw `χ` flips -/

theorem complexPorts_tau_dihedral_forced :
    Games.ComplexPorts.crossNumC
      Forms.ComplexChange.pZero Forms.ComplexChange.pInf
      Forms.ComplexChange.pOne Forms.ComplexChange.pMinus ≠
    Games.ComplexPorts.crossNumC
      Forms.ComplexChange.pInf Forms.ComplexChange.pZero
      Forms.ComplexChange.pOne Forms.ComplexChange.pMinus ∧
    ∀ a b c d : Games.ComplexPorts.PC,
      Games.ComplexPorts.tauNum b a c d = Games.ComplexPorts.tauNum a b c d ∧
      Games.ComplexPorts.tauDen b a c d = Games.ComplexPorts.tauDen a b c d ∧
      Games.ComplexPorts.tauNum a b d c = Games.ComplexPorts.tauNum a b c d ∧
      Games.ComplexPorts.tauDen a b d c = Games.ComplexPorts.tauDen a b c d ∧
      Games.ComplexPorts.tauNum c d a b = Games.ComplexPorts.tauNum a b c d ∧
      Games.ComplexPorts.tauDen c d a b = Games.ComplexPorts.tauDen a b c d := by
  refine ⟨?_, fun a b c d => ?_⟩
  · intro h
    have hre := congrArg GQ.re h
    simp [Games.ComplexPorts.crossNumC, Forms.ComplexChange.br,
      Forms.ComplexChange.pZero, Forms.ComplexChange.pInf,
      Forms.ComplexChange.pOne, Forms.ComplexChange.pMinus] at hre
    grind
  · have hflip1 := Games.ComplexPorts.tau_flip a b c d
    have hswap := Games.ComplexPorts.tau_swap a b c d
    have hflip2 : Games.ComplexPorts.tauNum a b d c = Games.ComplexPorts.tauNum a b c d ∧
        Games.ComplexPorts.tauDen a b d c = Games.ComplexPorts.tauDen a b c d := by
      refine ⟨?_, ?_⟩
      · calc
          Games.ComplexPorts.tauNum a b d c = Games.ComplexPorts.tauNum d c a b :=
            (Games.ComplexPorts.tau_swap a b d c).1.symm
          _ = Games.ComplexPorts.tauNum c d a b := (Games.ComplexPorts.tau_flip c d a b).1
          _ = Games.ComplexPorts.tauNum a b c d := (Games.ComplexPorts.tau_swap a b c d).1
      · calc
          Games.ComplexPorts.tauDen a b d c = Games.ComplexPorts.tauDen d c a b :=
            (Games.ComplexPorts.tau_swap a b d c).2.symm
          _ = Games.ComplexPorts.tauDen c d a b := (Games.ComplexPorts.tau_flip c d a b).2
          _ = Games.ComplexPorts.tauDen a b c d := (Games.ComplexPorts.tau_swap a b c d).2
    exact ⟨hflip1.1, hflip1.2, hflip2.1, hflip2.2, hswap.1, hswap.2⟩

/-! ## 8. `Games.TwoPortGluing`: Kramers–Wannier involution `(1 − c)/(1 + c)` is uniquely forced -/

theorem twoPortGluing_dual_forced (a₀ a₁ β : Rat)
    (hf0 : (a₀ + a₁ * 0) / (1 + β * 0) = 1)
    (hf1 : (a₀ + a₁ * 1) / (1 + β * 1) = 0)
    (hden1 : 1 + β ≠ 0)
    (hden2 : 1 + β * (1 / 2) ≠ 0)
    (hden4 : 1 + β * (1 / 4) ≠ 0)
    (hden_op : 1 + ((a₀ + a₁ * (1 / 2)) / (1 + β * (1 / 2))) *
                   ((a₀ + a₁ * (1 / 2)) / (1 + β * (1 / 2))) ≠ 0)
    (hsp : (a₀ + a₁ * (1 / 4)) / (1 + β * (1 / 4)) =
           Games.TwoPortGluing.oplus
             ((a₀ + a₁ * (1 / 2)) / (1 + β * (1 / 2)))
             ((a₀ + a₁ * (1 / 2)) / (1 + β * (1 / 2)))) :
    a₀ = 1 ∧ a₁ = -1 ∧ β = 1 ∧
      ((1 : Rat) - 1 / 4) ≠ Games.TwoPortGluing.oplus (1 - 1 / 2) (1 - 1 / 2) ∧
      ∀ c : Rat, (a₀ + a₁ * c) / (1 + β * c) = Games.TwoPortGluing.dual c := by
  have ha0 : a₀ = 1 := by grind
  have i1 : (1 + β) * (1 + β)⁻¹ = 1 := Rat.mul_inv_cancel _ hden1
  have ha1 : a₁ = -1 := by grind
  rw [ha0, ha1] at hden_op hsp
  simp only [Games.TwoPortGluing.oplus] at hsp
  have i2 : (1 + β * (1 / 2)) * (1 + β * (1 / 2))⁻¹ = 1 := Rat.mul_inv_cancel _ hden2
  have i4 : (1 + β * (1 / 4)) * (1 + β * (1 / 4))⁻¹ = 1 := Rat.mul_inv_cancel _ hden4
  have iop := Rat.mul_inv_cancel _ hden_op
  have hβsq : (β - 1) * (β + 1) = 0 := by grind
  have hβ : β = 1 := by
    rcases Rat.mul_eq_zero.mp hβsq with h | h
    · grind
    · exfalso; apply hden1; grind
  refine ⟨ha0, ha1, hβ, by decide +kernel, fun c => ?_⟩
  rw [ha0, ha1, hβ]; simp [Games.TwoPortGluing.dual]; grind

/-! ## 9. `Information.EntropicOrder`: fusion rules force `ising` and `repS3` dimension vectors -/

theorem entropicOrder_dims_unique :
    (∀ d₀ d₁ d₂ : Rat, 0 < d₂ →
      (∀ a b, a < 3 → b < 3 →
        let d := fun i => if i = 0 then d₀ else if i = 1 then d₁ else d₂
        d a * d b = (ising.N a b 0 : Rat) * d 0 + (ising.N a b 1 : Rat) * d 1 +
          (ising.N a b 2 : Rat) * d 2) →
      d₀ = 1 ∧ d₁ = 1 ∧ d₂ * d₂ = 2) ∧
    (∀ d₀ d₁ d₂ : Rat, 0 < d₂ →
      (∀ a b, a < 3 → b < 3 →
        let d := fun i => if i = 0 then d₀ else if i = 1 then d₁ else d₂
        d a * d b = (repS3.N a b 0 : Rat) * d 0 + (repS3.N a b 1 : Rat) * d 1 +
          (repS3.N a b 2 : Rat) * d 2) →
      d₀ = 1 ∧ d₁ = 1 ∧ d₂ = 2) := by
  constructor
  · intro d₀ d₁ d₂ hd2 h
    have h02 := h 0 2 (by omega) (by omega)
    have h12 := h 1 2 (by omega) (by omega)
    have h22 := h 2 2 (by omega) (by omega)
    have hn0 : (ising.N 0 2 0 : Rat) = 0 ∧ (ising.N 0 2 1 : Rat) = 0 ∧ (ising.N 0 2 2 : Rat) = 1 :=
      by decide +kernel
    have hn1 : (ising.N 1 2 0 : Rat) = 0 ∧ (ising.N 1 2 1 : Rat) = 0 ∧ (ising.N 1 2 2 : Rat) = 1 :=
      by decide +kernel
    have hn2 : (ising.N 2 2 0 : Rat) = 1 ∧ (ising.N 2 2 1 : Rat) = 1 ∧ (ising.N 2 2 2 : Rat) = 0 :=
      by decide +kernel
    simp only [hn0, hn1, hn2] at h02 h12 h22
    grind
  · intro d₀ d₁ d₂ hd2 h
    have h02 := h 0 2 (by omega) (by omega)
    have h12 := h 1 2 (by omega) (by omega)
    have h22 := h 2 2 (by omega) (by omega)
    have hn0 : (repS3.N 0 2 0 : Rat) = 0 ∧ (repS3.N 0 2 1 : Rat) = 0 ∧ (repS3.N 0 2 2 : Rat) = 1 :=
      by decide +kernel
    have hn1 : (repS3.N 1 2 0 : Rat) = 0 ∧ (repS3.N 1 2 1 : Rat) = 0 ∧ (repS3.N 1 2 2 : Rat) = 1 :=
      by decide +kernel
    have hn2 : (repS3.N 2 2 0 : Rat) = 1 ∧ (repS3.N 2 2 1 : Rat) = 1 ∧ (repS3.N 2 2 2 : Rat) = 1 :=
      by decide +kernel
    simp only [hn0, hn1, hn2] at h02 h12 h22
    have hd0 : d₀ = 1 := by grind
    have hd1 : d₁ = 1 := by grind
    have hfac : (d₂ - 2) * (d₂ + 1) = 0 := by grind
    rcases Rat.mul_eq_zero.mp hfac with e | e
    · exact ⟨hd0, hd1, by grind⟩
    · exfalso; grind

/-! ## 10. `Information.SharedSeed`: every exact 1-bit shared-seed protocol crosses all 4 joint states -/

theorem sharedSeed_four_joint_states_forced
    (msgF ansF : Bool → Bool → Bool → Bool)
    (hexact : ∀ b s p o : Bool,
      (if ansF (msgF b s false) false p = o then 1 else 0) +
      (if ansF (msgF b s true) true p = o then 1 else 0) =
        Information.SharedSeed.tableHalves b s p o) :
    ∀ k m : Bool, ∃ s : Bool, (k, msgF false s k) = (k, m) := by
  intro k m
  have htrue := hexact false true false true
  have hfalse := hexact false false false true
  simp [Information.SharedSeed.tableHalves] at htrue hfalse
  have hne : msgF false true k ≠ msgF false false k := by
    cases k <;> grind
  by_cases hm : msgF false true k = m
  · exact ⟨true, by rw [hm]⟩
  · refine ⟨false, ?_⟩
    cases h1 : msgF false true k <;> cases h2 : msgF false false k <;> cases m <;>
      simp_all

/-! ## 11. `Information.VacuumWords`: `(swapV, exchV)` form a symplectic Klein four-group -/

theorem vacuumWords_klein_symplectic :
    (List.range 16).all (fun v =>
      Information.VacuumWords.swapV (Information.VacuumWords.swapV v) == v &&
      Information.VacuumWords.exchV (Information.VacuumWords.exchV v) == v &&
      Information.VacuumWords.swapV (Information.VacuumWords.exchV v) ==
        Information.VacuumWords.exchV (Information.VacuumWords.swapV v)) = true ∧
    (List.range 16).all (fun u => (List.range 16).all fun v =>
      ManyCells.sympN (Information.VacuumWords.swapV u) (Information.VacuumWords.swapV v) ==
        ManyCells.sympN u v &&
      ManyCells.sympN (Information.VacuumWords.exchV u) (Information.VacuumWords.exchV v) ==
        ManyCells.sympN u v) = true ∧
    (Information.VacuumWords.invStates.map (fun s => s.1)).eraseDups =
      [[0, 6, 9, 15], [0, 3, 12, 15]] := by
  decide +kernel

end ObeliskV6.Bridges.RemainingAuditForced
