import Obelisk.Readings.ConeSpectralPBH

/-!
# Reading: maximal-index closure for single-sheet `sheetLE`

Lean core only (`Obelisk.*` + Lean core; zero Mathlib/Physlib).
Inherits the `sheetLE` density equations, `PrefixZero` elimination, and `triP`
blindness from `Obelisk.Readings.ConeSpectralPBH`. No new distance, Hamiltonian,
or transport law: the only added structure is the closed anti-diagonal of the
maximal surviving index.

For `n = 2j + 2` (`j ≥ 1`), the candidate `λ = -8(j + 1)/(2j + 1)` is the unique
index still inside the open range `1 ≤ j < (n - 1)/2`. The main anti-diagonal
from `(j, j)` exits through column `0` on row `2j = n - 2`, and the parallel
diagonal `p + q = 2j + 1` meets the outer row at `(n - 1, 0)`. Blindness at bin
`0` sees only those two cells, with sensor weight

`-(4j + 1) (8j² + 9j + 2) / (2j + 1)² · antiA j j`,

which is nonzero. Hence that candidate admits no nonzero `triP`-blind eigenvector.
Together with the upper-half exclusion already in `ConeSpectralPBH`, this is full
single-sheet PBH for `sheetLE` at `n = 4`. The same file then closes both sheets for
every `n ≥ 2`: row masses `S` of `sheetLE` and column masses `C` of `sheetLIT` obey a
1D balance whose only blind solution is zero, including `λ = 0`.
-/

namespace Obelisk.Readings.ConePBHClosure

open Obelisk Obelisk.EndpointKernel Obelisk.Readings.CellPermanent
open Obelisk.Readings.ProductChannel Obelisk.Readings.Observability
open Obelisk.Readings.ConeReductions
open Obelisk.Readings.ConeSpectralPBH

/-! ## Anti-diagonal coefficients -/

/-- Coefficient of `x(j, j)` on the main anti-diagonal cell `(j + d, j - d)`. -/
def antiA (j d : Nat) : Rat :=
  Nat.rec (1 : Rat)
    (fun k prev =>
      -(((2 * (j + k) + 1 : Nat) : Rat) / ((2 * (j + k + 1) : Nat) : Rat)) * prev) d

/-- Coefficient on the parallel cell `(j + 1 + d, j - d)`, for the candidate eigenvalue. -/
def antiB (j d : Nat) : Rat :=
  ((4 * d + 1 : Nat) : Rat) / ((2 * j + 1 : Nat) : Rat) * antiA j (d + 1)

/-- Outer-column value `x(2j + 1, 0) / x(j, j)` at `n = 2j + 2`. -/
def edgeB (j : Nat) : Rat :=
  -(((3 * j + 1 : Nat) : Rat) * ((4 * j + 1 : Nat) : Rat) /
      (((2 * j + 1 : Nat) : Rat) * ((2 * j + 1 : Nat) : Rat))) * antiA j j

/-- `triP` weight `(4j + 1) antiA j j + (4j + 3) edgeB j`. -/
def edgeSensor (j : Nat) : Rat :=
  ((4 * j + 1 : Nat) : Rat) * antiA j j + ((4 * j + 3 : Nat) : Rat) * edgeB j

theorem antiA_zero (j : Nat) : antiA j 0 = 1 := rfl

theorem antiA_succ (j k : Nat) :
    antiA j (k + 1) =
      -(((2 * (j + k) + 1 : Nat) : Rat) / ((2 * (j + k + 1) : Nat) : Rat)) * antiA j k := rfl

theorem antiB_eq (j d : Nat) :
    antiB j d = ((4 * d + 1 : Nat) : Rat) / ((2 * j + 1 : Nat) : Rat) * antiA j (d + 1) := rfl

theorem antiB_pred (j d : Nat) (hd : 1 ≤ d) :
    antiB j (d - 1) =
      ((4 * (d - 1) + 1 : Nat) : Rat) / ((2 * j + 1 : Nat) : Rat) * antiA j d := by
  have h : d - 1 + 1 = d := by omega
  unfold antiB
  rw [h]

theorem antiA_ne_zero (j d : Nat) : antiA j d ≠ 0 := by
  induction d with
  | zero =>
    rw [antiA_zero]
    intro h
    exact absurd h (by decide : (1 : Rat) ≠ 0)
  | succ k ih =>
    rw [antiA_succ]
    intro h
    have hneg : -(((2 * (j + k) + 1 : Nat) : Rat) / ((2 * (j + k + 1) : Nat) : Rat)) *
        antiA j k = 0 := h
    rcases Rat.mul_eq_zero.mp hneg with hdiv | hA
    · have hden : ((2 * (j + k + 1) : Nat) : Rat) ≠ 0 := by
        exact_mod_cast (by omega : 2 * (j + k + 1) ≠ 0)
      have hnum : ((2 * (j + k) + 1 : Nat) : Rat) ≠ 0 := by
        exact_mod_cast (by omega : 2 * (j + k) + 1 ≠ 0)
      have hc := Rat.div_mul_cancel hden (a := ((2 * (j + k) + 1 : Nat) : Rat))
      have hdiv0 : ((2 * (j + k) + 1 : Nat) : Rat) / ((2 * (j + k + 1) : Nat) : Rat) = 0 := by
        grind
      rw [hdiv0] at hc
      exact hnum (by grind)
    · exact ih hA

theorem antiB_zero (j : Nat) :
    antiB j 0 = -((1 : Rat) / ((2 * (j + 1) : Nat) : Rat)) := by
  have hδ : ((2 * j + 1 : Nat) : Rat) ≠ 0 := by exact_mod_cast (by omega : 2 * j + 1 ≠ 0)
  have hden : ((2 * (j + 1) : Nat) : Rat) ≠ 0 := by exact_mod_cast (by omega : 2 * (j + 1) ≠ 0)
  have hone : ((4 * 0 + 1 : Nat) : Rat) = 1 := by
    have : (4 * 0 + 1 : Nat) = 1 := by omega
    exact_mod_cast this
  have hmul : ((2 * (j + 1) : Nat) : Rat) * antiB j 0 = -1 := by
    rw [antiB_eq, antiA_succ, antiA_zero, hone]
    have hcδ := Rat.div_mul_cancel hδ (a := ((2 * j + 1 : Nat) : Rat))
    have hcden := Rat.div_mul_cancel hden (a := (1 : Rat))
    grind
  have htarget : ((2 * (j + 1) : Nat) : Rat) *
      (-((1 : Rat) / ((2 * (j + 1) : Nat) : Rat))) = -1 := by
    have hcden := Rat.div_mul_cancel hden (a := (1 : Rat))
    grind
  have hdiff : ((2 * (j + 1) : Nat) : Rat) *
      (antiB j 0 - (-((1 : Rat) / ((2 * (j + 1) : Nat) : Rat)))) = 0 := by
    grind
  have hz : antiB j 0 - (-((1 : Rat) / ((2 * (j + 1) : Nat) : Rat))) = 0 := by
    rcases Rat.mul_eq_zero.mp hdiff with h0 | h0
    · exact absurd h0 hden
    · exact h0
  grind

/-- Once `(2j + 1) λ + 8(j + 1) = 0`, `λ` is the image of the rational candidate. -/
theorem lam_eq_candidate {α : Type} [Lean.Grind.CommRing α] (φ : RatHom α)
    (j : Nat) (lam : α)
    (hlam : φ.toFun ((2 * j + 1 : Nat) : Rat) * lam +
      φ.toFun ((8 * (j + 1) : Nat) : Rat) = 0) :
    lam = φ.toFun (-(((8 * (j + 1) : Nat) : Rat) / ((2 * j + 1 : Nat) : Rat))) := by
  have hδ : ((2 * j + 1 : Nat) : Rat) ≠ 0 := by exact_mod_cast (by omega : 2 * j + 1 ≠ 0)
  let ratlam : Rat := -(((8 * (j + 1) : Nat) : Rat) / ((2 * j + 1 : Nat) : Rat))
  have hclear : ((2 * j + 1 : Nat) : Rat) * ratlam = -((8 * (j + 1) : Nat) : Rat) := by
    dsimp only [ratlam]
    have hc : ((2 * j + 1 : Nat) : Rat) *
        (((8 * (j + 1) : Nat) : Rat) / ((2 * j + 1 : Nat) : Rat)) =
        ((8 * (j + 1) : Nat) : Rat) := by
      rw [Rat.mul_comm]
      exact Rat.div_mul_cancel hδ
    grind
  have hmul : φ.toFun ((2 * j + 1 : Nat) : Rat) * lam =
      φ.toFun ((2 * j + 1 : Nat) : Rat) * φ.toFun ratlam := by
    have hright : φ.toFun ((2 * j + 1 : Nat) : Rat) * φ.toFun ratlam =
        φ.toFun (((2 * j + 1 : Nat) : Rat) * ratlam) := (φ.map_mul _ _).symm
    rw [hright, hclear, φ.map_neg]
    grind
  have hdiff : φ.toFun ((2 * j + 1 : Nat) : Rat) * (lam - φ.toFun ratlam) = 0 := by
    grind
  have hz : lam - φ.toFun ratlam = 0 := φ.reg_of_ne_zero _ hδ _ hdiff
  grind

/-- Interior parallel step, cleared of the eigenvalue: the `4d` terms cancel. -/
theorem parallel_identity (j d : Nat) (hd : 1 ≤ d) (hj : d < j) :
    let p := j + d
    let δ := ((2 * j + 1 : Nat) : Rat)
    let w := ((2 * p + 1 : Nat) : Rat)
    let s := ((2 * (p + 1) : Nat) : Rat)
    let u := ((2 * p : Nat) : Rat)
    let lam := -(((8 * (j + 1) : Nat) : Rat) / δ)
    let A := antiA j d
    let B := antiB j (d - 1)
    let t := antiB j d
    w * lam * A =
      s * (t - A) + u * (0 - A) + w * (B - A) + w * (0 - A) := by
  intro p δ w s u lam A B t
  have hδ : δ ≠ 0 := by
    dsimp only [δ]
    exact_mod_cast (by omega : 2 * j + 1 ≠ 0)
  have hAnext : antiA j (d + 1) = -(w / s) * A := by
    have hdef := antiA_succ j d
    dsimp only [A, w, s, p] at hdef ⊢
    -- `p = j + d`, so the casts agree
    simpa using hdef
  have hB : B = (((4 * (d - 1) + 1 : Nat) : Rat) / δ) * A := by
    dsimp only [B, A, δ]
    exact antiB_pred j d hd
  have ht : t = (((4 * d + 1 : Nat) : Rat) / δ) * antiA j (d + 1) := by
    dsimp only [t, δ]
    exact antiB_eq j d
  have h4 : ((4 * (d - 1) + 1 : Nat) : Rat) = ((4 * d - 3 : Nat) : Rat) := by
    have hnat : 4 * (d - 1) + 1 = 4 * d - 3 := by omega
    exact_mod_cast hnat
  have hsum : s + u + 2 * w = 4 * w := by
    dsimp only [s, u, w, p]
    push_cast
    grind
  have hRHS : s * (t - A) + u * (0 - A) + w * (B - A) + w * (0 - A) =
      s * t + w * B - (s + u + 2 * w) * A := by
    grind
  rw [hRHS, hsum]
  have hs0 : s ≠ 0 := by
    dsimp only [s, p]
    exact_mod_cast (by omega : 2 * (j + d + 1) ≠ 0)
  have hsw : s * (w / s) = w := by
    rw [Rat.mul_comm]
    exact Rat.div_mul_cancel hs0
  have hs_t : s * t = (-(((4 * d + 1 : Nat) : Rat) * w) / δ) * A := by
    rw [ht, hAnext]
    calc
      s * ((((4 * d + 1 : Nat) : Rat) / δ) * ((-(w / s)) * A))
          = (((4 * d + 1 : Nat) : Rat) / δ) * (s * (-(w / s))) * A := by grind
      _ = (((4 * d + 1 : Nat) : Rat) / δ) * (-(s * (w / s))) * A := by grind
      _ = (((4 * d + 1 : Nat) : Rat) / δ) * (-w) * A := by rw [hsw]
      _ = (-(((4 * d + 1 : Nat) : Rat) * w) / δ) * A := by grind
  have hwB : w * B = (w * ((4 * d - 3 : Nat) : Rat) / δ) * A := by
    rw [hB, h4]
    grind
  have hrest : s * t + w * B - 4 * w * A =
      (w * A / δ) * (-((4 * d + 1 : Nat) : Rat) + ((4 * d - 3 : Nat) : Rat) - 4 * δ) := by
    rw [hs_t, hwB]
    grind
  rw [hrest]
  have hcancel : -((4 * d + 1 : Nat) : Rat) + ((4 * d - 3 : Nat) : Rat) - 4 * δ =
      -((8 * (j + 1) : Nat) : Rat) := by
    have hsub : ((4 * d - 3 : Nat) : Rat) = 4 * (d : Rat) - 3 := by
      have hge : 3 ≤ 4 * d := by omega
      have hnat : 4 * d - 3 + 3 = 4 * d := by omega
      have hR : ((4 * d - 3 : Nat) : Rat) + 3 = ((4 * d : Nat) : Rat) := by exact_mod_cast hnat
      grind
    dsimp only [δ]
    rw [hsub]
    push_cast
    grind
  rw [hcancel]
  have hlam : lam = -((8 * (j + 1) : Nat) : Rat) / δ := by
    dsimp only [lam]
    grind
  rw [hlam]
  grind

/-- Left-edge step at `(2j, 0)`, where the `q - 1` neighbour is absent. -/
theorem edge_identity (j : Nat) (hj : 1 ≤ j) :
    let p := 2 * j
    let δ := ((2 * j + 1 : Nat) : Rat)
    let w := ((2 * p + 1 : Nat) : Rat)
    let s := ((2 * (p + 1) : Nat) : Rat)
    let u := ((2 * p : Nat) : Rat)
    let lam := -(((8 * (j + 1) : Nat) : Rat) / δ)
    let A := antiA j j
    let B := antiB j (j - 1)
    let t := edgeB j
    w * lam * A = s * (t - A) + u * (0 - A) + w * (B - A) := by
  intro p δ w s u lam A B t
  have hδ : δ ≠ 0 := by
    dsimp only [δ]
    exact_mod_cast (by omega : 2 * j + 1 ≠ 0)
  have hB : B = (((4 * j - 3 : Nat) : Rat) / δ) * A := by
    have hpred := antiB_pred j j hj
    dsimp only [B, A, δ] at hpred ⊢
    have h4 : ((4 * (j - 1) + 1 : Nat) : Rat) = ((4 * j - 3 : Nat) : Rat) := by
      have hnat : 4 * (j - 1) + 1 = 4 * j - 3 := by omega
      exact_mod_cast hnat
    rw [hpred, h4]
  have ht : t = -(((3 * j + 1 : Nat) : Rat) * ((4 * j + 1 : Nat) : Rat) / (δ * δ)) * A := by
    dsimp only [t, A, δ, edgeB]
  have hw : w = ((4 * j + 1 : Nat) : Rat) := by
    dsimp only [w, p]
    push_cast
    grind
  have hs : s = 2 * δ := by
    dsimp only [s, p, δ]
    push_cast
    grind
  have hsum : s + u + w = 3 * w := by
    dsimp only [s, u, w, p]
    push_cast
    grind
  have hRHS : s * (t - A) + u * (0 - A) + w * (B - A) =
      s * t + w * B - (s + u + w) * A := by
    grind
  rw [hRHS, hsum, ht, hB, hs, hw]
  have hsub : ((4 * j - 3 : Nat) : Rat) = 4 * (j : Rat) - 3 := by
    have hnat : 4 * j - 3 + 3 = 4 * j := by omega
    have hR : ((4 * j - 3 : Nat) : Rat) + 3 = ((4 * j : Nat) : Rat) := by exact_mod_cast hnat
    grind
  have hlam : lam = -(((8 * (j + 1) : Nat) : Rat) / δ) := by
    dsimp only [lam]
  rw [hlam, hsub]
  dsimp only [δ]
  push_cast
  grind

theorem edgeSensor_formula (j : Nat) :
    edgeSensor j * (((2 * j + 1 : Nat) : Rat) * ((2 * j + 1 : Nat) : Rat)) =
      antiA j j * ((4 * j + 1 : Nat) : Rat) *
        (-((8 * j * j + 9 * j + 2 : Nat) : Rat)) := by
  unfold edgeSensor edgeB
  have hδ : ((2 * j + 1 : Nat) : Rat) ≠ 0 := by exact_mod_cast (by omega : 2 * j + 1 ≠ 0)
  -- Multiply through and cancel the denominator `δ²`.
  grind

theorem edgeSensor_ne_zero (j : Nat) : edgeSensor j ≠ 0 := by
  have hA := antiA_ne_zero j j
  have h4 : ((4 * j + 1 : Nat) : Rat) ≠ 0 := by exact_mod_cast (by omega : 4 * j + 1 ≠ 0)
  have hδ : ((2 * j + 1 : Nat) : Rat) ≠ 0 := by exact_mod_cast (by omega : 2 * j + 1 ≠ 0)
  have hq : ((8 * j * j + 9 * j + 2 : Nat) : Rat) ≠ 0 := by
    intro h
    have h0 : 8 * j * j + 9 * j + 2 = 0 := by exact_mod_cast h
    have hle : 2 ≤ 8 * j * j + 9 * j + 2 := Nat.le_add_left 2 (8 * j * j + 9 * j)
    omega
  have hform := edgeSensor_formula j
  intro h
  rw [h, Rat.zero_mul] at hform
  have hneg : -((8 * j * j + 9 * j + 2 : Nat) : Rat) ≠ 0 := by
    intro hz
    apply hq
    grind
  have hprod : antiA j j * ((4 * j + 1 : Nat) : Rat) *
      (-((8 * j * j + 9 * j + 2 : Nat) : Rat)) ≠ 0 := by
    intro hz
    rcases Rat.mul_eq_zero.mp hz with h1 | h2
    · rcases Rat.mul_eq_zero.mp h1 with hA0 | h40
      · exact hA hA0
      · exact h4 h40
    · exact hneg h2
  exact hprod hform.symm

private theorem mul_one_left {α : Type} [Lean.Grind.CommRing α] (a : α) : (1 : α) * a = a := by
  grind

private theorem add_zero_right {α : Type} [Lean.Grind.CommRing α] (a : α) : a + 0 = a := by
  grind

private theorem mul_zero_left {α : Type} [Lean.Grind.CommRing α] (a : α) : (0 : α) * a = 0 := by
  grind

private theorem zero_add_left {α : Type} [Lean.Grind.CommRing α] (a : α) : (0 : α) + a = a := by
  grind

private theorem cancel_nat {α : Type} [Lean.Grind.CommRing α] (φ : RatHom α)
    (m : Nat) (hm : m ≠ 0) (z : α) (h : φ.toFun ((m : Nat) : Rat) * z = 0) : z = 0 := by
  have hm0 : ((m : Nat) : Rat) ≠ 0 := by exact_mod_cast hm
  exact φ.reg_of_ne_zero ((m : Nat) : Rat) hm0 z h

/-- Subtract a rational stencil from the density equation at an interior cell. -/
private theorem close4 {α : Type} [Lean.Grind.CommRing α] (φ : RatHom α)
    (w s u lamR A B t : Rat) (lam X C : α)
    (hlam : lam = φ.toFun lamR)
    (hid : w * lamR * A = s * (t - A) + u * (0 - A) + w * (B - A) + w * (0 - A))
    (he : φ.toFun w * lam * (φ.toFun A * C) =
      φ.toFun s * (X - φ.toFun A * C) +
      φ.toFun u * (0 - φ.toFun A * C) +
      φ.toFun w * (φ.toFun B * C - φ.toFun A * C) +
      φ.toFun w * (0 - φ.toFun A * C)) :
    φ.toFun s * (X - φ.toFun t * C) = 0 := by
  rw [hlam] at he
  have hφ := congrArg (fun r : Rat => φ.toFun r * C) hid
  have hL : φ.toFun w * φ.toFun lamR * (φ.toFun A * C) = φ.toFun (w * lamR * A) * C := by
    calc
      φ.toFun w * φ.toFun lamR * (φ.toFun A * C)
          = φ.toFun (w * lamR) * (φ.toFun A * C) := by rw [← φ.map_mul]
      _ = (φ.toFun (w * lamR) * φ.toFun A) * C := by grind
      _ = φ.toFun ((w * lamR) * A) * C := by rw [← φ.map_mul]
      _ = φ.toFun (w * lamR * A) * C := rfl
  have hR : φ.toFun (s * (t - A) + u * (0 - A) + w * (B - A) + w * (0 - A)) * C =
      φ.toFun s * (φ.toFun t * C - φ.toFun A * C) +
      φ.toFun u * (0 - φ.toFun A * C) +
      φ.toFun w * (φ.toFun B * C - φ.toFun A * C) +
      φ.toFun w * (0 - φ.toFun A * C) := by
    grind [φ.map_add, φ.map_mul, φ.map_sub, φ.map_zero]
  have heq : φ.toFun s * (X - φ.toFun A * C) = φ.toFun s * (φ.toFun t * C - φ.toFun A * C) := by
    grind
  grind

/-- Subtract a rational stencil from the density equation on the left edge. -/
private theorem close3 {α : Type} [Lean.Grind.CommRing α] (φ : RatHom α)
    (w s u lamR A B t : Rat) (lam X C : α)
    (hlam : lam = φ.toFun lamR)
    (hid : w * lamR * A = s * (t - A) + u * (0 - A) + w * (B - A))
    (he : φ.toFun w * lam * (φ.toFun A * C) =
      φ.toFun s * (X - φ.toFun A * C) +
      φ.toFun u * (0 - φ.toFun A * C) +
      φ.toFun w * (φ.toFun B * C - φ.toFun A * C)) :
    φ.toFun s * (X - φ.toFun t * C) = 0 := by
  rw [hlam] at he
  have hφ := congrArg (fun r : Rat => φ.toFun r * C) hid
  have hL : φ.toFun w * φ.toFun lamR * (φ.toFun A * C) = φ.toFun (w * lamR * A) * C := by
    calc
      φ.toFun w * φ.toFun lamR * (φ.toFun A * C)
          = φ.toFun (w * lamR) * (φ.toFun A * C) := by rw [← φ.map_mul]
      _ = (φ.toFun (w * lamR) * φ.toFun A) * C := by grind
      _ = φ.toFun ((w * lamR) * A) * C := by rw [← φ.map_mul]
      _ = φ.toFun (w * lamR * A) * C := rfl
  have hR : φ.toFun (s * (t - A) + u * (0 - A) + w * (B - A)) * C =
      φ.toFun s * (φ.toFun t * C - φ.toFun A * C) +
      φ.toFun u * (0 - φ.toFun A * C) +
      φ.toFun w * (φ.toFun B * C - φ.toFun A * C) := by
    grind [φ.map_add, φ.map_mul, φ.map_sub, φ.map_zero]
  have heq : φ.toFun s * (X - φ.toFun A * C) = φ.toFun s * (φ.toFun t * C - φ.toFun A * C) := by
    grind
  grind

/-! ## Maximal index `n = 2j + 2` -/

section MaxIndex
variable {α : Type} [Lean.Grind.CommRing α] (φ : RatHom α)

/-- At `n = 2j + 2`, a `triP`-blind eigenvector with the candidate eigenvalue and
`PrefixZero` through row `j` has `x(j, j) = 0`. -/
theorem sheetLE_blind_max_j_eq_zero
    (j : Nat) (hj : 1 ≤ j) (lam : α) (v : Nat → Nat → α)
    (heig : ∀ p q, inTri (2 * j + 2) p q →
      triOp (2 * j + 2) (liftKernel φ.toFun (sheetLEKernel (2 * j + 2))) v p q = lam * v p q)
    (hblind : ∀ k, k < 2 * j + 2 →
      triP (φ.toFun (1 / 2 : Rat)) (2 * j + 2) v k = 0)
    (hlam : φ.toFun ((2 * j + 1 : Nat) : Rat) * lam +
      φ.toFun ((8 * (j + 1) : Nat) : Rat) = 0)
    (hpref : PrefixZero (fun a b => v a b * φ.toFun (1 / volE (2 * j + 2) a b)) j) :
    v j j * φ.toFun (1 / volE (2 * j + 2) j j) = 0 := by
  let n := 2 * j + 2
  let x := fun a b => v a b * φ.toFun (1 / volE n a b)
  have hn2 : 2 ≤ n := by dsimp only [n]; omega
  have hn1 : 1 ≤ n := by omega
  have hlam_eq := lam_eq_candidate φ j lam hlam
  have hanti : ∀ d, d ≤ j →
      (∀ a b, a ≤ j + d → b ≤ a → a + b < 2 * j → x a b = 0) ∧
      x (j + d) (j - d) = φ.toFun (antiA j d) * x j j := by
    intro d hd
    induction d with
    | zero =>
      refine ⟨?_, ?_⟩
      · intro a b ha hba hsum
        by_cases haj : a < j
        · exact hpref.1 a b haj hba
        · have haeq : a = j := by omega
          rw [haeq] at hsum ⊢
          exact hpref.2 b (by omega)
      · rw [Nat.add_zero, Nat.sub_zero, antiA_zero, φ.map_one]
        grind
    | succ d ih =>
      have hd_le : d ≤ j := by omega
      obtain ⟨ih_zero, ih_diag⟩ := ih hd_le
      have hp_lt : j + d + 1 < n := by dsimp only [n]; omega
      have hstep_row : ∀ q, q ≤ j + d + 1 → (j + d + 1) + q < 2 * j → x (j + d + 1) q = 0 := by
        intro q hq hsum
        have hpq_in : inTri n (j + d) q := ⟨by omega, by dsimp only [n]; omega⟩
        have he := sheetLE_eigen_density_eq φ n hn1 lam v heig (j + d) q hpq_in
        dsimp only at he
        have hx0 : x (j + d) q = 0 := ih_zero (j + d) q (Nat.le_refl _) (by omega) (by omega)
        have hxm : q ≤ j + d - 1 → x (j + d - 1) q = 0 := fun hq' =>
          ih_zero (j + d - 1) q (by omega) hq' (by omega)
        have hqp : q + 1 ≤ j + d → x (j + d) (q + 1) = 0 := fun hq' =>
          ih_zero (j + d) (q + 1) (Nat.le_refl _) hq' (by omega)
        have hqm : 0 < q → x (j + d) (q - 1) = 0 := fun hq0 =>
          ih_zero (j + d) (q - 1) (Nat.le_refl _) (by omega) (by omega)
        have hne_pq : j + d ≠ q := by omega
        have hq_lt : q < j + d := by omega
        have hq_le : q + 1 ≤ j + d := by omega
        have hmul0 : φ.toFun ((2 * (j + d + 1) : Nat) : Rat) * x (j + d + 1) q = 0 := by
          by_cases hq0 : 0 < q
          · simp only [hp_lt, hne_pq, hq_lt, hq_le, hq0, ↓reduceIte] at he
            grind
          · simp only [hp_lt, hne_pq, hq_lt, hq_le, hq0, ↓reduceIte] at he
            grind
        exact cancel_nat φ (2 * (j + d + 1)) (by omega) _ hmul0
      refine ⟨?_, ?_⟩
      · intro a b ha hba hsum
        by_cases ha_old : a ≤ j + d
        · exact ih_zero a b ha_old hba hsum
        · have haeq : a = j + d + 1 := by omega
          rw [haeq] at hba hsum ⊢
          exact hstep_row b hba hsum
      · have hq_eq : j - (d + 1) < j + d := by omega
        have hpq_in : inTri n (j + d) (j - (d + 1)) := ⟨by omega, by dsimp only [n]; omega⟩
        have he := sheetLE_eigen_density_eq φ n hn1 lam v heig (j + d) (j - (d + 1)) hpq_in
        dsimp only at he
        have hx0 : x (j + d) (j - (d + 1)) = 0 :=
          ih_zero (j + d) (j - (d + 1)) (Nat.le_refl _) (by omega) (by omega)
        have hxm : x (j + d - 1) (j - (d + 1)) = 0 :=
          ih_zero (j + d - 1) (j - (d + 1)) (by omega) (by omega) (by omega)
        have hqp1_eq : j - (d + 1) + 1 = j - d := by omega
        have hqm : 0 < j - (d + 1) → x (j + d) (j - (d + 1) - 1) = 0 := fun hq0 =>
          ih_zero (j + d) (j - (d + 1) - 1) (Nat.le_refl _) (by omega) (by omega)
        have hne_pq : j + d ≠ j - (d + 1) := by omega
        have hq_le : j - (d + 1) + 1 ≤ j + d := by omega
        have hcoeff : φ.toFun ((2 * (j + d + 1) : Nat) : Rat) * x (j + d + 1) (j - (d + 1)) =
            -φ.toFun ((2 * (j + d) + 1 : Nat) : Rat) * x (j + d) (j - d) := by
          by_cases hq0 : 0 < j - (d + 1)
          · simp only [hp_lt, hne_pq, hq_eq, hq0, ↓reduceIte, hqp1_eq] at he
            grind
          · simp only [hp_lt, hne_pq, hq_eq, hq0, ↓reduceIte, hqp1_eq] at he
            grind
        rw [ih_diag] at hcoeff
        have hmul_c : φ.toFun ((2 * (j + d + 1) : Nat) : Rat) *
            (x (j + d + 1) (j - (d + 1)) - φ.toFun (antiA j (d + 1)) * x j j) = 0 := by
          have hc_step : φ.toFun ((2 * (j + d + 1) : Nat) : Rat) * φ.toFun (antiA j (d + 1)) =
              -φ.toFun ((2 * (j + d) + 1 : Nat) : Rat) * φ.toFun (antiA j d) := by
            rw [antiA_succ, φ.map_mul, φ.map_neg]
            have hden0 : ((2 * (j + d + 1) : Nat) : Rat) ≠ 0 := by
              exact_mod_cast (by omega : 2 * (j + d + 1) ≠ 0)
            have hrat : ((2 * (j + d + 1) : Nat) : Rat) *
                (((2 * (j + d) + 1 : Nat) : Rat) / ((2 * (j + d + 1) : Nat) : Rat)) =
                ((2 * (j + d) + 1 : Nat) : Rat) := by
              rw [Rat.mul_comm]
              exact Rat.div_mul_cancel hden0
            have hphi := congrArg φ.toFun hrat
            rw [φ.map_mul] at hphi
            grind
          grind
        have hz := cancel_nat φ (2 * (j + d + 1)) (by omega) _ hmul_c
        rw [show j + (d + 1) = j + d + 1 by omega]
        grind
  obtain ⟨hzero_all, hdiag_end⟩ := hanti j (Nat.le_refl _)
  have hpar : ∀ d, d < j →
      x (j + 1 + d) (j - d) = φ.toFun (antiB j d) * x j j := by
    intro d hd
    induction d with
    | zero =>
      have hstep := sheetLE_step_of_prefix_zero φ n hn2 lam v heig hblind j (by dsimp only [n]; omega) hpref
      have hform := hstep.2.2.1
      dsimp only at hform
      have hpos : 0 < j := hj
      simp only [hpos, ↓reduceIte] at hform
      rw [hlam_eq] at hform
      have htarget : φ.toFun ((2 * (j + 1) : Nat) : Rat) *
          (x (j + 1) j - φ.toFun (antiB j 0) * x j j) = 0 := by
        rw [antiB_zero]
        have hδ : ((2 * j + 1 : Nat) : Rat) ≠ 0 := by exact_mod_cast (by omega : 2 * j + 1 ≠ 0)
        have hclear : φ.toFun ((2 * j + 1 : Nat) : Rat) *
            φ.toFun (-(((8 * (j + 1) : Nat) : Rat) / ((2 * j + 1 : Nat) : Rat))) =
            -φ.toFun ((8 * (j + 1) : Nat) : Rat) := by
          rw [← φ.map_mul, ← φ.map_neg]
          have hc : ((2 * j + 1 : Nat) : Rat) *
              (((8 * (j + 1) : Nat) : Rat) / ((2 * j + 1 : Nat) : Rat)) =
              ((8 * (j + 1) : Nat) : Rat) := by
            rw [Rat.mul_comm]
            exact Rat.div_mul_cancel hδ
          grind
        have hhalf : φ.toFun (1 / 2 : Rat) * φ.toFun ((8 * (j + 1) : Nat) : Rat) =
            φ.toFun ((4 * (j + 1) : Nat) : Rat) := by
          rw [← φ.map_mul]
          have : (1 / 2 : Rat) * ((8 * (j + 1) : Nat) : Rat) = ((4 * (j + 1) : Nat) : Rat) := by
            push_cast
            grind
          exact congrArg φ.toFun this
        have hcoeff : φ.toFun (1 / 2 : Rat) * (φ.toFun ((2 * j + 1 : Nat) : Rat) *
              φ.toFun (-(((8 * (j + 1) : Nat) : Rat) / ((2 * j + 1 : Nat) : Rat)))) +
            φ.toFun ((2 * (j + 1) : Nat) : Rat) + φ.toFun ((2 * j + 1 : Nat) : Rat) = -1 := by
          rw [hclear]
          have hneghalf : φ.toFun (1 / 2 : Rat) * (-φ.toFun ((8 * (j + 1) : Nat) : Rat)) =
              -φ.toFun ((4 * (j + 1) : Nat) : Rat) := by
            grind
          rw [hneghalf, ← φ.map_neg, ← φ.map_add, ← φ.map_add]
          have : -((4 * (j + 1) : Nat) : Rat) + ((2 * (j + 1) : Nat) : Rat) +
              ((2 * j + 1 : Nat) : Rat) = -1 := by
            push_cast
            grind
          rw [this, φ.map_neg, φ.map_one]
        have hdenB : φ.toFun ((2 * (j + 1) : Nat) : Rat) *
            φ.toFun (-((1 : Rat) / ((2 * (j + 1) : Nat) : Rat))) = -1 := by
          rw [← φ.map_mul]
          have hden : ((2 * (j + 1) : Nat) : Rat) ≠ 0 := by exact_mod_cast (by omega : 2 * (j + 1) ≠ 0)
          have hc := Rat.div_mul_cancel hden (a := (1 : Rat))
          have hrat : ((2 * (j + 1) : Nat) : Rat) *
              (-((1 : Rat) / ((2 * (j + 1) : Nat) : Rat))) = -1 := by
            grind
          rw [hrat, φ.map_neg, φ.map_one]
        have hformx : φ.toFun ((2 * (j + 1) : Nat) : Rat) * x (j + 1) j =
            (φ.toFun (1 / 2 : Rat) * φ.toFun ((2 * j + 1 : Nat) : Rat) *
                φ.toFun (-(((8 * (j + 1) : Nat) : Rat) / ((2 * j + 1 : Nat) : Rat))) +
              φ.toFun ((2 * (j + 1) : Nat) : Rat) + φ.toFun ((2 * j + 1 : Nat) : Rat)) * x j j := by
          have hxdef : ∀ a b, x a b = v a b * φ.toFun (1 / volE n a b) := fun _ _ => rfl
          simpa [hxdef] using hform
        grind
      have hz := cancel_nat φ (2 * (j + 1)) (by omega) _ htarget
      have hxeq : x (j + 1) j = φ.toFun (antiB j 0) * x j j := by grind
      simpa [Nat.add_zero, Nat.sub_zero] using hxeq
    | succ d ih =>
      have hd_lt : d < j := by omega
      have ihv := ih hd_lt
      have hp : j + (d + 1) = j + d + 1 := by omega
      let p := j + (d + 1)
      have hq : j - (d + 1) > 0 := by omega
      have hp_lt : p + 1 < n := by dsimp only [p, n]; omega
      have hpq : inTri n p (j - (d + 1)) := ⟨by dsimp only [p]; omega, by dsimp only [n]; omega⟩
      have he := sheetLE_eigen_density_eq φ n hn1 lam v heig p (j - (d + 1)) hpq
      have hA : x p (j - (d + 1)) = φ.toFun (antiA j (d + 1)) * x j j := by
        have hdi := (hanti (d + 1) (by omega)).2
        simpa using hdi
      have hB : x p (j - (d + 1) + 1) = φ.toFun (antiB j d) * x j j := by
        have h1 : j - (d + 1) + 1 = j - d := by omega
        rw [h1]
        have hcell : x (j + 1 + d) (j - d) = φ.toFun (antiB j d) * x j j := ihv
        have hp_eq : j + 1 + d = p := by dsimp only [p]; omega
        simpa [hp_eq] using hcell
      have hdown : x (p - 1) (j - (d + 1)) = 0 := by
        have hsum : (p - 1) + (j - (d + 1)) < 2 * j := by dsimp only [p]; omega
        exact hzero_all (p - 1) (j - (d + 1)) (by dsimp only [p]; omega) (by omega) hsum
      have hleft : x p (j - (d + 1) - 1) = 0 := by
        have hsum : p + (j - (d + 1) - 1) < 2 * j := by dsimp only [p]; omega
        exact hzero_all p (j - (d + 1) - 1) (by dsimp only [p]; omega) (by omega) hsum
      have hid := parallel_identity j (d + 1) (by omega) (by omega)
      -- `hid` is the rational stencil at center `(j+(d+1), j-(d+1))`.
      -- The eigen equation, with the four neighbours substituted, matches it with
      -- `x(p+1, q)` in place of `antiB`.
      have hql : j - (d + 1) < p := by dsimp only [p]; omega
      have hqle : j - (d + 1) + 1 ≤ p := by dsimp only [p]; omega
      have hne_pq : p ≠ j - (d + 1) := by dsimp only [p]; omega
      have hxdef : ∀ a b, x a b = v a b * φ.toFun (1 / volE n a b) := fun _ _ => rfl
      simp only [← hxdef, hp_lt, hne_pq, hql, hqle, hq, ↓reduceIte, hA, hB, hdown, hleft] at he
      have hX : φ.toFun ((2 * (p + 1) : Nat) : Rat) *
          (x (p + 1) (j - (d + 1)) - φ.toFun (antiB j (d + 1)) * x j j) = 0 := by
        dsimp only at hid
        have hone : (1 : α) * φ.toFun ((2 * p + 1 : Nat) : Rat) =
            φ.toFun ((2 * p + 1 : Nat) : Rat) := by grind
        rw [hone] at he
        exact close4 φ
          ((2 * p + 1 : Nat) : Rat) ((2 * (p + 1) : Nat) : Rat) ((2 * p : Nat) : Rat)
          (-(((8 * (j + 1) : Nat) : Rat) / ((2 * j + 1 : Nat) : Rat)))
          (antiA j (d + 1)) (antiB j d) (antiB j (d + 1))
          lam (x (p + 1) (j - (d + 1))) (x j j) hlam_eq hid he
      have hz := cancel_nat φ (2 * (p + 1)) (by omega) _ hX
      have hxeq : x (p + 1) (j - (d + 1)) = φ.toFun (antiB j (d + 1)) * x j j := by
        grind
      have hp1 : j + 1 + (d + 1) = p + 1 := by dsimp only [p]; omega
      simpa [hp1] using hxeq
  -- Left edge `(2j, 0) → (2j+1, 0)`.
  have hedge : x (2 * j + 1) 0 = φ.toFun (edgeB j) * x j j := by
    have hpq : inTri n (2 * j) 0 := ⟨by omega, by dsimp only [n]; omega⟩
    have he := sheetLE_eigen_density_eq φ n hn1 lam v heig (2 * j) 0 hpq
    dsimp only at he
    have hA : x (2 * j) 0 = φ.toFun (antiA j j) * x j j := by
      have hdi := hdiag_end
      have hjj : j + j = 2 * j := by omega
      simpa [hjj] using hdi
    have hB : x (2 * j) 1 = φ.toFun (antiB j (j - 1)) * x j j := by
      have hcell := hpar (j - 1) (by omega)
      have hp : j + 1 + (j - 1) = 2 * j := by omega
      have hq : j - (j - 1) = 1 := by omega
      simpa [hp, hq] using hcell
    have hdown : x (2 * j - 1) 0 = 0 := by
      exact hzero_all (2 * j - 1) 0 (by omega) (by omega) (by omega)
    have hid := edge_identity j hj
    have hp_edge : 2 * j + 1 < n := by dsimp only [n]; omega
    have hql_edge : 0 < 2 * j := by omega
    have hqle_edge : 1 ≤ 2 * j := by omega
    have hq0_edge : ¬ 0 < (0 : Nat) := by omega
    have hne_edge : 2 * j ≠ 0 := by omega
    have hxdef : ∀ a b, x a b = v a b * φ.toFun (1 / volE n a b) := fun _ _ => rfl
    simp only [← hxdef, hp_edge, hql_edge, hqle_edge, hq0_edge, hne_edge, ↓reduceIte,
      hA, hB, hdown] at he
    have hX : φ.toFun ((2 * ((2 * j) + 1) : Nat) : Rat) *
        (x (2 * j + 1) 0 - φ.toFun (edgeB j) * x j j) = 0 := by
      dsimp only at hid
      have hone : (1 : α) * φ.toFun ((2 * (2 * j) + 1 : Nat) : Rat) =
          φ.toFun ((2 * (2 * j) + 1 : Nat) : Rat) := by grind
      rw [hone] at he
      have hdrop (a : α) : a + 0 = a := by grind
      rw [hdrop] at he
      exact close3 φ
        ((2 * (2 * j) + 1 : Nat) : Rat) ((2 * ((2 * j) + 1) : Nat) : Rat) ((2 * (2 * j) : Nat) : Rat)
        (-(((8 * (j + 1) : Nat) : Rat) / ((2 * j + 1 : Nat) : Rat)))
        (antiA j j) (antiB j (j - 1)) (edgeB j)
        lam (x (2 * j + 1) 0) (x j j) hlam_eq hid he
    have hcoef : 2 * ((2 * j) + 1) = 2 * (2 * j + 1) := by omega
    have hz := cancel_nat φ (2 * (2 * j + 1)) (by omega) _ (by simpa [hcoef] using hX)
    grind
  -- `triP` at bin 0 sees only `(2j, 0)` and `(2j+1, 0)`.
  have hsite : ∀ p q, inTri n p q → ¬ (p = 2 * j ∧ q = 0) → ¬ (p = 2 * j + 1 ∧ q = 0) →
      (p = 0 ∨ q = 0) → v p q = 0 := by
    intro p q hpq hn1' hn2' hcor
    have hx0 : x p q = 0 := by
      rcases hcor with rfl | rfl
      · have hq0 : q = 0 := by have hqle : q ≤ 0 := hpq.1; omega
        subst hq0
        exact hzero_all 0 0 (by omega) (Nat.le_refl _) (by omega)
      · have hp_split : p ≤ 2 * j ∨ p = 2 * j + 1 := by
          have hp_lt : p < n := hpq.2
          dsimp only [n] at hp_lt
          omega
        rcases hp_split with hp_le | hp_eq
        · by_cases hpe : p = 2 * j
          · exact absurd ⟨hpe, rfl⟩ hn1'
          · exact hzero_all p 0 (by omega) (by omega) (by omega)
        · exact absurd ⟨hp_eq, rfl⟩ hn2'
    have hne_v : volE n p q ≠ 0 := by have := volE_pos n p q hn1; grind
    have hc := φ.mul_inv_cancel (volE n p q) hne_v
    have hv : v p q = φ.toFun (volE n p q) * x p q := by
      change v p q = φ.toFun (volE n p q) * (v p q * φ.toFun (1 / volE n p q))
      have : φ.toFun (volE n p q) * (v p q * φ.toFun (1 / volE n p q)) =
          (φ.toFun (volE n p q) * φ.toFun (1 / volE n p q)) * v p q := by grind
      rw [this, hc]
      grind
    rw [hv, hx0]
    grind
  have hb0 := hblind 0 (by omega)
  unfold triP at hb0
  have h0n : 0 < n := by dsimp only [n]; omega
  rw [ite_eq_left h0n] at hb0
  have hsingle : sumTri n (fun p q =>
      ((if p = 0 then (1 : α) else 0) + (if q = 0 then 1 else 0)) * v p q) =
      v (2 * j) 0 + v (2 * j + 1) 0 := by
    have h1 : sumTri n (fun p q => (if q = 0 then (1 : α) else 0) * v p q) =
        v (2 * j) 0 + v (2 * j + 1) 0 := by
      have ha : sumTri n (fun p q => if p = 2 * j ∧ q = 0 then v p q else 0) = v (2 * j) 0 := by
        rw [sumTri_single n (2 * j) 0 _ (by dsimp only [n]; omega) (by omega)]
        · simp
        · intro a b hab hne
          simp [show ¬ (a = 2 * j ∧ b = 0) from fun e => hne ⟨e.1, e.2⟩]
      have hb : sumTri n (fun p q => if p = 2 * j + 1 ∧ q = 0 then v p q else 0) =
          v (2 * j + 1) 0 := by
        rw [sumTri_single n (2 * j + 1) 0 _ (by dsimp only [n]; omega) (by omega)]
        · simp
        · intro a b hab hne
          simp [show ¬ (a = 2 * j + 1 ∧ b = 0) from fun e => hne ⟨e.1, e.2⟩]
      have hsplit : sumTri n (fun p q => (if q = 0 then (1 : α) else 0) * v p q) =
          sumTri n (fun p q => if p = 2 * j ∧ q = 0 then v p q else 0) +
          sumTri n (fun p q => if p = 2 * j + 1 ∧ q = 0 then v p q else 0) := by
        rw [← sumTri_add]
        apply sumTri_congr
        intro p q hpq
        by_cases hq0 : q = 0
        · subst hq0
          by_cases hp1 : p = 2 * j
          · have hc1 : p = 2 * j ∧ 0 = 0 := ⟨hp1, rfl⟩
            have hc2 : ¬ (p = 2 * j + 1 ∧ 0 = 0) := by intro h; omega
            rw [ite_eq_left rfl, ite_eq_left hc1, ite_eq_right hc2, mul_one_left, add_zero_right]
          · by_cases hp2 : p = 2 * j + 1
            · have hc1 : ¬ (p = 2 * j ∧ 0 = 0) := by intro h; exact hp1 h.1
              have hc2 : p = 2 * j + 1 ∧ 0 = 0 := ⟨hp2, rfl⟩
              rw [ite_eq_left rfl, ite_eq_right hc1, ite_eq_left hc2, zero_add_left, mul_one_left]
            · have hv0 := hsite p 0 hpq (fun h => hp1 h.1) (fun h => hp2 h.1) (Or.inr rfl)
              have hc1 : ¬ (p = 2 * j ∧ 0 = 0) := by intro h; exact hp1 h.1
              have hc2 : ¬ (p = 2 * j + 1 ∧ 0 = 0) := by intro h; exact hp2 h.1
              rw [ite_eq_left rfl, ite_eq_right hc1, ite_eq_right hc2, hv0, mul_one_left, add_zero_right]
        · have hc1 : ¬ (p = 2 * j ∧ q = 0) := by intro h; exact hq0 h.2
          have hc2 : ¬ (p = 2 * j + 1 ∧ q = 0) := by intro h; exact hq0 h.2
          rw [ite_eq_right hq0, ite_eq_right hc1, ite_eq_right hc2, mul_zero_left, add_zero_right]
      rw [hsplit, ha, hb]
    have h0row : sumTri n (fun p q => (if p = 0 then (1 : α) else 0) * v p q) = 0 := by
      apply sumTri_zero
      intro p q hpq
      by_cases hp0 : p = 0
      · have hq0 : q = 0 := by have := hpq.1; omega
        subst hp0 hq0
        have hv0 := hsite 0 0 hpq (by omega) (by omega) (Or.inl rfl)
        rw [ite_eq_left rfl, hv0, mul_one_left]
      · rw [ite_eq_right hp0, mul_zero_left]
    have hsum : sumTri n (fun p q =>
        ((if p = 0 then (1 : α) else 0) + (if q = 0 then 1 else 0)) * v p q) =
        sumTri n (fun p q => (if p = 0 then (1 : α) else 0) * v p q) +
        sumTri n (fun p q => (if q = 0 then (1 : α) else 0) * v p q) := by
      rw [← sumTri_add]
      apply sumTri_congr
      intro p q _
      grind
    rw [hsum, h0row, h1]
    grind
  rw [hsingle] at hb0
  have hv1 : v (2 * j) 0 = φ.toFun (volE n (2 * j) 0 * antiA j j) * x j j := by
    have hne_v : volE n (2 * j) 0 ≠ 0 := by have := volE_pos n (2 * j) 0 hn1; grind
    have hc := φ.mul_inv_cancel (volE n (2 * j) 0) hne_v
    have hv : v (2 * j) 0 = φ.toFun (volE n (2 * j) 0) * x (2 * j) 0 := by
      change v (2 * j) 0 = φ.toFun (volE n (2 * j) 0) *
        (v (2 * j) 0 * φ.toFun (1 / volE n (2 * j) 0))
      grind
    rw [hv]
    have hjj : j + j = 2 * j := by omega
    have hx : x (2 * j) 0 = φ.toFun (antiA j j) * x j j := by simpa [hjj] using hdiag_end
    rw [hx, φ.map_mul]
    grind
  have hv2 : v (2 * j + 1) 0 = φ.toFun (volE n (2 * j + 1) 0 * edgeB j) * x j j := by
    have hne_v : volE n (2 * j + 1) 0 ≠ 0 := by have := volE_pos n (2 * j + 1) 0 hn1; grind
    have hc := φ.mul_inv_cancel (volE n (2 * j + 1) 0) hne_v
    have hv : v (2 * j + 1) 0 = φ.toFun (volE n (2 * j + 1) 0) * x (2 * j + 1) 0 := by
      change v (2 * j + 1) 0 = φ.toFun (volE n (2 * j + 1) 0) *
        (v (2 * j + 1) 0 * φ.toFun (1 / volE n (2 * j + 1) 0))
      grind
    rw [hv, hedge, φ.map_mul]
    grind
  have hvol1 : volE n (2 * j) 0 = ((4 * j + 1 : Nat) : Rat) / ((2 * n : Nat) : Rat) := by
    unfold volE coneR
    have hne : ¬ 2 * j = 0 := by omega
    simp only [hne, ↓reduceIte]
    dsimp only [n]
    push_cast
    grind
  have hvol2 : volE n (2 * j + 1) 0 = ((4 * j + 3 : Nat) : Rat) / ((2 * n : Nat) : Rat) := by
    unfold volE coneR
    have hne : ¬ 2 * j + 1 = 0 := by omega
    simp only [hne, ↓reduceIte]
    dsimp only [n]
    push_cast
    grind
  rw [hv1, hv2] at hb0
  have hpack : φ.toFun (1 / 2 : Rat) *
      (φ.toFun (volE n (2 * j) 0 * antiA j j) + φ.toFun (volE n (2 * j + 1) 0 * edgeB j)) *
      x j j = 0 := by
    grind
  have hsumv : volE n (2 * j) 0 * antiA j j + volE n (2 * j + 1) 0 * edgeB j =
      edgeSensor j / ((2 * n : Nat) : Rat) := by
    rw [hvol1, hvol2]
    unfold edgeSensor
    grind
  rw [← φ.map_add, hsumv, ← φ.map_mul] at hpack
  have hnz : (1 / 2 : Rat) * (edgeSensor j / ((2 * n : Nat) : Rat)) ≠ 0 := by
    have hs := edgeSensor_ne_zero j
    have h2n : ((2 * n : Nat) : Rat) ≠ 0 := by exact_mod_cast (by dsimp only [n]; omega : 2 * n ≠ 0)
    intro h
    rcases Rat.mul_eq_zero.mp h with h1 | h2
    · have hhalf : (2 : Rat) * (1 / 2) = 1 := by grind
      have hzero : (2 : Rat) * (1 / 2) = 0 := by rw [h1]; grind
      grind
    · have hc := Rat.div_mul_cancel h2n (a := edgeSensor j)
      rw [h2] at hc
      exact hs (by grind)
  exact φ.reg_of_ne_zero _ hnz _ hpack

end MaxIndex

/-- Full single-sheet PBH for `sheetLE` at `n = 4`: the only open index is the maximal one. -/
theorem sheetLE_pbh_n4 {α : Type} [Lean.Grind.CommRing α] (φ : RatHom α)
    (lam : α) (v : Nat → Nat → α)
    (hdom : ∀ a b : α, a * b = 0 → a = 0 ∨ b = 0)
    (heig : ∀ p q, inTri 4 p q →
      triOp 4 (liftKernel φ.toFun (sheetLEKernel 4)) v p q = lam * v p q)
    (hblind : ∀ k, k < 4 → triP (φ.toFun (1 / 2 : Rat)) 4 v k = 0) :
    ∀ p q, inTri 4 p q → v p q = 0 := by
  let x := fun a b => v a b * φ.toFun (1 / volE 4 a b)
  have hpref : ∀ j, j < 4 → PrefixZero x j := by
    intro j hj
    induction j with
    | zero => exact ⟨fun _ _ ha => by omega, fun _ hq => by omega⟩
    | succ j ih =>
      have hpj := ih (by omega)
      have hstep := sheetLE_step_of_prefix_zero φ 4 (by omega) lam v heig hblind j (by omega) hpj
      have hxjj : x j j = 0 := by
        by_cases hj0 : j = 0
        · subst hj0
          by_cases h8 : φ.toFun (8 : Rat) + lam = 0
          · have hlam8 : lam = φ.toFun (-8 : Rat) := by
              rw [show (-8 : Rat) = -(8 : Rat) by decide, φ.map_neg]
              grind
            rw [hlam8] at heig
            have hv := sheetLE_blind_neg8_eq_zero φ 4 (by omega) v heig hblind 0 0
              ⟨Nat.le_refl _, by omega⟩
            have hne : volE 4 0 0 ≠ 0 := by have := volE_pos 4 0 0 (by omega); grind
            have hc := φ.mul_inv_cancel (volE 4 0 0) hne
            have hx : x 0 0 = v 0 0 * φ.toFun (1 / volE 4 0 0) := rfl
            rw [hx, hv]
            grind
          · have heq := hstep.2.2.2
            have h8' : ((8 * (0 + 1) : Nat) : Rat) = (8 : Rat) := by push_cast; grind
            have h1' : ((2 * 0 + 1 : Nat) : Rat) = (1 : Rat) := by push_cast; grind
            rw [h8', h1', φ.map_one] at heq
            rcases hdom _ _ (by grind : (φ.toFun (8 : Rat) + lam) * x 0 0 = 0) with h0 | h0
            · exact absurd h0 h8
            · exact h0
        · by_cases hup : 4 - 1 ≤ 2 * j
          · exact sheetLE_blind_upper_j_eq_zero φ 4 (by omega) lam v heig hblind j (by omega) hup hpj
          · have hj1 : j = 1 := by omega
            subst hj1
            rcases hdom _ _ hstep.2.2.2 with hcoeff | hx
            · have hswap : φ.toFun ((2 * 1 + 1 : Nat) : Rat) * lam +
                  φ.toFun ((8 * (1 + 1) : Nat) : Rat) = 0 := by
                grind
              exact sheetLE_blind_max_j_eq_zero φ 1 (by omega) lam v heig hblind hswap hpj
            · exact hx
      exact sheetLE_prefix_zero_succ φ 4 (by omega) lam v heig hblind j (by omega) hpj hxjj
  exact sheetLE_zero_of_prefix_zero_last φ 4 (by omega) v hblind (hpref 3 (by omega))

/-- Over `Rat`, `sheetLE 4` has full PBH observability against `triP`. -/
theorem sheetLE_pbh_rat_n4 (lam : Rat) (v : Nat → Nat → Rat)
    (heig : ∀ p q, inTri 4 p q → sheetLE 4 v p q = lam * v p q)
    (hblind : ∀ k, k < 4 → triP (1 / 2 : Rat) 4 v k = 0) :
    ∀ p q, inTri 4 p q → v p q = 0 := by
  have heig' : ∀ p q, inTri 4 p q →
      triOp 4 (liftKernel RatHom.id.toFun (sheetLEKernel 4)) v p q = lam * v p q := by
    intro p q hpq
    rw [← heig p q hpq]
    have h := sheetLE_eq_triOp 4 (by omega) v p q hpq
    rw [h]
    apply triOp_congr
    intro r s _
    rfl
  have hdom : ∀ a b : Rat, a * b = 0 → a = 0 ∨ b = 0 := fun _ _ h => Rat.mul_eq_zero.mp h
  simpa [RatHom.id] using sheetLE_pbh_n4 RatHom.id lam v hdom heig' hblind


/-! ## All-`n` single-sheet PBH by row and column mass balance -/

private theorem cast_sub (a b : Nat) (h : b ≤ a) :
    ((a - b : Nat) : Rat) = (a : Rat) - (b : Rat) := by
  have hsum : (a - b) + b = a := Nat.sub_add_cancel h
  have hcast := congrArg (fun z : Nat => (z : Rat)) hsum
  push_cast at hcast
  grind

private theorem cast_mul (a b : Nat) :
    ((a * b : Nat) : Rat) = (a : Rat) * (b : Rat) := by
  push_cast
  rfl

private theorem bracket_back (j m : Nat) :
    -(((8 * (j + 1) : Nat) : Rat) * ((2 * m + 1 : Nat) : Rat)) +
      (((2 * j + 1 : Nat) : Rat) * ((8 * m : Nat) : Rat)) =
    -(((8 * (m + j + 1) : Nat) : Rat)) := by
  push_cast
  grind

private theorem bracket_edge (j n : Nat) (hn : 1 ≤ n) :
    -(((8 * (j + 1) : Nat) : Rat) * ((2 * n - 1 : Nat) : Rat)) +
      (((2 * j + 1 : Nat) : Rat) * ((8 * (n - 1) : Nat) : Rat)) =
    -(((8 * (n + j) : Nat) : Rat)) := by
  have hsub : ((n - 1 : Nat) : Rat) = (n : Rat) - 1 := cast_sub n 1 hn
  have hmul : ((8 * (n - 1) : Nat) : Rat) = (8 : Rat) * ((n - 1 : Nat) : Rat) := cast_mul 8 (n - 1)
  have hodd : ((2 * n - 1 : Nat) : Rat) = (2 : Rat) * (n : Rat) - 1 := by
    rw [cast_sub (2 * n) 1 (by omega)]
    push_cast
    rfl
  rw [hmul, hsub, hodd]
  push_cast
  grind

private theorem sum_step_diff {α : Type} [Lean.Grind.CommRing α] (m : Nat) (f : Nat → α) :
    sumToG m (fun q => f (q + 1) - f q) = f m - f 0 := by
  induction m with
  | zero => simp only [sumToG]; grind
  | succ m ih => rw [sumToG_succ, ih]; grind

private theorem sum_back_diff {α : Type} [Lean.Grind.CommRing α] (m : Nat) (f : Nat → α) :
    sumToG m (fun q => f q - f (q + 1)) = f 0 - f m := by
  induction m with
  | zero => simp only [sumToG]; grind
  | succ m ih => rw [sumToG_succ, ih]; grind

/-- Constant-weight neighbour differences on a path of length `p + 1` sum to zero. -/
private theorem path_diff_zero {α : Type} [Lean.Grind.CommRing α] (w : α) (p : Nat)
    (row : Nat → α) :
    sumToG (p + 1) (fun q =>
        (if q + 1 ≤ p then w * (row (q + 1) - row q) else 0) +
        (if 0 < q then w * (row (q - 1) - row q) else 0)) = 0 := by
  have hR : sumToG (p + 1) (fun q => if q + 1 ≤ p then w * (row (q + 1) - row q) else 0) =
      w * (row p - row 0) := by
    rw [sumToG_succ, ite_eq_right (show ¬ p + 1 ≤ p from by omega), add_zero_right]
    have hbody : sumToG p (fun q => if q + 1 ≤ p then w * (row (q + 1) - row q) else 0) =
        sumToG p (fun q => w * (row (q + 1) - row q)) := by
      apply sumToG_congr
      intro q hq
      rw [ite_eq_left (show q + 1 ≤ p from by omega)]
    rw [hbody, sumToG_mul_left, sum_step_diff]
  have hL : sumToG (p + 1) (fun q => if 0 < q then w * (row (q - 1) - row q) else 0) =
      w * (row 0 - row p) := by
    rw [sumToG_shift, ite_eq_right (show ¬ 0 < 0 from by omega), zero_add_left]
    have hbody : sumToG p (fun i =>
        if 0 < i + 1 then w * (row ((i + 1) - 1) - row (i + 1)) else 0) =
        sumToG p (fun i => w * (row i - row (i + 1))) := by
      apply sumToG_congr
      intro i _
      rw [ite_eq_left (show 0 < i + 1 from by omega), show (i + 1) - 1 = i from by omega]
    rw [hbody, sumToG_mul_left, sum_back_diff]
  have hsplit : sumToG (p + 1) (fun q =>
        (if q + 1 ≤ p then w * (row (q + 1) - row q) else 0) +
        (if 0 < q then w * (row (q - 1) - row q) else 0)) =
      sumToG (p + 1) (fun q => if q + 1 ≤ p then w * (row (q + 1) - row q) else 0) +
      sumToG (p + 1) (fun q => if 0 < q then w * (row (q - 1) - row q) else 0) := by
    rw [← sumToG_add]
  rw [hsplit, hR, hL]
  grind

private theorem eq_zero_of_zero_eq_one {α : Type} [Lean.Grind.CommRing α]
    (h : (0 : α) = 1) (a : α) : a = 0 := by
  calc
    a = (1 : α) * a := (mul_one_left a).symm
    _ = (0 : α) * a := by rw [← h]
    _ = 0 := mul_zero_left a

private theorem phi_nat_ne {α : Type} [Lean.Grind.CommRing α] (φ : RatHom α)
    (m : Nat) (hm : m ≠ 0) (hne : (0 : α) ≠ 1) : φ.toFun ((m : Nat) : Rat) ≠ 0 := by
  intro h
  have hm0 : ((m : Nat) : Rat) ≠ 0 := by exact_mod_cast hm
  have h1 := φ.mul_inv_cancel ((m : Nat) : Rat) hm0
  rw [h, mul_zero_left] at h1
  exact hne h1

private theorem phi_two {α : Type} [Lean.Grind.CommRing α] (φ : RatHom α) :
    φ.toFun (2 : Rat) = 1 + 1 := by
  rw [show (2 : Rat) = 1 + 1 by grind, φ.map_add, φ.map_one]

private theorem eight_nat (k : Nat) :
    ((2 : Rat) * ((2 : Rat) * ((2 * k : Nat) : Rat))) = ((8 * k : Nat) : Rat) := by
  push_cast
  grind

private theorem eight_scale {α : Type} [Lean.Grind.CommRing α] (φ : RatHom α) (k : Nat) :
    (1 + 1) * ((1 + 1) * φ.toFun ((2 * k : Nat) : Rat)) =
      φ.toFun ((8 * k : Nat) : Rat) := by
  rw [← phi_two φ, ← φ.map_mul, ← φ.map_mul]
  exact congrArg φ.toFun (eight_nat k)

private theorem half_sum {α : Type} [Lean.Grind.CommRing α] (φ : RatHom α) :
    φ.toFun (1 / 2 : Rat) + φ.toFun (1 / 2 : Rat) = 1 := by
  rw [← φ.map_add, show (1 / 2 : Rat) + (1 / 2 : Rat) = 1 by grind, φ.map_one]

private theorem two_half {α : Type} [Lean.Grind.CommRing α] (φ : RatHom α) :
    (1 + 1) * φ.toFun (1 / 2 : Rat) = 1 := by
  have h := φ.map_half
  rwa [phi_two φ] at h

private theorem pack_half {α : Type} [Lean.Grind.CommRing α] (half S Sp xpp : α)
    (h2 : half + half = 1) (hx : xpp = Sp + S) :
    (S - xpp) + half * xpp = half * (S - Sp) := by
  grind

private theorem clear_row {α : Type} [Lean.Grind.CommRing α]
    (w lam half up dn S Sp : α)
    (htwo : (1 + 1) * half = 1)
    (heq : w * lam * (half * (S - Sp)) =
      up * (-((1 + 1) * S)) + dn * ((1 + 1) * Sp)) :
    (w * lam + (1 + 1) * ((1 + 1) * up)) * S =
      (w * lam + (1 + 1) * ((1 + 1) * dn)) * Sp := by
  grind

private theorem clear_corner {α : Type} [Lean.Grind.CommRing α]
    (w lam half dn Sp : α)
    (htwo : (1 + 1) * half = 1)
    (heq : w * lam * (half * (-Sp)) = dn * ((1 + 1) * Sp)) :
    (w * lam + (1 + 1) * ((1 + 1) * dn)) * Sp = 0 := by
  grind

private theorem lin_last {α : Type} [Lean.Grind.CommRing α] (w lam half a b : α) :
    w * lam * a + half * w * lam * b = w * lam * (a + half * b) := by
  grind

private theorem two_neg {α : Type} [Lean.Grind.CommRing α] (up S : α) :
    up * (-S - S) = up * (-((1 + 1) * S)) := by
  grind

private theorem mul_zero_r {α : Type} [Lean.Grind.CommRing α] (a : α) : a * (0 : α) = 0 := by
  grind

private theorem add4_group {α : Type} [Lean.Grind.CommRing α] (a b c d : α) :
    a + b + c + d = a + (b + (c + d)) := by
  grind

private theorem add_zero_in {α : Type} [Lean.Grind.CommRing α] (a b : α) :
    a + (b + 0) = a + b := by
  grind

private theorem diag_join {α : Type} [Lean.Grind.CommRing α] (Sk Sk1 tail xpp : α)
    (hs : Sk1 = tail + xpp) (hsum : Sk + tail = 0) : xpp = Sk + Sk1 := by
  grind

private theorem tail_neg {α : Type} [Lean.Grind.CommRing α] (a b : α) (h : a + b = 0) : b = -a := by
  grind

private theorem cut_diag {α : Type} [Lean.Grind.CommRing α] (S xpp tail : α)
    (h : S = tail + xpp) : tail = S - xpp := by
  grind

private theorem down_gap {α : Type} [Lean.Grind.CommRing α] (Sp S xpp tail : α)
    (hx : xpp = Sp + S) (ht : tail = S - xpp) : Sp - tail = (1 + 1) * Sp := by
  grind

private theorem add_mul {α : Type} [Lean.Grind.CommRing α] (c a b : α) :
    c * a + c * b = c * (a + b) := by
  grind

private theorem mul_assoc_3 {α : Type} [Lean.Grind.CommRing α] (a b c : α) :
    a * (b * c) = a * b * c := by
  grind

private theorem mul_add2 {α : Type} [Lean.Grind.CommRing α] (a b c : α) :
    a * (b + c) = a * b + a * c := by
  grind

private theorem p0_to_eq {α : Type} [Lean.Grind.CommRing α] (w lam half up dn S : α)
    (h : w * lam * (half * S) = up * (-((1 + 1) * S))) :
    w * lam * (half * (S - 0)) = up * (-((1 + 1) * S)) + dn * ((1 + 1) * 0) := by
  grind

private theorem p0_pack {α : Type} [Lean.Grind.CommRing α] (half w lam up S x0 x1 : α)
    (h0 : x0 = S) (h1 : x1 = -S) (hcell : half * w * lam * x0 = up * (x1 - x0)) :
    w * lam * (half * S) = up * (-((1 + 1) * S)) := by
  grind

private theorem sum_to_neg {α : Type} [Lean.Grind.CommRing α] (a b : α) (h : a + b = 0) :
    a = -b := by
  grind

private theorem neg_zero {α : Type} [Lean.Grind.CommRing α] : -(0 : α) = 0 := by
  grind

private theorem cons_zero {α : Type} [Lean.Grind.CommRing α] (b c d z : α) (hz : z = 0) :
    b + c + d = z + b + c + d := by
  grind

private theorem corner_simplify {α : Type} [Lean.Grind.CommRing α] (w lam half dn Sp : α)
    (h : w * lam * (half * (0 - Sp)) = (0 : α) * (-((1 + 1) * 0)) + dn * ((1 + 1) * Sp)) :
    w * lam * (half * (-Sp)) = dn * ((1 + 1) * Sp) := by
  grind

private theorem drop_zeros {α : Type} [Lean.Grind.CommRing α] (a : α) : a + 0 + 0 + 0 = a := by
  grind

private theorem density_inv {α : Type} [Lean.Grind.CommRing α] (φ : RatHom α)
    (r : Rat) (hr : r ≠ 0) (v : α) :
    v = φ.toFun r * (v * φ.toFun (1 / r)) := by
  have hc := φ.mul_inv_cancel r hr
  grind

private theorem pos_ne_zero {r : Rat} (h : 0 < r) : r ≠ 0 := by
  intro hz
  rw [hz] at h
  grind

private theorem coneR_ne (n p : Nat) (hn : 1 ≤ n) : coneR n p ≠ 0 :=
  pos_ne_zero (coneR_pos n p hn)

private theorem two_half_vol {α : Type} [Lean.Grind.CommRing α] (φ : RatHom α) (r : Rat) :
    (1 + 1) * φ.toFun (r / 2) = φ.toFun r := by
  rw [← phi_two φ, ← φ.map_mul]
  exact congrArg φ.toFun (by grind)

private theorem half_phi_cancel {α : Type} [Lean.Grind.CommRing α] (φ : RatHom α)
    (r : Rat) (hr : r ≠ 0) (z : α)
    (h : φ.toFun (1 / 2 : Rat) * (φ.toFun r * z) = 0) : z = 0 := by
  have hhalf : (1 / 2 : Rat) ≠ 0 := by
    intro h0
    have h2 : (2 : Rat) * (1 / 2 : Rat) = 1 := by grind
    rw [h0] at h2
    grind
  exact φ.reg_of_ne_zero r hr z (φ.reg_of_ne_zero (1 / 2 : Rat) hhalf _ h)

private theorem sum_up {α : Type} [Lean.Grind.CommRing α] (up : α) (p : Nat)
    (uprow row : Nat → α) :
    sumToG (p + 1) (fun q => up * (uprow q - row q)) =
      up * (sumToG (p + 1) uprow - sumToG (p + 1) row) := by
  rw [sumToG_mul_left, sumToG_sub]

private theorem sum_strict_down {α : Type} [Lean.Grind.CommRing α] (dn : α) (p : Nat)
    (downrow row : Nat → α) :
    sumToG (p + 1) (fun q => if q < p then dn * (downrow q - row q) else 0) =
      dn * (sumToG p downrow - sumToG p row) := by
  rw [sumToG_succ, ite_eq_right (show ¬ p < p from by omega), add_zero_right]
  have hbody : sumToG p (fun q => if q < p then dn * (downrow q - row q) else 0) =
      sumToG p (fun q => dn * (downrow q - row q)) := by
    apply sumToG_congr
    intro q hq
    rw [ite_eq_left (show q < p from by omega)]
  rw [hbody, sumToG_mul_left, sumToG_sub]

private theorem neg_phi_reg {α : Type} [Lean.Grind.CommRing α] (φ : RatHom α)
    (m : Nat) (hm : m ≠ 0) (z : α)
    (h : -φ.toFun ((m : Nat) : Rat) * z = 0) : z = 0 := by
  have h' : φ.toFun ((m : Nat) : Rat) * z = 0 := by grind
  exact φ.reg_of_ne_zero _ (by exact_mod_cast hm) _ h'

private theorem neg_phi_zero {α : Type} [Lean.Grind.CommRing α] (φ : RatHom α)
    (m : Nat) (h : -φ.toFun ((m : Nat) : Rat) = 0) :
    φ.toFun ((m : Nat) : Rat) = 0 := by
  grind

private theorem mul_add_scale {α : Type} [Lean.Grind.CommRing α] (A C E lam S : α) :
    A * ((C * lam + E) * S) = (A * C * lam + A * E) * S := by
  grind

private theorem rel_sub {α : Type} [Lean.Grind.CommRing α] (A B C E lam : α)
    (h : A * lam = -B) :
    A * C * lam + A * E = -(B * C) + A * E := by
  grind

private theorem phi_of_bracket {α : Type} [Lean.Grind.CommRing α] (φ : RatHom α) (j m : Nat) :
    -(φ.toFun ((8 * (j + 1) : Nat) : Rat) * φ.toFun ((2 * m + 1 : Nat) : Rat)) +
      φ.toFun ((2 * j + 1 : Nat) : Rat) * φ.toFun ((8 * m : Nat) : Rat) =
    -φ.toFun ((8 * (m + j + 1) : Nat) : Rat) := by
  have h := congrArg φ.toFun (bracket_back j m)
  rw [φ.map_add, φ.map_neg, φ.map_mul, φ.map_mul, φ.map_neg] at h
  exact h

/-- A zero mass on a later row pulls the previous mass to zero, once row `j` has fixed `λ`. -/
private theorem mass_carry {α : Type} [Lean.Grind.CommRing α] (φ : RatHom α)
    (j m : Nat) (lam Sprev Scur : α)
    (hrel : φ.toFun ((2 * j + 1 : Nat) : Rat) * lam =
      -φ.toFun ((8 * (j + 1) : Nat) : Rat))
    (hbal : (φ.toFun ((2 * m + 1 : Nat) : Rat) * lam +
        φ.toFun ((8 * (m + 1) : Nat) : Rat)) * Scur =
      (φ.toFun ((2 * m + 1 : Nat) : Rat) * lam +
        φ.toFun ((8 * m : Nat) : Rat)) * Sprev)
    (hcur : Scur = 0) : Sprev = 0 := by
  let A := φ.toFun ((2 * j + 1 : Nat) : Rat)
  let B := φ.toFun ((8 * (j + 1) : Nat) : Rat)
  let C := φ.toFun ((2 * m + 1 : Nat) : Rat)
  let E := φ.toFun ((8 * m : Nat) : Rat)
  have h0 : (C * lam + E) * Sprev = 0 := by
    have h := hbal.symm
    rw [hcur, mul_zero_r] at h
    exact h
  have hscaled : A * ((C * lam + E) * Sprev) = 0 := by
    rw [h0, mul_zero_r]
  have hprod : (-(B * C) + A * E) * Sprev = 0 := by
    rw [← rel_sub A B C E lam hrel, ← mul_add_scale A C E lam Sprev, hscaled]
  rw [phi_of_bracket φ j m] at hprod
  exact neg_phi_reg φ (8 * (m + j + 1)) (by omega) Sprev hprod

private theorem phi_of_edge {α : Type} [Lean.Grind.CommRing α] (φ : RatHom α)
    (j n : Nat) (hn : 1 ≤ n) :
    -(φ.toFun ((8 * (j + 1) : Nat) : Rat) * φ.toFun ((2 * n - 1 : Nat) : Rat)) +
      φ.toFun ((2 * j + 1 : Nat) : Rat) * φ.toFun ((8 * (n - 1) : Nat) : Rat) =
    -φ.toFun ((8 * (n + j) : Nat) : Rat) := by
  have h := congrArg φ.toFun (bracket_edge j n hn)
  rw [φ.map_add, φ.map_neg, φ.map_mul, φ.map_mul, φ.map_neg] at h
  exact h

/-- The outer-row relation and the first nonzero row's relation on `λ` cannot both hold. -/
private theorem boundary_clash {α : Type} [Lean.Grind.CommRing α] (φ : RatHom α)
    (j n : Nat) (hn : 1 ≤ n) (hne : (0 : α) ≠ 1) (lam : α)
    (hrel : φ.toFun ((2 * j + 1 : Nat) : Rat) * lam =
      -φ.toFun ((8 * (j + 1) : Nat) : Rat))
    (hb : φ.toFun ((2 * (n - 1) + 1 : Nat) : Rat) * lam +
      φ.toFun ((8 * (n - 1) : Nat) : Rat) = 0) : False := by
  let A := φ.toFun ((2 * j + 1 : Nat) : Rat)
  let B := φ.toFun ((8 * (j + 1) : Nat) : Rat)
  let C := φ.toFun ((2 * n - 1 : Nat) : Rat)
  let E := φ.toFun ((8 * (n - 1) : Nat) : Rat)
  have hnat : 2 * (n - 1) + 1 = 2 * n - 1 := by omega
  have hb' : C * lam + E = 0 := by
    simpa [C, E, hnat] using hb
  have hmul : A * (C * lam + E) = 0 := by
    rw [hb', mul_zero_r]
  have hsum : A * (C * lam) + A * E = 0 := by
    rw [← mul_add2, hmul]
  rw [mul_assoc_3 A C lam] at hsum
  have hsub : -(B * C) + A * E = 0 := by
    rw [← rel_sub A B C E lam hrel, hsum]
  rw [phi_of_edge φ j n hn] at hsub
  exact phi_nat_ne φ (8 * (n + j)) (by omega) hne (neg_phi_zero φ _ hsub)

private theorem scaled_balance {α : Type} [Lean.Grind.CommRing α] (φ : RatHom α)
    (p : Nat) (w lam half up dn S Sp : α)
    (hup : up = φ.toFun ((2 * (p + 1) : Nat) : Rat))
    (hdn : dn = φ.toFun ((2 * p : Nat) : Rat))
    (htwo : (1 + 1) * half = 1)
    (heq : w * lam * (half * (S - Sp)) =
      up * (-((1 + 1) * S)) + dn * ((1 + 1) * Sp)) :
    (w * lam + φ.toFun ((8 * (p + 1) : Nat) : Rat)) * S =
      (w * lam + φ.toFun ((8 * p : Nat) : Rat)) * Sp := by
  have h := clear_row w lam half up dn S Sp htwo heq
  rw [hup, hdn, eight_scale φ (p + 1), eight_scale φ p] at h
  exact h

private theorem scaled_corner {α : Type} [Lean.Grind.CommRing α] (φ : RatHom α)
    (p : Nat) (w lam half dn Sp : α)
    (hdn : dn = φ.toFun ((2 * p : Nat) : Rat))
    (htwo : (1 + 1) * half = 1)
    (heq : w * lam * (half * (-Sp)) = dn * ((1 + 1) * Sp)) :
    (w * lam + φ.toFun ((8 * p : Nat) : Rat)) * Sp = 0 := by
  have h := clear_corner w lam half dn Sp htwo heq
  rw [hdn, eight_scale φ p] at h
  exact h

/-- Summing one `sheetLE` row. Horizontal steps cancel; the diagonal half clears after `× 2`. -/
private theorem le_mid_packed {α : Type} [Lean.Grind.CommRing α]
    (p : Nat) (w up dn half lam S Sp : α)
    (row uprow downrow : Nat → α)
    (hhalf : half + half = 1)
    (hS : S = sumToG (p + 1) row)
    (hSp : Sp = sumToG p downrow)
    (htail : sumToG (p + 1) uprow = -S)
    (hxpp : row p = Sp + S)
    (hcell : ∀ q, q ≤ p →
      (if p = q then half else (1 : α)) * w * lam * row q =
        up * (uprow q - row q) +
        (if q < p then dn * (downrow q - row q) else 0) +
        (if q + 1 ≤ p then w * (row (q + 1) - row q) else 0) +
        (if 0 < q then w * (row (q - 1) - row q) else 0)) :
    w * lam * (half * (S - Sp)) =
      up * (-((1 + 1) * S)) + dn * ((1 + 1) * Sp) := by
  let lhs q := (if p = q then half else (1 : α)) * w * lam * row q
  let rhs q :=
    up * (uprow q - row q) +
    (if q < p then dn * (downrow q - row q) else 0) +
    (if q + 1 ≤ p then w * (row (q + 1) - row q) else 0) +
    (if 0 < q then w * (row (q - 1) - row q) else 0)
  have hsum : sumToG (p + 1) lhs = sumToG (p + 1) rhs := by
    apply sumToG_congr
    intro q hq
    simpa [lhs, rhs] using hcell q (by omega)
  have hLHS : sumToG (p + 1) lhs = w * lam * (half * (S - Sp)) := by
    rw [sumToG_succ]
    have hpre : sumToG p lhs = w * lam * sumToG p row := by
      have h1 : sumToG p lhs = sumToG p (fun q => w * lam * row q) := by
        apply sumToG_congr
        intro q hq
        dsimp only [lhs]
        rw [ite_eq_right (show ¬ p = q from by omega), mul_one_left]
      rw [h1, sumToG_mul_left]
    have hlast : lhs p = half * w * lam * row p := by
      dsimp only [lhs]
      rw [ite_eq_left rfl]
    rw [hpre, hlast]
    have hcut : sumToG p row = S - row p := by
      have hS' : S = sumToG p row + row p := by
        rw [hS, sumToG_succ]
      exact cut_diag S (row p) _ hS'
    rw [hcut, lin_last w lam half (S - row p) (row p),
      pack_half half S Sp (row p) hhalf hxpp]
  have hRHS : sumToG (p + 1) rhs =
      up * (-((1 + 1) * S)) + dn * ((1 + 1) * Sp) := by
    have hgroup : sumToG (p + 1) rhs =
        sumToG (p + 1) (fun q => up * (uprow q - row q)) +
        (sumToG (p + 1) (fun q => if q < p then dn * (downrow q - row q) else 0) +
          sumToG (p + 1) (fun q =>
            (if q + 1 ≤ p then w * (row (q + 1) - row q) else 0) +
            (if 0 < q then w * (row (q - 1) - row q) else 0))) := by
      have hre : sumToG (p + 1) rhs = sumToG (p + 1) (fun q =>
          up * (uprow q - row q) +
          ((if q < p then dn * (downrow q - row q) else 0) +
           ((if q + 1 ≤ p then w * (row (q + 1) - row q) else 0) +
            (if 0 < q then w * (row (q - 1) - row q) else 0)))) := by
        apply sumToG_congr
        intro q _
        dsimp only [rhs]
        exact add4_group _ _ _ _
      rw [hre, sumToG_add, sumToG_add]
    rw [hgroup, path_diff_zero w p row, add_zero_in]
    rw [sum_up, sum_strict_down, htail, ← hS]
    have hcut : sumToG p row = S - row p := by
      have hS' : S = sumToG p row + row p := by
        rw [hS, sumToG_succ]
      exact cut_diag S (row p) _ hS'
    rw [hcut, ← hSp, down_gap Sp S (row p) (S - row p) hxpp rfl, two_neg]
  rw [hLHS, hRHS] at hsum
  exact hsum

private theorem le_edge_packed {α : Type} [Lean.Grind.CommRing α]
    (p : Nat) (w dn half lam Sp : α)
    (row downrow : Nat → α)
    (hhalf : half + half = 1)
    (hS : sumToG (p + 1) row = 0)
    (hSp : Sp = sumToG p downrow)
    (hxpp : row p = Sp)
    (hcell : ∀ q, q ≤ p →
      (if p = q then half else (1 : α)) * w * lam * row q =
        (if q < p then dn * (downrow q - row q) else 0) +
        (if q + 1 ≤ p then w * (row (q + 1) - row q) else 0) +
        (if 0 < q then w * (row (q - 1) - row q) else 0)) :
    w * lam * (half * (-Sp)) = dn * ((1 + 1) * Sp) := by
  have hmid := le_mid_packed p w 0 dn half lam 0 Sp row (fun _ => 0) downrow hhalf
      hS.symm hSp
      (by rw [sumToG_zero (p + 1) (fun _ => (0 : α)) (fun _ _ => rfl), neg_zero])
      (by rw [hxpp]; exact (add_zero_right Sp).symm)
      (by
        intro q hq
        exact (hcell q hq).trans (cons_zero _ _ _ _ (mul_zero_left _)))
  exact corner_simplify w lam half dn Sp hmid

/-- `triP` on the outer bin is a nonzero multiple of the outer row mass. -/
private theorem le_outer_sum {α : Type} [Lean.Grind.CommRing α] (φ : RatHom α)
    (n : Nat) (hn : 1 ≤ n) (v x : Nat → Nat → α)
    (hx : ∀ a b, x a b = v a b * φ.toFun (1 / volE n a b)) :
    sumTri n (fun p q =>
        ((if p = n - 1 then (1 : α) else 0) + (if q = n - 1 then (1 : α) else 0)) * v p q) =
      φ.toFun (coneR n (n - 1)) * sumToG n (fun q => x (n - 1) q) := by
  unfold sumTri
  have hinner : ∀ p, p < n → p ≠ n - 1 →
      sumToG (p + 1) (fun q =>
        ((if p = n - 1 then (1 : α) else 0) + (if q = n - 1 then 1 else 0)) * v p q) = 0 := by
    intro p hp hne
    apply sumToG_zero
    intro q hq
    rw [ite_eq_right hne, ite_eq_right (show ¬ q = n - 1 from by omega),
      zero_add_left, mul_zero_left]
  rw [sumToG_single n (n - 1) _ (by omega) hinner]
  have hnorm : sumToG ((n - 1) + 1) (fun q =>
      ((if n - 1 = n - 1 then (1 : α) else 0) + (if q = n - 1 then 1 else 0)) * v (n - 1) q) =
      sumToG n (fun q => ((1 : α) + (if q = n - 1 then 1 else 0)) * v (n - 1) q) := by
    rw [show (n - 1) + 1 = n from by omega]
    apply sumToG_congr
    intro q _
    rw [ite_eq_left rfl]
  rw [hnorm]
  have hrow : sumToG n (fun q =>
      ((1 : α) + (if q = n - 1 then 1 else 0)) * v (n - 1) q) =
      sumToG (n - 1) (fun q => v (n - 1) q) + (1 + 1) * v (n - 1) (n - 1) := by
    rw [sumToG_split_last n hn]
    have hpre : sumToG (n - 1) (fun q =>
        ((1 : α) + (if q = n - 1 then 1 else 0)) * v (n - 1) q) =
        sumToG (n - 1) (fun q => v (n - 1) q) := by
      apply sumToG_congr
      intro q hq
      rw [ite_eq_right (show ¬ q = n - 1 from by omega), add_zero_right, mul_one_left]
    rw [hpre, ite_eq_left rfl]
  rw [hrow]
  have hvol (q : Nat) (hq : q < n - 1) :
      v (n - 1) q = φ.toFun (coneR n (n - 1)) * x (n - 1) q := by
    have hv := density_inv φ (volE n (n - 1) q) (pos_ne_zero (volE_pos n (n - 1) q hn))
      (v (n - 1) q)
    rw [← hx, show volE n (n - 1) q = coneR n (n - 1) by
      unfold volE
      rw [ite_eq_right (show ¬ n - 1 = q from by omega)]] at hv
    exact hv
  have hsumq : sumToG (n - 1) (fun q => v (n - 1) q) =
      φ.toFun (coneR n (n - 1)) * sumToG (n - 1) (fun q => x (n - 1) q) := by
    rw [show sumToG (n - 1) (fun q => v (n - 1) q) =
        sumToG (n - 1) (fun q => φ.toFun (coneR n (n - 1)) * x (n - 1) q) from
      sumToG_congr _ _ _ (fun q hq => hvol q hq), sumToG_mul_left]
  have hcorner : (1 + 1) * v (n - 1) (n - 1) =
      φ.toFun (coneR n (n - 1)) * x (n - 1) (n - 1) := by
    have hv := density_inv φ (volE n (n - 1) (n - 1))
      (pos_ne_zero (volE_pos n (n - 1) (n - 1) hn)) (v (n - 1) (n - 1))
    rw [← hx, show volE n (n - 1) (n - 1) = coneR n (n - 1) / 2 by
      unfold volE
      rw [ite_eq_left rfl]] at hv
    rw [hv, mul_assoc_3, two_half_vol]
  rw [hsumq, hcorner, add_mul, sumToG_split_last n hn]

theorem sheetLE_pbh_all {α : Type} [Lean.Grind.CommRing α] (φ : RatHom α)
    (n : Nat) (hn : 2 ≤ n) (lam : α) (v : Nat → Nat → α)
    (hdom : ∀ a b : α, a * b = 0 → a = 0 ∨ b = 0)
    (heig : ∀ p q, inTri n p q →
      triOp n (liftKernel φ.toFun (sheetLEKernel n)) v p q = lam * v p q)
    (hblind : ∀ k, k < n → triP (φ.toFun (1 / 2 : Rat)) n v k = 0) :
    ∀ p q, inTri n p q → v p q = 0 := by
  by_cases h01 : (0 : α) = 1
  · intro p q _
    exact eq_zero_of_zero_eq_one h01 (v p q)
  let x := fun a b => v a b * φ.toFun (1 / volE n a b)
  let S := fun p => sumToG (p + 1) (fun q => x p q)
  have hn1 : 1 ≤ n := by omega
  have hhalf : φ.toFun (1 / 2 : Rat) + φ.toFun (1 / 2 : Rat) = 1 := half_sum φ
  have htwo : (1 + 1) * φ.toFun (1 / 2 : Rat) = 1 := two_half φ
  have hdef (k : Nat) (hk : k + 1 < n) :
      sumToG (k + 1) (fun q => x k q + x (k + 1) q) = 0 := by
    simpa using sheetLE_blind_defect_density_zero φ n hn lam v heig hblind k hk
  have hdiag (k : Nat) (hk : k + 1 < n) : x (k + 1) (k + 1) = S k + S (k + 1) := by
    refine diag_join (S k) (S (k + 1)) (sumToG (k + 1) (fun q => x (k + 1) q))
      (x (k + 1) (k + 1)) ?_ ?_
    · show sumToG ((k + 1) + 1) (fun q => x (k + 1) q) =
        sumToG (k + 1) (fun q => x (k + 1) q) + x (k + 1) (k + 1)
      rw [sumToG_succ]
    · have hd := hdef k hk
      rw [sumToG_add] at hd
      simpa [S] using hd
  have h00 : x 0 0 = S 0 := by
    show x 0 0 = sumToG (0 + 1) (fun q => x 0 q)
    rw [sumToG_succ, sumToG]
    exact (zero_add_left _).symm
  have hSlast : S (n - 1) = 0 := by
    have hb := hblind (n - 1) (by omega)
    unfold triP at hb
    rw [ite_eq_left (by omega : n - 1 < n),
      le_outer_sum φ n hn1 v x (fun _ _ => rfl)] at hb
    have hb' : φ.toFun (1 / 2 : Rat) * (φ.toFun (coneR n (n - 1)) * S (n - 1)) = 0 := by
      simpa [S, show (n - 1) + 1 = n from by omega] using hb
    exact half_phi_cancel φ (coneR n (n - 1)) (coneR_ne n (n - 1) hn1) _ hb'
  have hrec (p : Nat) (hp : p + 1 < n) :
      (φ.toFun ((2 * p + 1 : Nat) : Rat) * lam + φ.toFun ((8 * (p + 1) : Nat) : Rat)) * S p =
        (φ.toFun ((2 * p + 1 : Nat) : Rat) * lam + φ.toFun ((8 * p : Nat) : Rat)) *
          (if p = 0 then 0 else S (p - 1)) := by
    let w := φ.toFun ((2 * p + 1 : Nat) : Rat)
    let up := φ.toFun ((2 * (p + 1) : Nat) : Rat)
    let dn := φ.toFun ((2 * p : Nat) : Rat)
    let half := φ.toFun (1 / 2 : Rat)
    by_cases hp0 : p = 0
    · subst hp0
      have hcell : half * w * lam * x 0 0 = up * (x 1 0 - x 0 0) := by
        have he := sheetLE_eigen_density_eq φ n hn1 lam v heig 0 0 ⟨by omega, by omega⟩
        dsimp only at he
        rw [ite_eq_left rfl, ite_eq_left (by omega : 0 + 1 < n),
          ite_eq_right (show ¬ 0 < 0 from by omega),
          ite_eq_right (show ¬ 0 + 1 ≤ 0 from by omega),
          ite_eq_right (show ¬ 0 < 0 from by omega), drop_zeros] at he
        simpa [w, up, half, x] using he
      have h10 : x 1 0 = -S 0 := by
        have hd := hdef 0 (by omega)
        rw [sumToG_add] at hd
        have hneg := tail_neg _ _ (by simpa [S] using hd)
        simpa [S, sumToG_succ, sumToG, zero_add_left] using hneg
      have hpack := p0_pack half w lam up (S 0) (x 0 0) (x 1 0) h00 h10 hcell
      have heq := p0_to_eq w lam half up dn (S 0) hpack
      simpa [w, up, dn, half] using
        scaled_balance φ 0 w lam half up dn (S 0) 0 rfl rfl htwo heq
    · have htail : sumToG (p + 1) (fun q => x (p + 1) q) = -S p := by
        have hd := hdef p hp
        rw [sumToG_add] at hd
        exact tail_neg _ _ (by simpa [S] using hd)
      have hxpp : x p p = S (p - 1) + S p := by
        simpa [show p - 1 + 1 = p from by omega] using hdiag (p - 1) (by omega)
      have hcell : ∀ q, q ≤ p →
          (if p = q then half else (1 : α)) * w * lam * x p q =
            up * (x (p + 1) q - x p q) +
            (if q < p then dn * (x (p - 1) q - x p q) else 0) +
            (if q + 1 ≤ p then w * (x p (q + 1) - x p q) else 0) +
            (if 0 < q then w * (x p (q - 1) - x p q) else 0) := by
        intro q hq
        have he := sheetLE_eigen_density_eq φ n hn1 lam v heig p q ⟨hq, by omega⟩
        dsimp only at he
        rw [ite_eq_left hp] at he
        exact he
      have heq := le_mid_packed p w up dn half lam (S p) (S (p - 1))
        (fun q => x p q) (fun q => x (p + 1) q) (fun q => x (p - 1) q)
        hhalf rfl (by
          show sumToG ((p - 1) + 1) (fun q => x (p - 1) q) = sumToG p (fun q => x (p - 1) q)
          rw [show (p - 1) + 1 = p from by omega]) htail hxpp hcell
      have hscaled := scaled_balance φ p w lam half up dn (S p) (S (p - 1)) rfl rfl htwo heq
      rw [ite_eq_right hp0]
      simpa [w, up, dn, half] using hscaled
  have hlast : (φ.toFun ((2 * (n - 1) + 1 : Nat) : Rat) * lam +
      φ.toFun ((8 * (n - 1) : Nat) : Rat)) * S (n - 2) = 0 := by
    let p := n - 1
    let w := φ.toFun ((2 * p + 1 : Nat) : Rat)
    let dn := φ.toFun ((2 * p : Nat) : Rat)
    let half := φ.toFun (1 / 2 : Rat)
    have hS0 : sumToG (p + 1) (fun q => x p q) = 0 := by
      simpa [S, p] using hSlast
    have hxpp : x p p = S (p - 1) := by
      have h := hdiag (p - 1) (by dsimp [p]; omega)
      rw [show (p - 1) + 1 = p from by dsimp [p]; omega,
        show S p = 0 from by simpa [p] using hSlast, add_zero_right] at h
      exact h
    have hcell : ∀ q, q ≤ p →
        (if p = q then half else (1 : α)) * w * lam * x p q =
          (if q < p then dn * (x (p - 1) q - x p q) else 0) +
          (if q + 1 ≤ p then w * (x p (q + 1) - x p q) else 0) +
          (if 0 < q then w * (x p (q - 1) - x p q) else 0) := by
      intro q hq
      have he := sheetLE_eigen_density_eq φ n hn1 lam v heig p q ⟨hq, by dsimp [p]; omega⟩
      dsimp only at he
      rw [ite_eq_right (show ¬ p + 1 < n from by dsimp [p]; omega), zero_add_left] at he
      exact he
    have heq := le_edge_packed p w dn half lam (S (p - 1))
      (fun q => x p q) (fun q => x (p - 1) q) hhalf hS0
      (by
        show sumToG ((p - 1) + 1) (fun q => x (p - 1) q) = sumToG p (fun q => x (p - 1) q)
        rw [show (p - 1) + 1 = p from by dsimp [p]; omega]) hxpp hcell
    have hsc := scaled_corner φ p w lam half dn (S (p - 1)) rfl htwo heq
    rw [show p - 1 = n - 2 from by dsimp [p]; omega] at hsc
    simpa [w, dn, half, p] using hsc
  have hS : ∀ p, p < n → S p = 0 := by
    intro p hp
    induction p with
    | zero =>
      have hmul : (φ.toFun ((2 * 0 + 1 : Nat) : Rat) * lam +
          φ.toFun ((8 * (0 + 1) : Nat) : Rat)) * S 0 = 0 := by
        have h := hrec 0 (by omega)
        rw [ite_eq_left rfl, mul_zero_r] at h
        exact h
      exact Classical.byContradiction fun hne => by
        rcases hdom _ _ hmul with hcoeff | hzero
        · have hrel := sum_to_neg _ _ hcoeff
          have hcarry : ∀ t, t ≤ n - 2 → S t ≠ 0 := by
            intro t ht
            induction t with
            | zero => exact hne
            | succ t ihT =>
              have hprev := ihT (by omega)
              intro hnext
              have hbal := hrec (t + 1) (by omega)
              rw [ite_eq_right (show ¬ t + 1 = 0 from by omega),
                show (t + 1) - 1 = t from by omega] at hbal
              exact hprev (mass_carry φ 0 (t + 1) lam (S t) (S (t + 1)) hrel hbal hnext)
          have hS2 : S (n - 2) ≠ 0 := hcarry (n - 2) (by omega)
          rcases hdom _ _ hlast with hbc | hbs
          · exact boundary_clash φ 0 n hn1 h01 lam hrel hbc
          · exact hS2 hbs
        · exact hne hzero
    | succ p ih =>
      by_cases houter : p + 1 = n - 1
      · simpa [houter] using hSlast
      · have hprev : S p = 0 := ih (by omega)
        have hp1 : p + 1 + 1 < n := by omega
        have hmul : (φ.toFun ((2 * (p + 1) + 1 : Nat) : Rat) * lam +
            φ.toFun ((8 * (p + 1 + 1) : Nat) : Rat)) * S (p + 1) = 0 := by
          have h := hrec (p + 1) hp1
          rw [ite_eq_right (show ¬ p + 1 = 0 from by omega),
            show (p + 1) - 1 = p from by omega, hprev, mul_zero_r] at h
          exact h
        exact Classical.byContradiction fun hne => by
          rcases hdom _ _ hmul with hcoeff | hzero
          · have hrel := sum_to_neg _ _ hcoeff
            have hcarry : ∀ t, p + 1 + t ≤ n - 2 → S (p + 1 + t) ≠ 0 := by
              intro t ht
              induction t with
              | zero => exact hne
              | succ t ihT =>
                have hprevN := ihT (by omega)
                intro hnext
                have hbal := hrec (p + 1 + t + 1) (by omega)
                rw [ite_eq_right (show ¬ p + 1 + t + 1 = 0 from by omega),
                  show (p + 1 + t + 1) - 1 = p + 1 + t from by omega] at hbal
                exact hprevN (mass_carry φ (p + 1) (p + 1 + t + 1) lam
                  (S (p + 1 + t)) (S (p + 1 + t + 1)) hrel hbal hnext)
            have hS2 : S (n - 2) ≠ 0 := by
              have h := hcarry (n - 2 - (p + 1)) (by omega)
              simpa [show p + 1 + (n - 2 - (p + 1)) = n - 2 from by omega] using h
            rcases hdom _ _ hlast with hbc | hbs
            · exact boundary_clash φ (p + 1) n hn1 h01 lam hrel hbc
            · exact hS2 hbs
          · exact hne hzero
  have hxjj : ∀ j, j < n → x j j = 0 := by
    intro j hj
    by_cases hj0 : j = 0
    · rw [hj0, h00, hS 0 (by omega)]
    · have h := hdiag (j - 1) (by omega)
      rw [show (j - 1) + 1 = j from by omega, hS (j - 1) (by omega), hS j hj, zero_add_left] at h
      exact h
  have hpref : ∀ j, j < n → PrefixZero x j := by
    intro j hj
    induction j with
    | zero => exact ⟨fun _ _ ha => by omega, fun _ hq => by omega⟩
    | succ j ih =>
      exact sheetLE_prefix_zero_succ φ n hn lam v heig hblind j (by omega)
        (ih (by omega)) (hxjj j (by omega))
  exact sheetLE_zero_of_prefix_zero_last φ n hn1 v hblind (hpref (n - 1) (by omega))

/-- Over `Rat`, `sheetLE n` has full PBH observability against `triP` for every `n ≥ 2`. -/
theorem sheetLE_pbh_rat_all (n : Nat) (hn : 2 ≤ n) (lam : Rat) (v : Nat → Nat → Rat)
    (heig : ∀ p q, inTri n p q → sheetLE n v p q = lam * v p q)
    (hblind : ∀ k, k < n → triP (1 / 2 : Rat) n v k = 0) :
    ∀ p q, inTri n p q → v p q = 0 := by
  have heig' : ∀ p q, inTri n p q →
      triOp n (liftKernel RatHom.id.toFun (sheetLEKernel n)) v p q = lam * v p q := by
    intro p q hpq
    rw [← heig p q hpq]
    have h := sheetLE_eq_triOp n (by omega) v p q hpq
    rw [h]
    apply triOp_congr
    intro r s _
    rfl
  have hdom : ∀ a b : Rat, a * b = 0 → a = 0 ∨ b = 0 := fun _ _ h => Rat.mul_eq_zero.mp h
  simpa [RatHom.id] using sheetLE_pbh_all RatHom.id n hn lam v hdom heig' hblind

private theorem add_mul_r {α : Type} [Lean.Grind.CommRing α] (a b c : α) :
    (a + b) * c = a * c + b * c := by
  grind

private theorem two_pos {α : Type} [Lean.Grind.CommRing α] (dn S : α) :
    dn * (S - -S) = dn * ((1 + 1) * S) := by
  grind

private theorem zeros3 {α : Type} [Lean.Grind.CommRing α] (a : α) :
    ((0 : α) + 0) + 0 + a = a := by
  grind

private theorem col_diag {α : Type} [Lean.Grind.CommRing α] (Cj Cn tail yjj : α)
    (hC : Cj = yjj + tail) (hD : tail + Cn = 0) : yjj = Cj + Cn := by
  grind

private theorem mass_from_diag {α : Type} [Lean.Grind.CommRing α]
    (Cprev Cq y sumL : α) (hC : Cprev = y + sumL) (hy : y = Cprev + Cq) : sumL = -Cq := by
  grind

private theorem neg_flip {α : Type} [Lean.Grind.CommRing α] (a b : α) (h : a = -b) : b = -a := by
  grind

private theorem corner_pack {α : Type} [Lean.Grind.CommRing α]
    (half w lam d C yL y : α) (hy : y = C) (hL : yL = -C)
    (hcell : half * w * lam * y = d * (yL - y)) :
    w * lam * (half * C) = d * (-((1 + 1) * C)) := by
  grind

private theorem tail_neg_col {α : Type} [Lean.Grind.CommRing α] (C Cn row0 : α)
    (hy : row0 = C + Cn) : C - row0 = -Cn := by
  grind

private theorem sum_tail {α : Type} [Lean.Grind.CommRing α] (len : Nat) (hlen : 1 ≤ len)
    (row : Nat → α) :
    sumToG len row = row 0 + sumToG (len - 1) (fun i => row (i + 1)) := by
  rw [show len = (len - 1) + 1 from by omega, sumToG_shift,
    show (len - 1) + 1 - 1 = len - 1 from by omega]

private theorem cut_diag_swap {α : Type} [Lean.Grind.CommRing α] (C xpp tail : α)
    (h : C = xpp + tail) : tail = C - xpp := by
  grind

private theorem add_comm_α {α : Type} [Lean.Grind.CommRing α] (a b : α) : a + b = b + a := by
  grind

private theorem double_head {α : Type} [Lean.Grind.CommRing α] (a b : α) :
    a + (a + b) = (1 + 1) * a + b := by
  grind

private theorem clear_lit_corner {α : Type} [Lean.Grind.CommRing α]
    (w lam half d C : α) (htwo : (1 + 1) * half = 1)
    (heq : w * lam * (half * C) = d * (-((1 + 1) * C))) :
    (w * lam + (1 + 1) * ((1 + 1) * d)) * C = 0 := by
  grind

private theorem lit_mid_right (k r : Nat) :
    -(((8 * r : Nat) : Rat) * ((2 * k + 1 : Nat) : Rat)) +
      (((2 * r + 1 : Nat) : Rat) * ((8 * (k + 1) : Nat) : Rat)) =
    ((8 * (r + k + 1) : Nat) : Rat) := by
  push_cast
  grind

private theorem lit_top_right (k n : Nat) (hn : 1 ≤ n) :
    -(((8 * (n - 1) : Nat) : Rat) * ((2 * k + 1 : Nat) : Rat)) +
      (((2 * n - 1 : Nat) : Rat) * ((8 * (k + 1) : Nat) : Rat)) =
    ((8 * (n + k) : Nat) : Rat) := by
  rw [cast_mul 8 (n - 1), cast_sub n 1 hn,
    show ((2 * n - 1 : Nat) : Rat) = (2 : Rat) * (n : Rat) - 1 from by
      rw [cast_sub (2 * n) 1 (by omega)]; push_cast; rfl]
  push_cast
  grind

private theorem phi_lit_mid {α : Type} [Lean.Grind.CommRing α] (φ : RatHom α) (k r : Nat) :
    -(φ.toFun ((8 * r : Nat) : Rat) * φ.toFun ((2 * k + 1 : Nat) : Rat)) +
      φ.toFun ((2 * r + 1 : Nat) : Rat) * φ.toFun ((8 * (k + 1) : Nat) : Rat) =
    φ.toFun ((8 * (r + k + 1) : Nat) : Rat) := by
  have h := congrArg φ.toFun (lit_mid_right k r)
  rw [φ.map_add, φ.map_neg, φ.map_mul, φ.map_mul] at h
  exact h

private theorem phi_lit_top {α : Type} [Lean.Grind.CommRing α] (φ : RatHom α)
    (k n : Nat) (hn : 1 ≤ n) :
    -(φ.toFun ((8 * (n - 1) : Nat) : Rat) * φ.toFun ((2 * k + 1 : Nat) : Rat)) +
      φ.toFun ((2 * n - 1 : Nat) : Rat) * φ.toFun ((8 * (k + 1) : Nat) : Rat) =
    φ.toFun ((8 * (n + k) : Nat) : Rat) := by
  have h := congrArg φ.toFun (lit_top_right k n hn)
  rw [φ.map_add, φ.map_neg, φ.map_mul, φ.map_mul] at h
  exact h

private theorem lit_force_next {α : Type} [Lean.Grind.CommRing α] (φ : RatHom α)
    (k r : Nat) (lam Ck Cnext : α)
    (hrel : φ.toFun ((2 * r + 1 : Nat) : Rat) * lam =
      -φ.toFun ((8 * r : Nat) : Rat))
    (hbal : (φ.toFun ((2 * k + 1 : Nat) : Rat) * lam +
        φ.toFun ((8 * k : Nat) : Rat)) * Ck =
      (φ.toFun ((2 * k + 1 : Nat) : Rat) * lam +
        φ.toFun ((8 * (k + 1) : Nat) : Rat)) * Cnext)
    (hk : Ck = 0) : Cnext = 0 := by
  let A := φ.toFun ((2 * r + 1 : Nat) : Rat)
  let B := φ.toFun ((8 * r : Nat) : Rat)
  let W := φ.toFun ((2 * k + 1 : Nat) : Rat)
  let Ek := φ.toFun ((8 * k : Nat) : Rat)
  let En := φ.toFun ((8 * (k + 1) : Nat) : Rat)
  have h0 : (W * lam + En) * Cnext = 0 := by
    rw [hk, mul_zero_r] at hbal
    exact hbal.symm
  have hscaled : A * ((W * lam + En) * Cnext) = 0 := by
    rw [h0, mul_zero_r]
  have hprod : (-(B * W) + A * En) * Cnext = 0 := by
    rw [← rel_sub A B W En lam hrel, ← mul_add_scale A W En lam Cnext, hscaled]
  rw [phi_lit_mid φ k r] at hprod
  exact φ.reg_of_ne_zero _ (by exact_mod_cast (by omega : 8 * (r + k + 1) ≠ 0)) _ hprod

private theorem lit_force_top {α : Type} [Lean.Grind.CommRing α] (φ : RatHom α)
    (k n : Nat) (hn : 1 ≤ n) (lam Ck Cnext : α)
    (hrel : φ.toFun ((2 * n - 1 : Nat) : Rat) * lam =
      -φ.toFun ((8 * (n - 1) : Nat) : Rat))
    (hbal : (φ.toFun ((2 * k + 1 : Nat) : Rat) * lam +
        φ.toFun ((8 * k : Nat) : Rat)) * Ck =
      (φ.toFun ((2 * k + 1 : Nat) : Rat) * lam +
        φ.toFun ((8 * (k + 1) : Nat) : Rat)) * Cnext)
    (hk : Ck = 0) : Cnext = 0 := by
  let A := φ.toFun ((2 * n - 1 : Nat) : Rat)
  let B := φ.toFun ((8 * (n - 1) : Nat) : Rat)
  let W := φ.toFun ((2 * k + 1 : Nat) : Rat)
  let En := φ.toFun ((8 * (k + 1) : Nat) : Rat)
  have h0 : (W * lam + En) * Cnext = 0 := by
    rw [hk, mul_zero_r] at hbal
    exact hbal.symm
  have hscaled : A * ((W * lam + En) * Cnext) = 0 := by
    rw [h0, mul_zero_r]
  have hprod : (-(B * W) + A * En) * Cnext = 0 := by
    rw [← rel_sub A B W En lam hrel, ← mul_add_scale A W En lam Cnext, hscaled]
  rw [phi_lit_top φ k n hn] at hprod
  exact φ.reg_of_ne_zero _ (by exact_mod_cast (by omega : 8 * (n + k) ≠ 0)) _ hprod

private theorem lit_scaled {α : Type} [Lean.Grind.CommRing α] (φ : RatHom α)
    (q : Nat) (w lam half d u C Cn : α)
    (hd : d = φ.toFun ((2 * q : Nat) : Rat))
    (hu : u = φ.toFun ((2 * (q + 1) : Nat) : Rat))
    (htwo : (1 + 1) * half = 1)
    (heq : w * lam * (half * (C - Cn)) =
      d * (-((1 + 1) * C)) + u * ((1 + 1) * Cn)) :
    (w * lam + φ.toFun ((8 * q : Nat) : Rat)) * C =
      (w * lam + φ.toFun ((8 * (q + 1) : Nat) : Rat)) * Cn := by
  have h := clear_row w lam half d u C Cn htwo heq
  rw [hd, hu, eight_scale φ q, eight_scale φ (q + 1)] at h
  exact h

private theorem lit_corner_scaled {α : Type} [Lean.Grind.CommRing α] (φ : RatHom α)
    (q : Nat) (w lam half d C : α)
    (hd : d = φ.toFun ((2 * q : Nat) : Rat))
    (htwo : (1 + 1) * half = 1)
    (heq : w * lam * (half * C) = d * (-((1 + 1) * C))) :
    (w * lam + φ.toFun ((8 * q : Nat) : Rat)) * C = 0 := by
  have h := clear_lit_corner w lam half d C htwo heq
  rw [hd, eight_scale φ q] at h
  exact h

/-- Column sum of one `sheetLIT` eigenvalue. Vertical steps cancel. -/
private theorem lit_mid_packed {α : Type} [Lean.Grind.CommRing α]
    (q n len : Nat) (w u d half lam C Cn : α)
    (row right left : Nat → α)
    (hhalf : half + half = 1) (hlen : 1 ≤ len) (hidx : len = n - q)
    (hC : C = sumToG len row)
    (hCn : Cn = sumToG (len - 1) (fun i => right (i + 1)))
    (hy : row 0 = C + Cn)
    (hsumL : 0 < q → sumToG len left = -C)
    (hd0 : q = 0 → d = 0)
    (upAt dnAt : Nat → α)
    (hupAt : ∀ i, upAt i = row (i + 1))
    (hdnAt : ∀ i, 0 < i → dnAt i = row (i - 1))
    (hcell : ∀ i, i < len →
      (if q + i = q then half else (1 : α)) * w * lam * row i =
        (if q + i + 1 < n then w * (upAt i - row i) else 0) +
        (if q < q + i then w * (dnAt i - row i) else 0) +
        (if q + 1 ≤ q + i then u * (right i - row i) else 0) +
        (if 0 < q then d * (left i - row i) else 0)) :
    w * lam * (half * (C - Cn)) =
      d * (-((1 + 1) * C)) + u * ((1 + 1) * Cn) := by
  let lhs i := (if q + i = q then half else (1 : α)) * w * lam * row i
  let vert i :=
    (if q + i + 1 < n then w * (row (i + 1) - row i) else 0) +
    (if q < q + i then w * (row (i - 1) - row i) else 0)
  let rightT i := if q + 1 ≤ q + i then u * (right i - row i) else 0
  let leftT i := if 0 < q then d * (left i - row i) else 0
  have hsum : sumToG len lhs = sumToG len (fun i => vert i + rightT i + leftT i) := by
    apply sumToG_congr
    intro i hi
    have hcell' := hcell i hi
    by_cases hup : q + i + 1 < n
    · rw [ite_eq_left hup, hupAt i] at hcell'
      by_cases hdn : q < q + i
      · have hi0 : 0 < i := by omega
        rw [ite_eq_left hdn, hdnAt i hi0] at hcell'
        dsimp [lhs, vert, rightT, leftT]
        rw [ite_eq_left hup, ite_eq_left hdn]
        exact hcell'
      · rw [ite_eq_right hdn] at hcell'
        dsimp [lhs, vert, rightT, leftT]
        rw [ite_eq_left hup, ite_eq_right hdn]
        exact hcell'
    · rw [ite_eq_right hup] at hcell'
      by_cases hdn : q < q + i
      · have hi0 : 0 < i := by omega
        rw [ite_eq_left hdn, hdnAt i hi0] at hcell'
        dsimp [lhs, vert, rightT, leftT]
        rw [ite_eq_right hup, ite_eq_left hdn]
        exact hcell'
      · rw [ite_eq_right hdn] at hcell'
        dsimp [lhs, vert, rightT, leftT]
        rw [ite_eq_right hup, ite_eq_right hdn]
        exact hcell'
  have hV : sumToG len vert = 0 := by
    have hpath := path_diff_zero w (len - 1) row
    rw [show (len - 1) + 1 = len from by omega] at hpath
    have hcong : sumToG len (fun i =>
        (if i + 1 ≤ len - 1 then w * (row (i + 1) - row i) else 0) +
        (if 0 < i then w * (row (i - 1) - row i) else 0)) =
        sumToG len vert := by
      apply sumToG_congr
      intro i hi
      by_cases hup : q + i + 1 < n
      · have hi1 : i + 1 ≤ len - 1 := by rw [hidx] at hi ⊢; omega
        by_cases hdn : q < q + i
        · have hi0 : 0 < i := by omega
          dsimp only [vert]
          rw [ite_eq_left hup, ite_eq_left hi1, ite_eq_left hdn, ite_eq_left hi0]
        · have hi0 : ¬ 0 < i := by omega
          dsimp only [vert]
          rw [ite_eq_left hup, ite_eq_left hi1, ite_eq_right hdn, ite_eq_right hi0]
      · have hi1 : ¬ i + 1 ≤ len - 1 := by rw [hidx] at hi ⊢; omega
        by_cases hdn : q < q + i
        · have hi0 : 0 < i := by omega
          dsimp only [vert]
          rw [ite_eq_right hup, ite_eq_right hi1, ite_eq_left hdn, ite_eq_left hi0]
        · have hi0 : ¬ 0 < i := by omega
          dsimp only [vert]
          rw [ite_eq_right hup, ite_eq_right hi1, ite_eq_right hdn, ite_eq_right hi0]
    rw [hcong] at hpath
    exact hpath
  have hR : sumToG len rightT = u * ((1 + 1) * Cn) := by
    have hsplit := sum_tail len hlen rightT
    have h0 : rightT 0 = 0 := by
      simp only [rightT]
      rw [ite_eq_right (show ¬ q + 1 ≤ q + 0 from by omega)]
    rw [hsplit, h0, zero_add_left]
    have hbody : sumToG (len - 1) (fun i => rightT (i + 1)) =
        u * (sumToG (len - 1) (fun i => right (i + 1)) -
          sumToG (len - 1) (fun i => row (i + 1))) := by
      have h1 : sumToG (len - 1) (fun i => rightT (i + 1)) =
          sumToG (len - 1) (fun i => u * (right (i + 1) - row (i + 1))) := by
        apply sumToG_congr
        intro i _
        simp only [rightT]
        rw [ite_eq_left (show q + 1 ≤ q + (i + 1) from by omega)]
      rw [h1, sumToG_mul_left, sumToG_sub]
    rw [hbody, ← hCn]
    have htail : sumToG (len - 1) (fun i => row (i + 1)) = C - row 0 := by
      have hC' := hC
      rw [sum_tail len hlen row] at hC'
      exact cut_diag_swap C (row 0) _ hC'
    rw [htail, tail_neg_col C Cn (row 0) hy, two_pos]
  have hL : sumToG len leftT = d * (-((1 + 1) * C)) := by
    by_cases hq : q = 0
    · have hd := hd0 hq
      have hzero : sumToG len leftT = 0 := by
        apply sumToG_zero
        intro i _
        simp only [leftT]
        rw [ite_eq_right (show ¬ 0 < q from by rw [hq]; omega)]
      rw [hzero, hd, mul_zero_left]
    · have hq0 : 0 < q := by omega
      have hsumL' := hsumL hq0
      have h1 : sumToG len leftT = d * (sumToG len left - sumToG len row) := by
        have hc : sumToG len leftT = sumToG len (fun i => d * (left i - row i)) := by
          apply sumToG_congr
          intro i _
          simp only [leftT]
          rw [ite_eq_left hq0]
        rw [hc, sumToG_mul_left, sumToG_sub]
      rw [h1, hsumL', ← hC, two_neg]
  have hLHS : sumToG len lhs = w * lam * (half * (C - Cn)) := by
    rw [sum_tail len hlen lhs]
    have h0 : lhs 0 = half * w * lam * row 0 := by
      simp only [lhs]
      rw [ite_eq_left (show q + 0 = q from by omega)]
    have hbody : sumToG (len - 1) (fun i => lhs (i + 1)) =
        w * lam * sumToG (len - 1) (fun i => row (i + 1)) := by
      have h1 : sumToG (len - 1) (fun i => lhs (i + 1)) =
          sumToG (len - 1) (fun i => w * lam * row (i + 1)) := by
        apply sumToG_congr
        intro i _
        simp only [lhs]
        rw [ite_eq_right (show ¬ q + (i + 1) = q from by omega), mul_one_left]
      rw [h1, sumToG_mul_left]
    rw [h0, hbody]
    have htail : sumToG (len - 1) (fun i => row (i + 1)) = C - row 0 := by
      have hC' := hC
      rw [sum_tail len hlen row] at hC'
      exact cut_diag_swap C (row 0) _ hC'
    rw [htail, add_comm_α, lin_last w lam half (C - row 0) (row 0),
      pack_half half C Cn (row 0) hhalf (hy.trans (add_comm_α _ _))]
  have hgroup : sumToG len (fun i => vert i + rightT i + leftT i) =
      sumToG len vert + sumToG len rightT + sumToG len leftT := by
    have h1 : sumToG len (fun i => vert i + rightT i + leftT i) =
        sumToG len (fun i => vert i + rightT i) + sumToG len leftT := by
      rw [← sumToG_add]
    have h2 : sumToG len (fun i => vert i + rightT i) =
        sumToG len vert + sumToG len rightT := by
      rw [← sumToG_add]
    rw [h1, h2]
  rw [hsum, hgroup, hV, hR, hL, zero_add_left] at hLHS
  exact hLHS.symm.trans (add_comm_α _ _)

/-- `triP` at bin 0 is a nonzero multiple of column 0. -/
private theorem lit_bin0_sum {α : Type} [Lean.Grind.CommRing α] (φ : RatHom α)
    (n : Nat) (hn : 1 ≤ n) (v y : Nat → Nat → α)
    (hy : ∀ a b, y a b = v a b * φ.toFun (1 / volIT n a b)) :
    sumTri n (fun p q =>
        ((if p = 0 then (1 : α) else 0) + (if q = 0 then (1 : α) else 0)) * v p q) =
      φ.toFun (coneR n 0) * sumToG n (fun p => y p 0) := by
  have hsplit : sumTri n (fun p q =>
        ((if p = 0 then (1 : α) else 0) + (if q = 0 then 1 else 0)) * v p q) =
      sumTri n (fun p q => (if p = 0 then (1 : α) else 0) * v p q) +
      sumTri n (fun p q => (if q = 0 then (1 : α) else 0) * v p q) := by
    rw [← sumTri_add]
    apply sumTri_congr
    intro p q _
    exact add_mul_r _ _ _
  have hP : sumTri n (fun p q => (if p = 0 then (1 : α) else 0) * v p q) = v 0 0 := by
    have hcong : sumTri n (fun p q => (if p = 0 then (1 : α) else 0) * v p q) =
        sumTri n (fun p q => if p = 0 ∧ q = 0 then v p q else 0) := by
      apply sumTri_congr
      intro p q hpq
      by_cases hp : p = 0
      · have hq : q = 0 := by have := hpq.1; omega
        subst hp hq
        rw [ite_eq_left rfl, ite_eq_left (⟨rfl, rfl⟩ : 0 = 0 ∧ 0 = 0), mul_one_left]
      · rw [ite_eq_right hp, ite_eq_right (show ¬ (p = 0 ∧ q = 0) from fun h => hp h.1),
          mul_zero_left]
    rw [hcong]
    have hsing := sumTri_single n 0 0 (fun p q => if p = 0 ∧ q = 0 then v p q else 0)
      (by omega) (by omega) (fun a b _ hne => by rw [ite_eq_right hne])
    rw [hsing, ite_eq_left (⟨rfl, rfl⟩ : 0 = 0 ∧ 0 = 0)]
  have hQ : sumTri n (fun p q => (if q = 0 then (1 : α) else 0) * v p q) =
      sumToG n (fun p => v p 0) := by
    unfold sumTri
    apply sumToG_congr
    intro p hp
    change sumToG (p + 1) (fun q => (if q = 0 then (1 : α) else 0) * v p q) = v p 0
    rw [sumToG_single (p + 1) 0 _ (by omega) (fun q _ hne => by
      rw [ite_eq_right hne, mul_zero_left])]
    rw [ite_eq_left rfl, mul_one_left]
  rw [hsplit, hP, hQ, sum_tail n hn (fun p => v p 0), double_head]
  have htailY := sum_tail n hn (fun p => y p 0)
  have hv0 : (1 + 1) * v 0 0 = φ.toFun (coneR n 0) * y 0 0 := by
    have hv := density_inv φ (volIT n 0 0) (pos_ne_zero (volIT_pos n 0 0 hn)) (v 0 0)
    rw [← hy, show volIT n 0 0 = coneR n 0 / 2 from by
      unfold volIT; rw [ite_eq_left rfl]] at hv
    rw [hv, mul_assoc_3, two_half_vol]
  have hvpos : sumToG (n - 1) (fun i => v (i + 1) 0) =
      φ.toFun (coneR n 0) * sumToG (n - 1) (fun i => y (i + 1) 0) := by
    have h1 : sumToG (n - 1) (fun i => v (i + 1) 0) =
        sumToG (n - 1) (fun i => φ.toFun (coneR n 0) * y (i + 1) 0) := by
      apply sumToG_congr
      intro i _
      have hv := density_inv φ (volIT n (i + 1) 0) (pos_ne_zero (volIT_pos n (i + 1) 0 hn))
        (v (i + 1) 0)
      rw [← hy, show volIT n (i + 1) 0 = coneR n 0 from by
        unfold volIT
        rw [ite_eq_right (show ¬ i + 1 = 0 from by omega)]] at hv
      exact hv
    rw [h1, sumToG_mul_left]
  rw [hvpos, hv0, add_mul]
  have hjoin : y 0 0 + sumToG (n - 1) (fun i => y (i + 1) 0) = sumToG n (fun p => y p 0) := by
    rw [← htailY]
  rw [hjoin]

theorem sheetLIT_pbh_all {α : Type} [Lean.Grind.CommRing α] (φ : RatHom α)
    (n : Nat) (hn : 2 ≤ n) (lam : α) (v : Nat → Nat → α)
    (hdom : ∀ a b : α, a * b = 0 → a = 0 ∨ b = 0)
    (heig : ∀ p q, inTri n p q →
      triOp n (liftKernel φ.toFun (sheetLITKernel n)) v p q = lam * v p q)
    (hblind : ∀ k, k < n → triP (φ.toFun (1 / 2 : Rat)) n v k = 0) :
    ∀ p q, inTri n p q → v p q = 0 := by
  by_cases h01 : (0 : α) = 1
  · intro p q _
    exact eq_zero_of_zero_eq_one h01 (v p q)
  let y := fun a b => v a b * φ.toFun (1 / volIT n a b)
  let C := fun q => sumRangeG q (n - q) (fun p => y p q)
  have hn1 : 1 ≤ n := by omega
  have hhalf : φ.toFun (1 / 2 : Rat) + φ.toFun (1 / 2 : Rat) = 1 := half_sum φ
  have htwo : (1 + 1) * φ.toFun (1 / 2 : Rat) = 1 := two_half φ
  have hdef (j : Nat) (hj : j + 1 < n) :
      sumRangeG (j + 1) (n - (j + 1)) (fun p => y p j + y p (j + 1)) = 0 := by
    simpa using sheetLIT_blind_defect_density_zero φ n hn lam v heig hblind j hj
  have hsplit (j : Nat) (hj : j < n) :
      C j = y j j + sumRangeG (j + 1) (n - (j + 1)) (fun p => y p j) := by
    show sumToG (n - j) (fun i => y (j + i) j) =
      y j j + sumToG (n - (j + 1)) (fun i => y ((j + 1) + i) j)
    have hlen : n - j = (n - (j + 1)) + 1 := by omega
    rw [hlen, sumToG_shift]
    apply congrArg (fun z => y j j + z)
    apply sumToG_congr
    intro i _
    rw [show j + (i + 1) = (j + 1) + i from by omega]
  have hdiag (j : Nat) (hj : j + 1 < n) : y j j = C j + C (j + 1) := by
    refine col_diag (C j) (C (j + 1))
      (sumRangeG (j + 1) (n - (j + 1)) (fun p => y p j)) (y j j) (hsplit j (by omega)) ?_
    have hd := hdef j hj
    have htail : sumRangeG (j + 1) (n - (j + 1)) (fun p => y p j) + C (j + 1) =
        sumRangeG (j + 1) (n - (j + 1)) (fun p => y p j + y p (j + 1)) := by
      unfold sumRangeG C
      show sumToG (n - (j + 1)) (fun i => y ((j + 1) + i) j) +
          sumToG (n - (j + 1)) (fun i => y ((j + 1) + i) (j + 1)) =
        sumToG (n - (j + 1)) (fun i => y ((j + 1) + i) j + y ((j + 1) + i) (j + 1))
      rw [← sumToG_add]
    rw [htail, hd]
  have hC0 : C 0 = 0 := by
    have hb := hblind 0 (by omega)
    unfold triP at hb
    rw [ite_eq_left (by omega : 0 < n),
      lit_bin0_sum φ n hn1 v y (fun _ _ => rfl)] at hb
    have hb' : φ.toFun (1 / 2 : Rat) * (φ.toFun (coneR n 0) * C 0) = 0 := by
      simpa [C, sumRangeG] using hb
    exact half_phi_cancel φ (coneR n 0) (coneR_ne n 0 hn1) _ hb'
  have hlast : (φ.toFun ((2 * (n - 1) + 1 : Nat) : Rat) * lam +
      φ.toFun ((8 * (n - 1) : Nat) : Rat)) * C (n - 1) = 0 := by
    have hyN : y (n - 1) (n - 1) = C (n - 1) := by
      show y (n - 1) (n - 1) = sumToG (n - (n - 1)) (fun i => y ((n - 1) + i) (n - 1))
      rw [show n - (n - 1) = 1 from by omega, sumToG_succ, sumToG, zero_add_left,
        show (n - 1) + 0 = n - 1 from by omega]
    have hleft : y (n - 1) (n - 2) = -C (n - 1) := by
      have hd := hdef (n - 2) (by omega)
      have hsum : sumRangeG (n - 1) (n - (n - 1)) (fun p => y p (n - 2) + y p (n - 1)) =
          y (n - 1) (n - 2) + y (n - 1) (n - 1) := by
        unfold sumRangeG
        rw [show n - (n - 1) = 1 from by omega, sumToG_succ, sumToG, zero_add_left,
          show (n - 1) + 0 = n - 1 from by omega]
      rw [show n - 2 + 1 = n - 1 from by omega, hsum] at hd
      have h := neg_flip _ _ (tail_neg _ _ hd)
      rw [hyN] at h
      exact h
    let w := φ.toFun ((2 * (n - 1) + 1 : Nat) : Rat)
    let d := φ.toFun ((2 * (n - 1) : Nat) : Rat)
    let half := φ.toFun (1 / 2 : Rat)
    have hcell : half * w * lam * y (n - 1) (n - 1) =
        d * (y (n - 1) (n - 2) - y (n - 1) (n - 1)) := by
      have he := sheetLIT_eigen_density_eq φ n hn1 lam v heig (n - 1) (n - 1)
        ⟨by omega, by omega⟩
      dsimp only at he
      rw [ite_eq_left rfl,
        ite_eq_right (show ¬ (n - 1) + 1 < n from by omega),
        ite_eq_right (show ¬ n - 1 < n - 1 from by omega),
        ite_eq_right (show ¬ (n - 1) + 1 ≤ n - 1 from by omega),
        ite_eq_left (show 0 < n - 1 from by omega), zeros3,
        show (n - 1) - 1 = n - 2 from by omega] at he
      simpa [w, d, half, y] using he
    have heq := corner_pack half w lam d (C (n - 1))
      (y (n - 1) (n - 2)) (y (n - 1) (n - 1)) hyN hleft hcell
    simpa [w, d, half] using
      lit_corner_scaled φ (n - 1) w lam half d (C (n - 1)) rfl htwo heq
  have hrec (q : Nat) (hq : q + 1 < n) :
      (φ.toFun ((2 * q + 1 : Nat) : Rat) * lam + φ.toFun ((8 * q : Nat) : Rat)) * C q =
        (φ.toFun ((2 * q + 1 : Nat) : Rat) * lam + φ.toFun ((8 * (q + 1) : Nat) : Rat)) *
          C (q + 1) := by
    let len := n - q
    let w := φ.toFun ((2 * q + 1 : Nat) : Rat)
    let u := φ.toFun ((2 * (q + 1) : Nat) : Rat)
    let d := φ.toFun ((2 * q : Nat) : Rat)
    let half := φ.toFun (1 / 2 : Rat)
    let row := fun i => y (q + i) q
    let right := fun i => y (q + i) (q + 1)
    let left := fun i => y (q + i) (q - 1)
    have hlen : 1 ≤ len := by dsimp [len]; omega
    have hC : C q = sumToG len row := by
      simp only [C, sumRangeG, len, row]
    have hCn : C (q + 1) = sumToG (len - 1) (fun i => right (i + 1)) := by
      show sumToG (n - (q + 1)) (fun i => y ((q + 1) + i) (q + 1)) =
        sumToG (len - 1) (fun i => y (q + (i + 1)) (q + 1))
      rw [show n - (q + 1) = len - 1 from by dsimp [len]; omega]
      apply sumToG_congr
      intro i _
      rw [show (q + 1) + i = q + (i + 1) from by omega]
    have hy0 : row 0 = C q + C (q + 1) := by
      simpa [row] using hdiag q hq
    have hsumL : 0 < q → sumToG len left = -C q := by
      intro hq0
      have hprev := hdiag (q - 1) (by omega)
      have htail : C (q - 1) = y (q - 1) (q - 1) + sumToG len left := by
        have hs := hsplit (q - 1) (by omega)
        rw [show (q - 1) + 1 = q from by omega] at hs
        have hlen' : n - q = n - ((q - 1) + 1) := by omega
        simpa [C, sumRangeG, left, hlen',
          show n - ((q - 1) + 1) = len from by dsimp [len]; omega] using hs
      exact mass_from_diag _ _ _ _ htail
        (by simpa [show (q - 1) + 1 = q from by omega] using hprev)
    have hd0 : q = 0 → d = 0 := by
      intro hq0
      subst hq0
      simp only [d]
      rw [show ((2 * 0 : Nat) : Rat) = 0 by push_cast; rfl, φ.map_zero]
    let upAt := fun i => y ((q + i) + 1) q
    let dnAt := fun i => y ((q + i) - 1) q
    have hupAt : ∀ i, upAt i = row (i + 1) := by
      intro i
      dsimp [upAt, row]
      rw [show (q + i) + 1 = q + (i + 1) from by omega]
    have hdnAt : ∀ i, 0 < i → dnAt i = row (i - 1) := by
      intro i hi
      dsimp [dnAt, row]
      rw [show (q + i) - 1 = q + (i - 1) from by omega]
    have hcell : ∀ i, i < len →
        (if q + i = q then half else (1 : α)) * w * lam * row i =
          (if q + i + 1 < n then w * (upAt i - row i) else 0) +
          (if q < q + i then w * (dnAt i - row i) else 0) +
          (if q + 1 ≤ q + i then u * (right i - row i) else 0) +
          (if 0 < q then d * (left i - row i) else 0) := by
      intro i hi
      have he := sheetLIT_eigen_density_eq φ n hn1 lam v heig (q + i) q
        ⟨by dsimp [len] at hi; omega, by dsimp [len] at hi; omega⟩
      dsimp only at he
      exact he
    have heq := lit_mid_packed q n len w u d half lam (C q) (C (q + 1))
      row right left hhalf hlen rfl hC hCn hy0 hsumL hd0 upAt dnAt hupAt hdnAt hcell
    simpa [w, u, d, half] using
      lit_scaled φ q w lam half d u (C q) (C (q + 1)) rfl rfl htwo heq
  have hCdown : ∀ t, t < n → C (n - 1 - t) = 0 := by
    intro t ht
    induction t with
    | zero =>
      exact Classical.byContradiction fun hne => by
        rcases hdom _ _ hlast with hcoeff | hzero
        · have hrel : φ.toFun ((2 * n - 1 : Nat) : Rat) * lam =
              -φ.toFun ((8 * (n - 1) : Nat) : Rat) := by
            have hnat : 2 * (n - 1) + 1 = 2 * n - 1 := by omega
            simpa [hnat] using sum_to_neg _ _ hcoeff
          have hpos : ∀ s, s ≤ n - 1 → C (n - 1 - s) ≠ 0 := by
            intro s hs
            induction s with
            | zero => simpa using hne
            | succ s ihS =>
              have hnext := ihS (by omega)
              intro hk
              have hbal := hrec (n - 1 - (s + 1)) (by omega)
              exact hnext (lit_force_top φ (n - 1 - (s + 1)) n hn1 lam _ _
                hrel (by simpa [show (n - 1 - (s + 1)) + 1 = n - 1 - s from by omega] using hbal)
                (by simpa [show (n - 1 - (s + 1)) + 1 = n - 1 - s from by omega] using hk))
          have hne0 := hpos (n - 1) (by omega)
          rw [show n - 1 - (n - 1) = 0 from by omega] at hne0
          exact hne0 hC0
        · exact hne hzero
    | succ t ih =>
      have hnext := ih (by omega)
      by_cases h0 : n - 1 - (t + 1) = 0
      · rw [h0]; exact hC0
      · have hmul : (φ.toFun ((2 * (n - 1 - (t + 1)) + 1 : Nat) : Rat) * lam +
            φ.toFun ((8 * (n - 1 - (t + 1)) : Nat) : Rat)) * C (n - 1 - (t + 1)) = 0 := by
          have h := hrec (n - 1 - (t + 1)) (by omega)
          rw [show (n - 1 - (t + 1)) + 1 = n - 1 - t from by omega, hnext, mul_zero_r] at h
          exact h
        exact Classical.byContradiction fun hne => by
          rcases hdom _ _ hmul with hcoeff | hzero
          · have hrel := sum_to_neg _ _ hcoeff
            let q := n - 1 - (t + 1)
            have hpos : ∀ s, s ≤ q → C (q - s) ≠ 0 := by
              intro s hs
              induction s with
              | zero => simpa [q] using hne
              | succ s ihS =>
                have hnextN := ihS (by omega)
                intro hk
                have hbal := hrec (q - (s + 1)) (by omega)
                exact hnextN (lit_force_next φ (q - (s + 1)) q lam _ _ hrel
                  (by simpa [q, show (q - (s + 1)) + 1 = q - s from by omega] using hbal)
                  (by simpa [q, show (q - (s + 1)) + 1 = q - s from by omega] using hk))
            have hne0 := hpos q (by dsimp [q]; omega)
            rw [show q - q = 0 from by omega] at hne0
            exact hne0 hC0
          · exact hne hzero
  have hC : ∀ q, q < n → C q = 0 := by
    intro q hq
    simpa [show n - 1 - (n - 1 - q) = q from by omega] using hCdown (n - 1 - q) (by omega)
  have hyy : ∀ q, q < n → y q q = 0 := by
    intro q hq
    by_cases htop : q = n - 1
    · subst htop
      have hyN : y (n - 1) (n - 1) = C (n - 1) := by
        show y (n - 1) (n - 1) = sumToG (n - (n - 1)) (fun i => y ((n - 1) + i) (n - 1))
        rw [show n - (n - 1) = 1 from by omega, sumToG_succ, sumToG, zero_add_left,
          show (n - 1) + 0 = n - 1 from by omega]
      rw [hyN, hC (n - 1) (by omega)]
    · have h := hdiag q (by omega)
      rw [hC q hq, hC (q + 1) (by omega), zero_add_left] at h
      exact h
  have hsuf : ∀ t, t ≤ n - 1 → SuffixZero n y (n - t) := by
    intro t ht
    induction t with
    | zero =>
      exact ⟨fun a b hb _ han => by omega, fun p hp hpn _ => by omega⟩
    | succ t ih =>
      have hprev := ih (by omega)
      have hs := sheetLIT_suffix_zero_pred φ n hn1 lam v heig (n - (t + 1) - 1) (by omega)
        (by simpa [show n - (t + 1) - 1 + 2 = n - t from by omega] using hprev)
        (by simpa [show n - (t + 1) - 1 + 1 = n - (t + 1) from by omega] using
          hyy (n - (t + 1)) (by omega))
      simpa [show n - (t + 1) - 1 + 1 = n - (t + 1) from by omega] using hs
  exact sheetLIT_zero_of_suffix_zero_one φ n hn1 v hblind
    (by simpa [show n - (n - 1) = 1 from by omega] using hsuf (n - 1) (by omega))

/-- Over `Rat`, `sheetLIT n` has full PBH observability against `triP` for every `n ≥ 2`. -/
theorem sheetLIT_pbh_rat_all (n : Nat) (hn : 2 ≤ n) (lam : Rat) (v : Nat → Nat → Rat)
    (heig : ∀ p q, inTri n p q → sheetLIT n v p q = lam * v p q)
    (hblind : ∀ k, k < n → triP (1 / 2 : Rat) n v k = 0) :
    ∀ p q, inTri n p q → v p q = 0 := by
  have heig' : ∀ p q, inTri n p q →
      triOp n (liftKernel RatHom.id.toFun (sheetLITKernel n)) v p q = lam * v p q := by
    intro p q hpq
    rw [← heig p q hpq]
    have h := sheetLIT_eq_triOp n (by omega) v p q hpq
    rw [h]
    apply triOp_congr
    intro r s _
    rfl
  have hdom : ∀ a b : Rat, a * b = 0 → a = 0 ∨ b = 0 := fun _ _ h => Rat.mul_eq_zero.mp h
  simpa [RatHom.id] using sheetLIT_pbh_all RatHom.id n hn lam v hdom heig' hblind

end Obelisk.Readings.ConePBHClosure
