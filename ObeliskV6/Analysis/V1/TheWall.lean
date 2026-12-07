import Mathlib
import ObeliskV6.Analysis.V1.RectangleSplit
import ObeliskV6.Analysis.V1.LandingKernel
import ObeliskV6.Analysis.V1.ConeFolds
import ObeliskV6.Analysis.V1.WaveOnLattice

/-! **Carried into v6** from obelisk v1 (GitHub `obelisk-theory`), `theory/proofs/lean/Obelisk/TheWall.lean` at main `3a067ad6` (contained in obelisk-theory main `6eb1683`); Lean 4.34. Namespace `Obelisk` is renamed `ObeliskV1`; imports point here. Proofs unchanged except local fixes for Lean 4.36 and the Physlib Mathlib. Quotations of the owner inside comments are replaced by a marker; the words stay in the source repository. v1 has its own geometry; nothing here is stated on the primitives of `Obelisk/Primitives.lean`. Record labels (W-, TC-, R-, S-) are v1's. -/


/-!
# The 45° wall: where the two arms are tied, and the fold (ADDED candidate encoding, adopts nothing)

Agent-written (Claude Code subagent alpha-trion for the session e13cf057, 2026-11-12),
**tracker #188**. Brief and results: `records/runs/20261112-the-wall/brief.md`,
`records/runs/20261112-the-wall/RESULTS.md`. Outside the build root (not imported by
`Obelisk.lean`): build with `lake build ObeliskV1.TheWall`; axioms in `check/TheWallAxioms.lean`.
No existing module is changed.

**ADDED candidate encoding, adopts nothing.** Every definition below is an agent's encoding of the
brief's statements. The flow laws and the half-cell convention are encodings: nothing here chooses
a law of motion for the theory. Whether arrivals add is an open item of the theory's owner and is
not decided here; statement 6 is a consequence under stated hypotheses only. Nothing here is read
as, or measures, activation. No meaning is proposed for the 45° angle, for A, or for any held
item. The short-time sheet formula and the bulk equation are not stated. No definition is
motivated by Canonicle or any other application.

*Note 2026-11-13 (agent-written; head session `b7231f99`, tracker #211; docstring only, no statement
or proof changed):* the theory's owner has since answered that the surface adds up what arrives by
the two arms (W-097, TC-040). Statement 6 is still a consequence under its stated hypotheses and
does not derive that answer.

Coordinates. A place `z : ConeSwitch.Place n` has down cell `d = z.1.1` and across cell
`a = z.1.2`, with `a ≤ d < n` (C-057). The hand-off brief's `(ac, dn)` is `(a + 1, d + 1)`, its
`N` is `n`. A surface place has `a = d` (`LandingKernel.dg`). Links are those of `LandingKernel`:
a down link `(d, a) → (d + 1, a)` (`DownLink`; the hand-off's "across-link" `dn → dn + 1`) and an
across link `(d, a) → (d, a + 1)` (`AcLink`; the hand-off's "down-link" `ac → ac + 1`). The law is
the records' `DriftDiffusion.netFlow` / `flowStep` with the rates `wallRate pD qD pA qA`: forward
rate `pD d` on the down link from down cell `d` to `d + 1` and back rate `qD d`; forward rate
`pA a` on the across link from across cell `a` to `a + 1` and back rate `qA a`. Each rate depends
only on the index that moves along its link. In the hand-off's notation `pD d = kA(d + 1)`,
`qD d = 1/kA(d + 1)`, `pA a = kB(a + 1)`, `qA a = 1/kB(a + 1)`; the theorems below hold for any
real rates unless a hypothesis says otherwise. `wallRate` is `RectangleSplit.coneRate` of
neighbour rates: the full rectangle's rates restricted to the cone's region, every place a whole
cell. A unit square is `LandingKernel.sq w` with corners `(a+1, b+1)`, `(a+2, b+1)`, `(a+2, b)`,
`(a+1, b)` for `w = (a, b)`; its surface corner exists exactly when `b = a` (a "wall square").

Sections and statements (the brief's numbering).
1. Rates and local sums: what arrives at a place and what leaves it (`sum_in`, `sum_out`).
2. Statement 3, what the wall writes at first order: for a product `f(d)·g(a)` the rate of change
   of the logarithm `ℓ` is `α(d) + β(a)` below the surface row (`ell_off`), and short by `Q/u` at
   a surface place (`ell_surf`); the unit-square difference of `ℓ` is zero at every square off the
   surface row (`sqDiff_ell_deep`) and `−Q/u` at a wall square (`sqDiff_ell_wall`); the same as a
   derivative at step size zero (`hasDerivAt_logSq`). The full rectangle has `ℓ = α + β`
   everywhere (`netFlow_rect_prod`).
3. Statement 4, reciprocity for `(d + 1)(n − a)`, no field (`recip_wall`, `recip_deep`,
   `recip_product`).
4. Statement 1, the readings hear only the surface row (`dn_rate`, `ac_rate`).
5. Statement 2, the valve (`valve`, `netFlow_sq_mem`, `flowStep_sq_mem`).
6. Statement 5, the fold, with surface places as half cells and one profile used twice
   (`fold_netFlow`, `fold_flowStep`, `fold_flowRun`, `fold_injective`, `fold_surj_symm`,
   `fold_run_iff`).
7. Statement 6, the added arrivals follow a one-line law (`addArr_flowStep`, `addArr_flowRun`), and
   the two counterexamples (`wholeCells_not_law`, `twoProfiles_not_law`).
8. Statement 7, the continuum: the change of variables (`mixed_eq_quarter_s_sub_d`) and the
   products the wall leaves alone (`wall_split`).
-/

namespace ObeliskV1.TheWall
open Finset ObeliskV1.ConeSwitch ObeliskV1.LandingKernel ObeliskV1.DriftDiffusion ObeliskV1.RectangleSplit

noncomputable section
variable {n : ℕ}

/-- ADDED candidate encoding, adopts nothing. Neighbour rates on a line of cells: from cell `i` to
`i + 1` at `p i`, from `i + 1` back to `i` at `q i`, nothing else. -/
def nbRate (p q : ℕ → ℝ) : Fin n → Fin n → ℝ := fun i i' =>
  (if (i' : ℕ) = i + 1 then p i else 0) + (if (i : ℕ) = i' + 1 then q i' else 0)

/-- ADDED candidate encoding, adopts nothing. The law on the cone's region with every place a whole
cell: the rectangle's neighbour rates restricted to the triangle (`RectangleSplit.coneRate`). -/
def wallRate (pD qD pA qA : ℕ → ℝ) : ConeSwitch.Place n → ConeSwitch.Place n → ℝ :=
  coneRate (nbRate pD qD) (nbRate pA qA)

/-- A tool only. A pattern on the places read at a pair of natural numbers `(d, a)`: its value at
the place `(d, a)` when `a ≤ d < n`, and zero otherwise. -/
def zext (e : ConeSwitch.Place n → ℝ) (d a : ℕ) : ℝ :=
  if h : d < n ∧ a ≤ d then e ⟨(⟨d, h.1⟩, ⟨a, lt_of_le_of_lt h.2 h.1⟩), Fin.mk_le_mk.2 h.2⟩
  else 0

theorem zext_place (e : ConeSwitch.Place n → ℝ) (x : ConeSwitch.Place n) :
    zext e x.1.1 x.1.2 = e x := by
  obtain ⟨⟨d, a⟩, h⟩ := x
  have h' : (d : ℕ) < n ∧ (a : ℕ) ≤ d := ⟨d.isLt, h⟩
  simp only [zext, dite_eq_left h']

theorem zext_of_not (e : ConeSwitch.Place n → ℝ) {d a : ℕ} (h : ¬ (d < n ∧ a ≤ d)) :
    zext e d a = 0 := dite_eq_right h

theorem zext_mul (c : ℝ) (e : ConeSwitch.Place n → ℝ) (d a : ℕ) :
    zext (fun y => c * e y) d a = c * zext e d a := by
  unfold zext; split_ifs <;> simp

theorem sum_at (g : ConeSwitch.Place n → ℝ) (d a : ℕ) :
    ∑ y : ConeSwitch.Place n, (if (y.1.1 : ℕ) = d ∧ (y.1.2 : ℕ) = a then g y else 0) = zext g d a := by
  by_cases h : d < n ∧ a ≤ d
  · rw [zext, dite_eq_left h]
    rw [Finset.sum_eq_single ⟨(⟨d, h.1⟩, ⟨a, lt_of_le_of_lt h.2 h.1⟩), Fin.mk_le_mk.2 h.2⟩]
    · simp
    · intro y _ hy
      rw [ite_eq_right]
      rintro ⟨h1, h2⟩
      apply hy
      obtain ⟨⟨yd, ya⟩, hy'⟩ := y
      simp only at h1 h2
      subst h1 h2
      rfl
    · simp
  · rw [zext_of_not g h]
    apply Finset.sum_eq_zero
    intro y _
    rw [ite_eq_right]
    rintro ⟨h1, h2⟩
    apply h
    subst h1 h2
    exact ⟨y.1.1.isLt, y.2⟩

/-- A tool only. A number kept when a condition holds and zero otherwise. -/
def gd (P : Prop) [Decidable P] (c : ℝ) : ℝ := if P then c else 0


theorem piece_dn (f : ℕ → ℝ) (yd ya xd xa : ℕ) :
    (if ya = xa then (if xd = yd + 1 then f yd else 0) else 0)
      = if yd = xd - 1 ∧ ya = xa then gd (0 < xd) (f (xd - 1)) else 0 := by
  unfold gd
  by_cases h1 : ya = xa <;> by_cases h2 : xd = yd + 1
  · subst h2; simp [h1]
  · simp only [h1, h2, ite_true, ite_false]
    split_ifs <;> first | rfl | omega
  · simp [h1]
  · simp [h1]

theorem piece_up (c : ℝ) (yd ya xd xa : ℕ) :
    (if ya = xa then (if yd = xd + 1 then c else 0) else 0)
      = if yd = xd + 1 ∧ ya = xa then c else 0 := by
  by_cases h1 : ya = xa <;> simp [h1]

theorem wallRate_in (pD qD pA qA : ℕ → ℝ) (x y : ConeSwitch.Place n) :
    wallRate pD qD pA qA y x =
      (if (y.1.1 : ℕ) = x.1.1 - 1 ∧ (y.1.2 : ℕ) = x.1.2 then gd (0 < (x.1.1 : ℕ)) (pD (x.1.1 - 1)) else 0)
      + (if (y.1.1 : ℕ) = x.1.1 + 1 ∧ (y.1.2 : ℕ) = x.1.2 then qD x.1.1 else 0)
      + ((if (y.1.2 : ℕ) = x.1.2 - 1 ∧ (y.1.1 : ℕ) = x.1.1 then gd (0 < (x.1.2 : ℕ)) (pA (x.1.2 - 1)) else 0)
      + (if (y.1.2 : ℕ) = x.1.2 + 1 ∧ (y.1.1 : ℕ) = x.1.1 then qA x.1.2 else 0)) := by
  simp only [wallRate, coneRate, rectRate, nbRate, Fin.ext_iff]
  rw [← piece_dn, ← piece_up, ← piece_dn, ← piece_up]
  split_ifs <;> simp


theorem piece_dn' (f : ℕ → ℝ) (yd ya xd xa : ℕ) :
    (if xa = ya then (if xd = yd + 1 then f yd else 0) else 0)
      = if yd = xd - 1 ∧ ya = xa then gd (0 < xd) (f (xd - 1)) else 0 := by
  rw [← piece_dn]; by_cases h : xa = ya
  · subst h; rfl
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

theorem piece_up' (c : ℝ) (yd ya xd xa : ℕ) :
    (if xa = ya then (if yd = xd + 1 then c else 0) else 0)
      = if yd = xd + 1 ∧ ya = xa then c else 0 := by
  rw [← piece_up]; by_cases h : xa = ya
  · subst h; rfl
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

theorem wallRate_out (pD qD pA qA : ℕ → ℝ) (x y : ConeSwitch.Place n) :
    wallRate pD qD pA qA x y =
      (if (y.1.1 : ℕ) = x.1.1 + 1 ∧ (y.1.2 : ℕ) = x.1.2 then pD x.1.1 else 0)
      + (if (y.1.1 : ℕ) = x.1.1 - 1 ∧ (y.1.2 : ℕ) = x.1.2 then gd (0 < (x.1.1 : ℕ)) (qD (x.1.1 - 1)) else 0)
      + ((if (y.1.2 : ℕ) = x.1.2 + 1 ∧ (y.1.1 : ℕ) = x.1.1 then pA x.1.2 else 0)
      + (if (y.1.2 : ℕ) = x.1.2 - 1 ∧ (y.1.1 : ℕ) = x.1.1 then gd (0 < (x.1.2 : ℕ)) (qA (x.1.2 - 1)) else 0)) := by
  simp only [wallRate, coneRate, rectRate, nbRate, Fin.ext_iff]
  rw [← piece_up', ← piece_dn', ← piece_up', ← piece_dn']
  split_ifs <;> simp

theorem sum_at' (g : ConeSwitch.Place n → ℝ) (d a : ℕ) :
    ∑ y : ConeSwitch.Place n, (if (y.1.2 : ℕ) = a ∧ (y.1.1 : ℕ) = d then g y else 0) = zext g d a := by
  rw [← sum_at]; simp only [and_comm]

theorem sum_ite_mul (P : ConeSwitch.Place n → Prop) [DecidablePred P] (c : ℝ) (h : ConeSwitch.Place n → ℝ) :
    ∑ y, (if P y then c else 0) * h y = ∑ y, (if P y then c * h y else 0) := by
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs <;> simp

/-- What arrives at `x` along its links, weighted by `h` at the sending place. -/
theorem sum_in (pD qD pA qA : ℕ → ℝ) (x : ConeSwitch.Place n) (h : ConeSwitch.Place n → ℝ) :
    ∑ y, wallRate pD qD pA qA y x * h y =
      gd (0 < (x.1.1 : ℕ)) (pD (x.1.1 - 1)) * zext h (x.1.1 - 1) x.1.2
      + qD x.1.1 * zext h (x.1.1 + 1) x.1.2
      + gd (0 < (x.1.2 : ℕ)) (pA (x.1.2 - 1)) * zext h x.1.1 (x.1.2 - 1)
      + qA x.1.2 * zext h x.1.1 (x.1.2 + 1) := by
  simp only [wallRate_in, add_mul, Finset.sum_add_distrib, sum_ite_mul]
  rw [sum_at, sum_at, sum_at', sum_at', zext_mul, zext_mul, zext_mul, zext_mul]
  ring

/-- What leaves `x` along its links, weighted by `h` at the receiving place. -/
theorem sum_out (pD qD pA qA : ℕ → ℝ) (x : ConeSwitch.Place n) (h : ConeSwitch.Place n → ℝ) :
    ∑ y, wallRate pD qD pA qA x y * h y =
      pD x.1.1 * zext h (x.1.1 + 1) x.1.2
      + gd (0 < (x.1.1 : ℕ)) (qD (x.1.1 - 1)) * zext h (x.1.1 - 1) x.1.2
      + pA x.1.2 * zext h x.1.1 (x.1.2 + 1)
      + gd (0 < (x.1.2 : ℕ)) (qA (x.1.2 - 1)) * zext h x.1.1 (x.1.2 - 1) := by
  simp only [wallRate_out, add_mul, Finset.sum_add_distrib, sum_ite_mul]
  rw [sum_at, sum_at, sum_at', sum_at', zext_mul, zext_mul, zext_mul, zext_mul]
  ring

/-- The indicator of the places, extended by zero. -/
theorem zext_one (d a : ℕ) :
    zext (n := n) (fun _ => 1) d a = if d < n ∧ a ≤ d then 1 else 0 := by
  unfold zext; split_ifs <;> rfl

theorem netFlow_wall (pD qD pA qA : ℕ → ℝ) (u : ConeSwitch.Place n → ℝ) (x : ConeSwitch.Place n) :
    netFlow (wallRate pD qD pA qA) u x =
      (∑ y, wallRate pD qD pA qA y x * u y)
        - (∑ y, wallRate pD qD pA qA x y * (fun _ => (1 : ℝ)) y) * u x := by
  simp only [netFlow, Finset.sum_sub_distrib, mul_one, Finset.sum_mul]


section Product
variable (pD qD pA qA : ℕ → ℝ) (f g : ℕ → ℝ)

/-- A tool only. The product pattern `f(d)·g(a)`. -/
def prodP (f g : ℕ → ℝ) : ConeSwitch.Place n → ℝ := fun z => f z.1.1 * g z.1.2

theorem zext_prodP (d a : ℕ) :
    zext (n := n) (prodP f g) d a = (if d < n ∧ a ≤ d then 1 else 0) * (f d * g a) := by
  unfold zext prodP; split_ifs <;> simp

/-- A tool only. The rate of change of the product `f(d)·g(a)` at `(d, a)` on the full
`n × n` rectangle with the same rates (`netFlow_rect_prod`). -/
def Frect (n : ℕ) (d a : ℕ) : ℝ :=
  gd (0 < d) (pD (d - 1) * f (d - 1) * g a - qD (d - 1) * f d * g a)
  + gd (d + 1 < n) (qD d * f (d + 1) * g a - pD d * f d * g a)
  + gd (0 < a) (pA (a - 1) * f d * g (a - 1) - qA (a - 1) * f d * g a)
  + gd (a + 1 < n) (qA a * f d * g (a + 1) - pA a * f d * g a)

/-- A tool only. **What the cut removes at the surface place of cell `k`:** what the two links of
the full rectangle that the cone's region lacks, `(k − 1, k) → (k, k)` and `(k, k + 1) → (k, k)`,
would have carried, net, into `(k, k)` for the product `f(d)·g(a)` (each term present only when
that link exists in the rectangle). -/
def Qw (n : ℕ) (k : ℕ) : ℝ :=
  gd (0 < k) (pD (k - 1) * f (k - 1) * g k - qD (k - 1) * f k * g k)
  + gd (k + 1 < n) (qA k * f k * g (k + 1) - pA k * f k * g k)

/-- At a place below the surface row the product's rate of change on the cone's region is the
rectangle's (`Frect`): none of its links is cut. -/
theorem netFlow_prod_off (x : ConeSwitch.Place n) (hx : (x.1.2 : ℕ) < x.1.1) :
    netFlow (wallRate pD qD pA qA) (prodP f g) x = Frect pD qD pA qA f g n x.1.1 x.1.2 := by
  rw [netFlow_wall, sum_in, sum_out]
  simp only [zext_prodP, zext_one, prodP]
  have hd : (x.1.1 : ℕ) < n := x.1.1.isLt
  generalize (x.1.1 : ℕ) = d at hx hd ⊢
  generalize (x.1.2 : ℕ) = a at hx hd ⊢
  have e1 : (d - 1 < n ∧ a ≤ d - 1) := by omega
  have e2 : (d < n ∧ a - 1 ≤ d) := by omega
  have e3 : (d < n ∧ a + 1 ≤ d) := by omega
  have e4 : (d + 1 < n ∧ a ≤ d + 1) ↔ d + 1 < n := by omega
  have e5 : 0 < d := by omega
  have e6 : a + 1 < n := by omega
  simp only [e1, e2, e3, e4, e5, e6, and_self, ite_true, Frect, gd]
  by_cases h1 : d + 1 < n <;> by_cases h2 : 0 < a <;> simp only [h1, h2, ite_true, ite_false] <;> ring

/-- At a surface place the product's rate of change on the cone's region is the rectangle's minus
`Qw`: exactly what the two cut links would have carried in. -/
theorem netFlow_prod_surf (x : ConeSwitch.Place n) (hx : (x.1.2 : ℕ) = x.1.1) :
    netFlow (wallRate pD qD pA qA) (prodP f g) x
      = Frect pD qD pA qA f g n x.1.1 x.1.1 - Qw pD qD pA qA f g n x.1.1 := by
  rw [netFlow_wall, sum_in, sum_out]
  simp only [zext_prodP, zext_one, prodP]
  have hd : (x.1.1 : ℕ) < n := x.1.1.isLt
  simp only [hx]
  generalize (x.1.1 : ℕ) = k at hd ⊢
  simp only [Frect, Qw, gd]
  split_ifs <;> first | ring1 | (exfalso; omega)

/-- A tool only. The down part of the rectangle's `ℓ` for a product. -/
def alpha (n : ℕ) (d : ℕ) : ℝ :=
  gd (0 < d) (pD (d - 1) * f (d - 1) / f d - qD (d - 1))
  + gd (d + 1 < n) (qD d * f (d + 1) / f d - pD d)

/-- A tool only. The across part of the rectangle's `ℓ` for a product. -/
def beta (n : ℕ) (a : ℕ) : ℝ :=
  gd (0 < a) (pA (a - 1) * g (a - 1) / g a - qA (a - 1))
  + gd (a + 1 < n) (qA a * g (a + 1) / g a - pA a)

theorem Frect_eq {d a : ℕ} (hf : f d ≠ 0) (hg : g a ≠ 0) :
    Frect pD qD pA qA f g n d a = f d * g a * (alpha pD qD f n d + beta pA qA g n a) := by
  unfold Frect alpha beta gd
  split_ifs <;> field_simp <;> ring

/-- The rate of change of the logarithm at a place: `(rate of change of u) / u`. -/
def ell (R : ConeSwitch.Place n → ConeSwitch.Place n → ℝ) (u : ConeSwitch.Place n → ℝ)
    (x : ConeSwitch.Place n) : ℝ := netFlow R u x / u x

/-- **Statement 3, below the surface row.** For a product with nonzero factors at the place,
`ℓ = α(d) + β(a)`: a function of the down cell plus a function of the across cell. -/
theorem ell_off (x : ConeSwitch.Place n) (hx : (x.1.2 : ℕ) < x.1.1) (hf : f x.1.1 ≠ 0)
    (hg : g x.1.2 ≠ 0) :
    ell (wallRate pD qD pA qA) (prodP f g) x = alpha pD qD f n x.1.1 + beta pA qA g n x.1.2 := by
  rw [ell, netFlow_prod_off _ _ _ _ _ _ x hx, Frect_eq _ _ _ _ _ _ hf hg]
  simp only [prodP]; field_simp

/-- **Statement 3, at a surface place.** `ℓ = α(k) + β(k) − Q_k / u(k, k)`. -/
theorem ell_surf (x : ConeSwitch.Place n) (hx : (x.1.2 : ℕ) = x.1.1) (hf : f x.1.1 ≠ 0)
    (hg : g x.1.1 ≠ 0) :
    ell (wallRate pD qD pA qA) (prodP f g) x = alpha pD qD f n x.1.1 + beta pA qA g n x.1.1
      - Qw pD qD pA qA f g n x.1.1 / (f x.1.1 * g x.1.1) := by
  rw [ell, netFlow_prod_surf _ _ _ _ _ _ x hx, Frect_eq _ _ _ _ _ _ hf hg]
  simp only [prodP, hx]; field_simp


/-- **Statement 3, squares off the surface row.** For a product whose factors are nonzero at every
cell, the unit-square difference of `ℓ` is zero at every square none of whose corners is a surface
place. Any rates. -/
theorem sqDiff_ell_deep (w : ConeSwitch.Place (n - 2)) (hw : (w.1.2 : ℕ) < w.1.1)
    (hf : ∀ m < n, f m ≠ 0) (hg : ∀ m < n, g m ≠ 0) :
    lin (ell (wallRate pD qD pA qA) (prodP f g)) (sq w) = 0 := by
  have hl := w_lt w
  rw [lin_sq]
  rw [ell_off _ _ _ _ _ _ (c0 w) (by simp [c0]; omega) (hf _ (c0 w).1.1.isLt) (hg _ (c0 w).1.2.isLt),
    ell_off _ _ _ _ _ _ (c1 w) (by simp [c1]; omega) (hf _ (c1 w).1.1.isLt) (hg _ (c1 w).1.2.isLt),
    ell_off _ _ _ _ _ _ (c2 w) (by simp [c2]; omega) (hf _ (c2 w).1.1.isLt) (hg _ (c2 w).1.2.isLt),
    ell_off _ _ _ _ _ _ (c3 w) (by simp [c3]; omega) (hf _ (c3 w).1.1.isLt) (hg _ (c3 w).1.2.isLt)]
  simp only [c0, c1, c2, c3]
  ring

/-- **Statement 3, at the wall.** At the wall square whose surface corner is cell `k = a + 1`, the
unit-square difference of `ℓ` is `−Q_k / u(k, k)`. Any rates; factors nonzero at every cell. -/
theorem sqDiff_ell_wall (w : ConeSwitch.Place (n - 2)) (hw : (w.1.2 : ℕ) = w.1.1)
    (hf : ∀ m < n, f m ≠ 0) (hg : ∀ m < n, g m ≠ 0) :
    lin (ell (wallRate pD qD pA qA) (prodP f g)) (sq w)
      = - Qw pD qD pA qA f g n (w.1.1 + 1) / (f (w.1.1 + 1) * g (w.1.1 + 1)) := by
  have hl := w_lt w
  rw [lin_sq]
  rw [ell_surf _ _ _ _ _ _ (c0 w) (by simp [c0]; omega) (hf _ (c0 w).1.1.isLt)
      (by have := hg _ (c0 w).1.2.isLt; simpa [c0, hw] using this),
    ell_off _ _ _ _ _ _ (c1 w) (by simp [c1]; omega) (hf _ (c1 w).1.1.isLt) (hg _ (c1 w).1.2.isLt),
    ell_off _ _ _ _ _ _ (c2 w) (by simp [c2]; omega) (hf _ (c2 w).1.1.isLt) (hg _ (c2 w).1.2.isLt),
    ell_off _ _ _ _ _ _ (c3 w) (by simp [c3]; omega) (hf _ (c3 w).1.1.isLt) (hg _ (c3 w).1.2.isLt)]
  simp only [c0, c1, c2, c3, hw]
  ring

/-- The same rate read as the derivative, at step size zero, of the little-square difference of
the logarithm after one step of the records' law. -/
theorem hasDerivAt_logSq (R : ConeSwitch.Place n → ConeSwitch.Place n → ℝ)
    (u : ConeSwitch.Place n → ℝ) (w : ConeSwitch.Place (n - 2))
    (h0 : u (c0 w) ≠ 0) (h1 : u (c1 w) ≠ 0) (h2 : u (c2 w) ≠ 0) (h3 : u (c3 w) ≠ 0) :
    HasDerivAt (fun τ => lin (fun z => Real.log (flowStep τ R u z)) (sq w))
      (lin (ell R u) (sq w)) 0 := by
  have hc : ∀ c : ConeSwitch.Place n, u c ≠ 0 →
      HasDerivAt (fun τ => Real.log (flowStep τ R u c)) (ell R u c) 0 := by
    intro c hc
    have hl : HasDerivAt (fun τ : ℝ => u c + τ * netFlow R u c) (netFlow R u c) 0 :=
      (hasDerivAt_mul_const (netFlow R u c)).const_add (u c)
    have := hl.log (by simpa using hc)
    simpa [flowStep, ell] using this
  simp only [lin_sq]
  exact ((((hc _ h0).sub (hc _ h1)).add (hc _ h2)).sub (hc _ h3))

end Product

section Reciprocity

/-- A tool only. The down factor `d + 1` of C-073's reply to a level pattern. -/
def fRec : ℕ → ℝ := fun d => (d : ℝ) + 1
/-- A tool only. The across factor `n − a`. -/
def gRec (n : ℕ) : ℕ → ℝ := fun a => (n : ℝ) - a

/-- A tool only. Every rate one (no field). -/
def one : ℕ → ℝ := fun _ => 1

theorem fRec_ne (m : ℕ) : fRec m ≠ 0 := by unfold fRec; positivity
theorem gRec_ne {m : ℕ} (h : m < n) : gRec n m ≠ 0 := by
  unfold gRec; have : (m : ℝ) < n := by exact_mod_cast h
  linarith

theorem Qw_rec {k : ℕ} (hk0 : 0 < k) (hk : k + 1 < n) :
    Qw one one one one fRec (gRec n) n k = - ((n : ℝ) + 1) := by
  unfold Qw gd one fRec gRec
  rw [ite_eq_left hk0, ite_eq_left hk]
  have : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  push_cast
  rw [this]; ring

/-- **Statement 4.** No field (every rate one), the pattern `(d + 1)(n − a)`: at the wall square
whose surface corner is cell `k = a + 1` the rate is `(n + 1)/((k + 1)(n − k))`. -/
theorem recip_wall (w : ConeSwitch.Place (n - 2)) (hw : (w.1.2 : ℕ) = w.1.1) :
    lin (ell (wallRate one one one one) (prodP fRec (gRec n))) (sq w)
      = ((n : ℝ) + 1) / (((w.1.1 + 1 : ℕ) + 1 : ℝ) * ((n : ℝ) - (w.1.1 + 1 : ℕ))) := by
  have hl := w_lt w
  rw [sqDiff_ell_wall _ _ _ _ _ _ w hw (fun m _ => fRec_ne m) (fun m hm => gRec_ne hm),
    Qw_rec (by omega) (by omega)]
  unfold fRec gRec
  push_cast
  ring

theorem recip_deep (w : ConeSwitch.Place (n - 2)) (hw : (w.1.2 : ℕ) < w.1.1) :
    lin (ell (wallRate one one one one) (prodP fRec (gRec n))) (sq w) = 0 :=
  sqDiff_ell_deep _ _ _ _ _ _ w hw (fun m _ => fRec_ne m) (fun _ hm => gRec_ne hm)

/-- **Statement 4, reciprocity.** The wall's rate times the pattern's value at the surface place
is `n + 1`, at every wall square. -/
theorem recip_product (w : ConeSwitch.Place (n - 2)) (hw : (w.1.2 : ℕ) = w.1.1) :
    lin (ell (wallRate one one one one) (prodP fRec (gRec n))) (sq w)
      * prodP fRec (gRec n) (c0 w) = (n : ℝ) + 1 := by
  have hl := w_lt w
  rw [recip_wall w hw]
  have h1 : ((c0 w).1.1 : ℕ) = w.1.1 + 1 := rfl
  have h2 : ((c0 w).1.2 : ℕ) = w.1.1 + 1 := by simp [c0, hw]
  simp only [prodP, h1, h2, fRec, gRec]
  have hpos : ((n : ℝ) - (w.1.1 + 1 : ℕ)) ≠ 0 := by
    have : ((w.1.1 + 1 : ℕ) : ℝ) < n := by exact_mod_cast (by omega : w.1.1 + 1 < n)
    linarith
  have hpos2 : (((w.1.1 + 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
  field_simp

end Reciprocity



section Readings
variable (pD qD pA qA : ℕ → ℝ)

/-- Summation by parts for the records' law. -/
theorem sum_mul_netFlow {ι : Type*} [Fintype ι] (R : ι → ι → ℝ) (W e : ι → ℝ) :
    ∑ z, W z * netFlow R e z = ∑ x, e x * (∑ z, R x z * W z - W x * ∑ z, R x z) := by
  simp only [netFlow, Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- A tool only. The down reading at a cell given by a natural number (zero past the last cell). -/
def DnN (e : ConeSwitch.Place n → ℝ) (j : ℕ) : ℝ := ∑ x, if (x.1.1 : ℕ) = j then e x else 0
/-- A tool only. The across reading at a cell given by a natural number (zero past the last cell). -/
def AcN (e : ConeSwitch.Place n → ℝ) (j : ℕ) : ℝ := ∑ x, if (x.1.2 : ℕ) = j then e x else 0

theorem DnN_val (e : ConeSwitch.Place n → ℝ) (k : Fin n) : DnN e k = dnL k e := by
  rw [DnN, dnL_apply]; simp only [Fin.ext_iff]
theorem AcN_val (e : ConeSwitch.Place n → ℝ) (k : Fin n) : AcN e k = acL k e := by
  rw [AcN, acL_apply]; simp only [Fin.ext_iff]

theorem zext_dg (e : ConeSwitch.Place n → ℝ) (k : Fin n) : zext e k k = e (dg k) := by
  have := zext_place e (dg k); simpa [dg] using this

/-- A tool only. One when a condition holds, zero otherwise. -/
def ind (P : Prop) [Decidable P] : ℝ := if P then 1 else 0

theorem zext_ind (j : ℕ) (d a : ℕ) :
    zext (n := n) (fun z => if (z.1.1 : ℕ) = j then 1 else 0) d a = ind (d < n ∧ a ≤ d) * ind (d = j) := by
  unfold zext ind; split_ifs <;> simp_all

theorem zext_ind_ac (j : ℕ) (d a : ℕ) :
    zext (n := n) (fun z => if (z.1.2 : ℕ) = j then 1 else 0) d a = ind (d < n ∧ a ≤ d) * ind (a = j) := by
  unfold zext ind; split_ifs <;> simp_all

theorem sum_ind_mul (P : ConeSwitch.Place n → Prop) [DecidablePred P] (e : ConeSwitch.Place n → ℝ) :
    ∑ x, e x * ind (P x) = ∑ x, if P x then e x else 0 := by
  refine Finset.sum_congr rfl fun x _ => ?_; unfold ind; split_ifs <;> simp

set_option linter.unnecessarySeqFocus false in
theorem dn_point (n : ℕ) (pD qD : ℕ → ℝ) (k d a : ℕ) (hk : k < n) (hd : d < n) (ha : a ≤ d) :
    pD d * ind (d + 1 < n) * (ind (d + 1 = k) - ind (d = k))
      + gd (0 < d) (qD (d - 1)) * ind (a < d) * (ind (d - 1 = k) - ind (d = k))
    = gd (0 < k) (pD (k - 1)) * ind (d = k - 1)
      - (gd (k + 1 < n) (pD k) + gd (0 < k) (qD (k - 1))) * ind (d = k)
      + qD k * ind (d = k + 1)
      + gd (0 < k) (qD (k - 1)) * ind (d = k ∧ a = k)
      - qD k * ind (d = k + 1 ∧ a = k + 1) := by
  rcases lt_trichotomy (d + 1) k with h | h | h
  · -- d + 1 < k: everything vanishes
    have e1 : ¬ d + 1 = k := by omega
    have e2 : ¬ d = k := by omega
    have e3 : ¬ d - 1 = k := by omega
    have e4 : ¬ d = k - 1 := by omega
    have e5 : ¬ d = k + 1 := by omega
    simp [ind, e1, e2, e3, e4, e5]
  · subst h
    have e3 : ¬ d - 1 = d + 1 := by omega
    have e4 : ¬ d = d + 1 + 1 := by omega
    simp [ind, gd, e3, e4, hk]
  · rcases Nat.lt_or_ge (k + 1) d with h' | h'
    · have e1 : ¬ d + 1 = k := by omega
      have e2 : ¬ d = k := by omega
      have e3 : ¬ d - 1 = k := by omega
      have e4 : ¬ d = k - 1 := by omega
      have e5 : ¬ d = k + 1 := by omega
      simp [ind, e1, e2, e3, e4, e5]
    · rcases Nat.lt_or_ge d (k + 1) with h'' | h''
      · have hdk : d = k := by omega
        subst hdk
        have e3 : ¬ d - 1 = d ∨ d = 0 := by omega
        rcases Nat.eq_zero_or_pos d with h0 | h0
        · subst h0; by_cases h1 : 0 + 1 < n <;> by_cases h2 : a < 0 <;> simp [ind, gd, h1, h2]
        · have e3 : ¬ d - 1 = d := by omega
          have e4 : ¬ d = d - 1 := by omega
          by_cases h1 : d + 1 < n <;> by_cases h2 : a < d <;> by_cases h3 : a = d <;>
            simp [ind, gd, h0, h1, h2, h3, e3, e4] <;> first | ring1 | omega
      · have hdk : d = k + 1 := by omega
        subst hdk
        have e1 : ¬ k + 1 + 1 = k := by omega
        have e4 : ¬ k + 1 = k - 1 := by omega
        by_cases h2 : a < k + 1 <;> by_cases h3 : a = k + 1 <;>
          simp [ind, gd, h2, h3, e1, e4] <;> first | ring1 | omega

set_option linter.unnecessarySeqFocus false in
theorem ac_point (n : ℕ) (pA qA : ℕ → ℝ) (k d a : ℕ) (hk : k < n) (_hd : d < n) (ha : a ≤ d) :
    pA a * ind (a < d) * (ind (a + 1 = k) - ind (a = k))
      + gd (0 < a) (qA (a - 1)) * (ind (a - 1 = k) - ind (a = k))
    = gd (0 < k) (pA (k - 1)) * (ind (a = k - 1) - ind (a = k - 1 ∧ d = k - 1))
      - pA k * (ind (a = k) - ind (a = k ∧ d = k))
      + qA k * ind (a = k + 1)
      - gd (0 < k) (qA (k - 1)) * ind (a = k) := by
  rcases lt_trichotomy (a + 1) k with h | h | h
  · have e1 : ¬ a + 1 = k := by omega
    have e2 : ¬ a = k := by omega
    have e3 : ¬ a - 1 = k := by omega
    have e4 : ¬ a = k - 1 := by omega
    have e5 : ¬ a = k + 1 := by omega
    simp [ind, e1, e2, e3, e4, e5]
  · subst h
    have e3 : ¬ a - 1 = a + 1 := by omega
    have e4 : ¬ a = a + 1 + 1 := by omega
    by_cases h1 : a < d <;> by_cases h2 : d = a <;> simp [ind, gd, e3, e4, h1, h2] <;> omega
  · rcases Nat.lt_or_ge (k + 1) a with h' | h'
    · have e1 : ¬ a + 1 = k := by omega
      have e2 : ¬ a = k := by omega
      have e3 : ¬ a - 1 = k := by omega
      have e4 : ¬ a = k - 1 := by omega
      have e5 : ¬ a = k + 1 := by omega
      simp [ind, e1, e2, e3, e4, e5]
    · rcases Nat.lt_or_ge a (k + 1) with h'' | h''
      · have hak : a = k := by omega
        subst hak
        rcases Nat.eq_zero_or_pos a with h0 | h0
        · subst h0; by_cases h1 : 0 < d <;> by_cases h2 : d = 0 <;> simp [ind, gd, h1, h2] <;> omega
        · have e3 : ¬ a - 1 = a := by omega
          have e4 : ¬ a = a - 1 := by omega
          by_cases h1 : a < d <;> by_cases h3 : d = a <;>
            simp [ind, gd, h0, h1, h3, e3, e4] <;> first | ring1 | omega
      · have hak : a = k + 1 := by omega
        subst hak
        have e1 : ¬ k + 1 + 1 = k := by omega
        have e4 : ¬ k + 1 = k - 1 := by omega
        simp [ind, gd, e1, e4]

theorem zext_one' (d a : ℕ) :
    zext (n := n) (fun _ => 1) d a = ind (d < n ∧ a ≤ d) := zext_one d a

theorem sum_e_ind (e : ConeSwitch.Place n → ℝ) (c : ℝ) (P : ConeSwitch.Place n → Prop)
    [DecidablePred P] :
    ∑ x, e x * (c * ind (P x)) = c * ∑ x, if P x then e x else 0 := by
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
  unfold ind; split_ifs <;> ring

theorem ind_low {n d a : ℕ} (hd : d < n) (ha : a ≤ d) (c : ℝ) :
    gd (0 < d) c * ind (d - 1 < n ∧ a ≤ d - 1) = gd (0 < d) c * ind (a < d) := by
  unfold gd ind; split_ifs <;> first | (exfalso; omega) | rfl | simp

theorem ind_eq_of_iff {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) : ind P = ind Q := by
  unfold ind; by_cases hq : Q
  · rw [ite_eq_left (h.2 hq), ite_eq_left hq]
  · rw [ite_eq_right (fun hp => hq (h.1 hp)), ite_eq_right hq]

/-- **Statement 1, the down readings (A7 in these coordinates).** Under the law with forward
rate `pD m` from down cell `m` to `m + 1` and back rate `qD m`, and any rates `pA`, `qA` on the
across links, the rate of change of the down reading at cell `k` is
`[k > 0]·(pD(k−1)·Dn(k−1) − qD(k−1)·(Dn k − e(k,k))) + qD k·(Dn(k+1) − e(k+1,k+1))
 − [k + 1 < n]·pD k·Dn k`: the down readings and the surface amounts, nothing else. -/
theorem dn_rate (e : ConeSwitch.Place n → ℝ) (k : Fin n) :
    dnL k (netFlow (wallRate pD qD pA qA) e) =
      gd (0 < (k : ℕ)) (pD (k - 1) * DnN e (k - 1) - qD (k - 1) * (dnL k e - e (dg k)))
      + qD k * (DnN e (k + 1) - zext e (k + 1) (k + 1))
      - gd ((k : ℕ) + 1 < n) (pD k) * dnL k e := by
  have hk : (k : ℕ) < n := k.isLt
  have key : ∀ x : ConeSwitch.Place n,
      (∑ z, wallRate pD qD pA qA x z * (fun z : ConeSwitch.Place n => if z.1.1 = k then (1 : ℝ) else 0) z
        - (fun z : ConeSwitch.Place n => if z.1.1 = k then (1 : ℝ) else 0) x
          * ∑ z, wallRate pD qD pA qA x z)
      = gd (0 < (k : ℕ)) (pD (k - 1)) * ind ((x.1.1 : ℕ) = k - 1)
        - (gd ((k : ℕ) + 1 < n) (pD k) + gd (0 < (k : ℕ)) (qD (k - 1))) * ind ((x.1.1 : ℕ) = k)
        + qD k * ind ((x.1.1 : ℕ) = k + 1)
        + gd (0 < (k : ℕ)) (qD (k - 1)) * ind ((x.1.1 : ℕ) = k ∧ (x.1.2 : ℕ) = k)
        - qD k * ind ((x.1.1 : ℕ) = k + 1 ∧ (x.1.2 : ℕ) = k + 1) := by
    intro x
    have hW : (fun z : ConeSwitch.Place n => if z.1.1 = k then (1 : ℝ) else 0)
        = fun z => if (z.1.1 : ℕ) = k then 1 else 0 := by
      funext z; simp only [Fin.ext_iff]
    have h1 : ∑ z, wallRate pD qD pA qA x z = ∑ z, wallRate pD qD pA qA x z * (fun _ => (1 : ℝ)) z := by
      simp
    rw [hW, h1, sum_out, sum_out]
    simp only [zext_ind, zext_one']
    have hd : (x.1.1 : ℕ) < n := x.1.1.isLt
    have ha : (x.1.2 : ℕ) ≤ x.1.1 := x.2
    have hxk : ((if (x.1.1 : ℕ) = k then (1 : ℝ) else 0)) = ind ((x.1.1 : ℕ) = k) := rfl
    rw [hxk]
    generalize (x.1.1 : ℕ) = d at hd ha ⊢
    generalize (x.1.2 : ℕ) = a at hd ha ⊢
    rw [← dn_point n pD qD k d a hk hd ha]
    have i1 : ind (d + 1 < n ∧ a ≤ d + 1) = ind (d + 1 < n) := ind_eq_of_iff (by omega)
    have i2 : ind (d < n ∧ a + 1 ≤ d) = ind (a < d) := ind_eq_of_iff (by omega)
    have i3 : ind (d < n ∧ a - 1 ≤ d) = 1 := by unfold ind; rw [ite_eq_left (by omega)]
    have i4 := ind_low hd ha (qD (d - 1))
    have i5 : ind (d - 1 = k) = ind (d - 1 = (k : ℕ)) := rfl
    rw [i1, i2, i3]
    have : gd (0 < d) (qD (d - 1)) * (ind (d - 1 < n ∧ a ≤ d - 1) * ind (d - 1 = k))
        = gd (0 < d) (qD (d - 1)) * ind (a < d) * ind (d - 1 = k) := by
      rw [← mul_assoc, i4]
    rw [this]
    have : gd (0 < d) (qD (d - 1)) * ind (d - 1 < n ∧ a ≤ d - 1)
        = gd (0 < d) (qD (d - 1)) * ind (a < d) := i4
    rw [this]
    ring
  rw [show dnL k (netFlow (wallRate pD qD pA qA) e)
      = ∑ z, (fun z : ConeSwitch.Place n => if z.1.1 = k then (1 : ℝ) else 0) z
          * netFlow (wallRate pD qD pA qA) e z from rfl, sum_mul_netFlow]
  simp only [key, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_e_ind]
  have s1 : (∑ x : ConeSwitch.Place n, if (x.1.1 : ℕ) = k then e x else 0) = dnL k e := DnN_val e k
  have s2 : (∑ x : ConeSwitch.Place n, if (x.1.1 : ℕ) = k ∧ (x.1.2 : ℕ) = k then e x else 0)
      = e (dg k) := by rw [sum_at, zext_dg]
  have s3 : (∑ x : ConeSwitch.Place n, if (x.1.1 : ℕ) = k + 1 ∧ (x.1.2 : ℕ) = k + 1 then e x else 0)
      = zext e (k + 1) (k + 1) := sum_at e _ _
  rw [s1, s2, s3]
  unfold gd DnN
  split_ifs <;> ring

/-- **Statement 1, the across readings (the mirror).** With forward rate `pA m` from across cell
`m` to `m + 1` and back rate `qA m`, and any rates on the down links:
`[k > 0]·(pA(k−1)·(Ac(k−1) − e(k−1,k−1)) − qA(k−1)·Ac k) − pA k·(Ac k − e(k,k))
 + qA k·Ac(k+1)`. -/
theorem ac_rate (e : ConeSwitch.Place n → ℝ) (k : Fin n) :
    acL k (netFlow (wallRate pD qD pA qA) e) =
      gd (0 < (k : ℕ)) (pA (k - 1) * (AcN e (k - 1) - zext e (k - 1) (k - 1)) - qA (k - 1) * acL k e)
      - pA k * (acL k e - e (dg k))
      + qA k * AcN e (k + 1) := by
  have hk : (k : ℕ) < n := k.isLt
  have key : ∀ x : ConeSwitch.Place n,
      (∑ z, wallRate pD qD pA qA x z * (fun z : ConeSwitch.Place n => if z.1.2 = k then (1 : ℝ) else 0) z
        - (fun z : ConeSwitch.Place n => if z.1.2 = k then (1 : ℝ) else 0) x
          * ∑ z, wallRate pD qD pA qA x z)
      = gd (0 < (k : ℕ)) (pA (k - 1)) * ind ((x.1.2 : ℕ) = k - 1)
        - gd (0 < (k : ℕ)) (pA (k - 1)) * ind ((x.1.2 : ℕ) = k - 1 ∧ (x.1.1 : ℕ) = k - 1)
        - pA k * ind ((x.1.2 : ℕ) = k) + pA k * ind ((x.1.2 : ℕ) = k ∧ (x.1.1 : ℕ) = k)
        + qA k * ind ((x.1.2 : ℕ) = k + 1)
        - gd (0 < (k : ℕ)) (qA (k - 1)) * ind ((x.1.2 : ℕ) = k) := by
    intro x
    have hW : (fun z : ConeSwitch.Place n => if z.1.2 = k then (1 : ℝ) else 0)
        = fun z => if (z.1.2 : ℕ) = k then 1 else 0 := by
      funext z; simp only [Fin.ext_iff]
    have h1 : ∑ z, wallRate pD qD pA qA x z = ∑ z, wallRate pD qD pA qA x z * (fun _ => (1 : ℝ)) z := by
      simp
    rw [hW, h1, sum_out, sum_out]
    simp only [zext_ind_ac, zext_one']
    have hd : (x.1.1 : ℕ) < n := x.1.1.isLt
    have ha : (x.1.2 : ℕ) ≤ x.1.1 := x.2
    have hxk : ((if (x.1.2 : ℕ) = k then (1 : ℝ) else 0)) = ind ((x.1.2 : ℕ) = k) := rfl
    rw [hxk]
    generalize (x.1.1 : ℕ) = d at hd ha ⊢
    generalize (x.1.2 : ℕ) = a at hd ha ⊢
    have hp := ac_point n pA qA k d a hk hd ha
    have i2 : ind (d < n ∧ a + 1 ≤ d) = ind (a < d) := ind_eq_of_iff (by omega)
    have i3 : ind (d < n ∧ a - 1 ≤ d) = 1 := by unfold ind; rw [ite_eq_left (by omega)]
    rw [i2, i3]
    linear_combination hp
  rw [show acL k (netFlow (wallRate pD qD pA qA) e)
      = ∑ z, (fun z : ConeSwitch.Place n => if z.1.2 = k then (1 : ℝ) else 0) z
          * netFlow (wallRate pD qD pA qA) e z from rfl, sum_mul_netFlow]
  simp only [key, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_e_ind]
  have s1 : (∑ x : ConeSwitch.Place n, if (x.1.2 : ℕ) = k then e x else 0) = acL k e := AcN_val e k
  have s2 : (∑ x : ConeSwitch.Place n, if (x.1.2 : ℕ) = k ∧ (x.1.1 : ℕ) = k then e x else 0)
      = e (dg k) := by rw [sum_at', zext_dg]
  have s3 : (∑ x : ConeSwitch.Place n, if (x.1.2 : ℕ) = k - 1 ∧ (x.1.1 : ℕ) = k - 1 then e x else 0)
      = zext e (k - 1) (k - 1) := sum_at' e _ _
  rw [s1, s2, s3]
  unfold gd AcN
  split_ifs <;> ring

end Readings


section Valve
variable (pD qD pA qA : ℕ → ℝ)

theorem DnN_zero {e : ConeSwitch.Place n → ℝ} (h : ∀ k, dnL k e = 0) (j : ℕ) : DnN e j = 0 := by
  by_cases hj : j < n
  · have := DnN_val e ⟨j, hj⟩; simp only at this; rw [this, h]
  · unfold DnN; apply Finset.sum_eq_zero; intro x _
    rw [ite_eq_right]; intro hx; exact hj (hx ▸ x.1.1.isLt)

theorem AcN_zero {e : ConeSwitch.Place n → ℝ} (h : ∀ k, acL k e = 0) (j : ℕ) : AcN e j = 0 := by
  by_cases hj : j < n
  · have := AcN_val e ⟨j, hj⟩; simp only at this; rw [this, h]
  · unfold AcN; apply Finset.sum_eq_zero; intro x _
    rw [ite_eq_right]; intro hx; exact hj (hx ▸ x.1.2.isLt)

theorem zext_diag_zero {e : ConeSwitch.Place n → ℝ} (h : ∀ k, e (dg k) = 0) (j : ℕ) : zext e j j = 0 := by
  by_cases hj : j < n
  · have := zext_dg e ⟨j, hj⟩; simp only at this; rw [this, h]
  · exact zext_of_not e (fun h' => hj h'.1)

/-- **Statement 2, the valve.** A pattern with both readings zero at every cell and nothing on
any surface place has a rate of change with both readings zero at every cell. Any rates. -/
theorem valve {e : ConeSwitch.Place n → ℝ} (hdn : ∀ k, dnL k e = 0) (hac : ∀ k, acL k e = 0)
    (hs : ∀ k, e (dg k) = 0) (k : Fin n) :
    dnL k (netFlow (wallRate pD qD pA qA) e) = 0 ∧ acL k (netFlow (wallRate pD qD pA qA) e) = 0 := by
  refine ⟨?_, ?_⟩
  · rw [dn_rate, DnN_zero hdn, DnN_zero hdn, zext_diag_zero hs, hdn, hs]; unfold gd; split_ifs <;> ring
  · rw [ac_rate, AcN_zero hac, AcN_zero hac, zext_diag_zero hs, hac, hs]; unfold gd; split_ifs <;> ring

/-- A unit square none of whose corners is a surface place is zero on every surface place. -/
theorem sq_dg_zero (w : ConeSwitch.Place (n - 2)) (hw : (w.1.2 : ℕ) < w.1.1) (k : Fin n) :
    sq w (dg k) = 0 := by
  have hne : ∀ c : ConeSwitch.Place n, (c.1.2 : ℕ) < c.1.1 → dg k ≠ c := by
    intro c hc h; rw [← h] at hc; simp [dg] at hc
  simp only [LandingKernel.sq, Pi.sub_apply, Pi.add_apply]
  rw [Pi.single_eq_of_ne (hne _ (by simp [c0]; omega)), Pi.single_eq_of_ne (hne _ (by simp [c1]; omega)),
    Pi.single_eq_of_ne (hne _ (by simp [c2]; omega)), Pi.single_eq_of_ne (hne _ (by simp [c3]; omega))]
  ring

/-- **Statement 2, squares off the surface row.** For a unit square none of whose corners is a
surface place, the rate of change of its pattern has both readings zero, so (C-069,
`LandingKernel.ker_readings`) it is a combination of unit squares. Any rates. -/
theorem netFlow_sq_mem (w : ConeSwitch.Place (n - 2)) (hw : (w.1.2 : ℕ) < w.1.1) :
    netFlow (wallRate pD qD pA qA) (sq w) ∈ Submodule.span ℝ (Set.range (sq (n := n))) := by
  rw [← ker_readings, mem_ker_readings]
  have h := fun k => valve pD qD pA qA (fun k => sq_dn w k) (fun k => sq_ac w k)
    (fun k => sq_dg_zero w hw k) k
  exact ⟨fun k => (h k).1, fun k => (h k).2⟩

/-- The same after one step of any size. -/
theorem flowStep_sq_mem (τ : ℝ) (w : ConeSwitch.Place (n - 2)) (hw : (w.1.2 : ℕ) < w.1.1) :
    flowStep τ (wallRate pD qD pA qA) (sq w) ∈ Submodule.span ℝ (Set.range (sq (n := n))) := by
  have : flowStep τ (wallRate pD qD pA qA) (sq w) = sq w + τ • netFlow (wallRate pD qD pA qA) (sq w) := by
    funext z; simp [flowStep]
  rw [this]
  exact Submodule.add_mem _ (Submodule.subset_span ⟨w, rfl⟩)
    (Submodule.smul_mem _ τ (netFlow_sq_mem pD qD pA qA w hw))

end Valve


section Line

/-- A tool only. A profile on the cells, extended by zero past the last cell. -/
def ext1 (F : Fin n → ℝ) (m : ℕ) : ℝ := if h : m < n then F ⟨m, h⟩ else 0

theorem sum1_at (G : Fin n → ℝ) (m : ℕ) :
    ∑ j : Fin n, (if (j : ℕ) = m then G j else 0) = ext1 G m := by
  by_cases h : m < n
  · rw [ext1, dite_eq_left h, Finset.sum_eq_single ⟨m, h⟩]
    · simp
    · intro j _ hj; rw [ite_eq_right]; intro h'; exact hj (Fin.ext h')
    · simp
  · rw [ext1, dite_eq_right h]; apply Finset.sum_eq_zero; intro j _
    rw [ite_eq_right]; intro h'; exact h (h' ▸ j.isLt)

theorem ext1_mul (c : ℝ) (F : Fin n → ℝ) (m : ℕ) : ext1 (fun j => c * F j) m = c * ext1 F m := by
  unfold ext1; split_ifs <;> simp

theorem nb_in (p q : ℕ → ℝ) (i j : Fin n) :
    nbRate p q j i = (if (j : ℕ) = i - 1 then gd (0 < (i : ℕ)) (p (i - 1)) else 0)
      + (if (j : ℕ) = i + 1 then q i else 0) := by
  unfold nbRate gd
  congr 1
  · by_cases h : (i : ℕ) = j + 1
    · rw [ite_eq_left h, ite_eq_left (by omega), ite_eq_left (by omega)]; congr 1; omega
    · rw [ite_eq_right h]; split_ifs <;> first | rfl | (exfalso; omega)

theorem nb_out (p q : ℕ → ℝ) (i j : Fin n) :
    nbRate p q i j = (if (j : ℕ) = i + 1 then p i else 0)
      + (if (j : ℕ) = i - 1 then gd (0 < (i : ℕ)) (q (i - 1)) else 0) := by
  unfold nbRate gd
  congr 1
  by_cases h : (i : ℕ) = j + 1
  · rw [ite_eq_left h, ite_eq_left (by omega), ite_eq_left (by omega)]; congr 1; omega
  · rw [ite_eq_right h]; split_ifs <;> first | rfl | (exfalso; omega)

/-- The records' law on a line of cells with neighbour rates, at one cell. -/
theorem netFlow_nb (p q : ℕ → ℝ) (F : Fin n → ℝ) (i : Fin n) :
    netFlow (nbRate p q) F i =
      gd (0 < (i : ℕ)) (p (i - 1)) * ext1 F (i - 1) + q i * ext1 F (i + 1)
      - F i * (p i * ext1 (n := n) (fun _ => (1 : ℝ)) (i + 1)
          + gd (0 < (i : ℕ)) (q (i - 1)) * ext1 (n := n) (fun _ => (1 : ℝ)) (i - 1)) := by
  simp only [netFlow, Finset.sum_sub_distrib]
  have h1 : ∑ j, nbRate p q j i * F j = gd (0 < (i : ℕ)) (p (i - 1)) * ext1 F (i - 1) + q i * ext1 F (i + 1) := by
    simp only [nb_in, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib]
    rw [sum1_at (fun j => gd (0 < (i : ℕ)) (p (i - 1)) * F j), sum1_at (fun j => q i * F j),
      ext1_mul, ext1_mul]
  have h2 : ∑ j, nbRate p q i j * F i = F i * (p i * ext1 (n := n) (fun _ => (1 : ℝ)) (i + 1)
          + gd (0 < (i : ℕ)) (q (i - 1)) * ext1 (n := n) (fun _ => (1 : ℝ)) (i - 1)) := by
    rw [← Finset.sum_mul]
    simp only [nb_out, Finset.sum_add_distrib]
    have a1 := sum1_at (n := n) (fun _ => p i) (i + 1)
    have a2 := sum1_at (n := n) (fun _ => gd (0 < (i : ℕ)) (q (i - 1))) (i - 1)
    rw [a1, a2, show (fun _ : Fin n => p i) = fun j => p i * (fun _ => (1 : ℝ)) j by funext; ring,
      show (fun _ : Fin n => gd (0 < (i : ℕ)) (q (i - 1)))
        = fun j => gd (0 < (i : ℕ)) (q (i - 1)) * (fun _ => (1 : ℝ)) j by funext; ring,
      ext1_mul, ext1_mul]
    ring
  rw [h1, h2]

theorem ext1_one (m : ℕ) : ext1 (n := n) (fun _ => (1 : ℝ)) m = ind (m < n) := by
  unfold ext1 ind; split_ifs <;> rfl

end Line


section RectCompare

theorem ext1_scaled (f : ℕ → ℝ) (c : ℝ) (m : ℕ) :
    ext1 (n := n) (fun i : Fin n => f i * c) m = ind (m < n) * (f m * c) := by
  unfold ext1 ind; split_ifs <;> simp

theorem ext1_scaled' (g : ℕ → ℝ) (c : ℝ) (m : ℕ) :
    ext1 (n := n) (fun j : Fin n => c * g j) m = ind (m < n) * (c * g m) := by
  unfold ext1 ind; split_ifs <;> simp

/-- **The full rectangle, for comparison.** On the full `n × n` rectangle with the same rates
(`RectangleSplit.rectRate`), the rate of change of the product `f(d)·g(a)` at every place is
`Frect`; so off the surface row the cone's region and the rectangle agree (`netFlow_prod_off`),
and at a surface place the cone's region is short by exactly `Qw` (`netFlow_prod_surf`). -/
theorem netFlow_rect_prod (pD qD pA qA f g : ℕ → ℝ) (i j : Fin n) :
    netFlow (rectRate (nbRate pD qD) (nbRate pA qA))
        (RectangleSplit.prod (fun i : Fin n => f i) (fun j : Fin n => g j)) (i, j)
      = Frect pD qD pA qA f g n i j := by
  rw [netFlow_rect]
  simp only [RectangleSplit.prod, netFlow_nb, ext1_scaled, ext1_scaled', ext1_one]
  have hi : (i : ℕ) < n := i.isLt
  have hj : (j : ℕ) < n := j.isLt
  generalize (i : ℕ) = d at hi ⊢
  generalize (j : ℕ) = a at hj ⊢
  have i1 : ind (d - 1 < n) = 1 := by unfold ind; rw [ite_eq_left (by omega)]
  have i2 : ind (a - 1 < n) = 1 := by unfold ind; rw [ite_eq_left (by omega)]
  rw [i1, i2]
  unfold Frect gd ind
  split_ifs <;> ring

end RectCompare

section Fold
open ObeliskV1.ConeFolds

variable (p q : ℕ → ℝ)

/-- ADDED candidate encoding, adopts nothing. **Surface places as half cells.** The rate out of a
place is the whole-cell rate divided by the place's area weight `ConeSwitch.coneA` (one for a
place below the surface row, one half for a surface place): a surface place sends along each of
its two links at twice the rate. One profile is used along both kinds of link. -/
def halfRate : ConeSwitch.Place n → ConeSwitch.Place n → ℝ :=
  fun x y => wallRate p q p q x y / coneA x

/-- ADDED candidate encoding, adopts nothing. The square's law with the same profile along both
directions (`RectangleSplit.rectRate`). -/
def sqRate : Fin n × Fin n → Fin n × Fin n → ℝ := rectRate (nbRate p q) (nbRate p q)

/-- ADDED candidate encoding, adopts nothing. **The unfolding of a pattern on the cone's region to
the square**: the amount at a surface place stays on its diagonal cell; the amount at any other
place is split evenly between the cell and its mirror image. -/
def fold (v : ConeSwitch.Place n → ℝ) : Fin n × Fin n → ℝ :=
  fun z => if z.1 = z.2 then v (pl z.1 z.2) else v (pl z.1 z.2) / 2

theorem coneA_pl (i j : Fin n) : coneA (pl i j) = if i = j then 1 / 2 else 1 := by
  simp only [coneA, tri, pl]
  rcases lt_trichotomy i j with h | h | h
  · simp [max_eq_right h.le, min_eq_left h.le, h, h.ne]
  · subst h; simp
  · simp [max_eq_left h.le, min_eq_right h.le, h, h.ne']

theorem fold_eq (v : ConeSwitch.Place n → ℝ) (z : Fin n × Fin n) :
    fold v z = v (pl z.1 z.2) / coneA (pl z.1 z.2) / 2 := by
  rw [fold, coneA_pl]; split_ifs <;> ring

theorem netFlow_half (v : ConeSwitch.Place n → ℝ) :
    netFlow (halfRate p q) v = netFlow (wallRate p q p q) (fun x => v x / coneA x) := by
  funext x
  simp only [netFlow, halfRate]
  refine Finset.sum_congr rfl fun y _ => ?_
  ring


theorem zext_pl (c : ConeSwitch.Place n → ℝ) (i j : Fin n) :
    c (pl i j) = zext c (max (i : ℕ) j) (min (i : ℕ) j) := by
  rw [← zext_place c (pl i j)]; simp [pl, Fin.coe_max, Fin.coe_min]

theorem ext1_col (c : ConeSwitch.Place n → ℝ) (j : Fin n) (m : ℕ) :
    ext1 (fun i' => c (pl i' j) / 2) m = zext c (max m j) (min m j) / 2 := by
  unfold ext1
  split_ifs with h
  · dsimp only; rw [zext_pl c]
  · rw [zext_of_not c (by omega)]; simp

theorem ext1_row (c : ConeSwitch.Place n → ℝ) (i : Fin n) (m : ℕ) :
    ext1 (fun j' => c (pl i j') / 2) m = zext c (max (i : ℕ) m) (min (i : ℕ) m) / 2 := by
  unfold ext1
  split_ifs with h
  · dsimp only; rw [zext_pl c]
  · rw [zext_of_not c (by omega)]; simp

theorem netFlow_sq_sym (c : ConeSwitch.Place n → ℝ) (i j : Fin n) :
    netFlow (sqRate p q) (fun z => c (pl z.1 z.2) / 2) (i, j)
      = netFlow (sqRate p q) (fun z => c (pl z.1 z.2) / 2) (j, i) := by
  simp only [sqRate, netFlow_rect]
  rw [add_comm]
  simp only [pl_comm]

theorem netFlow_wall_at (c : ConeSwitch.Place n → ℝ) (x : ConeSwitch.Place n) :
    netFlow (wallRate p q p q) c x =
      gd (0 < (x.1.1 : ℕ)) (p (x.1.1 - 1)) * zext c (x.1.1 - 1) x.1.2
      + q x.1.1 * zext c (x.1.1 + 1) x.1.2
      + gd (0 < (x.1.2 : ℕ)) (p (x.1.2 - 1)) * zext c x.1.1 (x.1.2 - 1)
      + q x.1.2 * zext c x.1.1 (x.1.2 + 1)
      - (p x.1.1 * ind ((x.1.1 : ℕ) + 1 < n ∧ (x.1.2 : ℕ) ≤ x.1.1 + 1)
        + gd (0 < (x.1.1 : ℕ)) (q (x.1.1 - 1)) * ind ((x.1.1 : ℕ) - 1 < n ∧ (x.1.2 : ℕ) ≤ x.1.1 - 1)
        + p x.1.2 * ind ((x.1.1 : ℕ) < n ∧ (x.1.2 : ℕ) + 1 ≤ x.1.1)
        + gd (0 < (x.1.2 : ℕ)) (q (x.1.2 - 1)) * ind ((x.1.1 : ℕ) < n ∧ (x.1.2 : ℕ) - 1 ≤ x.1.1))
        * zext c x.1.1 x.1.2 := by
  rw [netFlow_wall, sum_in, sum_out]
  simp only [zext_one', zext_place]

theorem fold_core_le (c : ConeSwitch.Place n → ℝ) (i j : Fin n) (hji : j ≤ i) :
    netFlow (sqRate p q) (fun z => c (pl z.1 z.2) / 2) (i, j)
      = netFlow (wallRate p q p q) c (pl i j) / coneA (pl i j) / 2 := by
  have hpl : pl i j = ⟨(i, j), hji⟩ := Subtype.ext (Prod.ext (max_eq_left hji) (min_eq_right hji))
  rw [coneA_pl, hpl, netFlow_wall_at]
  simp only [sqRate, netFlow_rect, netFlow_nb, ext1_col, ext1_row, ext1_one]
  rw [zext_pl c i j]
  have hd : (i : ℕ) < n := i.isLt
  have ha : (j : ℕ) ≤ i := hji
  have hij : i = j ↔ (i : ℕ) = j := Fin.ext_iff
  simp only [hij]
  generalize (i : ℕ) = d at hd ha ⊢
  generalize (j : ℕ) = a at hd ha ⊢
  rcases ha.lt_or_eq with h | h
  · rw [ite_eq_right h.ne']
    have m1 : max (d - 1) a = d - 1 := by omega
    have m2 : min (d - 1) a = a := by omega
    have m3 : max (d + 1) a = d + 1 := by omega
    have m4 : min (d + 1) a = a := by omega
    have m5 : max d (a - 1) = d := by omega
    have m6 : min d (a - 1) = a - 1 := by omega
    have m7 : max d (a + 1) = d := by omega
    have m8 : min d (a + 1) = a + 1 := by omega
    have m9 : max d a = d := by omega
    have m10 : min d a = a := by omega
    have i1 : ind (d + 1 < n ∧ a ≤ d + 1) = ind (d + 1 < n) := ind_eq_of_iff (by omega)
    have i2 : ind (d - 1 < n ∧ a ≤ d - 1) = 1 := by unfold ind; rw [ite_eq_left (by omega)]
    have i3 : ind (d < n ∧ a + 1 ≤ d) = 1 := by unfold ind; rw [ite_eq_left (by omega)]
    have i4 : ind (d < n ∧ a - 1 ≤ d) = 1 := by unfold ind; rw [ite_eq_left (by omega)]
    have i5 : ind (d - 1 < n) = 1 := by unfold ind; rw [ite_eq_left (by omega)]
    have i6 : ind (a + 1 < n) = 1 := by unfold ind; rw [ite_eq_left (by omega)]
    have i7 : ind (a - 1 < n) = 1 := by unfold ind; rw [ite_eq_left (by omega)]
    rw [m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, i1, i2, i3, i4, i5, i6, i7]
    ring
  · subst h
    rw [ite_eq_left rfl]
    have m3 : max (a + 1) a = a + 1 := by omega
    have m4 : min (a + 1) a = a := by omega
    have m7 : max a (a + 1) = a + 1 := by omega
    have m8 : min a (a + 1) = a := by omega
    have m9 : max a a = a := by omega
    have m10 : min a a = a := by omega
    have z2 : zext c a (a + 1) = 0 := zext_of_not c (by omega)
    have i3 : ind (a < n ∧ a + 1 ≤ a) = 0 := by unfold ind; rw [ite_eq_right (by omega)]
    have i4 : ind (a < n ∧ a - 1 ≤ a) = 1 := by unfold ind; rw [ite_eq_left (by omega)]
    have i1 : ind (a + 1 < n ∧ a ≤ a + 1) = ind (a + 1 < n) := ind_eq_of_iff (by omega)
    have i5 : ind (a - 1 < n) = 1 := by unfold ind; rw [ite_eq_left (by omega)]
    rw [m3, m4, m7, m8, m9, m10, z2, i3, i4, i1, i5]
    rcases Nat.eq_zero_or_pos a with h0 | h0
    · subst h0
      simp only [gd, lt_irrefl, ite_false]
      ring
    · have m1 : max (a - 1) a = a := by omega
      have m2 : min (a - 1) a = a - 1 := by omega
      have m5 : max a (a - 1) = a := by omega
      have m6 : min a (a - 1) = a - 1 := by omega
      have z1 : zext c (a - 1) a = 0 := zext_of_not c (by omega)
      have i2 : ind (a - 1 < n ∧ a ≤ a - 1) = 0 := by unfold ind; rw [ite_eq_right (by omega)]
      rw [m1, m2, m5, m6, z1, i2]
      simp only [gd, h0, ite_true]
      ring

/-- **Statement 5, the rate.** For any pattern `v` on the cone's region, the square's rate of
change of the unfolded pattern is the unfolding of the half-cell rate of change of `v`. -/
theorem fold_netFlow (v : ConeSwitch.Place n → ℝ) :
    netFlow (sqRate p q) (fold v) = fold (netFlow (halfRate p q) v) := by
  set c : ConeSwitch.Place n → ℝ := fun x => v x / coneA x with hc
  have hf : fold v = fun z => c (pl z.1 z.2) / 2 := by
    funext z; rw [fold_eq]
  funext z
  obtain ⟨i, j⟩ := z
  rw [hf, fold_eq (netFlow (halfRate p q) v), netFlow_half]
  rcases le_total j i with h | h
  · exact fold_core_le p q c i j h
  · rw [netFlow_sq_sym p q c i j, fold_core_le p q c j i h, pl_comm]

theorem fold_add_smul (v N : ConeSwitch.Place n → ℝ) (τ : ℝ) :
    fold (fun x => v x + τ * N x) = fun z => fold v z + τ * fold N z := by
  funext z; unfold fold; split_ifs <;> ring

/-- **Statement 5, the fold, for the records' step of any size.** Unfolding commutes with the
step: the half-cell law on the cone's region and the square's law with the same profile along both
directions. -/
theorem fold_flowStep (τ : ℝ) (v : ConeSwitch.Place n → ℝ) :
    fold (flowStep τ (halfRate p q) v) = flowStep τ (sqRate p q) (fold v) := by
  have : flowStep τ (halfRate p q) v = fun x => v x + τ * netFlow (halfRate p q) v x := rfl
  rw [this, fold_add_smul, ← fold_netFlow]
  rfl

theorem fold_flowRun (τ : ℝ) (v : ConeSwitch.Place n → ℝ) (t : ℕ) :
    fold (flowRun τ (halfRate p q) v t) = flowRun τ (sqRate p q) (fold v) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [flowRun, flowRun, fold_flowStep, ih]

/-- The unfolding loses nothing: a pattern is read back from its unfolding. -/
theorem fold_injective : Function.Injective (fold (n := n)) := by
  intro v v' h
  funext x
  have hx := congrFun h (x.1.1, x.1.2)
  have hpl : pl x.1.1 x.1.2 = x := Subtype.ext (Prod.ext (max_eq_left x.2) (min_eq_right x.2))
  simp only [fold, hpl] at hx
  split_ifs at hx <;> linarith

/-- Every pattern on the square that is the same at a cell and at its mirror image is an
unfolding. -/
theorem fold_surj_symm (U : Fin n × Fin n → ℝ) (hU : ∀ i j, U (i, j) = U (j, i)) :
    ∃ v, fold v = U := by
  refine ⟨fun x => if x.1.1 = x.1.2 then U x.1 else 2 * U x.1, ?_⟩
  funext z
  obtain ⟨i, j⟩ := z
  simp only [fold]
  have hpl : ∀ a b : Fin n, (pl a b).1 = (max a b, min a b) := fun a b => rfl
  simp only [hpl]
  rcases le_total j i with h | h
  · simp only [max_eq_left h, min_eq_right h]
    split_ifs <;> ring
  · simp only [max_eq_right h, min_eq_left h, hU i j]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · ring

/-- **Statement 5 as an equivalence.** A run on the cone's region follows the half-cell law from
`v` exactly when its unfolding follows the square's law from the unfolding of `v`. -/
theorem fold_run_iff (τ : ℝ) (v : ConeSwitch.Place n → ℝ) (vs : ℕ → ConeSwitch.Place n → ℝ) :
    (∀ t, vs t = flowRun τ (halfRate p q) v t)
      ↔ ∀ t, fold (vs t) = flowRun τ (sqRate p q) (fold v) t := by
  constructor
  · intro h t; rw [h t, fold_flowRun]
  · intro h t; apply fold_injective; rw [h t, fold_flowRun]


/-- The added arrival with an even split (C-069 item 5's quantity at `p = 1/2`; a surface place
lands whole) is the row total of the unfolding. -/
theorem addArr_fold (v : ConeSwitch.Place n → ℝ) (k : Fin n) :
    addArr (1 / 2) v k = rowTot (fold v) k := by
  have h1 : addArr (1 / 2) v k = ∑ z : ConeSwitch.Place n,
      (if z.1.1 = k ∨ z.1.2 = k then (if z.1.1 = z.1.2 then v z else v z / 2) else 0) := by
    rw [addArr, dnL_apply, acL_apply, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases ha : z.1.1 = k <;> by_cases hb : z.1.2 = k
    · rw [ite_eq_left ha, ite_eq_left hb, ite_eq_left (Or.inl ha), ite_eq_left (ha.trans hb.symm)]; ring
    · rw [ite_eq_left ha, ite_eq_right hb, ite_eq_left (Or.inl ha), ite_eq_right (fun (h : z.1.1 = z.1.2) => hb (h ▸ ha))]; ring
    · rw [ite_eq_right ha, ite_eq_left hb, ite_eq_left (Or.inr hb), ite_eq_right (fun (h : z.1.1 = z.1.2) => ha (h.trans hb))]; ring
    · rw [ite_eq_right ha, ite_eq_right hb, ite_eq_right (by tauto)]; ring
  rw [h1, sum_pl k (fun z => if z.1.1 = z.1.2 then v z else v z / 2), rowTot]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [fold, pl]
  rcases le_total l k with h | h
  · simp only [max_eq_left h, min_eq_right h]
  · simp only [max_eq_right h, min_eq_left h]
    by_cases hkl : k = l
    · subst hkl; simp
    · rw [ite_eq_right (Ne.symm hkl), ite_eq_right hkl]

/-- **Statement 6.** With surface places as half cells and one profile used twice, the added
arrivals with an even split after one step of the records' law (any step size) are the one-line
step, with the same rates, of the added arrivals before it. -/
theorem addArr_flowStep (τ : ℝ) (v : ConeSwitch.Place n → ℝ) :
    (fun k => addArr (1 / 2) (flowStep τ (halfRate p q) v) k)
      = flowStep τ (nbRate p q) (fun k => addArr (1 / 2) v k) := by
  have h : (fun k => addArr (1 / 2) v k) = rowTot (fold v) := funext (addArr_fold v)
  funext k
  rw [addArr_fold, fold_flowStep, h]
  have := rowTot_flowStep_rect τ (nbRate p q) (nbRate p q) (fold v)
  exact congrFun this k

theorem addArr_flowRun (τ : ℝ) (v : ConeSwitch.Place n → ℝ) (t : ℕ) :
    (fun k => addArr (1 / 2) (flowRun τ (halfRate p q) v t) k)
      = flowRun τ (nbRate p q) (fun k => addArr (1 / 2) v k) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [flowRun, flowRun, addArr_flowStep, ih]

end Fold


section Counter

/-- ADDED candidate encoding, adopts nothing. Half cells with two profiles: down links with
forward `pD`, back `qD`; across links with forward `pA`, back `qA`. -/
def halfRate4 (pD qD pA qA : ℕ → ℝ) : ConeSwitch.Place n → ConeSwitch.Place n → ℝ :=
  fun x y => wallRate pD qD pA qA x y / coneA x

theorem netFlow_half4 (pD qD pA qA : ℕ → ℝ) (v : ConeSwitch.Place n → ℝ) :
    netFlow (halfRate4 pD qD pA qA) v = netFlow (wallRate pD qD pA qA) (fun x => v x / coneA x) := by
  funext x
  simp only [netFlow, halfRate4]
  refine Finset.sum_congr rfl fun y _ => ?_
  ring

/-- A tool only. Rate two. -/
def two : ℕ → ℝ := fun _ => 2
/-- A tool only. Rate one half. -/
def half : ℕ → ℝ := fun _ => 1 / 2

theorem addArr_flowStep_lin (τ : ℝ) (R : ConeSwitch.Place n → ConeSwitch.Place n → ℝ)
    (v : ConeSwitch.Place n → ℝ) (k : Fin n) :
    addArr (1 / 2) (flowStep τ R v) k = addArr (1 / 2) v k + τ * addArr (1 / 2) (netFlow R v) k := by
  have : flowStep τ R v = v + τ • netFlow R v := by funext z; simp [flowStep]
  rw [this, addArr, addArr, addArr, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

theorem dnL_single (c : ConeSwitch.Place n) (k : Fin n) :
    dnL k (Pi.single c 1) = if c.1.1 = k then 1 else 0 := by
  rw [dnL, lin_single, mul_one]

theorem acL_single (c : ConeSwitch.Place n) (k : Fin n) :
    acL k (Pi.single c 1) = if c.1.2 = k then 1 else 0 := by
  rw [acL, lin_single, mul_one]

/-- The surface place of the first cell, with two cells. -/
def s0 : ConeSwitch.Place 2 := dg 0
/-- The place (down 1, across 0), with two cells. -/
def x10 : ConeSwitch.Place 2 := ⟨(1, 0), by decide⟩

theorem nb_two_at0 (p q : ℕ → ℝ) (R : Fin 2 → ℝ) :
    netFlow (nbRate p q) R 0 = q 0 * R 1 - p 0 * R 0 := by
  rw [netFlow_nb]
  simp [gd, ext1]
  ring

/-- **Statement 6, first counterexample: whole cells.** Two cells, every rate one, surface places
counted as whole cells (the law of statements 1 to 4): for any nonzero step the added arrivals
after one step are not the one-line step of the added arrivals before it. The pattern is one unit
on the surface place of the first cell. -/
theorem wholeCells_not_law {τ : ℝ} (hτ : τ ≠ 0) :
    ∃ v : ConeSwitch.Place 2 → ℝ,
      (fun k => addArr (1 / 2) (flowStep τ (wallRate one one one one) v) k)
        ≠ flowStep τ (nbRate one one) (fun k => addArr (1 / 2) v k) := by
  refine ⟨Pi.single s0 1, fun h => ?_⟩
  have h0 := congrFun h 0
  have e1 : dnL (0 : Fin 2) (netFlow (wallRate one one one one) (Pi.single s0 1)) = -1 := by
    rw [dn_rate]
    have a1 : DnN (Pi.single s0 1 : ConeSwitch.Place 2 → ℝ) (((0 : Fin 2) : ℕ) + 1) = 0 := by
      have := DnN_val (Pi.single s0 1 : ConeSwitch.Place 2 → ℝ) 1
      simp only [Fin.val_zero, zero_add]; rw [show (1 : ℕ) = ((1 : Fin 2) : ℕ) from rfl, this,
        dnL_single]; simp [s0, dg]
    have a2 : zext (Pi.single s0 1 : ConeSwitch.Place 2 → ℝ) (((0 : Fin 2) : ℕ) + 1) (((0 : Fin 2) : ℕ) + 1) = 0 := by
      have := zext_dg (Pi.single s0 1 : ConeSwitch.Place 2 → ℝ) 1
      simp only [Fin.val_zero, zero_add]; rw [show (1 : ℕ) = ((1 : Fin 2) : ℕ) from rfl, this]
      simp [s0, dg]
    rw [a1, a2, dnL_single]
    simp [gd, one, s0, dg]
  have e2 : acL (0 : Fin 2) (netFlow (wallRate one one one one) (Pi.single s0 1)) = 0 := by
    rw [ac_rate]
    have a1 : AcN (Pi.single s0 1 : ConeSwitch.Place 2 → ℝ) (((0 : Fin 2) : ℕ) + 1) = 0 := by
      have := AcN_val (Pi.single s0 1 : ConeSwitch.Place 2 → ℝ) 1
      simp only [Fin.val_zero, zero_add]; rw [show (1 : ℕ) = ((1 : Fin 2) : ℕ) from rfl, this,
        acL_single]; simp [s0, dg]
    rw [a1, acL_single]
    simp [gd, one, s0, dg]
  have r0 : addArr (1 / 2) (Pi.single s0 1 : ConeSwitch.Place 2 → ℝ) 0 = 1 := by
    rw [addArr, dnL_single, acL_single]; norm_num [s0, dg]
  have r1 : addArr (1 / 2) (Pi.single s0 1 : ConeSwitch.Place 2 → ℝ) 1 = 0 := by
    rw [addArr, dnL_single, acL_single]; simp [s0, dg]
  have hN : addArr (1 / 2) (netFlow (wallRate one one one one) (Pi.single s0 1)) 0 = -1 / 2 := by
    rw [addArr, e1, e2]; norm_num
  rw [addArr_flowStep_lin, hN, r0] at h0
  rw [show ∀ R : Fin 2 → ℝ, flowStep τ (nbRate one one) R 0 = R 0 + τ * netFlow (nbRate one one) R 0
    from fun R => rfl, nb_two_at0, r0, r1] at h0
  simp only [one] at h0
  apply hτ; linarith

/-- **Statement 6, second counterexample: two profiles.** Two cells, half cells, down links with
rate one each way, across links with rate two forward and one half back: for any nonzero step the
added arrivals after one step are neither the one-line step with the down profile nor the one-line
step with the across profile. The pattern is one unit on the place (down 1, across 0). -/
theorem twoProfiles_not_law {τ : ℝ} (hτ : τ ≠ 0) :
    ∃ v : ConeSwitch.Place 2 → ℝ,
      (fun k => addArr (1 / 2) (flowStep τ (halfRate4 one one two half) v) k)
          ≠ flowStep τ (nbRate one one) (fun k => addArr (1 / 2) v k)
        ∧ (fun k => addArr (1 / 2) (flowStep τ (halfRate4 one one two half) v) k)
          ≠ flowStep τ (nbRate two half) (fun k => addArr (1 / 2) v k) := by
  have hv : (fun x => (Pi.single x10 1 : ConeSwitch.Place 2 → ℝ) x / coneA x) = Pi.single x10 1 := by
    funext x
    by_cases hx : x = x10
    · subst hx; simp [coneA, tri, x10]
    · simp [Pi.single_eq_of_ne hx]
  have e1 : dnL (0 : Fin 2) (netFlow (halfRate4 one one two half) (Pi.single x10 1)) = 1 := by
    rw [netFlow_half4, hv, dn_rate]
    have a1 : DnN (Pi.single x10 1 : ConeSwitch.Place 2 → ℝ) (((0 : Fin 2) : ℕ) + 1) = 1 := by
      have := DnN_val (Pi.single x10 1 : ConeSwitch.Place 2 → ℝ) 1
      simp only [Fin.val_zero, zero_add]; rw [show (1 : ℕ) = ((1 : Fin 2) : ℕ) from rfl, this,
        dnL_single]; simp [x10]
    have a2 : zext (Pi.single x10 1 : ConeSwitch.Place 2 → ℝ) (((0 : Fin 2) : ℕ) + 1) (((0 : Fin 2) : ℕ) + 1) = 0 := by
      have := zext_dg (Pi.single x10 1 : ConeSwitch.Place 2 → ℝ) 1
      simp only [Fin.val_zero, zero_add]; rw [show (1 : ℕ) = ((1 : Fin 2) : ℕ) from rfl, this]
      simp [x10, dg]
    rw [a1, a2, dnL_single]
    simp [gd, one, x10]
  have e2 : acL (0 : Fin 2) (netFlow (halfRate4 one one two half) (Pi.single x10 1)) = -2 := by
    rw [netFlow_half4, hv, ac_rate]
    have a1 : AcN (Pi.single x10 1 : ConeSwitch.Place 2 → ℝ) (((0 : Fin 2) : ℕ) + 1) = 0 := by
      have := AcN_val (Pi.single x10 1 : ConeSwitch.Place 2 → ℝ) 1
      simp only [Fin.val_zero, zero_add]; rw [show (1 : ℕ) = ((1 : Fin 2) : ℕ) from rfl, this,
        acL_single]; simp [x10]
    rw [a1, acL_single]
    simp [gd, two, half, x10, dg]
  have r0 : addArr (1 / 2) (Pi.single x10 1 : ConeSwitch.Place 2 → ℝ) 0 = 1 / 2 := by
    rw [addArr, dnL_single, acL_single]; norm_num [x10]
  have r1 : addArr (1 / 2) (Pi.single x10 1 : ConeSwitch.Place 2 → ℝ) 1 = 1 / 2 := by
    rw [addArr, dnL_single, acL_single]; norm_num [x10]
  have hN : addArr (1 / 2) (netFlow (halfRate4 one one two half) (Pi.single x10 1)) 0 = -1 / 2 := by
    rw [addArr, e1, e2]; norm_num
  refine ⟨Pi.single x10 1, fun h => ?_, fun h => ?_⟩
  · have h0 := congrFun h 0
    rw [addArr_flowStep_lin, hN, r0] at h0
    rw [show ∀ R : Fin 2 → ℝ, flowStep τ (nbRate one one) R 0 = R 0 + τ * netFlow (nbRate one one) R 0
      from fun R => rfl, nb_two_at0, r0, r1] at h0
    simp only [one] at h0
    apply hτ; linarith
  · have h0 := congrFun h 0
    rw [addArr_flowStep_lin, hN, r0] at h0
    rw [show ∀ R : Fin 2 → ℝ, flowStep τ (nbRate two half) R 0 = R 0 + τ * netFlow (nbRate two half) R 0
      from fun R => rfl, nb_two_at0, r0, r1] at h0
    simp only [two, half] at h0
    apply hτ; linarith

end Counter


section Continuum

/-- **Statement 7(a), the change of variables.** For `w` twice continuously differentiable near a
point of the plane of `(a, b)`, write `D v v'` for its second derivative there in the directions
`v`, `v'`. With `s = (a + b)/2` and `d = b − a` the direction of `s` (at fixed `d`) is `(1, 1)` and
the direction of `d` (at fixed `s`) is `(−1/2, 1/2)`; then the mixed second derivative in `(a, b)`
is a quarter of the second derivative along `s` minus the second derivative along `d`. -/
theorem mixed_eq_quarter_s_sub_d {w : ℝ × ℝ → ℝ} {x : ℝ × ℝ} (hw : ContDiffAt ℝ 2 w x) :
    fderiv ℝ (fderiv ℝ w) x (1, 0) (0, 1)
      = (1 / 4) * fderiv ℝ (fderiv ℝ w) x (1, 1) (1, 1)
        - fderiv ℝ (fderiv ℝ w) x (-1 / 2, 1 / 2) (-1 / 2, 1 / 2) := by
  have hs := hw.isSymmSndFDerivAt (by simp)
  set D := fderiv ℝ (fderiv ℝ w) x
  have e1 : ((1 : ℝ), (1 : ℝ)) = (1, 0) + (0, 1) := by simp
  have e2 : ((-1 / 2 : ℝ), (1 / 2 : ℝ)) = (-1 / 2 : ℝ) • ((1 : ℝ), (0 : ℝ)) + (1 / 2 : ℝ) • ((0 : ℝ), (1 : ℝ)) := by
    simp
  have hsym : D (0, 1) (1, 0) = D (1, 0) (0, 1) := hs (0, 1) (1, 0)
  rw [e1, e2]
  simp only [map_add, map_smul, add_apply, smul_apply,
    smul_eq_mul]
  rw [hsym]
  ring

/-- **Statement 7(b), the products the wall leaves alone, in the continuum (on the whole plane).**
Let `φ (r, h)` have a rate of change `ψ (r, h)` in `h` at every point. Then: the rate in `h` has
rate zero in `r` everywhere, **and** on the line `r = h` the rate of `φ` in `r` exists and equals
its rate in `h`, exactly when `φ (r, h) = P r + P h + c` for one differentiable profile `P` and
a constant `c`. -/
theorem wall_split {φ ψ : ℝ → ℝ → ℝ} (hh : ∀ r h, HasDerivAt (fun h' => φ r h') (ψ r h) h) :
    ((∀ r h, HasDerivAt (fun r' => ψ r' h) 0 r) ∧ ∀ t, HasDerivAt (fun r' => φ r' t) (ψ t t) t)
      ↔ ∃ P : ℝ → ℝ, Differentiable ℝ P ∧ ∃ c : ℝ, ∀ r h, φ r h = P r + P h + c := by
  constructor
  · rintro ⟨hmix, hwall⟩
    obtain ⟨F, G, hG, hsplit⟩ := (ObeliskV1.WaveOnLattice.mixed_zero_iff_split hh).1 hmix
    have hψ : ∀ t, ψ t t = deriv G t := by
      intro t
      have h2 : HasDerivAt (fun h' => φ t h') (deriv G t) t := by
        have : (fun h' => φ t h') = fun h' => F t + G h' := funext fun h' => hsplit t h'
        rw [this]; exact (hG t).hasDerivAt.const_add (F t)
      exact (hh t t).unique h2
    have hF : ∀ t, HasDerivAt F (deriv G t) t := by
      intro t
      have h1 := hwall t
      have : (fun r' => φ r' t) = fun r' => F r' + G t := funext fun r' => hsplit r' t
      rw [this, hψ t] at h1
      have := h1.add_const (-(G t))
      simpa using this
    have hd : ∀ t, HasDerivAt (fun r => F r - G r) 0 t := by
      intro t; have := (hF t).sub (hG t).hasDerivAt; rw [sub_self] at this; exact this
    have hconst : ∀ r, F r - G r = F 0 - G 0 := fun r =>
      is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) r 0
    refine ⟨G, hG, F 0 - G 0, fun r h => ?_⟩
    rw [hsplit r h]
    have := hconst r
    linarith
  · rintro ⟨P, hP, c, hsplit⟩
    have hψ : ∀ r t, ψ r t = deriv P t := by
      intro r t
      have h2 : HasDerivAt (fun h' => φ r h') (deriv P t) t := by
        have : (fun h' => φ r h') = fun h' => (P r + c) + P h' := funext fun h' => by
          rw [hsplit r h']; ring
        rw [this]; exact (hP t).hasDerivAt.const_add (P r + c)
      exact (hh r t).unique h2
    refine ⟨fun r h => ?_, fun t => ?_⟩
    · have : (fun r' => ψ r' h) = fun _ => deriv P h := funext fun r' => hψ r' h
      rw [this]; exact hasDerivAt_const r _
    · have : (fun r' => φ r' t) = fun r' => P r' + (P t + c) := funext fun r' => by
        rw [hsplit r' t]; ring
      rw [this, hψ t t]
      exact (hP t).hasDerivAt.add_const (P t + c)

end Continuum

end
end ObeliskV1.TheWall
