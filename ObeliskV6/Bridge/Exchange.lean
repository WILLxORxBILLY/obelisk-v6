import ObeliskV6.Bridge.Table
import lemmas.Lemma2
import lemmas.Lemma3
import lemmas.Lemma9

/-!
# Bridge 3 and 4 — Lemma 3's exchange, Lemmas 2/9's "ways the fields meet", and the cone

Lean 4 core only. No `sorry`, no `native_decide`, no new axiom.
Imports the Table bridge (so Will's primitives) and Lemmas 2, 3, 9.

**The explicit map.** `ι(a, b) = gridPt x θ a b` (Bridge 1): the pair `(a, b)` with `a, b < n` goes
to the meridian point with depth level `x a` and radius level `x b`. For `n = 2` its domain is the
four elements of `ℤ/2 ⊕ ℤ/2` used in Lemma 3. `ι` is one-to-one (`iota_injective`).
`ι` is a **chosen labelling**: it uses the order of the levels, but nothing in the primitives
gives the levels a group law. That is the limit of every statement below.

**Question 3 (Lemma 3's exchange vs Geometry's swap). Answer: the same, under `ι`. Proved.**
* `exch_is_swap`: `Φ (ι v) = ι (exch v)` for every pair `v`, every `n`. As maps on the grid,
  Lemma 3's exchange `(a, b) ↦ (b, a)` is Geometry's swap.
* `exch_fixed_iff_boundary`: `exch v = v` ⇔ `ι v` is on the cone `Γ`. The points the exchange
  fixes are exactly the boundary points.
* `lemma3_boundaries_on_meridian` (n = 2): Lemma 3's two Lagrangian subgroups go to
  row 0 = `{Γ point, strict exterior cell}` and column 0 = `{Γ point, interior point}`.
  The exchange swaps them (Lemma 3, `exchange_swaps_boundaries`) because `Φ` swaps row and column.
  Neither of them is `Γ`.

**Question 4 (is a Lagrangian subgroup "the boundary `Γ`" under `ι`?). Answer: no. Proved.**
* `boundary_is_diagonal`: `ι⁻¹(Γ)` is the diagonal `Δ = {(a, a)}` (from Bridge 1).
* `diagonal_is_the_fermion_subgroup` (n = 2): `Δ = {0, (1,1)}`. It is a subgroup, it is isotropic
  for the symmetric bilinear form, and it is **not** one of the two Lagrangian subgroups of
  Lemma 2 (`list_Z2`). It is exactly Lemma 2's `extra_is_fermion` set: `(1,1)` has `q = 1/2`.
* `diagonal_not_isotropic` (every `n ≥ 2`): `(1,1) ∈ Δ` has `q(1,1) = 1/n ≠ 0`. So for every
  `n ≥ 2` the boundary `Γ` is never a Lagrangian subgroup under `ι`.
* `swap_Ld` (every `n`, every divisor `d`): `Φ` (= `exch`) sends Lemma 9's `L_d` to `L_{n/d}`.
* `swap_fixes_Ld_iff`: `Φ` maps `L_d` to itself ⇔ `d = n/d` (`d² = n`). For `n = 2` no `d` works,
  which is Lemma 3's `exchange_fixes_none`.

**What is missing for a positive link (not invented here).** To say "a Lagrangian subgroup is a
way the two fields meet *at `Γ`*", one needs a group law on the meridian points that comes from
the primitives, and a rule that turns a subgroup into a part of `Γ`. The primitives give order
only, so `ι` had to be chosen. Under `ι`, `Γ` is the diagonal, the diagonal is the fermion
subgroup, and the Lagrangians are rows/columns through the corner `(0,0)`.

**Reading (not proved):** at `n = 2`, `Γ` carries Lemma 2's fermion `(1,1)`, and the two
"ways the fields meet" are row 0 (exterior side) and column 0 (interior side).
-/

namespace Obelisk.Bridge

open Obelisk
open Lean.Grind

section Order
variable {α : Type} {Θ : Type}
  [CommRing α] [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α]

/-- `ι` is one-to-one on the `n × n` grid. -/
theorem iota_injective {x : Nat → α} {n : Nat} (L : Levels x n) (θ : Θ) {a b a' b' : Nat}
    (ha : a < n) (hb : b < n) (ha' : a' < n) (hb' : b' < n)
    (h : gridPt x θ a b = gridPt x θ a' b') : a = a' ∧ b = b' := by
  simp only [gridPt, Pt.mk.injEq] at h
  obtain ⟨h1, -, h3⟩ := h
  have h3' : x a = x a' := by grind
  exact ⟨(L.eq_iff ha ha').1 h3', (L.eq_iff hb hb').1 h1⟩

omit [LE α] [LT α] [Std.IsLinearOrder α] [Std.LawfulOrderLT α] [OrderedRing α] in
/-- `ι` of `exch v` is the transpose entry. -/
theorem exch_is_swap (x : Nat → α) (θ : Θ) (v : Nat × Nat) :
    swap (gridPt x θ v.1 v.2) = gridPt x θ (Lemma3.exch v).1 (Lemma3.exch v).2 := by
  simp only [Lemma3.exch, swap_gridPt]

/-- **The exchange fixes `v` ⇔ `ι v` is on the boundary `Γ`.** -/
theorem exch_fixed_iff_boundary {x : Nat → α} {n : Nat} (L : Levels x n) (θ : Θ)
    (v : Nat × Nat) (h1 : v.1 < n) (h2 : v.2 < n) :
    Lemma3.exch v = v ↔ OnLateralInterface (gridPt x θ v.1 v.2) := by
  rw [gridPt_onInterface_iff L θ h1 h2]
  obtain ⟨a, b⟩ := v
  simp only [Lemma3.exch, Prod.mk.injEq]
  constructor
  · intro h; exact h.2
  · intro h; exact ⟨h.symm, h⟩

/-- `ι⁻¹(Γ)` is the diagonal. -/
theorem boundary_is_diagonal {x : Nat → α} {n : Nat} (L : Levels x n) (θ : Θ) {a b : Nat}
    (ha : a < n) (hb : b < n) : OnLateralInterface (gridPt x θ a b) ↔ a = b :=
  gridPt_onInterface_iff L θ ha hb

/-- **Lemma 3's two boundaries on the meridian (n = 2).** `bdryA = {(0,0), (0,1)}` is row 0:
a `Γ` point and a strict exterior cell. `bdryB = {(0,0), (1,0)}` is column 0: a `Γ` point and an
interior point. -/
theorem lemma3_boundaries_on_meridian {x : Nat → α} (L : Levels x 2) (θ : Θ) :
    Lemma3.bdryA = [(0, 0), (0, 1)] ∧ Lemma3.bdryB = [(0, 0), (1, 0)] ∧
    OnLateralInterface (gridPt x θ 0 0) ∧ InStrictExterior (gridPt x θ 0 1) ∧
    InStrictInterior (gridPt x θ 1 0) ∧
    ¬ OnLateralInterface (gridPt x θ 0 1) ∧ ¬ OnLateralInterface (gridPt x θ 1 0) := by
  refine ⟨rfl, rfl, (gridPt_onInterface_iff L θ (by decide) (by decide)).2 rfl,
    ((gridPt_trichotomy L θ (by decide) (by decide)).2.2).2 (by decide),
    (gridPt_strictInterior_iff L θ (by decide) (by decide)).2 (by decide), ?_, ?_⟩
  · rw [gridPt_onInterface_iff L θ (by decide) (by decide)]; decide
  · rw [gridPt_onInterface_iff L θ (by decide) (by decide)]; decide

end Order

/-! ## The diagonal is not a way the fields meet -/

/-- **(n = 2) `ι⁻¹(Γ)` is Lemma 2's fermion subgroup `{0, (1,1)}`, not a Lagrangian.** -/
theorem diagonal_is_the_fermion_subgroup :
    Lemma3.allPairs.filter (fun v => v.1 == v.2) = [(0, 0), (1, 1)] ∧
    [(0, 0), (1, 1)] ∈ Lemma2.bilinearIsotropic2 ∧
    [(0, 0), (1, 1)] ∉ Lemma2.lagrangians 2 ∧
    Lemma2.isoQ 2 (1, 1) = false := by
  refine ⟨by decide, Lemma2.extra_is_fermion.1, ?_, Lemma2.extra_is_fermion.2⟩
  rw [Lemma2.list_Z2]; decide

/-- The diagonal of `ℤ/n ⊕ ℤ/n` is closed under addition: it is a subgroup. -/
theorem diagonal_closed (n a b : Nat) :
    Lemma2.addP n (a, a) (b, b) = ((a + b) % n, (a + b) % n) := rfl

/-- **(every n ≥ 2) The diagonal is not isotropic:** `(1,1)` has `q = 1/n ≠ 0`. -/
theorem diagonal_not_isotropic (n : Nat) (hn : 2 ≤ n) : Lemma2.isoQ n (1, 1) = false := by
  simp only [Lemma2.isoQ, Nat.one_mul, Nat.mod_eq_of_lt (show 1 < n by omega)]
  decide

/-- **The swap sends `L_d` to `L_{n/d}`** (Lemma 9's subgroups, every `n`, every `d ∣ n`). -/
theorem swap_Ld (n d : Nat) (hn : 0 < n) (hd : d ∣ n) (v : Nat × Nat) :
    Lemma9.inL n d (Lemma3.exch v) ↔ Lemma9.inL n (n / d) v := by
  have e : n / (n / d) = d := Nat.div_div_self hd (by omega)
  simp only [Lemma9.inL, Lemma3.exch, e]
  exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

/-- **The swap fixes `L_d` ⇔ `d = n/d`.** -/
theorem swap_fixes_Ld_iff (n d : Nat) (hn : 0 < n) (hd : d ∣ n) :
    (∀ v : Nat × Nat, v.1 < n → v.2 < n →
      (Lemma9.inL n d (Lemma3.exch v) ↔ Lemma9.inL n d v)) ↔ d = n / d := by
  constructor
  · intro h
    have hd' : n / d ∣ n := Nat.div_dvd_of_dvd hd
    refine Lemma9.Ld_distinct n d (n / d) hn hd hd' ?_
    intro v h1 h2
    rw [← swap_Ld n d hn hd v]
    exact (h v h1 h2).symm
  · intro h v _ _
    rw [swap_Ld n d hn hd v]
    rw [← h]

/-- At `n = 2` the swap fixes no Lagrangian `L_d` (`d² = 2` has no solution); compare Lemma 3. -/
theorem swap_fixes_no_Ld_two (d : Nat) (hd : d ∣ 2) : d ≠ 2 / d := by
  have : d ≤ 2 := Nat.le_of_dvd (by decide) hd
  have : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  rcases this with h | h | h <;> subst h <;> simp_all

end Obelisk.Bridge
