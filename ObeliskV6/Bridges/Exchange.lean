import ObeliskV6.Bridges.Meridian
import ObeliskV6.Forms.Orthogonal
import ObeliskV6.Forms.Bilinear

/-!
# Bridge: the exchange of `Forms.Orthogonal` and the swap of the two setpoints

Lean core only. Joins `Obelisk` (through `Bridges.Meridian`) to `ObeliskV6.Forms`.

**The choice this file makes.** `ι(a, b) = gridPt x θ a b` sends a pair `(a, b)` with `a, b < n`
to a grid point of one meridian (`Bridges.Meridian`). The pairs are also the elements of
`ℤ/n ⊕ ℤ/n` in `ObeliskV6.Forms`. `ι` is a chosen labelling. It uses the order of the levels;
nothing in the primitives gives the levels a group law. Every statement below that mentions a
subgroup or the form `q` holds under that choice and says nothing without it.

**Proved without the group law (every `n`):**
* `iota_injective`: `ι` is one-to-one on the grid.
* `exch_is_swap`: `Φ (ι v) = ι (exch v)`. On the grid, the exchange `(a, b) ↦ (b, a)` of
  `Forms.Orthogonal` is the swap of `Obelisk/Geometry.lean`.
* `exch_fixed_iff_boundary`, `boundary_is_diagonal`: the pairs the exchange fixes are exactly the
  boundary points; the boundary is the diagonal `a = b`.

**Proved with the group law and `q(a, b) = ab/n` of `ObeliskV6.Forms`:**
* `lagrangians_on_meridian` (n = 2): the two Lagrangian subgroups are `{(0,0), (0,1)}` (a boundary
  point and a strict exterior cell) and `{(0,0), (1,0)}` (a boundary point and a strict interior
  point). Neither is the boundary.
* `diagonal_not_lagrangian` (n = 2), `diagonal_closed`, `diagonal_not_isotropic` (every `n ≥ 2`):
  the diagonal is closed under addition and `q(1, 1) = 1/n ≠ 0`. So under `ι` the boundary is
  never a Lagrangian subgroup.
* `swap_Ld`, `swap_fixes_Ld_iff`, `swap_fixes_no_Ld_two`: the exchange sends `L_d` to `L_{n/d}`
  and fixes `L_d` exactly when `d * d = n`.
* `boundary_is_spin_lagrangian` (n = 2): the diagonal is the only spin Lagrangian
  (`Forms.Bilinear.spin_Z2`): `q` is `0` on `(0,0)` and `1/2` on `(1,1)`. So at `n = 2` the
  boundary is not a bosonic Lagrangian but is exactly the spin one. For `n ≥ 3` the diagonal is
  neither (`Forms.Bilinear.diagonal_not_spin`).

*Reading* (formal candidate bridge, not proved): at `n = 2` the boundary has the form of the
gapped boundary at which the fermion `(1,1)` condenses, which needs a spin structure (cited:
Aasen–Lake–Walker arXiv:1709.01941). The exchange fixes `(1,1)`.

**What is missing.** To read a Lagrangian subgroup as a way the two fields meet at the boundary,
one needs a group law on meridian points that comes from the primitives. The primitives give
order only. This file does not supply one.

Source: obelisk-v6 branch `claude/project-thread-o5s02g`, `ObeliskV6/Bridge/Exchange.lean`; proofs
unchanged except `lagrangians_on_meridian`, restated on `Hyperbolic.lagrangians 2`.
-/

namespace ObeliskV6.Bridges.Exchange

open ObeliskV6.Bridges.Meridian
open ObeliskV6.Forms ObeliskV6.Forms.Hyperbolic ObeliskV6.Forms.Orthogonal ObeliskV6.Forms.Bilinear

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
/-- Under `ι`, the swap `Φ` is `exch`. -/
theorem exch_is_swap (x : Nat → α) (θ : Θ) (v : Nat × Nat) :
    swap (gridPt x θ v.1 v.2) = gridPt x θ (exch v).1 (exch v).2 := by
  simp only [exch, swap_gridPt]

/-- **The exchange fixes `v` ⇔ `ι v` is on the boundary `Γ`.** -/
theorem exch_fixed_iff_boundary {x : Nat → α} {n : Nat} (L : Levels x n) (θ : Θ)
    (v : Nat × Nat) (h1 : v.1 < n) (h2 : v.2 < n) :
    exch v = v ↔ OnLateralInterface (gridPt x θ v.1 v.2) := by
  rw [gridPt_onInterface_iff L θ h1 h2]
  obtain ⟨a, b⟩ := v
  simp only [exch, Prod.mk.injEq]
  constructor
  · intro h; exact h.2
  · intro h; exact ⟨h.symm, h⟩

/-- `ι⁻¹(Γ)` is the diagonal. -/
theorem boundary_is_diagonal {x : Nat → α} {n : Nat} (L : Levels x n) (θ : Θ) {a b : Nat}
    (ha : a < n) (hb : b < n) : OnLateralInterface (gridPt x θ a b) ↔ a = b :=
  gridPt_onInterface_iff L θ ha hb

/-- **The two Lagrangian subgroups on the meridian (n = 2).** `{(0,0), (0,1)}` is a boundary
point and a strict exterior cell. `{(0,0), (1,0)}` is a boundary point and a strict interior
point. Neither is the boundary. -/
theorem lagrangians_on_meridian {x : Nat → α} (L : Levels x 2) (θ : Θ) :
    lagrangians 2 = [[(0, 0), (0, 1)], [(0, 0), (1, 0)]] ∧
    OnLateralInterface (gridPt x θ 0 0) ∧ InStrictExterior (gridPt x θ 0 1) ∧
    InStrictInterior (gridPt x θ 1 0) ∧
    ¬ OnLateralInterface (gridPt x θ 0 1) ∧ ¬ OnLateralInterface (gridPt x θ 1 0) := by
  refine ⟨list_Z2, (gridPt_onInterface_iff L θ (by decide) (by decide)).2 rfl,
    ((gridPt_trichotomy L θ (by decide) (by decide)).2.2).2 (by decide),
    (gridPt_strictInterior_iff L θ (by decide) (by decide)).2 (by decide), ?_, ?_⟩
  · rw [gridPt_onInterface_iff L θ (by decide) (by decide)]; decide
  · rw [gridPt_onInterface_iff L θ (by decide) (by decide)]; decide

end Order

/-! ## Under `ι` the boundary is the diagonal, and the diagonal is not Lagrangian -/

/-- **(n = 2)** The diagonal `{(0,0), (1,1)}` is isotropic for the symmetric bilinear form, is
not one of the two Lagrangian subgroups, and `(1,1)` is not isotropic for `q`. -/
theorem diagonal_not_lagrangian :
    (allPairs 2).filter (fun v => v.1 == v.2) = [(0, 0), (1, 1)] ∧
    [(0, 0), (1, 1)] ∈ bilinearIsotropic2 ∧
    [(0, 0), (1, 1)] ∉ lagrangians 2 ∧
    isoQ 2 (1, 1) = false := by
  refine ⟨by decide, extra_not_isotropic.1, ?_, extra_not_isotropic.2⟩
  rw [list_Z2]; decide

/-- **(n = 2) Under `ι` the boundary is the spin Lagrangian.** The diagonal `{(0,0), (1,1)}`, which
is the boundary (`boundary_is_diagonal`), is the only spin Lagrangian of `ℤ/2 ⊕ ℤ/2`
(`Forms.Bilinear.spin_Z2`): a subgroup of order 2 on which `q` takes the values `0` and `1/2`. -/
theorem boundary_is_spin_lagrangian :
    (allPairs 2).filter (fun v => v.1 == v.2) = [(0, 0), (1, 1)] ∧
    spinLagrangians 2 = [(allPairs 2).filter (fun v => v.1 == v.2)] := by
  refine ⟨by decide, ?_⟩
  rw [spin_Z2]; decide

/-- The diagonal of `ℤ/n ⊕ ℤ/n` is closed under addition: it is a subgroup. -/
theorem diagonal_closed (n a b : Nat) :
    addP n (a, a) (b, b) = ((a + b) % n, (a + b) % n) := rfl

/-- **(every n ≥ 2) The diagonal is not isotropic:** `(1,1)` has `q = 1/n ≠ 0`. -/
theorem diagonal_not_isotropic (n : Nat) (hn : 2 ≤ n) : isoQ n (1, 1) = false := by
  simp only [isoQ, Nat.one_mul, Nat.mod_eq_of_lt (show 1 < n by omega)]
  decide

/-- **The swap sends `L_d` to `L_{n/d}`** (the subgroups of `Forms.Hyperbolic`, every `n`, every `d ∣ n`). -/
theorem swap_Ld (n d : Nat) (hn : 0 < n) (hd : d ∣ n) (v : Nat × Nat) :
    inL n d (exch v) ↔ inL n (n / d) v := by
  have e : n / (n / d) = d := Nat.div_div_self hd (by omega)
  simp only [inL, exch, e]
  exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

/-- **The swap fixes `L_d` ⇔ `d = n/d`.** -/
theorem swap_fixes_Ld_iff (n d : Nat) (hn : 0 < n) (hd : d ∣ n) :
    (∀ v : Nat × Nat, v.1 < n → v.2 < n →
      (inL n d (exch v) ↔ inL n d v)) ↔ d = n / d := by
  constructor
  · intro h
    have hd' : n / d ∣ n := Nat.div_dvd_of_dvd hd
    refine Ld_distinct n d (n / d) hn hd hd' ?_
    intro v h1 h2
    rw [← swap_Ld n d hn hd v]
    exact (h v h1 h2).symm
  · intro h v _ _
    rw [swap_Ld n d hn hd v]
    rw [← h]

/-- At `n = 2` the swap fixes no Lagrangian `L_d` (`d² = 2` has no solution). -/
theorem swap_fixes_no_Ld_two (d : Nat) (hd : d ∣ 2) : d ≠ 2 / d := by
  have : d ≤ 2 := Nat.le_of_dvd (by decide) hd
  have : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  rcases this with h | h | h <;> subst h <;> simp_all

end ObeliskV6.Bridges.Exchange
