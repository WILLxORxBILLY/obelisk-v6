import ObeliskV6.Bridges.ToricDatum

/-!
# Join: the `R₄` braiding is a Yetter–Drinfeld braiding over `ℤ/2 × ℤ/2`

Lean core only. Joins `Bridges.FourStates` (the dihedral quandle braiding `B(x, y) = (2x − y, x)`
on the four states, its inner group the Klein group of the two dualities, `inner_is_klein`) to
`Bridges.ToricDatum` (`monodromy_is_linking`: `B²` fixes a pair exactly when `χ` of the surfaces
over them vanishes).

**Choice.** The group is `K = ℤ/2 × ℤ/2`, coded as `Bool × Bool`, acting on the four states
through the two dualities: `(s₁, s₂)` acts as `d₁^{s₁} d₂^{s₂}` (`FourStates.q1`, `q2`). The
degree of a state is its inner automorphism `y ↦ 2x − y`: `d₂` for *is*, *is not* (even labels)
and `d₁` for *neither*, *both* (odd labels). `V = ℚ⁴` on the four states, `K`-graded by the
degree, with the action above.

* `act_mul`, `act_one`: an action of `K`.
* `deg_invariant`: `deg(g · x) = deg x` — the Yetter–Drinfeld condition for an abelian group
  (`deg(g · x) = g deg(x) g⁻¹`), so `V` is a Yetter–Drinfeld module over `ℚ[K]`.
* `braiding_is_B`: the Yetter–Drinfeld braiding `c(e_x ⊗ e_y) = e_{deg(x)·y} ⊗ e_x` is the quandle
  braiding `B` on the basis. Its linearisation `C` on `V ⊗ V` is invertible (`C_inv`), satisfies
  the braid relation on `V ⊗ V ⊗ V` (`C_braid`), commutes with the diagonal action of `K`
  (`C_equivariant`), and sends degree `(g, h)` to degree `(h, g)` (`C_degree`).
* `double_braiding`: `c²(e_x ⊗ e_y) = deg(y)·e_x ⊗ deg(x)·e_y`: each factor is moved by the
  degree of the other.
* `double_braiding_trivial_iff`: `C² = 1` on the basis vector `e_x ⊗ e_y` exactly when
  `χ(over x, over y) = 0`, with `over` of `Bridges.ToricDatum`; and `deg_eq_iff_over`: two states
  have the same degree exactly when they lie over the same surface. So the Yetter–Drinfeld
  double braiding is read by the linking sign `χ` of the toric code's `e` and `m`.
-/

namespace ObeliskV6.Bridges.YetterDrinfeldR4

open ObeliskV6.Bridges.FourStates
open ObeliskV6.Cocycles.Z2xZ2
open ObeliskV6.Bridges.LadderSurface
open ObeliskV6.Bridges.ToricDatum

/-- `ℤ/2 × ℤ/2`. -/
abbrev K := Bool × Bool

def kmul (g h : K) : K := (xor g.1 h.1, xor g.2 h.2)
def kone : K := (false, false)

/-- `(s₁, s₂)` acts as `d₁^{s₁} d₂^{s₂}`. -/
def act (g : K) (y : Nat) : Nat := (if g.1 then q1 else id) ((if g.2 then q2 else id) y)

/-- The degree of a state: its inner automorphism `y ↦ 2x − y`. -/
def deg (x : Nat) : K := if x % 2 == 0 then (false, true) else (true, false)

def allK : List K := [(false, false), (false, true), (true, false), (true, true)]

theorem act_one : ∀ y, y < 4 → act kone y = y := by decide

theorem act_mul : allK.all (fun g => allK.all fun h => L4.all fun y =>
    act (kmul g h) y == act g (act h y)) = true := by decide

theorem act_lt : allK.all (fun g => L4.all fun y => decide (act g y < 4)) = true := by decide

/-- **The Yetter–Drinfeld condition** (abelian group): the action keeps the degree. -/
theorem deg_invariant : allK.all (fun g => L4.all fun x => deg (act g x) == deg x) = true := by
  decide

/-- **The Yetter–Drinfeld braiding on the basis is the quandle braiding `B`.** -/
theorem braiding_is_B : ∀ x, x < 4 → ∀ y, y < 4 → Bq (x, y) = (act (deg x) y, x) := by decide

/-- The linearised braiding on `V ⊗ V`: `C(e_x ⊗ e_y) = e_{B(x, y)}`, i.e. `(C f)(p) = f(B⁻¹ p)`. -/
def C (f : Nat × Nat → Rat) : Nat × Nat → Rat := fun p => f (Bqinv p)

def Cinv (f : Nat × Nat → Rat) : Nat × Nat → Rat := fun p => f (Bq p)

/-- The basis vector `e_x ⊗ e_y`. -/
def e2 (x y : Nat) : Nat × Nat → Rat := fun p => if p = (x, y) then 1 else 0

theorem Bq_inv : ∀ x, x < 4 → ∀ y, y < 4 →
    Bqinv (Bq (x, y)) = (x, y) ∧ Bq (Bqinv (x, y)) = (x, y) := by decide

/-- On the basis, `C(e_x ⊗ e_y) = e_{B(x, y)}` (on the sixteen basis pairs). -/
theorem C_basis : ∀ x, x < 4 → ∀ y, y < 4 → ∀ a, a < 4 → ∀ b, b < 4 →
    C (e2 x y) (a, b) = e2 (Bq (x, y)).1 (Bq (x, y)).2 (a, b) := by decide

theorem C_inv (f : Nat × Nat → Rat) : ∀ x, x < 4 → ∀ y, y < 4 →
    Cinv (C f) (x, y) = f (x, y) ∧ C (Cinv f) (x, y) = f (x, y) := by
  intro x hx y hy
  simp only [C, Cinv]
  rw [(Bq_inv x hx y hy).1, (Bq_inv x hx y hy).2]
  exact ⟨rfl, rfl⟩

/-- The braiding in the first two and the last two factors of `V ⊗ V ⊗ V`. -/
def B12inv (t : Nat × Nat × Nat) : Nat × Nat × Nat := let r := Bqinv (t.1, t.2.1); (r.1, r.2, t.2.2)
def B23inv (t : Nat × Nat × Nat) : Nat × Nat × Nat := let r := Bqinv (t.2.1, t.2.2); (t.1, r.1, r.2)

def C12 (f : Nat × Nat × Nat → Rat) : Nat × Nat × Nat → Rat := fun t => f (B12inv t)
def C23 (f : Nat × Nat × Nat → Rat) : Nat × Nat × Nat → Rat := fun t => f (B23inv t)

theorem inv_braid : ∀ a, a < 4 → ∀ b, b < 4 → ∀ c, c < 4 →
    B12inv (B23inv (B12inv (a, b, c))) = B23inv (B12inv (B23inv (a, b, c))) := by decide

/-- **The braid relation** on `V ⊗ V ⊗ V`. -/
theorem C_braid (f : Nat × Nat × Nat → Rat) : ∀ a, a < 4 → ∀ b, b < 4 → ∀ c, c < 4 →
    C12 (C23 (C12 f)) (a, b, c) = C23 (C12 (C23 f)) (a, b, c) := by
  intro a ha b hb c hc
  show f (B12inv (B23inv (B12inv (a, b, c)))) = f (B23inv (B12inv (B23inv (a, b, c))))
  rw [inv_braid a ha b hb c hc]

/-- **Equivariance**: `B` commutes with the diagonal action of `K`. -/
theorem C_equivariant : allK.all (fun g => pairs4.all fun p =>
    Bq (act g p.1, act g p.2) == (act g (Bq p).1, act g (Bq p).2)) = true := by decide

/-- **Degrees**: `B` sends degree `(deg x, deg y)` to `(deg y, deg x)`. -/
theorem C_degree : pairs4.all (fun p =>
    (deg (Bq p).1, deg (Bq p).2) == (deg p.2, deg p.1)) = true := by decide

/-- **The double braiding**: each factor is moved by the degree of the other. -/
theorem double_braiding : ∀ x, x < 4 → ∀ y, y < 4 →
    Bq (Bq (x, y)) = (act (deg y) x, act (deg x) y) := by decide

/-- Two states have the same degree exactly when they lie over the same surface. -/
theorem deg_eq_iff_over : ∀ x, x < 4 → ∀ y, y < 4 → (deg x = deg y ↔ over x = over y) := by
  decide

/-- **The double braiding is read by the linking.** `C²` fixes `e_x ⊗ e_y` exactly when
`χ(over x, over y) = 0`. -/
theorem double_braiding_trivial_iff : ∀ x, x < 4 → ∀ y, y < 4 →
    ((∀ a, a < 4 → ∀ b, b < 4 → C (C (e2 x y)) (a, b) = e2 x y (a, b)) ↔
      chi (over x) (over y) = 0) := by
  decide

end ObeliskV6.Bridges.YetterDrinfeldR4
