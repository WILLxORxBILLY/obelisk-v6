import ObeliskV6.Bridges.Information.MemoryLadder
import ObeliskV6.Bridges.SharedPortMemory

/-!
# The cost of two ports is read by the memory invariant: one bit each, and together what `𝓘` says

Lean core only, over `ℚ`. Joins the per-port accounting (`Bridges.SharedPortMemory`: a component
whose state is a port vector and whose two kinds of action are involutions `A`, `B`) to the memory
invariant `𝓘(A, B) = tr([A, B]²) / (2 det(B − A))` (`Bridges.Information.MemoryInvariant`,
`MemoryLadder`). An involution `A` with `A² = I` is a duality there (`matrix_duality`), and
`g = tr(AB)/2` is `trMul A B / 2` (`g_matrix`). For two dualities `𝓘 = 2(1 + g)`.

**Proved.**
* `port_alone_two`: each port alone keeps one bit: `A(Av) = v`.
* `shares_one_iff_g`: two exterior involutions share exactly one port **iff** `[A, B] ≠ 0` and
  `g = ±1` (from `Forms.SharedPort.shares_one_iff` and `[A, B]² = tr(AB)² − 4`).
  `shares_one_iff_inv`: when `g ≠ 1` (so `det(B − A) ≠ 0`), **iff** `[A, B] ≠ 0` and `𝓘 = 0`.
  So the unbounded joint memory of `SharedPortMemory.share_one_unbounded` (every start off the
  shared port) sits at `𝓘 = 0`, the end of the elliptic range `0 ≤ 𝓘 ≤ 4` where the causal action
  vanishes.
* `g_ne_one_of_inv`: a nonzero `𝓘` forces `g ≠ 1`, so the ladder needs no separate hypothesis.
* `cost_three`, `cost_four`, `cost_six`: **`𝓘 = 1, 2, 3` give a loop of order `3, 4, 6`, so the
  joint memory is at most `6, 8, 12` vectors** (`SharedPortMemory.orbit_closed`): the vectors
  `(AB)^k v`, `(AB)^k Av` contain `v` and are closed under both ports.
* `port_cost`: the three together with the shared-port case, in one statement.

So on undamped dualities, where `𝓘 = 4cos²(π/m)` for a loop of order `m`, the deterministic cost
of the two ports together is at most `2m` against `2` for each alone, and it is unbounded exactly
at the shared-port end. The stochastic cost of the damped pair is read by the same `𝓘`:
three states exactly when `𝓘 ≤ 1` for `aS₀, bS₁` (`Analysis.Information.MemoryIndex`), and the
regular `k`-gon rule of the memory-invariant lane (`k`-state threshold `𝓘 ≤ 4cos²(π/k)` in the
window `k ≤ m ≤ 2k`, the bisector placement beyond it) is its composition rule; that part needs
`Analysis.Information.MemoryPolygon` and is stated where it lands.

**What is classical and what is new.** Dihedral groups of two involutions and the trace
classification of `SL(2)` elements are classical. The new part is the per-port accounting read by
one invariant across the deterministic and the stochastic backend.
-/

namespace ObeliskV6.Bridges.Information.PortCost

open ObeliskV6.Forms.HarmonicQuadruple (M2 det)
open ObeliskV6.Forms.Traceless
open ObeliskV6.Forms.Traceless.Traceless
open ObeliskV6.Forms.SharedPort
open ObeliskV6.Bridges.Information.MemoryInvariant
open ObeliskV6.Bridges.Information.MemoryLadder
open ObeliskV6.Bridges.SharedPortMemory

/-- An involution with `A² = I` is a duality. -/
theorem matrix_duality (A : Traceless) (hA : A.sq = 1) : IsDuality A.matrix :=
  ⟨rfl, by simp only [Traceless.matrix]; simp only [Traceless.sq] at hA; exact hA⟩

/-- `g = tr(AB)/2` is `trMul A B / 2`. -/
theorem g_matrix (A B : Traceless) : g A.matrix B.matrix = trMul A B / 2 := by
  simp only [g, trace, Traceless.matrix, M2.mul, trMul]; grind

/-- Each port alone keeps one bit. -/
theorem port_alone_two (A : Traceless) (hA : A.sq = 1) (v : Rat × Rat) : ap A (ap A v) = v :=
  port_alone A hA v

/-- **Sharing exactly one port is `g = ±1` with a nonzero commutator.** -/
theorem shares_one_iff_g (A B : Traceless) (hA : A.sq = 1) (hB : B.sq = 1) :
    SharesOne A B ↔ comm A B ≠ Traceless.zero ∧
      (g A.matrix B.matrix = 1 ∨ g A.matrix B.matrix = -1) := by
  have hext : Exterior A := by simp only [Exterior]; rw [hA]; decide
  rw [shares_one_iff A B hext, comm_sq_trace, hA, hB, g_matrix]
  constructor
  · rintro ⟨hc, hs⟩
    refine ⟨hc, ?_⟩
    have h4 : (trMul A B / 2 - 1) * (trMul A B / 2 + 1) = 0 := by grind
    rcases Rat.mul_eq_zero.mp h4 with e | e
    · left; grind
    · right; grind
  · rintro ⟨hc, h | h⟩ <;> exact ⟨hc, by grind⟩

/-- **With `g ≠ 1`: sharing exactly one port is `𝓘 = 0` with a nonzero commutator.** -/
theorem shares_one_iff_inv (A B : Traceless) (hA : A.sq = 1) (hB : B.sq = 1)
    (hg : g A.matrix B.matrix ≠ 1) :
    SharesOne A B ↔ comm A B ≠ Traceless.zero ∧ inv A.matrix B.matrix = 0 := by
  rw [shares_one_iff_g A B hA hB,
    duality_inv (matrix_duality A hA) (matrix_duality B hB) hg]
  constructor
  · rintro ⟨hc, h | h⟩
    · exact absurd h hg
    · exact ⟨hc, by rw [h]; grind⟩
  · rintro ⟨hc, h⟩
    exact ⟨hc, Or.inr (by grind)⟩

/-- A nonzero `𝓘` forces `g ≠ 1` (at `g = 1`, `det(B − A) = 0`). -/
theorem g_ne_one_of_inv {A B : M2 Rat} (hA : IsDuality A) (hB : IsDuality B)
    (h : inv A B ≠ 0) : g A B ≠ 1 := by
  intro hg
  apply h
  have hd : det (sub B A) = 0 := by rw [duality_det_sub hA hB, hg]; grind
  simp only [inv, hd, Rat.mul_zero, Rat.div_def, Rat.inv_zero, Rat.mul_zero]

/-! ## The loop acts on vectors as the matrix product -/

/-- A `2 × 2` matrix acting on a vector. -/
def mv (M : M2 Rat) (v : Rat × Rat) : Rat × Rat := (M.a * v.1 + M.b * v.2, M.c * v.1 + M.d * v.2)

theorem mv_mul (M N : M2 Rat) (v : Rat × Rat) : mv (M.mul N) v = mv M (mv N v) := by
  simp only [mv, M2.mul, Prod.mk.injEq]; constructor <;> grind

theorem ap_mv (A : Traceless) (v : Rat × Rat) : ap A v = mv A.matrix v := by
  simp only [ap, app, mv, Traceless.matrix, Prod.mk.injEq]; constructor <;> grind

theorem loop_mv (A B : Traceless) (v : Rat × Rat) :
    loop (ap A) (ap B) v = mv (A.matrix.mul B.matrix) v := by
  simp only [loop]; rw [ap_mv, ap_mv, mv_mul]

theorem mv_one (v : Rat × Rat) : mv M2.one v = v := by
  obtain ⟨x, y⟩ := v; simp only [mv, M2.one, Prod.mk.injEq]; constructor <;> grind

theorem mv_neg_one (v : Rat × Rat) : mv (neg M2.one) v = (-v.1, -v.2) := by
  obtain ⟨x, y⟩ := v; simp only [mv, neg, M2.one, Prod.mk.injEq]; constructor <;> grind

theorem neg_neg_vec (v : Rat × Rat) : ((-(-v.1), -(-v.2)) : Rat × Rat) = v := by
  obtain ⟨x, y⟩ := v; simp only [Prod.mk.injEq]; constructor <;> grind

theorem pow2 (A B : Traceless) (v : Rat × Rat) :
    pow (loop (ap A) (ap B)) 2 v = mv ((A.matrix.mul B.matrix).mul (A.matrix.mul B.matrix)) v := by
  simp only [pow, loop, ap_mv, mv_mul]

theorem pow3 (A B : Traceless) (v : Rat × Rat) :
    pow (loop (ap A) (ap B)) 3 v =
      mv (((A.matrix.mul B.matrix).mul (A.matrix.mul B.matrix)).mul (A.matrix.mul B.matrix)) v := by
  simp only [pow, loop, ap_mv, mv_mul]

/-- The joint orbit of two involutive ports whose loop has order dividing `m`. -/
abbrev JointOrbit (A B : Traceless) (m : Nat) (v : Rat × Rat) : Rat × Rat → Prop :=
  Orb (ap A) (ap B) m v

theorem closed_of_order (A B : Traceless) (hA : A.sq = 1) (hB : B.sq = 1) (m : Nat) (hm : 0 < m)
    (hH : ∀ x, pow (loop (ap A) (ap B)) m x = x) (v : Rat × Rat) :
    JointOrbit A B m v v ∧ (∀ x, JointOrbit A B m v x → JointOrbit A B m v (ap A x)) ∧
      (∀ x, JointOrbit A B m v x → JointOrbit A B m v (ap B x)) :=
  orbit_closed (ap A) (ap B) (port_alone A hA) (port_alone B hB) m hm hH v

/-- **`𝓘 = 1`: the loop has order three; the two ports together need at most `6` vectors.** -/
theorem cost_three (A B : Traceless) (hA : A.sq = 1) (hB : B.sq = 1)
    (h : inv A.matrix B.matrix = 1) (v : Rat × Rat) :
    JointOrbit A B 3 v v ∧ (∀ x, JointOrbit A B 3 v x → JointOrbit A B 3 v (ap A x)) ∧
      (∀ x, JointOrbit A B 3 v x → JointOrbit A B 3 v (ap B x)) := by
  have dA := matrix_duality A hA; have dB := matrix_duality B hB
  have hg := g_ne_one_of_inv dA dB (by rw [h]; decide)
  have h3 := duality_order_three dA dB hg h
  exact closed_of_order A B hA hB 3 (by decide) (fun x => by rw [pow3, h3, mv_one]) v

/-- **`𝓘 = 2`: the loop has order four; at most `8` vectors.** -/
theorem cost_four (A B : Traceless) (hA : A.sq = 1) (hB : B.sq = 1)
    (h : inv A.matrix B.matrix = 2) (v : Rat × Rat) :
    JointOrbit A B 4 v v ∧ (∀ x, JointOrbit A B 4 v x → JointOrbit A B 4 v (ap A x)) ∧
      (∀ x, JointOrbit A B 4 v x → JointOrbit A B 4 v (ap B x)) := by
  have dA := matrix_duality A hA; have dB := matrix_duality B hB
  have hg := g_ne_one_of_inv dA dB (by rw [h]; decide)
  have h2 := duality_order_four dA dB hg h
  have hp2 : ∀ x, pow (loop (ap A) (ap B)) 2 x = (-x.1, -x.2) := fun x => by
    rw [pow2, h2, mv_neg_one]
  refine closed_of_order A B hA hB 4 (by decide) (fun x => ?_) v
  rw [show (4 : Nat) = 2 + 2 from rfl, pow_add, hp2, hp2, neg_neg_vec]

/-- **`𝓘 = 3`: the loop has order six; at most `12` vectors.** -/
theorem cost_six (A B : Traceless) (hA : A.sq = 1) (hB : B.sq = 1)
    (h : inv A.matrix B.matrix = 3) (v : Rat × Rat) :
    JointOrbit A B 6 v v ∧ (∀ x, JointOrbit A B 6 v x → JointOrbit A B 6 v (ap A x)) ∧
      (∀ x, JointOrbit A B 6 v x → JointOrbit A B 6 v (ap B x)) := by
  have dA := matrix_duality A hA; have dB := matrix_duality B hB
  have hg := g_ne_one_of_inv dA dB (by rw [h]; decide)
  have h6 := duality_order_six dA dB hg h
  have hp3 : ∀ x, pow (loop (ap A) (ap B)) 3 x = (-x.1, -x.2) := fun x => by
    rw [pow3, h6, mv_neg_one]
  refine closed_of_order A B hA hB 6 (by decide) (fun x => ?_) v
  rw [show (6 : Nat) = 3 + 3 from rfl, pow_add, hp3, hp3, neg_neg_vec]

/-- **The cost of two ports, read by `𝓘`.** For two involutions `A`, `B` (`A² = B² = I`): each
port alone returns in two steps; at `𝓘 = 1, 2, 3` the joint orbit of any start lies in the
`2m` vectors `(AB)^k v`, `(AB)^k Av` with `m = 3, 4, 6`, closed under both ports; and when `g ≠ 1`,
sharing exactly one port is `𝓘 = 0` with `[A, B] ≠ 0`, where from every start off the shared port
the joint memory is unbounded. -/
theorem port_cost (A B : Traceless) (hA : A.sq = 1) (hB : B.sq = 1) :
    (∀ v, ap A (ap A v) = v ∧ ap B (ap B v) = v) ∧
    (inv A.matrix B.matrix = 1 → ∀ v x, JointOrbit A B 3 v x → JointOrbit A B 3 v (ap A x) ∧
      JointOrbit A B 3 v (ap B x)) ∧
    (inv A.matrix B.matrix = 2 → ∀ v x, JointOrbit A B 4 v x → JointOrbit A B 4 v (ap A x) ∧
      JointOrbit A B 4 v (ap B x)) ∧
    (inv A.matrix B.matrix = 3 → ∀ v x, JointOrbit A B 6 v x → JointOrbit A B 6 v (ap A x) ∧
      JointOrbit A B 6 v (ap B x)) ∧
    (g A.matrix B.matrix ≠ 1 → comm A B ≠ Traceless.zero → inv A.matrix B.matrix = 0 →
      ∀ u w : Rat, (u ≠ 0 ∨ w ≠ 0) → ¬ (Port A u w ∧ Port B u w) →
        ∀ n k : Nat, n ≠ k → iter (sq2 A B) n (u, w) ≠ iter (sq2 A B) k (u, w)) := by
  refine ⟨fun v => ⟨port_alone A hA v, port_alone B hB v⟩, ?_, ?_, ?_, ?_⟩
  · intro h v x hx
    obtain ⟨-, h1, h2⟩ := cost_three A B hA hB h v
    exact ⟨h1 x hx, h2 x hx⟩
  · intro h v x hx
    obtain ⟨-, h1, h2⟩ := cost_four A B hA hB h v
    exact ⟨h1 x hx, h2 x hx⟩
  · intro h v x hx
    obtain ⟨-, h1, h2⟩ := cost_six A B hA hB h v
    exact ⟨h1 x hx, h2 x hx⟩
  · intro hg hc h0 u w hv hoff
    have hs := (shares_one_iff_inv A B hA hB hg).mpr ⟨hc, h0⟩
    exact share_one_unbounded A B hA hB hs u w hv hoff

end ObeliskV6.Bridges.Information.PortCost
