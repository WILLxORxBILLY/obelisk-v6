import ObeliskV6.Forms.SharedPort
import ObeliskV6.Bridges.PortTransport

/-!
# Bridges — the memory two ports need together is set by the ports they share

Lean core only, over `ℚ`. Joins `Forms.SharedPort` (two exterior elements share exactly one port iff
their commutator is nonzero with square zero) and `Bridges.PortTransport` (a star of cells is flat,
a triangle has holonomy `H² = −1`) to the memory a component needs when its state is a port vector
and its actions are port transports. The choice made in this join: the component's state is the
vector itself, its two kinds of action are the two involutions `A`, `B` (`A² = B² = I`), and it
must tell every reachable vector apart. So its memory is the number of vectors reachable from the
start: the orbit of the loop `AB`, the holonomy.

**Proved.**
* `port_alone`: each port alone returns in two steps (`A(Av) = v`): one bit.
* `comm_sq_trace`: for traceless `A`, `B`, `[A, B]² = tr(AB)² − 4 A² B²` (as the scalars of
  `Traceless.sq`); `hol_split`: `ABv = (tr(AB)/2) v + [A, B]v / 2`.
* `share_both_flat`: **ports that commute cost nothing.** If `[A, B] = 0` the loop squares to the
  identity, so the joint orbit is `{v, Av, Bv, ABv}`.
* `share_one_square`, `share_one_iter`, `share_one_unbounded`: **sharing exactly one port makes the
  holonomy parabolic and the joint memory unbounded.** With `A² = B² = I` sharing exactly one port,
  `N = [A, B] ≠ 0`, `N² = 0` and `tr(AB) = ±2`, so `(AB)²v = v + s N v` with `s = ±1`, and
  `(AB)^{2n} v = v + n s N v`. The kernel of `N` is the shared port (`off_port_moved`), so **from
  every start off the shared port** these vectors are pairwise distinct: each port alone needs one
  bit, together no finite memory suffices. From a start on the shared port the loop's square does
  nothing (`on_port_still`): the unbounded memory needs the start off the shared port.
* `interior_no_common`: if `[A, B]² < 0` the two share no port.
* `orbit_closed`: **sharing none costs the order of the loop.** For any two involutions whose loop
  `H = A ∘ B` has `H^m = 1`, the vectors `H^k v`, `H^k (A v)` (`k < m`) contain `v` and are closed
  under `A` and `B`: at most `2m` states. `quarter_turn`: `A = diag(1, −1)`, `B` the swap (axes `0`
  and `π/4`, no common port) have `H² = −1`, `H⁴ = 1`.
* `star_memoryless`: a star of cells round one shared port returns every vector: no memory.
  `triangle_four`, `triangle_lines`: **a triangle of cells costs four vectors and two lines**:
  `a, Ha, −a, −Ha` are distinct and closed under `H`, and `Ha` is not on the line of `a`, while
  `H` sends the line of `Ha` back to the line of `a`.

**What is classical and what is new.** Everything proved here is classical linear algebra and
group theory; the new part is the per-port accounting it serves (`Analysis.Memory.PortHolonomy`):
reading these orbits as the memory a component needs for two ports together, against one bit for
each alone.

**Prior work.** That two involutions generate a dihedral group whose size is twice the order of
their product, finite or infinite, is classical; that two `2 × 2` matrices share an eigenvector iff
`det [A, B] = 0` is the `2 × 2` case of Shemesh (Linear Algebra Appl. 62 (1984) 11–18), and the
trichotomy elliptic / parabolic / hyperbolic by `tr(AB)` is the classical classification of `SL(2)`
elements. Krohn–Rhodes–Zeiger holonomy decomposition (Zeiger 1967) studies the groups an
automaton's transformations generate. This module joins them to `Forms.SharedPort` and
`Bridges.PortTransport`.
-/

namespace ObeliskV6.Bridges.SharedPortMemory

open ObeliskV6.Forms.Traceless
open ObeliskV6.Forms.Traceless.Traceless
open ObeliskV6.Forms.SharedPort

/-- A traceless element acting on a vector. -/
def ap (A : Traceless) (v : Rat × Rat) : Rat × Rat := A.app v.1 v.2

/-- The loop: `B`, then `A`. -/
def hol (A B : Traceless) (v : Rat × Rat) : Rat × Rat := ap A (ap B v)

theorem ap_ap (A : Traceless) (v : Rat × Rat) : ap A (ap A v) = (A.sq * v.1, A.sq * v.2) := by
  simp only [ap, app, Traceless.sq, Prod.mk.injEq]; constructor <;> grind

/-- **Each port alone needs one bit.** -/
theorem port_alone (A : Traceless) (hA : A.sq = 1) (v : Rat × Rat) : ap A (ap A v) = v := by
  rw [ap_ap, hA]; simp

theorem comm_sq_trace (A B : Traceless) :
    (comm A B).sq = trMul A B * trMul A B - 4 * A.sq * B.sq := by
  simp only [comm, trMul, Traceless.sq]; grind

theorem hol_split (A B : Traceless) (v : Rat × Rat) :
    hol A B v = (trMul A B / 2 * v.1 + (ap (comm A B) v).1 / 2,
      trMul A B / 2 * v.2 + (ap (comm A B) v).2 / 2) := by
  simp only [hol, ap, app, comm, trMul, Prod.mk.injEq]; constructor <;> grind

/-- **Commuting ports cost nothing:** the loop squares to the identity. -/
theorem share_both_flat (A B : Traceless) (hA : A.sq = 1) (hB : B.sq = 1)
    (hc : comm A B = Traceless.zero) (v : Rat × Rat) : hol A B (hol A B v) = v := by
  have hcom : ∀ x : Rat × Rat, ap A (ap B x) = ap B (ap A x) := fun x => commute_app A B hc x.1 x.2
  simp only [hol]
  rw [← hcom (ap B v), port_alone B hB, port_alone A hA]

theorem ap_add_smul (N : Traceless) (v : Rat × Rat) (t : Rat) :
    ap N (v.1 + t * (ap N v).1, v.2 + t * (ap N v).2) =
      ((ap N v).1 + t * N.sq * v.1, (ap N v).2 + t * N.sq * v.2) := by
  simp only [ap, app, Traceless.sq, Prod.mk.injEq]; constructor <;> grind

/-- With `A² = B² = I` sharing exactly one port: the loop's square is `v ↦ v + s N v`, `s = ±1`. -/
theorem share_one_square (A B : Traceless) (hA : A.sq = 1) (hB : B.sq = 1)
    (hs : SharesOne A B) :
    (trMul A B / 2) * (trMul A B / 2) = 1 ∧ ∀ v : Rat × Rat,
      hol A B (hol A B v) = (v.1 + trMul A B / 2 * (ap (comm A B) v).1,
        v.2 + trMul A B / 2 * (ap (comm A B) v).2) := by
  have hext : Exterior A := by simp only [Exterior]; rw [hA]; decide
  obtain ⟨-, hN⟩ := shares_one_forward A B hext hs
  have ht : trMul A B * trMul A B = 4 := by
    have := comm_sq_trace A B; rw [hN, hA, hB] at this; grind
  refine ⟨by grind, fun v => ?_⟩
  rw [hol_split A B (hol A B v), hol_split A B v]
  generalize hs' : trMul A B = s at *
  generalize hc' : comm A B = N at *
  obtain ⟨a, b, c⟩ := N
  simp only [ap, app, Traceless.sq] at hN ⊢
  simp only [Prod.mk.injEq]
  constructor <;> grind

/-- The loop's square, iterated. -/
def sq2 (A B : Traceless) (v : Rat × Rat) : Rat × Rat := hol A B (hol A B v)

def iter (f : Rat × Rat → Rat × Rat) : Nat → Rat × Rat → Rat × Rat
  | 0, v => v
  | n + 1, v => f (iter f n v)

theorem share_one_iter (A B : Traceless) (hA : A.sq = 1) (hB : B.sq = 1) (hs : SharesOne A B)
    (v : Rat × Rat) (n : Nat) :
    iter (sq2 A B) n v = (v.1 + n * (trMul A B / 2) * (ap (comm A B) v).1,
      v.2 + n * (trMul A B / 2) * (ap (comm A B) v).2) := by
  have hext : Exterior A := by simp only [Exterior]; rw [hA]; decide
  obtain ⟨-, hN⟩ := shares_one_forward A B hext hs
  obtain ⟨-, hsq⟩ := share_one_square A B hA hB hs
  induction n with
  | zero => obtain ⟨x, y⟩ := v; simp only [iter, Prod.mk.injEq]; constructor <;> grind
  | succ n ih =>
    simp only [iter]; rw [ih]
    simp only [sq2]; rw [hsq]
    have h := ap_add_smul (comm A B) v (n * (trMul A B / 2))
    rw [hN] at h
    simp only [Rat.mul_zero, Rat.zero_mul, Rat.add_zero] at h
    rw [h]
    simp only [Prod.mk.injEq]
    have hc : ((n + 1 : Nat) : Rat) = (n : Rat) + 1 := by grind
    rw [hc]
    constructor <;> grind

/-- A nonzero traceless element moves some vector. -/
theorem exists_moved (N : Traceless) (hN : N ≠ Traceless.zero) : ∃ v, ap N v ≠ (0, 0) := by
  apply Classical.byContradiction
  intro h
  have h1 : ap N (1, 0) = (0, 0) := Classical.byContradiction fun e => h ⟨_, e⟩
  have h2 : ap N (0, 1) = (0, 0) := Classical.byContradiction fun e => h ⟨_, e⟩
  apply hN
  obtain ⟨a, b, c⟩ := N
  simp only [ap, app, Prod.mk.injEq] at h1 h2
  simp only [Traceless.zero, Traceless.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> grind

/-- A common port is scaled, not moved, so it stays a port. -/
theorem port_scale (A : Traceless) (u w u' w' : Rat) (hp : Port A u' w')
    (hs : u * w' - w * u' = 0) (hv : u ≠ 0 ∨ w ≠ 0) : Port A u w := by
  refine ⟨hv, ?_⟩
  obtain ⟨hp0, hp1⟩ := hp
  simp only [Traceless.fixPoly] at hp1 ⊢
  rcases hp0 with h | h
  · have hw : w = u * w' / u' := by grind
    have : A.c * (u * u) - 2 * A.a * (u * w) - A.b * (w * w) =
        (u / u') * (u / u') * (A.c * (u' * u') - 2 * A.a * (u' * w') - A.b * (w' * w')) := by
      rw [hw]; grind
    rw [this, hp1]; grind
  · have hu : u = w * u' / w' := by grind
    have : A.c * (u * u) - 2 * A.a * (u * w) - A.b * (w * w) =
        (w / w') * (w / w') * (A.c * (u' * u') - 2 * A.a * (u' * w') - A.b * (w' * w')) := by
      rw [hu]; grind
    rw [this, hp1]; grind

/-- **A start off the shared port is moved by `[A, B]`.** -/
theorem off_port_moved (A B : Traceless) (hA : Exterior A) (hs : SharesOne A B) (u w : Rat)
    (hv : u ≠ 0 ∨ w ≠ 0) (hoff : ¬ (Port A u w ∧ Port B u w)) : ap (comm A B) (u, w) ≠ (0, 0) := by
  intro h0
  obtain ⟨hc, -⟩ := shares_one_forward A B hA hs
  obtain ⟨⟨u', w', pA, pB⟩, -⟩ := hs
  have hk := comm_kills_common A B u' w' pA pB
  by_cases hsame : ObeliskV6.Forms.BinaryForm.Same u w u' w'
  · exact hoff ⟨port_scale A u w u' w' pA hsame hv, port_scale B u w u' w' pB hsame hv⟩
  · exact hc (kill_two (comm A B) u w u' w' h0 hk hsame)

/-- **On the shared port the loop's square does nothing.** -/
theorem on_port_still (A B : Traceless) (hA : A.sq = 1) (hB : B.sq = 1) (hs : SharesOne A B)
    (u w : Rat) (pA : Port A u w) (pB : Port B u w) (n : Nat) :
    iter (sq2 A B) n (u, w) = (u, w) := by
  rw [share_one_iter A B hA hB hs]
  have h := comm_kills_common A B u w pA pB
  simp only [ap, h, Rat.mul_zero, Rat.add_zero]

/-- **Sharing exactly one port: unbounded joint memory from every start off the shared port.**
The even powers of the loop send such a start to pairwise distinct vectors. -/
theorem share_one_unbounded (A B : Traceless) (hA : A.sq = 1) (hB : B.sq = 1)
    (hs : SharesOne A B) (u w : Rat) (hv : u ≠ 0 ∨ w ≠ 0) (hoff : ¬ (Port A u w ∧ Port B u w)) :
    ∀ n m : Nat, n ≠ m → iter (sq2 A B) n (u, w) ≠ iter (sq2 A B) m (u, w) := by
  have hext : Exterior A := by simp only [Exterior]; rw [hA]; decide
  obtain ⟨ht, -⟩ := share_one_square A B hA hB hs
  have hmv := off_port_moved A B hext hs u w hv hoff
  intro n m hnm h
  rw [share_one_iter A B hA hB hs, share_one_iter A B hA hB hs] at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  generalize trMul A B / 2 = s at *
  generalize ap (comm A B) (u, w) = x at *
  have hnm' : ((n : Rat) - m) ≠ 0 := by
    intro e
    apply hnm
    have : (n : Rat) = m := by grind
    exact_mod_cast this
  have e1 : ((n : Rat) - m) * s * x.1 = 0 := by grind
  have e2 : ((n : Rat) - m) * s * x.2 = 0 := by grind
  have hs0 : s ≠ 0 := by intro e; rw [e] at ht; grind
  apply hmv
  have hk : ((n : Rat) - m) * s ≠ 0 := fun e => by
    rcases Rat.mul_eq_zero.mp e with e | e
    · exact hnm' e
    · exact hs0 e
  have x1 : x.1 = 0 := by
    rcases Rat.mul_eq_zero.mp e1 with e | e
    · exact absurd e hk
    · exact e
  have x2 : x.2 = 0 := by
    rcases Rat.mul_eq_zero.mp e2 with e | e
    · exact absurd e hk
    · exact e
  obtain ⟨y, z⟩ := x
  simp only at x1 x2; rw [x1, x2]

/-- **No common port when the commutator is interior.** -/
theorem interior_no_common (A B : Traceless) (h : (comm A B).sq < 0) (u w : Rat) :
    ¬ (Port A u w ∧ Port B u w) := by
  rintro ⟨pA, pB⟩
  have hk := comm_kills_common A B u w pA pB
  have hz : (comm A B).sq = 0 := kernel_sq_zero _ u w pA.1 hk
  rw [hz] at h; exact Rat.lt_irrefl h

/-! ## Sharing none: the order of the loop -/

section Involutions

variable {α : Type} (A B : α → α)

def loop (x : α) : α := A (B x)

def pow (H : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => H (pow H n x)

theorem pow_add (H : α → α) (n k : Nat) (x : α) : pow H (n + k) x = pow H n (pow H k x) := by
  induction n with
  | zero => simp [pow]
  | succ n ih => rw [Nat.succ_add]; simp only [pow]; rw [ih]

theorem pow_succ' (H : α → α) (n : Nat) (x : α) : pow H (n + 1) x = pow H n (H x) := by
  have := pow_add H n 1 x
  simpa [pow] using this

theorem conj_pow (hA : ∀ x, A (A x) = x) (hB : ∀ x, B (B x) = x) (k : Nat) (x : α) :
    pow (loop A B) k (A (pow (loop A B) k x)) = A x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    have step : ∀ y, loop A B (A (loop A B y)) = A y := by
      intro y; simp only [loop]; rw [hA, hB]
    rw [pow_succ']
    show pow (loop A B) k (loop A B (A (loop A B (pow (loop A B) k x)))) = A x
    rw [step, ih]

/-- The vectors `H^k v` and `H^k (A v)`, `k < m`. -/
def Orb (m : Nat) (v x : α) : Prop :=
  ∃ k, k < m ∧ (x = pow (loop A B) k v ∨ x = pow (loop A B) k (A v))

/-- **Sharing none costs the order of the loop.** If the loop `H = A ∘ B` has `H^m = 1`, the
`2m` vectors `H^k v`, `H^k (A v)` contain `v` and are closed under both ports. -/
theorem orbit_closed (hA : ∀ x, A (A x) = x) (hB : ∀ x, B (B x) = x) (m : Nat) (hm : 0 < m)
    (hH : ∀ x, pow (loop A B) m x = x) (v : α) :
    Orb A B m v v ∧ (∀ x, Orb A B m v x → Orb A B m v (A x)) ∧
      (∀ x, Orb A B m v x → Orb A B m v (B x)) := by
  -- `A (H^k y) = H^(m-k) (A y)`
  have hconj : ∀ k y, k ≤ m → A (pow (loop A B) k y) = pow (loop A B) (m - k) (A y) := by
    intro k y hk
    have h1 := conj_pow A B hA hB k y
    have h2 := hH (A (pow (loop A B) k y))
    rw [← h2]
    have : m = (m - k) + k := by omega
    conv => lhs; rw [this]
    rw [pow_add, h1]
  have hAcl : ∀ x, Orb A B m v x → Orb A B m v (A x) := by
    rintro x ⟨k, hk, hx | hx⟩ <;> subst hx
    · by_cases h0 : k = 0
      · subst h0; exact ⟨0, hm, Or.inr rfl⟩
      · refine ⟨m - k, by omega, Or.inr ?_⟩; exact hconj k v (by omega)
    · by_cases h0 : k = 0
      · subst h0; exact ⟨0, hm, Or.inl (hA v)⟩
      · refine ⟨m - k, by omega, Or.inl ?_⟩; rw [hconj k (A v) (by omega), hA]
  have hHcl : ∀ x, Orb A B m v x → Orb A B m v (loop A B x) := by
    rintro x ⟨k, hk, hx | hx⟩ <;> subst hx
    · by_cases hk' : k + 1 < m
      · exact ⟨k + 1, hk', Or.inl rfl⟩
      · have e : k + 1 = m := by omega
        refine ⟨0, hm, Or.inl ?_⟩
        show loop A B (pow (loop A B) k v) = v
        have := hH v; rw [← e] at this; exact this
    · by_cases hk' : k + 1 < m
      · exact ⟨k + 1, hk', Or.inr rfl⟩
      · have e : k + 1 = m := by omega
        refine ⟨0, hm, Or.inr ?_⟩
        show loop A B (pow (loop A B) k (A v)) = A v
        have := hH (A v); rw [← e] at this; exact this
  refine ⟨⟨0, hm, Or.inl rfl⟩, hAcl, fun x hx => ?_⟩
  have hBx : B x = A (loop A B x) := by simp only [loop]; rw [hA]
  rw [hBx]; exact hAcl _ (hHcl x hx)

end Involutions

/-- **The quarter turn:** `A = diag(1, −1)` and the swap share no port, and their loop has
`H² = −1`, `H⁴ = 1`: memory at most `2 · 4`. -/
def diagA : Traceless := ⟨1, 0, 0⟩
def swapB : Traceless := ⟨0, 1, 1⟩

theorem quarter_turn :
    diagA.sq = 1 ∧ swapB.sq = 1 ∧ (comm diagA swapB).sq < 0 ∧
      (∀ v : Rat × Rat, hol diagA swapB (hol diagA swapB v) = (-v.1, -v.2)) ∧
      (∀ v, pow (hol diagA swapB) 4 v = v) := by
  refine ⟨by simp only [diagA, Traceless.sq]; grind, by simp only [swapB, Traceless.sq]; grind,
    by simp only [comm, diagA, swapB, Traceless.sq]; grind, fun v => ?_, fun v => ?_⟩
  · simp only [hol, ap, app, diagA, swapB, Prod.mk.injEq]; constructor <;> grind
  · obtain ⟨x, y⟩ := v
    simp only [pow, hol, ap, app, diagA, swapB, Prod.mk.injEq]; constructor <;> grind

/-! ## Star and triangle of cells -/

open Obelisk.ExteriorField
open ObeliskV6.Bridges.PortTransport

/-- **A star of cells needs no memory:** going round returns every vector. -/
theorem star_memoryless (b c d s : Port Rat) (hb : bracket b s ≠ 0) (hc : bracket c s ≠ 0)
    (hd : bracket d s ≠ 0) (v : Port Rat) :
    transport d s b (transport c s d (transport b s c v)) = v := star_flat b c d s hb hc hd v

/-- **A triangle of cells costs four vectors.** `a, Ha, −a, −Ha` are closed under `H` and pairwise
distinct. -/
theorem triangle_four (a b c : Port Rat) (hab : bracket a b ≠ 0) (hbc : bracket b c ≠ 0)
    (hca : bracket c a ≠ 0) :
    let H := triangleHol a b c
    H (H a) = negP a ∧ H (negP a) = negP (H a) ∧ H (negP (H a)) = a ∧
      a ≠ H a ∧ a ≠ negP a ∧ a ≠ negP (H a) ∧ H a ≠ negP a ∧ H a ≠ negP (H a) ∧
      negP a ≠ negP (H a) := by
  intro H
  have sq : ∀ v, H (H v) = negP v := triangle_sq a b c hab hbc hca
  have nn : ∀ v : Port Rat, negP (negP v) = v := by
    intro v; cases v; simp only [negP, Port.mk.injEq]; constructor <;> grind
  have negInj : ∀ v w : Port Rat, negP v = negP w → v = w := by
    intro v w h; rw [← nn v, ← nn w, h]
  obtain ⟨c1, c2⟩ := triangle_curved a b c hab hbc hca
  have ha0 : a ≠ negP a := by
    intro h; apply hab; cases a; simp only [negP, Port.mk.injEq] at h
    simp only [bracket]; grind
  have hH3 : H (negP a) = negP (H a) := by rw [← sq a, sq (H a)]
  refine ⟨sq a, hH3, ?_, fun h => c1 h.symm, ha0, ?_, c2, ?_, ?_⟩
  · rw [← sq (H a), sq, sq, nn]
  · intro h; apply c2; have e := congrArg negP h; rw [nn] at e; exact e.symm
  · intro h
    have : H (H a) = H (negP (H a)) := by rw [← h]
    rw [sq, ← sq (H a), sq, sq, nn] at this
    exact ha0 this.symm
  · intro h; exact c1 (negInj _ _ h).symm

/-- **And two lines:** `Ha` is off the line of `a`, and `H` sends the line of `Ha` to the line of
`a` (`H (Ha) = −a`). -/
theorem triangle_lines (a b c : Port Rat) (hab : bracket a b ≠ 0) (hbc : bracket b c ≠ 0)
    (hca : bracket c a ≠ 0) :
    bracket (triangleHol a b c a) a ≠ 0 ∧ triangleHol a b c (triangleHol a b c a) = negP a := by
  refine ⟨fun h => ?_, triangle_sq a b c hab hbc hca a⟩
  obtain ⟨hb, -⟩ := triangle_flips a b c hab hbc hca
  have h0 : triangleHol a b c ⟨0, 0⟩ = ⟨0, 0⟩ := by
    simp only [triangleHol, transport, bracket, smulP, addP, Port.mk.injEq]
    constructor <;> grind
  have hsq := triangle_sq a b c hab hbc hca a
  generalize triangleHol a b c a = x at *
  have hx : x ≠ ⟨0, 0⟩ := by
    intro e; rw [e, h0] at hsq
    apply hab; cases a; simp only [negP, Port.mk.injEq] at hsq; simp only [bracket]; grind
  apply hab
  obtain ⟨xu, xv⟩ := x; obtain ⟨au, av⟩ := a; obtain ⟨bu, bv⟩ := b
  simp only [bracket] at h hb ⊢
  have e1 : xu * (au * bv - av * bu) = 0 := by grind
  have e2 : xv * (au * bv - av * bu) = 0 := by grind
  by_cases hu : xu = 0
  · have hv : xv ≠ 0 := fun e => hx (by rw [hu, e])
    rcases Rat.mul_eq_zero.mp e2 with e | e
    · exact absurd e hv
    · exact e
  · rcases Rat.mul_eq_zero.mp e1 with e | e
    · exact absurd e hu
    · exact e

end ObeliskV6.Bridges.SharedPortMemory
