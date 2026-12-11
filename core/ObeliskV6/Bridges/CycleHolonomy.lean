import ObeliskV6.Bridges.PortTransport

/-!
# Bridges — the holonomy of transport around any cycle of cells

Lean core only. Join: the cell transport of `ObeliskV6.Bridges.PortTransport` around a closed walk of k cells, ports `P 0, …, P k`. Odd k: the holonomy swaps the two ports of the first cell and squares to −1 (a quarter turn, whatever the ports). Even k: it keeps both ports, scaling them by c and 1/c, with c the alternating product of consecutive brackets μ = ∏ [p_i, p_{i+1}]^{(−1)^i}; so tr H = ±(μ + 1/μ), and the cycle is flat (H = ±1) exactly when μ = ±1, the Coxeter frieze closure (k = 4: `square_trace`, `square_flat`). The alternating product is the face weight of bipartite dimer models (Goncharov–Kenyon) and μ = −1 is frieze closure (Conway–Coxeter 1973; Morier-Genoud–Ovsienko–Tabachnikov 2012); the parity-plus-one-invariant description of corner-parabolic holonomy was not found. Exact certificate: 3000 random rational cycles, k = 3 … 9.

**How this extends what is already proved.** `PortTransport` has the trichotomy for three shapes:
a star is flat (`star_flat`), a triangle is a quarter turn (`triangle_sq`, `triangle_flips`), a
square has `tr H = −(x + 1/x)` and is flat exactly at the harmonic quadruple (`square_trace`,
`square_flat_iff`). Here `holN` is the composite of any number of corners, and
`triangle_is_cycle`, `square_is_cycle` identify `PortTransport`'s triangle and square holonomies as
its three- and four-corner cases; `odd_cycle` and `even_cycle` give every length: the triangle's
quarter turn is the odd case, the square's trace the even case with one invariant per even cycle
(the alternating bracket product; for `k = 4` it is `−1/x`, `square_trace`). A star is not a
cycle of distinct cells and stays `star_flat`. `SignedCycle` reaches the same quarter turn from
the other side: saturating a signed cycle of `n` ports gives the angle `π/n` and closes with `−1`
(`SignedCycleHolonomy.cycle_closes_triangle`, `cycle_closes_square`, `dualities_flat_square`); there
the cycle is of ports read in sequence and the angle comes from saturation, here it is of cells
and the transport keeps the bracket; the two meet at `n = 3, 4`, where the saturated cycle's `−1`
is the odd quarter turn squared and the harmonic flat square. What is new here is every `k`. -/
namespace ObeliskV6.Bridges.CycleHolonomy
open Obelisk.ExteriorField ObeliskV6.Bridges.PortTransport

variable {α : Type} [Lean.Grind.Field α]

/-- The composite of the first `n` corners. -/
def holN (P : Nat → Port α) : Nat → Port α → Port α
  | 0 => fun v => v
  | n + 1 => fun v => transport (P n) (P (n + 1)) (P (n + 2)) (holN P n v)

/-- The factor picked up by the port moved at corner `i`. -/
def rho (P : Nat → Port α) (i : Nat) : α := bracket (P i) (P (i + 1)) / bracket (P (i + 2)) (P (i + 1))

/-- `∏_{j < m} f j`. -/
def prodTo (f : Nat → α) : Nat → α
  | 0 => 1
  | m + 1 => prodTo f m * f m

theorem transport_smul (x s y : Port α) (k : α) (v : Port α) :
    transport x s y (smulP k v) = smulP k (transport x s y v) := by
  cases x; cases s; cases y; cases v
  simp only [transport, addP, smulP, bracket, Port.mk.injEq]
  constructor <;> grind

theorem smul_smul (k l : α) (v : Port α) : smulP k (smulP l v) = smulP (k * l) v := by
  cases v; simp only [smulP, Port.mk.injEq]; constructor <;> grind

theorem bracket_swap_ne (p q : Port α) (h : bracket p q ≠ 0) : bracket q p ≠ 0 := fun h' =>
  h (by simp only [bracket] at h' ⊢; grind)

/-- Two corners `(x, s, y)` then `(s, y, z)`: `x` lands on `y`, `s` lands on `z`. -/
theorem two_corners (x s y z : Port α) (hxs : bracket x s ≠ 0) (hsy : bracket s y ≠ 0) (k : α) :
    transport s y z (transport x s y (smulP k x)) = smulP (k * (bracket x s / bracket y s)) y ∧
    transport s y z (transport x s y (smulP k s)) = smulP (k * (bracket s y / bracket z y)) z := by
  constructor
  · rw [transport_smul, transport_port, transport_smul, transport_smul,
      transport_shared _ _ _ hsy, smul_smul]
  · rw [transport_smul, transport_shared _ _ _ hxs, transport_smul, transport_port, smul_smul]

theorem holN_two (P : Nat → Port α) (n : Nat) (v : Port α) :
    holN P (n + 2) v = transport (P (n + 1)) (P (n + 2)) (P (n + 3))
      (transport (P n) (P (n + 1)) (P (n + 2)) (holN P n v)) := rfl

/-- **Two corners keep the order:** after `2m` corners the ports of the first cell sit on
multiples of the ports of the last cell, first on first and second on second. -/
theorem holN_even (P : Nat → Port α) (hP : ∀ i, bracket (P i) (P (i + 1)) ≠ 0) (m : Nat) :
    holN P (2 * m) (P 0) = smulP (prodTo (fun j => rho P (2 * j)) m) (P (2 * m)) ∧
    holN P (2 * m) (P 1) = smulP (prodTo (fun j => rho P (2 * j + 1)) m) (P (2 * m + 1)) := by
  induction m with
  | zero =>
    constructor <;> (cases P 0 <;> cases P 1 <;> simp only [holN, prodTo, smulP, Port.mk.injEq] <;>
      constructor <;> grind)
  | succ m ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have h2 : 2 * (m + 1) = 2 * m + 2 := by omega
    rw [h2, holN_two, holN_two, ih1, ih2]
    obtain ⟨a1, -⟩ := two_corners (P (2*m)) (P (2*m+1)) (P (2*m+2)) (P (2*m+3)) (hP _) (hP _)
      (prodTo (fun j => rho P (2 * j)) m)
    obtain ⟨-, a2⟩ := two_corners (P (2*m)) (P (2*m+1)) (P (2*m+2)) (P (2*m+3)) (hP _) (hP _)
      (prodTo (fun j => rho P (2 * j + 1)) m)
    refine ⟨?_, ?_⟩
    · rw [a1]; rfl
    · rw [a2]; rfl

/-- **One more corner crosses them.** -/
theorem holN_odd (P : Nat → Port α) (hP : ∀ i, bracket (P i) (P (i + 1)) ≠ 0) (m : Nat) :
    holN P (2 * m + 1) (P 0) = smulP (prodTo (fun j => rho P (2 * j)) (m + 1)) (P (2 * m + 2)) ∧
    holN P (2 * m + 1) (P 1) = smulP (prodTo (fun j => rho P (2 * j + 1)) m) (P (2 * m + 1)) := by
  obtain ⟨ih1, ih2⟩ := holN_even P hP m
  show transport _ _ _ (holN P (2 * m) (P 0)) = _ ∧ transport _ _ _ (holN P (2 * m) (P 1)) = _
  rw [ih1, ih2, transport_smul, transport_port, smul_smul, transport_smul,
    transport_shared _ _ _ (hP _)]
  exact ⟨rfl, rfl⟩

theorem holN_bracket (P : Nat → Port α) (hP : ∀ i, bracket (P i) (P (i + 1)) ≠ 0) (n : Nat)
    (v w : Port α) : bracket (holN P n v) (holN P n w) = bracket v w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show bracket (transport _ _ _ (holN P n v)) (transport _ _ _ (holN P n w)) = _
    rw [transport_bracket _ _ _ (hP n) (bracket_swap_ne _ _ (hP (n + 1))), ih]

theorem bracket_smul (k l : α) (p q : Port α) :
    bracket (smulP k p) (smulP l q) = k * l * bracket p q := by
  cases p; cases q; simp only [smulP, bracket]; grind

/-- **Odd cycle: a quarter turn.** Around a closed cycle of `2m+1` cells the holonomy carries
the first port of the base cell onto the second and the second onto the first, with factors whose
product is `−1`; so `H² = −1` on both ports, whatever the ports. -/
theorem odd_cycle (P : Nat → Port α) (hP : ∀ i, bracket (P i) (P (i + 1)) ≠ 0) (m : Nat)
    (hper : ∀ i, P (i + (2 * m + 1)) = P i) :
    ∃ c d : α, holN P (2 * m + 1) (P 0) = smulP c (P 1) ∧
      holN P (2 * m + 1) (P 1) = smulP d (P 0) ∧ c * d = -1 := by
  obtain ⟨h1, h2⟩ := holN_odd P hP m
  have e1 : P (2 * m + 2) = P 1 := by rw [← hper 1]; congr 1; omega
  have e0 : P (2 * m + 1) = P 0 := by rw [← hper 0]; congr 1; omega
  rw [e1] at h1; rw [e0] at h2
  refine ⟨_, _, h1, h2, ?_⟩
  have hb := holN_bracket P hP (2 * m + 1) (P 0) (P 1)
  rw [h1, h2, bracket_smul] at hb
  have h01 := hP 0
  have : bracket (P 1) (P 0) = - bracket (P 0) (P 1) := by simp only [bracket]; grind
  rw [this] at hb
  have hinv : bracket (P 0) (P 1) * (bracket (P 0) (P 1))⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel h01
  grind

/-- **Even cycle: a boost along the base cell.** Around a closed cycle of `2m` cells the holonomy
keeps both ports of the base cell, scaling them by `c` and `1/c`, with `c` the product of the
ratios `[P (2j), P (2j+1)] / [P (2j+2), P (2j+1)]`. -/
theorem even_cycle (P : Nat → Port α) (hP : ∀ i, bracket (P i) (P (i + 1)) ≠ 0) (m : Nat)
    (hper : ∀ i, P (i + 2 * m) = P i) :
    holN P (2 * m) (P 0) = smulP (prodTo (fun j => rho P (2 * j)) m) (P 0) ∧
    holN P (2 * m) (P 1) = smulP (prodTo (fun j => rho P (2 * j + 1)) m) (P 1) ∧
    prodTo (fun j => rho P (2 * j)) m * prodTo (fun j => rho P (2 * j + 1)) m = 1 := by
  obtain ⟨h1, h2⟩ := holN_even P hP m
  have e0 : P (2 * m) = P 0 := by rw [← hper 0]; congr 1; omega
  have e1 : P (2 * m + 1) = P 1 := by rw [← hper 1]; congr 1; omega
  rw [e0] at h1; rw [e1] at h2
  refine ⟨h1, h2, ?_⟩
  have hb := holN_bracket P hP (2 * m) (P 0) (P 1)
  rw [h1, h2, bracket_smul] at hb
  have hinv : bracket (P 0) (P 1) * (bracket (P 0) (P 1))⁻¹ = 1 :=
    Lean.Grind.Field.mul_inv_cancel (hP 0)
  grind

/-! ## The existing cases are the first members -/

/-- Three ports read cyclically. -/
def cyc3 (a b c : Port α) (i : Nat) : Port α := if i % 3 = 0 then a else if i % 3 = 1 then b else c

/-- Four ports read cyclically. -/
def cyc4 (a b c d : Port α) (i : Nat) : Port α :=
  if i % 4 = 0 then a else if i % 4 = 1 then b else if i % 4 = 2 then c else d

/-- **`PortTransport`'s triangle holonomy is the three-corner case.** -/
theorem triangle_is_cycle (a b c v : Port α) : holN (cyc3 a b c) 3 v = triangleHol a b c v := by
  simp [holN, triangleHol, cyc3]

/-- **`PortTransport`'s square holonomy is the four-corner case.** -/
theorem square_is_cycle (a b c d v : Port α) : holN (cyc4 a b c d) 4 v = squareHol a b c d v := by
  simp [holN, squareHol, cyc4]

end ObeliskV6.Bridges.CycleHolonomy

