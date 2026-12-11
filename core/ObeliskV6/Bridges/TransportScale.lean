import ObeliskV6.Bridges.PortTransport

/-!
# Join: triangle holonomy is scale-blind (`H² = −1`), while square curvature sees link scales

Lean core only, over any field (`Lean.Grind.Field`). Settles the `PortTransport` scale choice from
the forced-or-chosen audit (`PortTransport` fixes `μ = 1` per link, keeping the shared port vector
rather than only its line).

**Forced:** the triangle's quarter-turn curvature (`H² = −1`) holds for every triple of nonzero link
scales `(μ, ν, ρ)`. **The stated choice:** fixing `μ = 1` (or a link-scale gauge ratio) is genuinely
required for the four-cell square's trace (`square_scale_moves`).

**The one-parameter link family.** Keeping the shared port `s` as a line (`s ↦ μ s`, `μ ≠ 0`),
sending `x` to a multiple of `y`, and keeping the bracket `[g v, g w] = [v, w]` give the unique
`SL(2)` link map
`transportMu μ x s y v = ([v, s] / (μ [y, s])) y + μ ([x, v] / [x, s]) s`
(`transportMu_shared_line`, `transportMu_port_line`, `transportMu_bracket`, `transportMu_one`).

**Proved.**
* `triangle_flips_mu`: around a triangle `{a, b} → {b, c} → {c, a} → {a, b}` with arbitrary link
  scales `(μ, ν, ρ)`, `H(a) = k_a b` and `H(b) = k_b a` with `k_a · k_b = −1` (`triangle_scales_cancel`):
  `H` itself depends on `ν / (μ ρ)`, while the product of the two exchange factors cancels every scale.
* `triangle_sq_mu`: **`H (H v) = −v` for every `(μ, ν, ρ)` (`μ, ν, ρ ≠ 0`) and every triple of
  ports with nonzero brackets.** The triangle's quarter-turn curvature (`H² = −1`) does not depend
  on the `μ = 1` choice.
* `square_scale_moves`: **the square's trace does depend on `μ`.** On the four rational ports
  `(1, 0)`, `(0, 1)`, `(1, 1)`, `(1, −1)` (all consecutive brackets nonzero), scaling the first link
  alone gives `trace2 = 5/2` at `μ = 1` and `trace2 = 2` at `μ = 2` (`5/2 ≠ 2`). So fixing a link
  calibration (or working modulo gauge `μ_j / μ_i`) is genuinely required for four-cell curvature.
-/

namespace ObeliskV6.Bridges.TransportScale

open Obelisk.ExteriorField
open ObeliskV6.Bridges.PortTransport

section GeneralField

variable {α : Type} [Lean.Grind.Field α]

/-- Transport from `{x, s}` to `{y, s}` scaling the shared port by `μ`:
`v ↦ ([v, s] / (μ [y, s])) y + μ ([x, v] / [x, s]) s`. -/
def transportMu (μ : α) (x s y : Port α) (v : Port α) : Port α :=
  addP (smulP (bracket v s / (μ * bracket y s)) y) (smulP (μ * (bracket x v / bracket x s)) s)

/-- At `μ = 1`, `transportMu` is `PortTransport.transport`. -/
theorem transportMu_one (x s y v : Port α) :
    transportMu 1 x s y v = transport x s y v := by
  cases x; cases s; cases y; cases v
  simp only [transportMu, transport, addP, smulP, bracket, Port.mk.injEq]
  constructor <;> grind

/-- `transportMu` scales the shared port vector `s` by `μ` (keeping its line). -/
theorem transportMu_shared_line (μ : α) (x s y : Port α) (hx : bracket x s ≠ 0) :
    transportMu μ x s y s = smulP μ s := by
  have h : bracket x s * (bracket x s)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hx
  cases x; cases s; cases y
  simp only [transportMu, addP, smulP, bracket, Port.mk.injEq] at *
  constructor <;> grind

/-- `transportMu` sends `x` onto the line of `y` with factor `[x, s] / (μ [y, s])`. -/
theorem transportMu_port_line (μ : α) (x s y : Port α) :
    transportMu μ x s y x = smulP (bracket x s / (μ * bracket y s)) y := by
  cases x; cases s; cases y
  simp only [transportMu, addP, smulP, bracket, Port.mk.injEq]
  constructor <;> grind

/-- `transportMu` keeps the bracket (`det = 1`) for every `μ ≠ 0`. -/
theorem transportMu_bracket (μ : α) (x s y : Port α) (hμ : μ ≠ 0)
    (hx : bracket x s ≠ 0) (hy : bracket y s ≠ 0) (v w : Port α) :
    bracket (transportMu μ x s y v) (transportMu μ x s y w) = bracket v w := by
  have e0 : μ * μ⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hμ
  have e1 : bracket x s * (bracket x s)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hx
  have e2 : bracket y s * (bracket y s)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hy
  cases x; cases s; cases y; cases v; cases w
  simp only [transportMu, addP, smulP, bracket] at *
  grind

/-- Additivity of `transportMu` in `v`. -/
theorem transportMu_add (μ : α) (x s y v w : Port α) :
    transportMu μ x s y (addP v w) =
      addP (transportMu μ x s y v) (transportMu μ x s y w) := by
  cases x; cases s; cases y; cases v; cases w
  simp only [transportMu, addP, smulP, bracket, Port.mk.injEq]
  constructor <;> grind

/-- Homogeneity of `transportMu` in `v`. -/
theorem transportMu_smul (μ : α) (x s y : Port α) (k : α) (v : Port α) :
    transportMu μ x s y (smulP k v) = smulP k (transportMu μ x s y v) := by
  cases x; cases s; cases y; cases v
  simp only [transportMu, addP, smulP, bracket, Port.mk.injEq]
  constructor <;> grind

/-! ## Triangle holonomy with arbitrary link scales -/

/-- Holonomy round `{a, b} → {b, c} → {c, a} → {a, b}` with link scales `(μ, ν, ρ)`. -/
def triangleHolMu (μ ν ρ : α) (a b c : Port α) (v : Port α) : Port α :=
  transportMu ρ c a b (transportMu ν b c a (transportMu μ a b c v))

theorem triangleHolMu_add (μ ν ρ : α) (a b c v w : Port α) :
    triangleHolMu μ ν ρ a b c (addP v w) =
      addP (triangleHolMu μ ν ρ a b c v) (triangleHolMu μ ν ρ a b c w) := by
  simp only [triangleHolMu, transportMu_add]

theorem triangleHolMu_smul (μ ν ρ : α) (a b c : Port α) (k : α) (v : Port α) :
    triangleHolMu μ ν ρ a b c (smulP k v) = smulP k (triangleHolMu μ ν ρ a b c v) := by
  simp only [triangleHolMu, transportMu_smul]

/-- The exchange scalar carrying `a` onto `b` around the scaled triangle. -/
def ka (μ ν ρ : α) (a b c : Port α) : α :=
  (bracket a b / (μ * bracket c b)) * ν * (bracket c a / (ρ * bracket b a))

/-- The exchange scalar carrying `b` onto `a` around the scaled triangle. -/
def kb (μ ν ρ : α) (a b c : Port α) : α :=
  μ * (bracket b c / (ν * bracket a c)) * ρ

private theorem smulP_mul (k l : α) (p : Port α) : smulP k (smulP l p) = smulP (k * l) p := by
  cases p; simp only [smulP, Port.mk.injEq]; constructor <;> grind

private theorem smulP_neg_one (p : Port α) : smulP (-1) p = negP p := by
  cases p; simp only [smulP, negP, Port.mk.injEq]; constructor <;> grind

private theorem addP_negP (p q : Port α) : addP (negP p) (negP q) = negP (addP p q) := by
  cases p; cases q; simp only [addP, negP, Port.mk.injEq]; constructor <;> grind

private theorem smulP_negP (k : α) (p : Port α) : smulP k (negP p) = negP (smulP k p) := by
  cases p; simp only [smulP, negP, Port.mk.injEq]; constructor <;> grind

/-- Around the scaled triangle, `H(a) = ka · b` and `H(b) = kb · a`. -/
theorem triangle_flips_mu (μ ν ρ : α) (a b c : Port α)
    (hab : bracket a b ≠ 0) (hbc : bracket b c ≠ 0) (hca : bracket c a ≠ 0) :
    triangleHolMu μ ν ρ a b c a = smulP (ka μ ν ρ a b c) b ∧
      triangleHolMu μ ν ρ a b c b = smulP (kb μ ν ρ a b c) a := by
  constructor
  · simp only [triangleHolMu, ka]
    rw [transportMu_port_line μ a b c,
      transportMu_smul ν b c a, transportMu_shared_line ν b c a hbc, smulP_mul,
      transportMu_smul ρ c a b, transportMu_port_line ρ c a b, smulP_mul]
  · simp only [triangleHolMu, kb]
    rw [transportMu_shared_line μ a b c hab,
      transportMu_smul ν b c a, transportMu_port_line ν b c a, smulP_mul,
      transportMu_smul ρ c a b, transportMu_shared_line ρ c a b hca, smulP_mul]

/-- The product of the two exchange scalars is `−1`, cancelling `(μ, ν, ρ)`. -/
theorem triangle_scales_cancel (μ ν ρ : α) (a b c : Port α)
    (hμ : μ ≠ 0) (hν : ν ≠ 0) (hρ : ρ ≠ 0)
    (hab : bracket a b ≠ 0) (hbc : bracket b c ≠ 0) (hca : bracket c a ≠ 0) :
    ka μ ν ρ a b c * kb μ ν ρ a b c = -1 := by
  have hba : bracket b a ≠ 0 := fun h => hab (by cases a; cases b; simp only [bracket] at h ⊢; grind)
  have hcb : bracket c b ≠ 0 := fun h => hbc (by cases b; cases c; simp only [bracket] at h ⊢; grind)
  have hac : bracket a c ≠ 0 := fun h => hca (by cases c; cases a; simp only [bracket] at h ⊢; grind)
  have u1 : μ * μ⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hμ
  have u2 : ν * ν⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hν
  have u3 : ρ * ρ⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hρ
  have e1 : bracket b a * (bracket b a)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hba
  have e2 : bracket c b * (bracket c b)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hcb
  have e3 : bracket a c * (bracket a c)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hac
  have s1 : bracket b a = -bracket a b := by cases a; cases b; simp only [bracket]; grind
  have s2 : bracket c b = -bracket b c := by cases b; cases c; simp only [bracket]; grind
  have s3 : bracket a c = -bracket c a := by cases c; cases a; simp only [bracket]; grind
  simp only [ka, kb]
  grind

/-- Decomposition of any vector `v` in the basis `{a, b}` when `[a, b] ≠ 0`. -/
theorem basis_decomp (a b v : Port α) (hab : bracket a b ≠ 0) :
    v = addP (smulP (bracket v b / bracket a b) a) (smulP (bracket a v / bracket a b) b) := by
  have e : bracket a b * (bracket a b)⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel hab
  cases a; cases b; cases v
  simp only [addP, smulP, bracket, Port.mk.injEq] at *
  constructor <;> grind

/-- **Triangle curvature is independent of link scales:** `H (H v) = −v` for all `μ, ν, ρ ≠ 0`. -/
theorem triangle_sq_mu (μ ν ρ : α) (a b c : Port α)
    (hμ : μ ≠ 0) (hν : ν ≠ 0) (hρ : ρ ≠ 0)
    (hab : bracket a b ≠ 0) (hbc : bracket b c ≠ 0) (hca : bracket c a ≠ 0) (v : Port α) :
    triangleHolMu μ ν ρ a b c (triangleHolMu μ ν ρ a b c v) = negP v := by
  obtain ⟨ha, hb⟩ := triangle_flips_mu μ ν ρ a b c hab hbc hca
  have hprod := triangle_scales_cancel μ ν ρ a b c hμ hν hρ hab hbc hca
  have hHa : triangleHolMu μ ν ρ a b c (triangleHolMu μ ν ρ a b c a) = negP a := by
    rw [ha, triangleHolMu_smul, hb, smulP_mul, hprod, smulP_neg_one]
  have hHb : triangleHolMu μ ν ρ a b c (triangleHolMu μ ν ρ a b c b) = negP b := by
    rw [hb, triangleHolMu_smul, ha, smulP_mul, Lean.Grind.CommRing.mul_comm, hprod, smulP_neg_one]
  have hv := basis_decomp a b v hab
  calc triangleHolMu μ ν ρ a b c (triangleHolMu μ ν ρ a b c v)
      = triangleHolMu μ ν ρ a b c (triangleHolMu μ ν ρ a b c
          (addP (smulP (bracket v b / bracket a b) a) (smulP (bracket a v / bracket a b) b))) := by
        rw [← hv]
    _ = negP v := by
        rw [triangleHolMu_add, triangleHolMu_add,
          triangleHolMu_smul, triangleHolMu_smul,
          triangleHolMu_smul, triangleHolMu_smul,
          hHa, hHb, smulP_negP, smulP_negP, addP_negP, ← hv]

/-! ## Square holonomy with arbitrary link scales -/

/-- Holonomy round `{a, b} → {b, c} → {c, d} → {d, a} → {a, b}` with link scales `(μ, ν, ρ, σ)`. -/
def squareHolMu (μ ν ρ σ : α) (a b c d : Port α) (v : Port α) : Port α :=
  transportMu σ d a b (transportMu ρ c d a (transportMu ν b c d (transportMu μ a b c v)))

end GeneralField

/-! ## Witness: the square's trace moves with `μ` -/

def pA : Port Rat := ⟨1, 0⟩
def pB : Port Rat := ⟨0, 1⟩
def pC : Port Rat := ⟨1, 1⟩
def pD : Port Rat := ⟨1, -1⟩

/-- All four consecutive brackets around `(pA, pB, pC, pD)` are nonzero (`1, −1, −2, 1`). -/
theorem witness_brackets_nonzero :
    bracket pA pB = 1 ∧ bracket pB pC = -1 ∧ bracket pC pD = -2 ∧ bracket pD pA = 1 := by
  simp only [pA, pB, pC, pD, bracket]
  grind

/-- **The square sees the link scale:** `trace2` on `(pA, pB, pC, pD)` is `5/2` at `μ = 1` and `2`
at `μ = 2` (with the other three link scales at `1`). -/
theorem square_scale_moves :
    trace2 (squareHolMu (1 : Rat) 1 1 1 pA pB pC pD) = 5 / 2 ∧
      trace2 (squareHolMu (2 : Rat) 1 1 1 pA pB pC pD) = 2 ∧
      trace2 (squareHolMu (1 : Rat) 1 1 1 pA pB pC pD) ≠
        trace2 (squareHolMu (2 : Rat) 1 1 1 pA pB pC pD) := by
  simp only [trace2, squareHolMu, transportMu, addP, smulP, bracket, pA, pB, pC, pD]
  grind

end ObeliskV6.Bridges.TransportScale
