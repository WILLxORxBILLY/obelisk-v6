
/-! **Carried into v6** from obelisk-v5 `Obelisk/Bridges/ArchimedesChart.lean` (main `cfbdb4f`). Proofs unchanged; only imports changed, and names that v6 had already defined are taken from v6. Adds a metric and a volume: a chart of the cells onto a half-ball. -/
/-
Archimedes chart of the cell domain: self-contained Lean 4.34 core file (no imports).
Coordinates as in the v5 dictionary: x = 1 - h is depth below the point A, y = r is radius.
A cell is 0 < x ≤ y ≤ 1. All statements are polynomial identities or short case analyses
over `Rat`; the measure-theoretic readings are in the accompanying report, not here.
-/
namespace Obelisk.ArchimedesChart

/-- Squared cylindrical radius of the image of the cell (x, y) under the Archimedes chart Ψ:
the point at depth x below A whose distance from A is y. -/
def chartSq (x y : Rat) : Rat := y^2 - x^2

/-- Ψ(P) lies at distance y from A: squared cylindrical radius plus squared depth is y². -/
theorem chart_distance (x y : Rat) : chartSq x y + x^2 = y^2 := by
  unfold chartSq; grind

/-- Both setpoints go to the axis: P_r has (depth, radius) = (x, x), P_v has (y, y). -/
theorem chart_setpoints (x y : Rat) : chartSq x x = 0 ∧ chartSq y y = 0 := by
  unfold chartSq; constructor <;> grind

/-- The image of a cell lies in the closed unit ball about A, below A. -/
theorem chart_in_half_ball (x y : Rat) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    0 ≤ chartSq x y ∧ chartSq x y + x^2 ≤ 1 := by
  unfold chartSq
  have a : 0 ≤ (y - x) * (y + x) := Rat.mul_nonneg (by grind) (by grind)
  have b : 0 ≤ (1 - y) * (1 + y) := Rat.mul_nonneg (by grind) (by grind)
  constructor <;> grind

/-- Hat-box theorem in volume form. At every depth z the shell between A-distances y₁ and y₂
has slice area π(y₂² − y₁²), independent of z, and equal to the area of the exterior annulus
between radii y₁ and y₂ at that depth (units of π). -/
theorem shell_slice_hatbox (z y₁ y₂ : Rat) :
    chartSq z y₂ - chartSq z y₁ = y₂^2 - y₁^2 := by
  unfold chartSq; grind

/-- The only axis-centred round ball whose depth slices match the cell slices π(1 − x²) at every
cell depth is the unit ball centred at A. (Ball centre at depth c, squared radius R2.) -/
theorem slice_ball_unique (c R2 : Rat) :
    (∀ x : Rat, 0 < x → x ≤ 1 → R2 - (x - c)^2 = 1 - x^2) ↔ (c = 0 ∧ R2 = 1) := by
  constructor
  · intro h
    have h1 := h 1 (by decide +kernel) (by decide +kernel)
    have h2 := h (1/2) (by decide +kernel) (by decide +kernel)
    grind
  · rintro ⟨rfl, rfl⟩ x _ _; grind

/-- Slope family. At slope m the cell slice has area π m²(1 − x²) (outer cylinder at r = m).
With depth weighted by c in the metric dr² + c·dh², the slices are those of a metric-round
ball about A exactly when c = m². -/
theorem slope_slices_round (m c R2 : Rat) :
    (∀ x : Rat, 0 < x → x ≤ 1 → m^2 * (1 - x^2) = R2 - c * x^2) ↔ (R2 = m^2 ∧ c = m^2) := by
  constructor
  · intro h
    have h1 := h 1 (by decide +kernel) (by decide +kernel)
    have h2 := h (1/2) (by decide +kernel) (by decide +kernel)
    grind
  · rintro ⟨rfl, rfl⟩ x _ _; grind

theorem euclidean_round_iff (m : Rat) (hm : 0 < m) :
    (∀ x : Rat, 0 < x → x ≤ 1 → m^2 * (1 - x^2) = m^2 - x^2) ↔ m = 1 := by
  constructor
  · intro h
    have h1 := h (1/2) (by decide +kernel) (by decide +kernel)
    have e : (m - 1) * (m + 1) = 0 := by grind
    rcases Rat.mul_eq_zero.mp e with e | e <;> grind
  · rintro rfl x _ _; grind

/-- Equal arms measured in the metric dr² + c·dh². At slope m the radial arm is m·d and the
vertical arm is d (departure d). Their metric lengths agree exactly when m² = c: the same
condition as self-duality of the signed slice under the pairing r·s + c·D·E. -/
theorem metric_equal_arms_iff (m c d : Rat) (hd : d ≠ 0) :
    (m * d)^2 = c * d^2 ↔ m^2 = c := by
  constructor
  · intro h
    have e : (m^2 - c) * (d^2) = 0 := by grind
    rcases Rat.mul_eq_zero.mp e with e | e
    · grind
    · exact absurd (by grind : d * d = 0) (fun z => hd (by rcases Rat.mul_eq_zero.mp z with z | z <;> exact z))
  · intro h; grind

/-- Mirror link. The positive block at a point of depth t and horizontal coordinates (a, b)
is ½[[t + a, b], [b, t − a]]. At a cell of depth x and radius y (a = y·co, b = y·si) its
determinant is (x² − y²)/4; at the mirror partner (depth y, radius x) it is (y² − x²)/4. -/
def blockDet (t a b : Rat) : Rat := ((t + a) / 2) * ((t - a) / 2) - (b / 2)^2

theorem block_det_mirror_odd (x y co si : Rat) (unit : co^2 + si^2 = 1) :
    blockDet x (y * co) (y * si) = (x^2 - y^2) / 4 ∧
    blockDet y (x * co) (x * si) = (y^2 - x^2) / 4 ∧
    blockDet y (x * co) (x * si) = - blockDet x (y * co) (y * si) := by
  unfold blockDet
  refine ⟨?_, ?_, ?_⟩ <;> grind

/-- The coherence of the chart state equals the partner determinant. Chart state: Bloch
vector with z = x and transverse components (u, w), u² + w² = y² − x². Its squared
off-diagonal |ρ₀₁|² is (u² + w²)/4. -/
theorem coherence_eq_partner_det (x y u w co si : Rat) (unit : co^2 + si^2 = 1)
    (chart : u^2 + w^2 + x^2 = y^2) :
    (u^2 + w^2) / 4 = blockDet y (x * co) (x * si) := by
  unfold blockDet; grind

/-- Gelfand–Tsetlin form. For a 2×2 Hermitian matrix [[μ, b₁ + i b₂], [b₁ − i b₂, ν]] with
eigenvalues λ₁, λ₂ (given by their sum and product), the squared off-diagonal entry is the
product of the two interlacing gaps (λ₁ − μ)(μ − λ₂). -/
theorem offdiag_eq_gap_product (μ ν b₁ b₂ l₁ l₂ : Rat)
    (sum : l₁ + l₂ = μ + ν) (prod : l₁ * l₂ = μ * ν - (b₁^2 + b₂^2)) :
    b₁^2 + b₂^2 = (l₁ - μ) * (μ - l₂) := by
  grind

/-- The cell as a GT pattern for the chart state (trace 1): λ₁ = (1+y)/2, λ₂ = (1−y)/2,
μ = (1+x)/2. Its interlacing gaps are (y − x)/2 and (y + x)/2, and these are exactly the two
eigenvalues of the partner block: both are roots of its characteristic polynomial. -/
theorem partner_eigenvalues_are_gaps (x y co si : Rat) (unit : co^2 + si^2 = 1) :
    let l₁ := (1 + y) / 2; let l₂ := (1 - y) / 2; let μ := (1 + x) / 2
    let charPoly := fun e : Rat =>
      ((y + x * co) / 2 - e) * ((y - x * co) / 2 - e) - (x * si / 2)^2
    charPoly (l₁ - μ) = 0 ∧ charPoly (μ - l₂) = 0 := by
  intro l₁ l₂ μ charPoly
  simp only [charPoly, l₁, l₂, μ]
  constructor <;> grind

/-- The cell inequalities are the upper half of GT interlacing with nonnegative spectrum. -/
theorem cell_iff_upper_gt (x y : Rat) :
    (0 < x ∧ x ≤ y ∧ y ≤ 1) ↔
      ((1 + y) / 2 + (1 - y) / 2) / 2 < (1 + x) / 2 ∧ (1 + x) / 2 ≤ (1 + y) / 2 ∧
        0 ≤ (1 - y) / 2 := by
  constructor <;> intro h <;> grind

/-- Joint (j, m) law in product form. Cell volume per unit angle of the box
x₁ ≤ x ≤ x₂, y₁ ≤ y ≤ y₂ (inside the cell domain) is (x₂ − x₁)·(y₂² − y₁²)/2: a product of a
length in m = x and a function of j = y. Hence m is uniform given j (the hat-box kernel). -/
def cellBox (x₁ x₂ y₁ y₂ : Rat) : Rat := (x₂ - x₁) * (y₂^2 - y₁^2) / 2

theorem cellBox_additive_in_m (x₁ x₂ x₃ y₁ y₂ : Rat) :
    cellBox x₁ x₃ y₁ y₂ = cellBox x₁ x₂ y₁ y₂ + cellBox x₂ x₃ y₁ y₂ := by
  unfold cellBox; grind

theorem cellBox_translation_invariant_in_m (x₁ x₂ y₁ y₂ t : Rat) :
    cellBox (x₁ + t) (x₂ + t) y₁ y₂ = cellBox x₁ x₂ y₁ y₂ := by
  unfold cellBox; grind

/-- Flat rival in oscillator coordinates. With n_a = j + m and n_b = j − m the cell condition
0 < m ≤ j becomes 0 ≤ n_b < n_a, and the linear change has constant Jacobian. -/
theorem flat_is_quadrant (j m : Rat) :
    (0 < m ∧ m ≤ j) ↔ (0 ≤ j - m ∧ j - m < j + m) := by
  constructor <;> intro h <;> grind

/-- Isometries of an interval: a map g of [a, b] (a < b) preserving all squared distances is
q ↦ g a + (q − a) or q ↦ g a − (q − a). On a depth slice in squared-radius coordinates this
leaves exactly the Archimedes shift and the inside-out flip. -/
theorem interval_isometry (g : Rat → Rat) (a b : Rat) (hab : a < b)
    (iso : ∀ p q, a ≤ p → p ≤ b → a ≤ q → q ≤ b → (g p - g q)^2 = (p - q)^2) :
    (∀ q, a ≤ q → q ≤ b → g q = g a + (q - a)) ∨
    (∀ q, a ≤ q → q ≤ b → g q = g a - (q - a)) := by
  have sq (u v : Rat) (h : u^2 = v^2) : u = v ∨ u = -v := by
    have e : (u - v) * (u + v) = 0 := by grind
    rcases Rat.mul_eq_zero.mp e with e | e
    · left; grind
    · right; grind
  have hb := sq _ _ (iso b a (by grind) (by grind) (by grind) (by grind))
  rcases hb with hb | hb
  · left
    intro q hq1 hq2
    have h1 := sq _ _ (iso q a hq1 hq2 (by grind) (by grind))
    have h2 := sq _ _ (iso q b hq1 hq2 (by grind) (by grind))
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> grind
  · right
    intro q hq1 hq2
    have h1 := sq _ _ (iso q a hq1 hq2 (by grind) (by grind))
    have h2 := sq _ _ (iso q b hq1 hq2 (by grind) (by grind))
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> grind

end Obelisk.ArchimedesChart