import ObeliskV6.Analysis.Substrate.PairingMirrors

/-!
# Four distinctions on a projective line: anticommutation, the round form, and ports

Source: an agent derivation Will shared on 10 December 2026, "the emergent cone" (kept privately
on obelisk-v5 branch `archive/v6-private-notes-20261207`, `emergent-cone/`). It starts from the
four distinctions (is, is not, both, neither) and the two dualities (is ↔ is not, both ↔ neither),
places the four on a real projective line, and asks each duality to be a projectivity that
exchanges its own pair and fixes the two points of the other pair. This file proves the
algebraic steps of that derivation and joins them to the pairing space of `PairingSpace` and
`PairingMirrors`.

Added structure, none of it from `Obelisk/Primitives.lean`: the real projective line, its
projectivities and their linear lifts (real 2 × 2 matrices). Coordinates: is = `[1:0]`,
is not = `[0:1]`, both = `[1:1]`, and neither = `[1:c]`, `c` unknown.

Proved
- `harmonic_forced`: a projectivity that fixes `[1:0]` and `[0:1]` and swaps `[1:1]` with
  `[1:c]`, `c ≠ 1`, forces `c = −1`. The four distinctions form a harmonic quadruple.
- `lift_fixing_pair_is_Z`, `lift_fixing_other_pair_is_X`: the only linear lifts of the two
  dualities are the multiples of `Z = axisOp 1 0` and of `X = axisOp 0 1`.
- `lifts_anticommute`, `XZ_sq`: every pair of such lifts anticommutes, and `(XZ)² = −1`. The two
  dualities commute as projectivities and anticommute as matrices: a projective representation
  of the Klein four-group with a nontrivial sign (compare `ObeliskV6.Cocycles.Z2xZ2`).
- `invariant_form_scalar`: a symmetric form invariant under both lifts is a multiple of the
  identity. Roundness, and the right angle between the two pairs of lines, are forced.
- `swap_other_pair_iff`, `ising_selects_harmonic`: join with `PairingMirrors`. For a line with
  two fusion channels and quantum dimension `d`, the channel sign of one pairing exchanges the
  two channels of the other pairing exactly when `d² = 2`. So the requirement above holds on
  the pairing space of the Ising line and of no other line in that family.
- Ports: for the symmetric operator `Q = [[t + z, x], [x, t − z]]` (`pairingOp (t, z, x)`), the
  vectors `w` with `wᵀ Q w = 0`. `port_disc`: the discriminant is `−4 det Q`.
  `interior_no_port` (`det Q > 0`: no port), `boundary_one_port` (`det Q = 0`, `Q ≠ 0`: one port
  line), `exterior_two_ports` (`det Q < 0`: two port lines), `apex_every_port` (`Q = 0`).
- Tangency (`tangent_unit`, `tangent_level`, `tangent_on_boundary`, `tangent_orthogonal`,
  `tangent_gap_sq`): for an exterior response `v = (x, z)` with `x² + z² = R > t² > 0`, the two
  probes `u± = (t v ± √(R − t²) J v)/R` are unit, have response `t`, give contacts `p± = t u±`
  on the boundary `|p| = t`, with `(v − p±) · p± = 0`, and `|p₊ − p₋|² = 4 t² (R − t²)/R`, which
  goes to `0` as `R → t²`. So two contacts outside, one on the boundary, none inside.

Not proved here, from the same derivation (see `OPEN.md`): the Fisher–Bures hemisphere and the
curvature `1/2` of the cone surface (these need equal normalisation of the two channels, which is
`Obelisk.ScaleGauge`'s unit choice); the agreement of all strictly Schur-concave spectral
entropies on the boundary; the different fundamental groups of the two regions and the lifted
exchange whose projection is a non-invertible relation.
-/

namespace Obelisk.Substrate.Harmonic

open Matrix Obelisk.Substrate

/-- A projectivity `x ↦ k x` (it fixes `0` and `∞`) that swaps `1` and `c ≠ 1` forces `c = −1`. -/
theorem harmonic_forced (k c : ℝ) (h1 : k * 1 = c) (hc : k * c = 1) (hne : c ≠ 1) : c = -1 := by
  have hk : k = c := by linarith
  subst hk
  have : (k - 1) * (k + 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp this with h | h
  · exact absurd (by linarith) hne
  · linarith

/-- A linear map that keeps the lines `[1:0]`, `[0:1]` and sends `(1, 1)` onto the line of
`(1, −1)` is a multiple of `Z`. -/
theorem lift_fixing_pair_is_Z (M : Matrix (Fin 2) (Fin 2) ℝ) (h01 : M 0 1 = 0) (h10 : M 1 0 = 0)
    (μ : ℝ) (hswap : M *ᵥ ![1, 1] = μ • ![1, -1]) : M = M 0 0 • axisOp 1 0 := by
  have e0 := congrFun hswap 0
  have e1 := congrFun hswap 1
  simp [mulVec, dotProduct, Fin.sum_univ_two, h01, h10] at e0 e1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [axisOp, h01, h10]; linarith

/-- A linear map that keeps the lines `[1:1]`, `[1:−1]` and sends `(1, 0)` onto the line of
`(0, 1)` is a multiple of `X`. -/
theorem lift_fixing_other_pair_is_X (M : Matrix (Fin 2) (Fin 2) ℝ)
    (α β : ℝ) (hp : M *ᵥ ![1, 1] = α • ![1, 1]) (hm : M *ᵥ ![1, -1] = β • ![1, -1])
    (μ : ℝ) (hswap : M *ᵥ ![1, 0] = μ • ![0, 1]) : M = M 0 1 • axisOp 0 1 := by
  have p0 := congrFun hp 0; have p1 := congrFun hp 1
  have m0 := congrFun hm 0; have m1 := congrFun hm 1
  have s0 := congrFun hswap 0; have s1 := congrFun hswap 1
  simp [mulVec, dotProduct, Fin.sum_univ_two] at p0 p1 m0 m1 s0 s1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [axisOp] <;> linarith

/-- Every pair of lifts anticommutes. -/
theorem lifts_anticommute (a b : ℝ) :
    (a • axisOp 1 0) * (b • axisOp 0 1) = -((b • axisOp 0 1) * (a • axisOp 1 0)) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [axisOp, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- The product of the two lifts squares to `−1`. -/
theorem XZ_sq : (axisOp 0 1 * axisOp 1 0) * (axisOp 0 1 * axisOp 1 0) = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [axisOp, Matrix.mul_apply, Fin.sum_univ_two]

/-- A symmetric form invariant under both lifts is a multiple of the identity. -/
theorem invariant_form_scalar (G : Matrix (Fin 2) (Fin 2) ℝ) (hs : Gᵀ = G)
    (hX : (axisOp 0 1)ᵀ * G * axisOp 0 1 = G) (hZ : (axisOp 1 0)ᵀ * G * axisOp 1 0 = G) :
    G = G 0 0 • 1 := by
  have x00 := congrFun (congrFun hX 0) 0
  have z01 := congrFun (congrFun hZ 0) 1
  have s := congrFun (congrFun hs 0) 1
  simp [axisOp, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply] at x00 z01 s
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> linarith

/-- `Z (u Z + v X) Z = −(u Z + v X)` exactly when `u = 0`. -/
theorem swap_other_pair_iff (u v : ℝ) :
    axisOp 1 0 * axisOp u v * axisOp 1 0 = -(axisOp u v) ↔ u = 0 := by
  constructor
  · intro h
    have := congrFun (congrFun h 0) 0
    simp [axisOp, Matrix.mul_apply, Fin.sum_univ_two] at this
    linarith
  · intro hu
    subst hu
    ext i j
    fin_cases i <;> fin_cases j <;> simp [axisOp, Matrix.mul_apply, Fin.sum_univ_two]

/-- On the pairing space of a line with quantum dimension `d`, the channel sign `Z` of the first
pairing exchanges the two channels of the second pairing (whose sign is
`recouplingOf d s * Z * recouplingOf d s`) exactly when `d² = 2`. -/
theorem ising_selects_harmonic (d s : ℝ) (hd : d ≠ 0) (hs : s ^ 2 = d ^ 2 - 1) :
    axisOp 1 0 * (recouplingOf d s * axisOp 1 0 * recouplingOf d s) * axisOp 1 0 =
        -(recouplingOf d s * axisOp 1 0 * recouplingOf d s) ↔ d ^ 2 = 2 := by
  rw [recouplingOf_conj d s hd hs, swap_other_pair_iff]
  have hd2 : d ^ 2 ≠ 0 := pow_ne_zero 2 hd
  constructor
  · intro h
    field_simp at h
    linarith
  · intro h
    rw [h]; norm_num

/-! ### Ports: the isotropic directions of the configuration -/

/-- The binary quadratic form of `pairingOp (t, z, x) = [[t + z, x], [x, t − z]]`. -/
def portForm (t z x u v : ℝ) : ℝ := (t + z) * u ^ 2 + 2 * x * u * v + (t - z) * v ^ 2

theorem portForm_eq (t z x u v : ℝ) :
    portForm t z x u v = ![u, v] ⬝ᵥ (pairingOp (t, z, x) *ᵥ ![u, v]) := by
  simp [portForm, pairingOp, mulVec, dotProduct, Fin.sum_univ_two]; ring

theorem port_disc (t z x : ℝ) :
    (2 * x) ^ 2 - 4 * (t + z) * (t - z) = -4 * (pairingOp (t, z, x)).det := by
  simp [pairingOp, Matrix.det_fin_two]; ring

/-- Interior (`det Q > 0`): no port. -/
theorem interior_no_port (t z x : ℝ) (h : 0 < (pairingOp (t, z, x)).det) (u v : ℝ)
    (hw : portForm t z x u v = 0) : u = 0 ∧ v = 0 := by
  simp [pairingOp, Matrix.det_fin_two] at h
  have key : (t + z) * portForm t z x u v =
      ((t + z) * u + x * v) ^ 2 + ((t + z) * (t - z) - x * x) * v ^ 2 := by
    simp [portForm]; ring
  rw [hw, mul_zero] at key
  have hv : v = 0 := by
    have h1 : 0 ≤ ((t + z) * u + x * v) ^ 2 := sq_nonneg _
    have h2 : ((t + z) * (t - z) - x * x) * v ^ 2 = 0 := by nlinarith [sq_nonneg v]
    rcases mul_eq_zero.mp h2 with h3 | h3
    · linarith
    · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h3
  subst hv
  have htz : t + z ≠ 0 := by
    intro h0; rw [h0] at h; nlinarith [sq_nonneg x]
  simp [portForm] at hw
  rcases hw with h0 | h0
  · exact absurd h0 htz
  · exact ⟨h0, rfl⟩

/-- Exterior (`det Q < 0`): two port lines. -/
theorem exterior_two_ports (t z x : ℝ) (h : (pairingOp (t, z, x)).det < 0) :
    ∃ p q : ℝ × ℝ, portForm t z x p.1 p.2 = 0 ∧ portForm t z x q.1 q.2 = 0 ∧
      p.1 * q.2 - p.2 * q.1 ≠ 0 := by
  simp [pairingOp, Matrix.det_fin_two] at h
  set D := x * x - (t + z) * (t - z) with hD
  have hDpos : 0 < D := by linarith
  by_cases htz : t + z = 0
  · have hx : x ≠ 0 := by
      intro hx0; rw [hx0, htz] at hD; simp at hD; linarith
    refine ⟨(1, 0), (t - z, -2 * x), ?_, ?_, ?_⟩
    · simp [portForm]
      have : t + z = 0 := htz
      nlinarith [this]
    · simp [portForm]; rw [show t + z = 0 from htz]; ring
    · simp; exact hx
  · have hs := Real.sq_sqrt hDpos.le
    have hsq : 0 < Real.sqrt D := Real.sqrt_pos.mpr hDpos
    refine ⟨(-x + Real.sqrt D, t + z), (-x - Real.sqrt D, t + z), ?_, ?_, ?_⟩
    · simp only [portForm]; linear_combination (t + z) * hs + (t + z) * hD
    · simp only [portForm]; linear_combination (t + z) * hs + (t + z) * hD
    · simp only
      have : (-x + Real.sqrt D) * (t + z) - (t + z) * (-x - Real.sqrt D) =
          2 * Real.sqrt D * (t + z) := by ring
      rw [this]
      exact mul_ne_zero (mul_ne_zero two_ne_zero hsq.ne') htz

/-- Boundary (`det Q = 0`, `Q ≠ 0`): one port line. -/
theorem boundary_one_port (t z x : ℝ) (h : (pairingOp (t, z, x)).det = 0)
    (hQ : (t, z, x) ≠ (0, 0, 0)) :
    ∃ w : ℝ × ℝ, w ≠ (0, 0) ∧ ∀ u v, portForm t z x u v = 0 ↔ u * w.2 - v * w.1 = 0 := by
  simp [pairingOp, Matrix.det_fin_two] at h
  by_cases htz : t + z = 0
  · have hx : x = 0 := by
      have hxx : x * x = 0 := by rw [htz, zero_mul] at h; linarith
      exact mul_self_eq_zero.mp hxx
    have htz' : t - z ≠ 0 := by
      intro h0; apply hQ
      have ht : t = 0 := by linarith
      have hz : z = 0 := by linarith
      simp [ht, hz, hx]
    refine ⟨(1, 0), by simp, fun u v => ?_⟩
    simp [portForm, hx, htz]
    intro h0; exact absurd h0 htz'
  · refine ⟨(-x, t + z), by simp [htz], fun u v => ?_⟩
    have key : (t + z) * portForm t z x u v = ((t + z) * u + x * v) ^ 2 := by
      simp only [portForm]; nlinarith [h]
    constructor
    · intro h0
      rw [h0, mul_zero] at key
      have : (t + z) * u + x * v = 0 := by
        have := key.symm; exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
      simp only; linarith
    · intro h0
      simp only at h0
      have : (t + z) * u + x * v = 0 := by linarith
      rw [this] at key
      have : (t + z) * portForm t z x u v = 0 := by rw [key]; ring
      rcases mul_eq_zero.mp this with h1 | h1
      · exact absurd h1 htz
      · exact h1

/-- The apex (`Q = 0`): every direction is a port. -/
theorem apex_every_port (u v : ℝ) : portForm 0 0 0 u v = 0 := by simp [portForm]

/-! ### The two tangent contacts of an exterior response -/

section Tangency

variable (x z t : ℝ)

/-- `R = x² + z²`, `s = √(R − t²)`. -/
noncomputable def tR : ℝ := x ^ 2 + z ^ 2
noncomputable def tS : ℝ := Real.sqrt (tR x z - t ^ 2)

/-- The two probes `u± = (t v ± s J v)/R`, `J (x, z) = (−z, x)`. -/
noncomputable def probe (σ : ℝ) : ℝ × ℝ :=
  ((t * x - σ * tS x z t * z) / tR x z, (t * z + σ * tS x z t * x) / tR x z)

variable {x z t}

theorem tangent_unit (hR : t ^ 2 < tR x z) (σ : ℝ) (hσ : σ ^ 2 = 1) :
    (probe x z t σ).1 ^ 2 + (probe x z t σ).2 ^ 2 = 1 := by
  have hpos : 0 < tR x z := lt_of_le_of_lt (sq_nonneg t) hR
  have hs := Real.sq_sqrt (sub_nonneg.mpr hR.le)
  simp only [probe, tS] at *
  rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 hpos.ne')]
  simp only [tR] at hs hpos ⊢
  linear_combination ((Real.sqrt (x ^ 2 + z ^ 2 - t ^ 2)) ^ 2 * (x ^ 2 + z ^ 2)) * hσ +
    (x ^ 2 + z ^ 2) * hs

theorem tangent_level (hR : t ^ 2 < tR x z) (σ : ℝ) :
    (probe x z t σ).1 * x + (probe x z t σ).2 * z = t := by
  have hpos : 0 < tR x z := lt_of_le_of_lt (sq_nonneg t) hR
  simp only [probe]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hpos.ne']
  simp only [tR]; ring

theorem tangent_on_boundary (hR : t ^ 2 < tR x z) (σ : ℝ) (hσ : σ ^ 2 = 1) :
    (t * (probe x z t σ).1) ^ 2 + (t * (probe x z t σ).2) ^ 2 = t ^ 2 := by
  have := tangent_unit hR σ hσ
  calc (t * (probe x z t σ).1) ^ 2 + (t * (probe x z t σ).2) ^ 2
      = t ^ 2 * ((probe x z t σ).1 ^ 2 + (probe x z t σ).2 ^ 2) := by ring
    _ = t ^ 2 := by rw [this, mul_one]

theorem tangent_orthogonal (hR : t ^ 2 < tR x z) (σ : ℝ) (hσ : σ ^ 2 = 1) :
    (x - t * (probe x z t σ).1) * (t * (probe x z t σ).1) +
      (z - t * (probe x z t σ).2) * (t * (probe x z t σ).2) = 0 := by
  have hu := tangent_unit hR σ hσ
  have hl := tangent_level hR σ
  have : (x - t * (probe x z t σ).1) * (t * (probe x z t σ).1) +
      (z - t * (probe x z t σ).2) * (t * (probe x z t σ).2) =
      t * ((probe x z t σ).1 * x + (probe x z t σ).2 * z) -
        t ^ 2 * ((probe x z t σ).1 ^ 2 + (probe x z t σ).2 ^ 2) := by ring
  rw [this, hl, hu]; ring

theorem tangent_gap_sq (hR : t ^ 2 < tR x z) :
    (t * (probe x z t 1).1 - t * (probe x z t (-1)).1) ^ 2 +
      (t * (probe x z t 1).2 - t * (probe x z t (-1)).2) ^ 2 =
      4 * t ^ 2 * (tR x z - t ^ 2) / tR x z := by
  have hpos : 0 < tR x z := lt_of_le_of_lt (sq_nonneg t) hR
  have hs := Real.sq_sqrt (sub_nonneg.mpr hR.le)
  simp only [probe, tS, tR] at *
  set S := Real.sqrt (x ^ 2 + z ^ 2 - t ^ 2)
  calc _ = 4 * t ^ 2 * S ^ 2 * (x ^ 2 + z ^ 2) / (x ^ 2 + z ^ 2) ^ 2 := by
        field_simp; ring
    _ = _ := by rw [hs]; field_simp

end Tangency

end Obelisk.Substrate.Harmonic
