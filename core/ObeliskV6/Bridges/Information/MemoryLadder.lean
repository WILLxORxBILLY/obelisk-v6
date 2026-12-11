import ObeliskV6.Bridges.Information.MemoryInvariant

/-!
# The memory invariant decides BM-004's common-memory boundary; the holonomy does not

Lean core only. Rationals. BM-004 (two damped reflections `A = aS₀`, `B = bS₁` of a planar qubit,
`S₀ = diag(1, −1)`, `S₁ = [[0, 1], [1, 0]]`, `0 < a, b ≤ 1`) finds that a common classical
realization needs `3` states when `a⁻² + b⁻² ≥ 4` and `4` otherwise (BM-004 checkpoint,
analytic proof; not stated here). This module computes the memory invariant of that pair.

Proved:
* `bm004_inv`: `𝓘(aS₀, bS₁) = 4a²b² / (a² + b²)`, i.e. `𝓘 · (a⁻² + b⁻²) = 4`.
* `bm004_boundary`: for `a, b > 0`, `a⁻² + b⁻² ≥ 4 ↔ 𝓘 ≤ 1`. BM-004's sharp boundary is `𝓘 = 1`.
* `same_holonomy`: `(a, b) = (3/4, 3/4)` and `(1, 9/16)` have the same holonomy
  `AB = (9/16)·R(π/2)` and the same commutator square `q = −81/64`, but `𝓘 = 9/8` and `324/337`,
  on opposite sides of `1` (BM-004: `4` and `3` states). The count is not a function of the
  holonomy or of `q`; it is read by `𝓘 = q / det(B − A)`.
* The undamped ladder `𝓘 = 2(1 + g) = 4cos²(π/m)` with `AB` of order `m`:
  `duality_order_three` (in `MemoryInvariant`, `𝓘 = 1`), `duality_order_four` (`𝓘 = 2`:
  `(AB)² = −I`), `duality_order_six` (`𝓘 = 3`: `(AB)³ = −I`), with rational witnesses.
-/
namespace ObeliskV6.Bridges.Information.MemoryLadder

open ObeliskV6.Forms.HarmonicQuadruple (M2 det)
open ObeliskV6.Bridges.Information.MemoryInvariant

def S0 : M2 Rat := ⟨1, 0, 0, -1⟩
def S1 : M2 Rat := ⟨0, 1, 1, 0⟩

/-- **`𝓘(aS₀, bS₁) = 4a²b²/(a² + b²)`.** -/
theorem bm004_inv (a b : Rat) :
    inv (shift a 0 S0) (shift b 0 S1) = 4 * (a * a) * (b * b) / (a * a + b * b) := by
  rw [inv_eq]
  have hq : sqc (shift a 0 S0) (shift b 0 S1) = -(4 * (a * a) * (b * b)) := by
    simp only [sqc, comm, sub, M2.mul, det, shift, S0, S1]; grind
  have hd : det (sub (shift b 0 S1) (shift a 0 S0)) = -(a * a + b * b) := by
    simp only [sub, det, shift, S0, S1]; grind
  rw [hq, hd]; grind

theorem nonneg_div_iff {t p : Rat} (hp : 0 < p) : 0 ≤ t / p ↔ 0 ≤ t := by
  have e : t / p * p = t := by grind
  constructor
  · intro h; have := Rat.mul_nonneg h (Rat.le_of_lt hp); grind
  · intro h
    apply Classical.byContradiction; intro hn
    have hn' : 0 < -(t / p) := by have := Rat.not_le.mp hn; grind
    have := Rat.mul_pos hn' hp
    grind

/-- **BM-004's boundary is `𝓘 = 1`:** for `a, b > 0`, `a⁻² + b⁻² ≥ 4 ↔ 𝓘 ≤ 1`. -/
theorem bm004_boundary (a b : Rat) (ha : 0 < a) (hb : 0 < b) :
    4 ≤ 1 / (a * a) + 1 / (b * b) ↔ inv (shift a 0 S0) (shift b 0 S1) ≤ 1 := by
  have pa : 0 < a * a := Rat.mul_pos ha ha
  have pb : 0 < b * b := Rat.mul_pos hb hb
  rw [bm004_inv a b]
  generalize a * a = x at pa
  generalize b * b = y at pb
  have pxy : 0 < x * y := Rat.mul_pos pa pb
  have ps : 0 < x + y := by grind
  have e1 : 1 / x + 1 / y - 4 = (x + y - 4 * x * y) / (x * y) := by grind
  have e2 : 1 - 4 * x * y / (x + y) = (x + y - 4 * x * y) / (x + y) := by grind
  have l : 4 ≤ 1 / x + 1 / y ↔ 0 ≤ x + y - 4 * x * y := by
    rw [← nonneg_div_iff pxy, ← e1]; grind
  have r : 4 * x * y / (x + y) ≤ 1 ↔ 0 ≤ x + y - 4 * x * y := by
    rw [← nonneg_div_iff ps, ← e2]; grind
  rw [l, r]

/-- **Same holonomy, same `q`, opposite sides of `𝓘 = 1`.** -/
theorem same_holonomy :
    (shift (3/4) 0 S0).mul (shift (3/4) 0 S1) = (shift 1 0 S0).mul (shift (9/16) 0 S1) ∧
    sqc (shift (3/4) 0 S0) (shift (3/4) 0 S1) = -81/64 ∧
    sqc (shift 1 0 S0) (shift (9/16) 0 S1) = -81/64 ∧
    inv (shift (3/4) 0 S0) (shift (3/4) 0 S1) = 9/8 ∧
    inv (shift 1 0 S0) (shift (9/16) 0 S1) = 324/337 := by
  decide +kernel

/-- **`𝓘 = 2` (`g = 0`): `(AB)² = −I`, order four.** -/
theorem duality_order_four {A B : M2 Rat} (hA : IsDuality A) (hB : IsDuality B)
    (h : g A B ≠ 1) (h2 : inv A B = 2) : (A.mul B).mul (A.mul B) = neg M2.one := by
  rw [duality_inv hA hB h] at h2
  have hg : g A B = 0 := by grind
  have t1 := hA.traceless; have t2 := hA.square; have t3 := hB.traceless; have t4 := hB.square
  simp only [g, trace, M2.mul] at hg
  obtain ⟨a, b, c, d⟩ := A; obtain ⟨a', b', c', d'⟩ := B
  simp only at t1 t2 t3 t4 hg
  subst t1 t3
  simp only [M2.mul, M2.one, neg, M2.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- **`𝓘 = 3` (`g = ½`): `(AB)³ = −I`, order six.** -/
theorem duality_order_six {A B : M2 Rat} (hA : IsDuality A) (hB : IsDuality B)
    (h : g A B ≠ 1) (h3 : inv A B = 3) :
    ((A.mul B).mul (A.mul B)).mul (A.mul B) = neg M2.one := by
  rw [duality_inv hA hB h] at h3
  have hg : g A B = 1 / 2 := by grind
  have t1 := hA.traceless; have t2 := hA.square; have t3 := hB.traceless; have t4 := hB.square
  simp only [g, trace, M2.mul] at hg
  obtain ⟨a, b, c, d⟩ := A; obtain ⟨a', b', c', d'⟩ := B
  simp only at t1 t2 t3 t4 hg
  subst t1 t3
  simp only [M2.mul, M2.one, neg, M2.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- A rational pair of dualities with `g = ½`: `AB` has order six. -/
def hexB : M2 Rat := ⟨1 / 2, 1, 3 / 4, -1 / 2⟩

theorem hex_witness :
    IsDuality S0 ∧ IsDuality hexB ∧ g S0 hexB = 1 / 2 ∧ inv S0 hexB = 3 ∧
    (S0.mul hexB).mul (S0.mul hexB) ≠ M2.one ∧
    ((S0.mul hexB).mul (S0.mul hexB)).mul (S0.mul hexB) ≠ M2.one := by
  refine ⟨⟨by decide +kernel, by decide +kernel⟩, ⟨by decide +kernel, by decide +kernel⟩,
    by decide +kernel, ?_, by decide +kernel, by decide +kernel⟩
  decide +kernel

/-- The quarter turn: `S₀`, `S₁` have `𝓘 = 2`, and `S₀S₁` has order four. -/
theorem square_witness :
    inv S0 S1 = 2 ∧ (S0.mul S1).mul (S0.mul S1) ≠ M2.one := by
  decide +kernel

end ObeliskV6.Bridges.Information.MemoryLadder
