import ObeliskV6.Forms.Traceless
import ObeliskV6.Bridges.FusionShadow
import Obelisk.Readings.Dynamics.Divisible

/-!
# Join: the flow of each part of the boundary, and its shadow

Lean core only, rational arithmetic. Joins `ObeliskV6.Forms.Traceless` (a change of directions is a
traceless `A` with `A² = s·I`; exterior `s > 0`, boundary `A ≠ 0 = s`, interior `s < 0`) to the
dynamics reading `Obelisk.Readings.Dynamics.Divisible`.

**The flow, without transcendental functions.** `flow A p q = p·I + q·A`. On the conic
`p² − s q² = 1` these form a group (`flow_mul`, `conic_mul`, `flow_one`, `flow_inv`): the flow of
`A` up to reparametrising time (`e^{tA} = c(t) I + s(t) A` with `c² − s·s(t)² = 1`). Its determinant
is `p² − s q²` (`det_flow`).
* Exterior: a port with `A v = r v` (`r > 0`, `r² = s`) is stretched by `p + qr > 1`, the other port
  `A w = −r w` shrunk by `p − qr = 1/(p + qr) < 1`, for `p, q > 0` (`exterior_attract_repel`).
* Boundary: `(I + qA) v − v = q A v`, and `A v` lies on the port (`A (A v) = 0`): every direction
  moves toward the one port (`boundary_moves_to_port`); `flow A 1 q · flow A 1 q' = flow A 1 (q + q')`.
* Interior: no port (`Traceless.interior_no_port`) and the flow passes `−I` (`flow A (−1) 0`), whose
  shadow is the identity (`shadow_minus_one`): it returns.

**The shadow.** `shadowM M` squares each entry and normalises each column: a stochastic table for
every invertible `M` (`shadowM_stochastic`).
* **Interior, in every basis.** A 2 × 2 stochastic table that some stochastic table joins back to
  the identity is the identity or the swap (`return_only_permutation`). So once the interior flow's
  shadow leaves the permutations, the return to `−I` cannot be divided: `interior_indivisible`,
  for every interior `A` and every point of its flow whose shadow is not a permutation. The lemma
  uses only the return to `−I`, whose shadow is the identity: it holds for any process that leaves
  the permutations and comes back to the identity. What makes it the interior's is that the
  interior flow reaches `−I` (the flow is a group, `conic_mul`, `flow_one`, `flow_inv`, and the
  interior's conic is closed), while an exterior or boundary flow from `I` stays on the branch
  `p ≥ 1`.
* **Interior, exactly where (rotation basis `A = [[0, 1], [−1, 0]]`).** The shadow of `p I + q A`
  (`p² + q² = 1`) is `sym2 (p² − q²)` (`rot_shadow`), so from one point to a later one it divides
  exactly when `p₂² − q₂² = c (p₁² − q₁²)` with `|c| ≤ 1` (`rot_divides_iff`): divisible up to the
  eighth turn, where `p² = q²`, and indivisible across any later pair where `|p² − q²|` has grown
  back. Witness: `(3/5, 4/5)` to the quarter turn `(0, 1)` (`rot_witness`).
* **Exterior (`A = [[0, 1], [1, 0]]`, the duality `X`).** The shadow is `sym2 (1/(p² + q²))`
  (`ext_shadow`), and every earlier point of the flow divides to every later one
  (`ext_divides`, `q₁² ≤ q₂²`).
* **Boundary (`A = [[0, 1], [0, 0]]`).** The shadow of `I + qA` is `[[1, a], [0, 1 − a]]`,
  `a = q²/(1 + q²)`, and every earlier point divides to every later one (`bnd_divides`).
So in the basis where all three sit on one line, `A_c = [[0, 1], [c, 0]]` (`A_c² = c I`), the flow's
shadow is divisible at `c = 1` and `c = 0` and indivisible at `c = −1` here; for **every** `c ≥ 0`
divisibility along the flow is `Bridges.ReadingDivides.Ac_divisible`, and for every `c < 0` the
process `I, P, −I` through a rational point `P` is indivisible (`ReadingDivides.Ac_interior_indivisible`):
the boundary `c = 0` is where the change happens. The sweep over rational `c` is also the exact
certificate `engine/dynamics/flow_shadow.py`. In a general basis the exterior and boundary shadows can fail to
divide (recorded there); the interior's indivisibility holds in every basis.

**Joins.** The rotation's shadow at the identity, the eighth turn (`p² = q² = ½`) and the quarter
turn is the two-cell witness `Dynamics.twoCell` (`rot_samples_twoCell`); the eighth-turn shadow is
the uniform table, the shadow of the `ℤ/2` character transform (`Bridges.FusionShadow`). The eight
signed words `±I, ±X, ±Z, ±XZ` have permutation shadows (`words_shadow_perm`): the group divides,
the indivisibility lives between its elements. Their traces on the five classes are
`2, −2, 0, 0, 0`, the column of the line `m` in the characters of `Rep(D₄)`
(`words_trace_is_line`, against `FusionShadow.tyKleinChi`): the signed words are the
two-dimensional label `m`, and the interior generator `XZ` is one of them.
-/

namespace ObeliskV6.Bridges.FlowShadow

open Obelisk Obelisk.Readings.CellPermanent Obelisk.Readings.ProductChannel Obelisk.Readings.Dynamics
open ObeliskV6.Forms.HarmonicQuadruple (M2)
open ObeliskV6.Forms.Traceless

/-! ## Arithmetic helpers -/

private theorem eq_zero_of_mul_left {a b : Rat} (ha : a ≠ 0) (h : a * b = 0) : b = 0 := by
  have hinv : a⁻¹ * a = 1 := by rw [Rat.mul_comm]; exact Rat.mul_inv_cancel a ha
  calc b = (a⁻¹ * a) * b := by rw [hinv]; grind
    _ = a⁻¹ * (a * b) := by grind
    _ = 0 := by rw [h]; grind

private theorem self_mul_nonneg (u : Rat) : 0 ≤ u * u := by
  by_cases h : 0 ≤ u
  · exact Rat.mul_nonneg h h
  · have h' : 0 ≤ -u := by grind
    have := Rat.mul_nonneg h' h'
    grind

private theorem inv_nonneg_of_pos {D : Rat} (hD : 0 < D) : 0 ≤ D⁻¹ := by
  have hne : D ≠ 0 := by grind
  have h1 : D * D⁻¹ = 1 := Rat.mul_inv_cancel D hne
  have h2 : 0 ≤ D * (D⁻¹ * D⁻¹) := Rat.mul_nonneg (by grind) (self_mul_nonneg _)
  have h3 : D * (D⁻¹ * D⁻¹) = D⁻¹ := by
    calc D * (D⁻¹ * D⁻¹) = (D * D⁻¹) * D⁻¹ := by grind
      _ = D⁻¹ := by rw [h1]; grind
  rw [h3] at h2; exact h2

private theorem sum_sq_pos {u v : Rat} (h : u ≠ 0 ∨ v ≠ 0) : 0 < u * u + v * v := by
  have hu := self_mul_nonneg u
  have hv := self_mul_nonneg v
  rcases h with h | h
  · have : 0 < u * u := by
      by_cases hp : 0 < u
      · exact Rat.mul_pos hp hp
      · have hn : 0 < -u := by grind
        have := Rat.mul_pos hn hn
        grind
    grind
  · have : 0 < v * v := by
      by_cases hp : 0 < v
      · exact Rat.mul_pos hp hp
      · have hn : 0 < -v := by grind
        have := Rat.mul_pos hn hn
        grind
    grind

/-! ## 1. The flow -/

/-- `p·I + q·A`. -/
def flow (A : Traceless) (p q : Rat) : M2 Rat := ⟨p + q * A.a, q * A.b, q * A.c, p - q * A.a⟩

/-- The determinant of a 2 × 2 matrix. -/
def det (M : M2 Rat) : Rat := M.a * M.d - M.b * M.c

theorem flow_mul (A : Traceless) (p q p' q' : Rat) :
    (flow A p q).mul (flow A p' q') = flow A (p * p' + A.sq * q * q') (p * q' + q * p') := by
  simp only [flow, M2.mul, Traceless.sq, M2.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem det_flow (A : Traceless) (p q : Rat) : det (flow A p q) = p * p - A.sq * q * q := by
  simp only [det, flow, Traceless.sq]; grind

/-- The conic is closed under the product (Brahmagupta's identity). -/
theorem conic_mul (s p q p' q' : Rat) :
    (p * p' + s * q * q') * (p * p' + s * q * q') - s * (p * q' + q * p') * (p * q' + q * p') =
      (p * p - s * q * q) * (p' * p' - s * q' * q') := by grind

theorem flow_one (A : Traceless) : flow A 1 0 = M2.one := by
  simp only [flow, M2.one, M2.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- On the conic, `flow A p (−q)` inverts `flow A p q`. -/
theorem flow_inv (A : Traceless) (p q : Rat) (h : p * p - A.sq * q * q = 1) :
    (flow A p q).mul (flow A p (-q)) = M2.one := by
  rw [flow_mul]
  simp only [flow, M2.one, M2.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- Apply a matrix to a vector. -/
def app (M : M2 Rat) (u w : Rat) : Rat × Rat := (M.a * u + M.b * w, M.c * u + M.d * w)

theorem flow_app (A : Traceless) (p q u w : Rat) :
    app (flow A p q) u w = (p * u + q * (A.app u w).1, p * w + q * (A.app u w).2) := by
  simp only [app, flow, Traceless.app, Prod.mk.injEq]; constructor <;> grind

/-- **Exterior: one port attracts, the other repels.** -/
theorem exterior_attract_repel (A : Traceless) (r p q u w u' w' : Rat) (hr : 0 < r)
    (hp : 0 < p) (hq : 0 < q) (hc : p * p - r * r * q * q = 1)
    (hv : A.app u w = (r * u, r * w)) (hw : A.app u' w' = (-r * u', -r * w')) :
    app (flow A p q) u w = ((p + q * r) * u, (p + q * r) * w) ∧
    app (flow A p q) u' w' = ((p - q * r) * u', (p - q * r) * w') ∧
    1 < p + q * r ∧ 0 < p - q * r ∧ p - q * r < 1 ∧ (p + q * r) * (p - q * r) = 1 := by
  have hprod : (p + q * r) * (p - q * r) = 1 := by grind
  have hqr : 0 < q * r := Rat.mul_pos hq hr
  have hp1 : 1 < p := by
    apply Classical.byContradiction; intro hn
    have h1 : 0 ≤ (1 - p) * p := Rat.mul_nonneg (by grind) (by grind)
    have h2 : 0 < (q * r) * (q * r) := Rat.mul_pos hqr hqr
    grind
  have hl : 1 < p + q * r := by grind
  have hm0 : 0 < p - q * r := by
    apply Classical.byContradiction; intro hn
    have : 0 ≤ (p + q * r) * (q * r - p) := Rat.mul_nonneg (by grind) (by grind)
    grind
  have hm1 : p - q * r < 1 := by
    apply Classical.byContradiction; intro hn
    have : 0 ≤ (p + q * r - 1) * (p - q * r - 1) := Rat.mul_nonneg (by grind) (by grind)
    grind
  refine ⟨?_, ?_, hl, hm0, hm1, hprod⟩
  · rw [flow_app, hv]; simp only [Prod.mk.injEq]; constructor <;> grind
  · rw [flow_app, hw]; simp only [Prod.mk.injEq]; constructor <;> grind

/-- **Boundary: every direction moves toward the one port.** The displacement `q A v` lies on the
port: `A` kills it. -/
theorem boundary_moves_to_port (A : Traceless) (h : A.sq = 0) (q u w : Rat) :
    app (flow A 1 q) u w = (u + q * (A.app u w).1, w + q * (A.app u w).2) ∧
    A.app (A.app u w).1 (A.app u w).2 = (0, 0) ∧
    (flow A 1 q).mul (flow A 1 q) = flow A 1 (q + q) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [flow_app]; simp only [Prod.mk.injEq]; constructor <;> grind
  · simp only [Traceless.sq] at h
    simp only [Traceless.app, Prod.mk.injEq]; constructor <;> grind
  · rw [flow_mul, h]; congr 1 <;> grind

/-! ## 2. The shadow -/

/-- The entry `(i, j)` of a 2 × 2 matrix. -/
def ent (M : M2 Rat) : Nat → Nat → Rat
  | 0, 0 => M.a
  | 0, 1 => M.b
  | 1, 0 => M.c
  | 1, 1 => M.d
  | _, _ => 0

/-- The squared length of column `j`. -/
def colNorm (M : M2 Rat) (j : Nat) : Rat := ent M 0 j * ent M 0 j + ent M 1 j * ent M 1 j

/-- **The shadow** of `M`: each entry squared, each column normalised. -/
def shadowM (M : M2 Rat) : ChanceTable := fun i j => ent M i j * ent M i j * (colNorm M j)⁻¹

private theorem two_cases (i : Nat) (hi : i < 2) : i = 0 ∨ i = 1 := by omega

private theorem colNorm_pos (M : M2 Rat) (hM : det M ≠ 0) (j : Nat) (hj : j < 2) :
    0 < colNorm M j := by
  rcases two_cases j hj with rfl | rfl
  · apply sum_sq_pos
    apply Classical.byContradiction; intro hn
    apply hM; simp only [det]; simp only [ent] at hn; grind
  · apply sum_sq_pos
    apply Classical.byContradiction; intro hn
    apply hM; simp only [det]; simp only [ent] at hn; grind

/-- **The shadow of an invertible matrix is stochastic.** -/
theorem shadowM_stochastic (M : M2 Rat) (hM : det M ≠ 0) : Stochastic 2 (shadowM M) := by
  refine ⟨fun i j _ hj => ?_, fun j hj => ?_⟩
  · exact Rat.mul_nonneg (self_mul_nonneg _) (inv_nonneg_of_pos (colNorm_pos M hM j hj))
  · have hpos := colNorm_pos M hM j hj
    have hinv : colNorm M j * (colNorm M j)⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
    have hdef : colNorm M j = ent M 0 j * ent M 0 j + ent M 1 j * ent M 1 j := rfl
    simp only [sumTo, shadowM]
    grind

/-- Transport `DividesFrom` along entrywise equality on the readings. -/
theorem divides_congr (n : Nat) (A A' B B' : ChanceTable) (hA : TEq n A A') (hB : TEq n B B') :
    DividesFrom n A B ↔ DividesFrom n A' B' := by
  constructor
  · rintro ⟨K, hK, hJ⟩
    refine ⟨K, hK, fun i k hi hk => ?_⟩
    rw [← hB i k hi hk, hJ i k hi hk]
    unfold tmul; exact sumTo_congr n _ _ (fun j hj => by rw [hA j k hj hk])
  · rintro ⟨K, hK, hJ⟩
    refine ⟨K, hK, fun i k hi hk => ?_⟩
    rw [hB i k hi hk, hJ i k hi hk]
    unfold tmul; exact sumTo_congr n _ _ (fun j hj => by rw [hA j k hj hk])

/-- **Only a permutation returns.** A 2 × 2 stochastic table that a stochastic table joins back to
the identity is the identity or the swap. -/
theorem return_only_permutation (G : ChanceTable) (hG : Stochastic 2 G) (h : DividesFrom 2 G idT) :
    (G 0 0 = 1 ∧ G 0 1 = 0) ∨ (G 0 0 = 0 ∧ G 0 1 = 1) := by
  obtain ⟨K, ⟨hKp, hKs⟩, hJ⟩ := h
  have e00 := hJ 0 0 (by omega) (by omega)
  have e01 := hJ 0 1 (by omega) (by omega)
  have s0 := hG.2 0 (by omega)
  have s1 := hG.2 1 (by omega)
  have k0 := hKs 0 (by omega)
  have k1 := hKs 1 (by omega)
  have g00 := hG.1 0 0 (by omega) (by omega)
  have g01 := hG.1 0 1 (by omega) (by omega)
  have g10 := hG.1 1 0 (by omega) (by omega)
  have g11 := hG.1 1 1 (by omega) (by omega)
  have p00 := hKp 0 0 (by omega) (by omega)
  have p01 := hKp 0 1 (by omega) (by omega)
  have p10 := hKp 1 0 (by omega) (by omega)
  have p11 := hKp 1 1 (by omega) (by omega)
  simp only [tmul, sumTo, idT] at e00 e01 s0 s1 k0 k1
  simp at e00 e01
  -- the four products that must vanish
  have a1 : 0 ≤ K 0 0 * G 0 1 := Rat.mul_nonneg p00 g01
  have a2 : 0 ≤ K 0 1 * G 1 1 := Rat.mul_nonneg p01 g11
  have a3 : 0 ≤ (1 - K 0 0) * G 0 0 := Rat.mul_nonneg (by grind) g00
  have a4 : 0 ≤ (1 - K 0 1) * G 1 0 := Rat.mul_nonneg (by grind) g10
  have z1 : K 0 0 * G 0 1 = 0 := by grind
  have z2 : K 0 1 * G 1 1 = 0 := by grind
  have z3 : (1 - K 0 0) * G 0 0 = 0 := by grind
  have z4 : (1 - K 0 1) * G 1 0 = 0 := by grind
  by_cases hk : K 0 0 = 0
  · -- then `G 0 0 = 0`, `G 1 0 = 1`, `K 0 1 = 1`, `G 1 1 = 0`
    have h00 : G 0 0 = 0 := eq_zero_of_mul_left (a := 1 - K 0 0) (by grind) z3
    have hk1 : 1 - K 0 1 = 0 := by
      have : G 1 0 ≠ 0 := by grind
      have := eq_zero_of_mul_left (a := G 1 0) this (by rw [Rat.mul_comm]; exact z4)
      exact this
    have h11 : G 1 1 = 0 := eq_zero_of_mul_left (a := K 0 1) (by grind) z2
    right; constructor <;> grind
  · have h01 : G 0 1 = 0 := eq_zero_of_mul_left hk z1
    have hk1 : K 0 1 = 0 := by
      have : G 1 1 ≠ 0 := by grind
      exact eq_zero_of_mul_left (a := G 1 1) this (by rw [Rat.mul_comm]; exact z2)
    have h10 : G 1 0 = 0 := eq_zero_of_mul_left (a := 1 - K 0 1) (by grind) z4
    left; constructor <;> grind

/-- `−I`, the half turn of an interior flow, has the identity as shadow. -/
theorem shadow_minus_one (A : Traceless) : TEq 2 (shadowM (flow A (-1) 0)) idT := by
  intro i k hi hk
  rcases two_cases i hi with rfl | rfl <;> rcases two_cases k hk with rfl | rfl <;>
    simp [shadowM, colNorm, ent, flow, idT] <;> (try grind)

/-- The three-time process: the identity, the shadow of `M`, the shadow of `N`. -/
def proc (M N : M2 Rat) : Nat → ChanceTable
  | 0 => idT
  | 1 => shadowM M
  | _ => shadowM N

/-- **The interior flow is indivisible, in every basis.** Any point of an interior flow whose
shadow is not a permutation, followed by the return `−I`, gives an indivisible shadow process. -/
theorem interior_indivisible (A : Traceless) (p q : Rat) (hdet : det (flow A p q) ≠ 0)
    (hnp : ¬ ((shadowM (flow A p q) 0 0 = 1 ∧ shadowM (flow A p q) 0 1 = 0) ∨
              (shadowM (flow A p q) 0 0 = 0 ∧ shadowM (flow A p q) 0 1 = 1))) :
    Indivisible 2 (proc (flow A p q) (flow A (-1) 0)) := by
  intro h
  have h12 := h 1 2 (by omega)
  have hd : DividesFrom 2 (shadowM (flow A p q)) idT :=
    (divides_congr 2 _ _ _ _ (fun _ _ _ _ => rfl) (shadow_minus_one A)).1 h12
  exact hnp (return_only_permutation _ (shadowM_stochastic _ hdet) hd)

/-! ## 3. The line `A_c = [[0, 1], [c, 0]]`: rotation, duality, nilpotent -/

/-- `A_c = [[0, 1], [c, 0]]`, with `A_c² = c·I`. -/
def Ac (c : Rat) : Traceless := ⟨0, 1, c⟩

theorem Ac_sq (c : Rat) : (Ac c).sq = c := by simp only [Ac, Traceless.sq]; grind

/-- **Interior, rotation basis**: the shadow of `p I + q A_{−1}` with `p² + q² = 1` is
`sym2 (p² − q²)`. -/
theorem rot_shadow (p q : Rat) (h : p * p + q * q = 1) :
    TEq 2 (shadowM (flow (Ac (-1)) p q)) (sym2 (p * p - q * q)) := by
  have c0 : colNorm (flow (Ac (-1)) p q) 0 = 1 := by simp [colNorm, ent, flow, Ac] <;> grind
  have c1 : colNorm (flow (Ac (-1)) p q) 1 = 1 := by simp [colNorm, ent, flow, Ac] <;> grind
  intro i k hi hk
  rcases two_cases i hi with rfl | rfl <;> rcases two_cases k hk with rfl | rfl <;>
    simp only [shadowM, c0, c1] <;> simp [ent, flow, Ac, sym2] <;> (try grind)

/-- **Interior, exactly where**: divisible from one point to another exactly when
`p₂² − q₂² = c (p₁² − q₁²)` with `|c| ≤ 1`. -/
theorem rot_divides_iff (p₁ q₁ p₂ q₂ : Rat) (h₁ : p₁ * p₁ + q₁ * q₁ = 1)
    (h₂ : p₂ * p₂ + q₂ * q₂ = 1) :
    DividesFrom 2 (shadowM (flow (Ac (-1)) p₁ q₁)) (shadowM (flow (Ac (-1)) p₂ q₂)) ↔
      ∃ c, -1 ≤ c ∧ c ≤ 1 ∧ p₂ * p₂ - q₂ * q₂ = c * (p₁ * p₁ - q₁ * q₁) := by
  rw [divides_congr 2 _ _ _ _ (rot_shadow p₁ q₁ h₁) (rot_shadow p₂ q₂ h₂)]
  exact sym2_divides_iff _ _

/-- **The witness**: from `(3/5, 4/5)` to the quarter turn `(0, 1)` no stochastic table joins. -/
theorem rot_witness :
    ¬ DividesFrom 2 (shadowM (flow (Ac (-1)) (3/5) (4/5))) (shadowM (flow (Ac (-1)) 0 1)) := by
  rw [rot_divides_iff _ _ _ _ (by decide +kernel) (by decide +kernel)]
  rintro ⟨c, hlo, hhi, h⟩
  grind

/-- **Exterior, the duality `X = A_1`**: on `p² − q² = 1` the shadow is `sym2 (1/(p² + q²))`. -/
theorem ext_shadow (p q : Rat) (h : p * p - q * q = 1) :
    TEq 2 (shadowM (flow (Ac 1) p q)) (sym2 (p * p + q * q)⁻¹) := by
  have hD : 0 < p * p + q * q := by
    have := self_mul_nonneg q; grind
  have hinv : (p * p + q * q) * (p * p + q * q)⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
  have c0 : colNorm (flow (Ac 1) p q) 0 = p * p + q * q := by simp [colNorm, ent, flow, Ac] <;> grind
  have c1 : colNorm (flow (Ac 1) p q) 1 = p * p + q * q := by simp [colNorm, ent, flow, Ac] <;> grind
  intro i k hi hk
  rcases two_cases i hi with rfl | rfl <;> rcases two_cases k hk with rfl | rfl <;>
    simp only [shadowM, c0, c1] <;> simp [ent, flow, Ac, sym2] <;> (try grind)

/-- **Exterior: every earlier point of the flow divides to every later one.** -/
theorem ext_divides (p₁ q₁ p₂ q₂ : Rat) (h₁ : p₁ * p₁ - q₁ * q₁ = 1) (h₂ : p₂ * p₂ - q₂ * q₂ = 1)
    (hq : q₁ * q₁ ≤ q₂ * q₂) :
    DividesFrom 2 (shadowM (flow (Ac 1) p₁ q₁)) (shadowM (flow (Ac 1) p₂ q₂)) := by
  rw [divides_congr 2 _ _ _ _ (ext_shadow p₁ q₁ h₁) (ext_shadow p₂ q₂ h₂), sym2_divides_iff]
  have hq1 := self_mul_nonneg q₁
  have hD1 : 0 < p₁ * p₁ + q₁ * q₁ := by grind
  have hD2 : 0 < p₂ * p₂ + q₂ * q₂ := by grind
  have i1 : (p₁ * p₁ + q₁ * q₁) * (p₁ * p₁ + q₁ * q₁)⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
  have i2 : (p₂ * p₂ + q₂ * q₂) * (p₂ * p₂ + q₂ * q₂)⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
  have n2 := inv_nonneg_of_pos hD2
  refine ⟨(p₁ * p₁ + q₁ * q₁) * (p₂ * p₂ + q₂ * q₂)⁻¹, ?_, ?_, ?_⟩
  · have := Rat.mul_nonneg (Rat.le_of_lt hD1) n2; grind
  · have : 0 ≤ ((p₂ * p₂ + q₂ * q₂) - (p₁ * p₁ + q₁ * q₁)) * (p₂ * p₂ + q₂ * q₂)⁻¹ :=
      Rat.mul_nonneg (by grind) n2
    grind
  · calc (p₂ * p₂ + q₂ * q₂)⁻¹
        = (p₂ * p₂ + q₂ * q₂)⁻¹ * ((p₁ * p₁ + q₁ * q₁) * (p₁ * p₁ + q₁ * q₁)⁻¹) := by
          rw [i1]; grind
      _ = (p₁ * p₁ + q₁ * q₁) * (p₂ * p₂ + q₂ * q₂)⁻¹ * (p₁ * p₁ + q₁ * q₁)⁻¹ := by grind

/-- The boundary shadow table `[[1, a], [0, 1 − a]]`. -/
def bndT (a : Rat) : ChanceTable := fun i j =>
  if j = 0 then (if i = 0 then 1 else 0) else (if i = 0 then a else 1 - a)

/-- **Boundary, `A_0 = [[0, 1], [0, 0]]`**: the shadow of `I + q A_0` is `bndT (q²/(1 + q²))`. -/
theorem bnd_shadow (q : Rat) :
    TEq 2 (shadowM (flow (Ac 0) 1 q)) (bndT (q * q * (1 + q * q)⁻¹)) := by
  have hD : 0 < 1 + q * q := by have := self_mul_nonneg q; grind
  have hinv : (1 + q * q) * (1 + q * q)⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
  have c0 : colNorm (flow (Ac 0) 1 q) 0 = 1 := by simp [colNorm, ent, flow, Ac]
  have c1 : colNorm (flow (Ac 0) 1 q) 1 = 1 + q * q := by simp [colNorm, ent, flow, Ac] <;> grind
  intro i k hi hk
  rcases two_cases i hi with rfl | rfl <;> rcases two_cases k hk with rfl | rfl <;>
    simp only [shadowM, c0, c1] <;> simp [ent, flow, Ac, bndT] <;> (try grind)

/-- **Boundary: every earlier point of the flow divides to every later one.** -/
theorem bnd_divides (q₁ q₂ : Rat) (hq : q₁ * q₁ ≤ q₂ * q₂) :
    DividesFrom 2 (shadowM (flow (Ac 0) 1 q₁)) (shadowM (flow (Ac 0) 1 q₂)) := by
  rw [divides_congr 2 _ _ _ _ (bnd_shadow q₁) (bnd_shadow q₂)]
  have hq1 := self_mul_nonneg q₁
  have hD1 : 0 < 1 + q₁ * q₁ := by grind
  have hD2 : 0 < 1 + q₂ * q₂ := by grind
  have i1 : (1 + q₁ * q₁) * (1 + q₁ * q₁)⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
  have i2 : (1 + q₂ * q₂) * (1 + q₂ * q₂)⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
  have n2 := inv_nonneg_of_pos hD2
  -- `K = bndT k` with `1 − k = (1 + q₁²)/(1 + q₂²)`
  let k : Rat := (q₂ * q₂ - q₁ * q₁) * (1 + q₂ * q₂)⁻¹
  have hk0 : 0 ≤ k := Rat.mul_nonneg (by grind) n2
  have hk1 : 1 - k = (1 + q₁ * q₁) * (1 + q₂ * q₂)⁻¹ := by
    show 1 - (q₂ * q₂ - q₁ * q₁) * (1 + q₂ * q₂)⁻¹ = _
    grind
  have hk1' : 0 ≤ 1 - k := by rw [hk1]; exact Rat.mul_nonneg (by grind) n2
  refine ⟨bndT k, ⟨fun i j hi hj => ?_, fun j hj => ?_⟩, fun i j hi hj => ?_⟩
  · rcases two_cases i hi with rfl | rfl <;> rcases two_cases j hj with rfl | rfl <;>
      simp [bndT] <;> (try grind)
  · rcases two_cases j hj with rfl | rfl <;> simp [sumTo, bndT] <;> (try grind)
  · -- the identity `(1 − k)(1 − a₁) = 1 − a₂`, with `1 − a = 1/(1 + q²)`
    have key : (1 - k) * (1 - q₁ * q₁ * (1 + q₁ * q₁)⁻¹) = 1 - q₂ * q₂ * (1 + q₂ * q₂)⁻¹ := by
      rw [hk1]
      have e1 : 1 - q₁ * q₁ * (1 + q₁ * q₁)⁻¹ = (1 + q₁ * q₁)⁻¹ := by grind
      have e2 : 1 - q₂ * q₂ * (1 + q₂ * q₂)⁻¹ = (1 + q₂ * q₂)⁻¹ := by grind
      rw [e1, e2]
      calc (1 + q₁ * q₁) * (1 + q₂ * q₂)⁻¹ * (1 + q₁ * q₁)⁻¹
          = ((1 + q₁ * q₁) * (1 + q₁ * q₁)⁻¹) * (1 + q₂ * q₂)⁻¹ := by grind
        _ = (1 + q₂ * q₂)⁻¹ := by rw [i1]; grind
    rcases two_cases i hi with rfl | rfl <;> rcases two_cases j hj with rfl | rfl <;>
      simp [tmul, sumTo, bndT] <;> (try grind)

/-! ## 4. Joins -/

/-- **The rotation's samples are the two-cell witness**: at the identity, the eighth turn
(`p² = q² = ½`) and the quarter turn, `sym2 (p² − q²)` is `Dynamics.twoCell`. -/
theorem rot_samples_twoCell :
    sym2 (1 - 0) = twoCell 0 ∧ sym2 (1/2 - 1/2) = twoCell 1 ∧ sym2 (0 - 1) = twoCell 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> funext i j <;> simp [twoCell, sym2] <;> (try grind)

/-- The eighth-turn shadow is the shadow of the `ℤ/2` character transform (characters `(1, 1)`,
`(1, −1)`): the uniform table. -/
theorem eighth_turn_is_z2_transform :
    TEq 2 (FusionShadow.shadow 2 (fun k a => if k = 1 ∧ a = 1 then -1 else 1)) (sym2 0) := by
  intro i k hi hk
  rcases two_cases i hi with rfl | rfl <;> rcases two_cases k hk with rfl | rfl <;> decide +kernel

/-- The eight signed words `±I, ±X, ±Z, ±XZ`. -/
def words : List (M2 Rat) :=
  [⟨1, 0, 0, 1⟩, ⟨-1, 0, 0, -1⟩, ⟨0, 1, 1, 0⟩, ⟨0, -1, -1, 0⟩,
   ⟨1, 0, 0, -1⟩, ⟨-1, 0, 0, 1⟩, ⟨0, -1, 1, 0⟩, ⟨0, 1, -1, 0⟩]

/-- **The group divides**: each signed word's shadow is the identity or the swap. -/
theorem words_shadow_perm :
    words.all (fun M => (shadowM M 0 0 == 1 && shadowM M 0 1 == 0 && shadowM M 1 0 == 0 &&
      shadowM M 1 1 == 1) || (shadowM M 0 0 == 0 && shadowM M 0 1 == 1 && shadowM M 1 0 == 1 &&
      shadowM M 1 1 == 0)) = true := by
  decide +kernel

/-- The trace. -/
def trace (M : M2 Rat) : Rat := M.a + M.d

/-- **The signed words are the line `m` of `Rep(D₄)`**: their traces on the classes
`{I}, {−I}, {±X}, {±Z}, {±XZ}` are `2, −2, 0, 0, 0`, the column of `m` (label `4`) in the
characters of `Fusion.tyKlein`. -/
theorem words_trace_is_line :
    [trace ⟨1, 0, 0, 1⟩, trace ⟨-1, 0, 0, -1⟩, trace ⟨0, 1, 1, 0⟩, trace ⟨1, 0, 0, -1⟩,
      trace ⟨0, -1, 1, 0⟩] =
    (List.range 5).map (fun k => ((FusionShadow.tyKleinChi k 4 : Int) : Rat)) := by
  decide +kernel

end ObeliskV6.Bridges.FlowShadow
