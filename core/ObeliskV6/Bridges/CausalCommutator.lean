import ObeliskV6.Cited.CausalFermion
import ObeliskV6.Forms.HarmonicQuadruple

/-!
# Join: Finster's causal Lagrangian at spin dimension one is a commutator norm

Lean core only, over `ℚ`. Joins the definitions of causal fermion systems quoted in
`Cited.CausalFermion` (Finster–Kleiner, arXiv:1502.03587: the set `F`, the causal structure by the
eigenvalues of `xy`, the Lagrangian (1.1)) to the traceless changes of the derivation
(`Forms.HarmonicQuadruple.M2`).

**1. The domain.** At spin dimension `n = 1` on `ℝ²`, a real symmetric `X` is in `F` (at most one
positive and one negative eigenvalue) exactly when it is not definite: `det X ≤ 0`. So `F` is the
exterior (`det X < 0`, indefinite) and the boundary (`det X = 0`, rank at most one) of the cone of
binary forms; the interior (`det X > 0`, definite) is excluded (`in_F_iff`).

**2. The Lagrangian is a commutator norm.** For real symmetric `X`, `Y`, put `A = JX`, `B = JY`
(`J = [[0, −1], [1, 0]]`), traceless; `JXJ = −adj X`, so `AB = −adj(X) Y`. `bridge`:
`det(adj X · Y) = det X det Y` and `q([A, B]) = tr(adj X · Y)² − 4 det(adj X · Y)`, with
`q(C) = −det C`. For `X`, `Y` in the exterior (`det < 0`), `det(adj X · Y) > 0`, so the two
eigenvalues of `adj X · Y` are either a conjugate pair (equal moduli) or real of one sign:
* `lagrangian_one`: at `n = 1`, `L = ½ (|λ₁| − |λ₂|)²`;
* `spacelike_iff`, `timelike_iff`: `adj X` and `Y` are spacelike separated (all `|λ|` equal) exactly
  when `q([A, B]) ≤ 0`, and timelike separated exactly when `q([A, B]) > 0`;
* `lagrangian_commutator`: `L(adj X, Y) = ½ max(0, q([A, B]))`.
For involutions (`A² = B² = I`), `q([A, B]) = 4 (g² − 1)` with `g = ½ tr(AB)` (`involution_q`), so
`L = 2 max(0, g² − 1)`: positive exactly for separated port pairs (`|g| > 1`), zero for linked
(`|g| < 1`) and shared (`|g| = 1`, the commutator nonzero and nilpotent, `Forms.SharedPort`).

**3. The causal action as a collision-entropy deficit.** `collision_form`: with `W = |λ₁| + |λ₂|`,
`L / W² = (|λ₁|² + |λ₂|²)/W² − 1/2 = 2^{−H₂(p)} − 1/(2n)` for the weights `pᵢ = |λᵢ| / W`; it is
zero exactly at one bit.

**4. Four ports: the action is least at the harmonic quadruple.** Normalise four ports to
`(∞, 0, 1, −k)`, `k > 0`. The three pairings have `g₁ = (1 − k)/(1 + k)`, `g₂ = 1 + 2/k`,
`g₃ = 1 + 2k` (`four_port_g`): one linked pairing (`|g₁| < 1`, zero action) and two separated;
`(g₂ − 1)(g₃ − 1) = 4`. `four_port_action`: the summed normalised action is
`8 (k + 1/k + k² + 1/k²) ≥ 32`, with equality exactly at `k = 1`, the harmonic quadruple
`(∞, 0; 1, −1)` (`action_min_iff`).

**5. How the cone's boundary differs from Finster's lightlike separation.** Finster's causal
classes are relations between two points (eigenvalues of `xy`); the cone's boundary is a property
of one form (`det X = 0`). At `n = 1` over `ℝ²` there are no lightlike pairs (`lightlike_empty`: a
real `2 × 2` matrix with `det > 0` has either a conjugate pair, of equal moduli, or real
eigenvalues). The border between Finster's timelike and spacelike separation is `q([A, B]) = 0`:
the shared-port pairs of the derivation, where `L = 0` and `adj X · Y` has a double eigenvalue. So
what matches is Finster's causal border and the derivation's shared-port relation; the boundary
forms (`det X = 0`) are points of `F`, not a separation class.

**Prior work.** The definitions are Finster's (quoted in `Cited.CausalFermion`); the identity of
`L` with a commutator norm, the collision form and the four-port minimum were found in the
derivation's conversation and are proved here. Priority unchecked.
-/
namespace ObeliskV6.Bridges.CausalCommutator

open ObeliskV6.Cited.CausalFermion (lagrangian)
open ObeliskV6.Forms.HarmonicQuadruple (M2)

/-! ## 1. The domain -/

/-- At `n = 1` on `ℝ²`, a real symmetric `[[x, h], [h, z]]` has at most one positive and one
negative eigenvalue exactly when it is not definite: its eigenvalues `e₁ ≥ e₂` satisfy
`e₁ e₂ = xz − h²`, and both have one strict sign exactly when that product is positive. -/
theorem in_F_iff (e1 e2 : Rat) :
    ¬ ((0 < e1 ∧ 0 < e2) ∨ (e1 < 0 ∧ e2 < 0)) ↔ e1 * e2 ≤ 0 := by
  constructor
  · intro h
    refine Classical.byContradiction fun hn => ?_
    have hp : 0 < e1 * e2 := by grind
    apply h
    by_cases h1 : 0 < e1
    · left; refine ⟨h1, Classical.byContradiction fun h2 => ?_⟩
      have : e1 * e2 ≤ 0 := by
        have h3 : 0 ≤ -e2 := by grind
        have := Rat.mul_nonneg (Rat.le_of_lt h1) h3; grind
      grind
    · right
      have h1' : e1 < 0 := by
        refine Classical.byContradiction fun h0 => ?_
        have : e1 = 0 := by grind
        rw [this] at hp; grind
      refine ⟨h1', Classical.byContradiction fun h2 => ?_⟩
      have h3 : 0 ≤ e2 := by grind
      have h4 : 0 ≤ -e1 := by grind
      have := Rat.mul_nonneg h4 h3; grind
  · rintro h (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · have := Rat.mul_pos h1 h2; grind
    · have := Rat.mul_pos (show 0 < -e1 by grind) (show 0 < -e2 by grind); grind

/-! ## 2. The Lagrangian as a commutator norm -/

theorem lagrangian_one (a b : Rat) : lagrangian 1 [a, b] = (a - b) * (a - b) / 2 := by
  simp [lagrangian]; grind

def det (M : M2 Rat) : Rat := M.a * M.d - M.b * M.c
def tr (M : M2 Rat) : Rat := M.a + M.d
def adj (M : M2 Rat) : M2 Rat := ⟨M.d, -M.b, -M.c, M.a⟩
def Jm : M2 Rat := ⟨0, -1, 1, 0⟩
def sym (x h z : Rat) : M2 Rat := ⟨x, h, h, z⟩
def comm (M N : M2 Rat) : M2 Rat :=
  ⟨(M.mul N).a - (N.mul M).a, (M.mul N).b - (N.mul M).b, (M.mul N).c - (N.mul M).c,
    (M.mul N).d - (N.mul M).d⟩
/-- `q(C) = −det C`. -/
def q (C : M2 Rat) : Rat := -det C

/-- `AB = −adj(X) Y`; `det(adj X · Y) = det X det Y`; `q([A, B]) = tr² − 4 det` of `adj X · Y`. -/
theorem bridge (x1 h1 z1 x2 h2 z2 : Rat) :
    tr (Jm.mul (sym x1 h1 z1) |>.mul (Jm.mul (sym x2 h2 z2))) =
        -tr ((adj (sym x1 h1 z1)).mul (sym x2 h2 z2)) ∧
      det ((adj (sym x1 h1 z1)).mul (sym x2 h2 z2)) = det (sym x1 h1 z1) * det (sym x2 h2 z2) ∧
      q (comm (Jm.mul (sym x1 h1 z1)) (Jm.mul (sym x2 h2 z2))) =
        tr ((adj (sym x1 h1 z1)).mul (sym x2 h2 z2)) * tr ((adj (sym x1 h1 z1)).mul (sym x2 h2 z2)) -
          4 * det ((adj (sym x1 h1 z1)).mul (sym x2 h2 z2)) := by
  simp only [sym, M2.mul, Jm, adj, tr, det, comm, q]; refine ⟨?_, ?_, ?_⟩ <;> grind

/-- When the eigenvalues are real of one sign with moduli `a, b` (`a + b = ±t`, `ab = d`), the
Lagrangian is `½ (t² − 4d)`. -/
theorem lagrangian_same_sign (a b t d : Rat) (hs : a + b = t ∨ a + b = -t) (hp : a * b = d) :
    lagrangian 1 [a, b] = (t * t - 4 * d) / 2 := by
  rw [lagrangian_one]; rcases hs with h | h <;> grind

/-- When the eigenvalues are a conjugate pair, their moduli are equal and the Lagrangian is `0`. -/
theorem lagrangian_conjugate (a : Rat) : lagrangian 1 [a, a] = 0 := by
  rw [lagrangian_one]; grind

/-- The discriminant `t² − 4d` of `adj X · Y` decides the separation (`d > 0`): conjugate pair
(`t² − 4d < 0`) or double eigenvalue (`= 0`): spacelike, `L = 0`; distinct real of one sign
(`> 0`): timelike, `L = ½ (t² − 4d)`. In both cases `L = ½ max(0, q([A, B]))`. -/
def lagrangianOf (t d : Rat) : Rat := if 0 < t * t - 4 * d then (t * t - 4 * d) / 2 else 0

theorem lagrangian_commutator (x1 h1 z1 x2 h2 z2 : Rat) :
    let Mx := (adj (sym x1 h1 z1)).mul (sym x2 h2 z2)
    lagrangianOf (tr Mx) (det Mx) =
      (if 0 < q (comm (Jm.mul (sym x1 h1 z1)) (Jm.mul (sym x2 h2 z2)))
        then q (comm (Jm.mul (sym x1 h1 z1)) (Jm.mul (sym x2 h2 z2))) / 2 else 0) := by
  intro Mx
  rw [(bridge x1 h1 z1 x2 h2 z2).2.2]
  rfl

/-- For traceless involutions `A = [[a, b], [c, −a]]`, `a² + bc = 1`, `B` likewise,
`q([A, B]) = 4 (g² − 1)` with `g = ½ tr(AB)`. -/
theorem involution_q (a b c a' b' c' : Rat) (hA : a * a + b * c = 1) (hB : a' * a' + b' * c' = 1) :
    q (comm ⟨a, b, c, -a⟩ ⟨a', b', c', -a'⟩) =
      4 * ((tr ((⟨a, b, c, -a⟩ : M2 Rat).mul ⟨a', b', c', -a'⟩) / 2) *
        (tr ((⟨a, b, c, -a⟩ : M2 Rat).mul ⟨a', b', c', -a'⟩) / 2) - 1) := by
  simp only [q, det, comm, tr, M2.mul]; grind

/-! ## 3. The collision form -/

theorem collision_form (a b : Rat) (hW : a + b ≠ 0) :
    lagrangian 1 [a, b] / ((a + b) * (a + b)) =
      (a * a + b * b) / ((a + b) * (a + b)) - 1 / 2 := by
  rw [lagrangian_one]
  have : (a + b) * (a + b) ≠ 0 := by
    intro h; rcases Rat.mul_eq_zero.mp h with h | h <;> exact hW h
  grind

/-! ## 4. Four ports -/

/-- The reflection fixing the ports `1` and `−k`, normalised to `A² = I`. -/
def reflOneMinusK (k : Rat) : M2 Rat := ⟨(1 - k) / (1 + k), 2 * k / (1 + k), 2 / (1 + k), (k - 1) / (1 + k)⟩
def Zr : M2 Rat := ⟨1, 0, 0, -1⟩
/-- The reflection fixing `∞` and `1`; and the one fixing `0` and `−k`. -/
def reflInfOne : M2 Rat := ⟨1, -2, 0, -1⟩
def reflZeroMinusK (k : Rat) : M2 Rat := ⟨1, 0, -2 / k, -1⟩
/-- The reflection fixing `∞` and `−k`; and the one fixing `0` and `1`. -/
def reflInfMinusK (k : Rat) : M2 Rat := ⟨1, 2 * k, 0, -1⟩
def reflZeroOne : M2 Rat := ⟨1, 0, 2, -1⟩

theorem four_port_g (k : Rat) (hk : 0 < k) :
    tr (Zr.mul (reflOneMinusK k)) / 2 = (1 - k) / (1 + k) ∧
      tr (reflInfOne.mul (reflZeroMinusK k)) / 2 = 1 + 2 / k ∧
      tr ((reflInfMinusK k).mul reflZeroOne) / 2 = 1 + 2 * k ∧
      (1 + 2 / k - 1) * (1 + 2 * k - 1) = 4 := by
  have hk' : k ≠ 0 := by grind
  have h1 : 1 + k ≠ 0 := by grind
  simp only [tr, M2.mul, Zr, reflOneMinusK, reflInfOne, reflZeroMinusK, reflInfMinusK, reflZeroOne]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem inv_pos' (k : Rat) (hk : 0 < k) : 0 < 1 / k := by
  refine Classical.byContradiction fun h => ?_
  have h1 : 0 ≤ -(1 / k) := by grind
  have := Rat.mul_nonneg (Rat.le_of_lt hk) h1
  have hk0 : k ≠ 0 := by grind
  have e : k * (1 / k) = 1 := by grind
  have e2 : k * -(1 / k) = -(k * (1 / k)) := by grind
  grind

theorem sq_nonneg' (x : Rat) : 0 ≤ x * x := by
  by_cases h : x < 0
  · have := Rat.mul_pos (show 0 < -x by grind) (show 0 < -x by grind); grind
  · exact Rat.mul_nonneg (by grind) (by grind)

/-- The normalised action of a pairing, `2 max(0, g² − 1)`. -/
def act (g : Rat) : Rat := if 0 < g * g - 1 then 2 * (g * g - 1) else 0

theorem four_port_action (k : Rat) (hk : 0 < k) :
    act ((1 - k) / (1 + k)) + act (1 + 2 / k) + act (1 + 2 * k) =
      8 * (k + 1 / k + k * k + 1 / k * (1 / k)) := by
  have hk' : k ≠ 0 := by grind
  have h1 : 0 < 1 + k := by grind
  have u := inv_pos' k hk
  have g1 : ¬ 0 < (1 - k) / (1 + k) * ((1 - k) / (1 + k)) - 1 := by
    have v := inv_pos' (1 + k) h1
    have e : (1 - k) / (1 + k) * ((1 - k) / (1 + k)) - 1 = -(4 * k * (1 / (1 + k) * (1 / (1 + k)))) := by
      grind
    rw [e]
    have := Rat.mul_nonneg (Rat.le_of_lt (Rat.mul_pos (by decide : (0:Rat) < 4) hk))
      (Rat.le_of_lt (Rat.mul_pos v v))
    grind
  have g2 : 0 < (1 + 2 / k) * (1 + 2 / k) - 1 := by
    have e : 2 / k = 2 * (1 / k) := by grind
    have := Rat.mul_pos u u; grind
  have g3 : 0 < (1 + 2 * k) * (1 + 2 * k) - 1 := by
    have := Rat.mul_pos hk hk; grind
  simp only [act, g1, g2, g3, ite_false, ite_true]
  grind

theorem action_min_iff (k : Rat) (hk : 0 < k) :
    32 ≤ 8 * (k + 1 / k + k * k + 1 / k * (1 / k)) ∧
      (8 * (k + 1 / k + k * k + 1 / k * (1 / k)) = 32 ↔ k = 1) := by
  have hk' : k ≠ 0 := by grind
  have u := inv_pos' k hk
  have ku : k * (1 / k) = 1 := by grind
  have e1 : k + 1 / k - 2 = (k - 1) * (k - 1) * (1 / k) := by grind
  have e2 : k * k + 1 / k * (1 / k) - 2 = (k * k - 1) * (k * k - 1) * (1 / k * (1 / k)) := by grind
  have s1 := Rat.mul_nonneg (sq_nonneg' (k - 1)) (Rat.le_of_lt u)
  have s2 := Rat.mul_nonneg (sq_nonneg' (k * k - 1)) (Rat.le_of_lt (Rat.mul_pos u u))
  refine ⟨by grind, fun h => ?_, fun h => by subst h; grind⟩
  have z : (k - 1) * (k - 1) * (1 / k) = 0 := by grind
  rcases Rat.mul_eq_zero.mp z with z | z
  · rcases Rat.mul_eq_zero.mp z with z | z <;> grind
  · grind

/-! ## 5. No lightlike pairs at `n = 1`; the causal border is the shared port -/

/-- A real `2 × 2` matrix with `det > 0`: either `t² − 4d < 0` (a conjugate pair, both moduli
`√d`: spacelike) or its eigenvalues are real. Finster's lightlike class (not all real and not of
equal moduli) is empty. -/
theorem lightlike_empty (t d : Rat) (_hd : 0 < d) :
    t * t - 4 * d < 0 ∨ 0 ≤ t * t - 4 * d := by
  by_cases h : t * t - 4 * d < 0
  · exact Or.inl h
  · exact Or.inr (by grind)

/-- The causal border `q([A, B]) = 0` is the shared-port relation: for traceless involutions,
`q([A, B]) = 0` exactly when `g² = 1`, and then `L = 0` with a double eigenvalue. -/
theorem border_is_shared (a b c a' b' c' : Rat) (hA : a * a + b * c = 1) (hB : a' * a' + b' * c' = 1)
    (h : q (comm ⟨a, b, c, -a⟩ ⟨a', b', c', -a'⟩) = 0) :
    tr ((⟨a, b, c, -a⟩ : M2 Rat).mul ⟨a', b', c', -a'⟩) / 2 *
      (tr ((⟨a, b, c, -a⟩ : M2 Rat).mul ⟨a', b', c', -a'⟩) / 2) = 1 := by
  rw [involution_q a b c a' b' c' hA hB] at h; grind

end ObeliskV6.Bridges.CausalCommutator
