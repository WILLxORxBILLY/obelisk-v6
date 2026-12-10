/-!
# On one qubit four ports cannot all be nearly orthogonal

Lean core only, over `ℚ`. The finite core of item 73 of the sweep (small leakage and nearby exact
Clifford families). A sharp port on one qubit is a Bloch vector `v` (`|v| = 1`), and two ports have
`{Uᵢ, Uⱼ} = 2 (vᵢ · vⱼ) I`: the Gram matrix of the ports is the matrix of dot products.

* `pair_bound`, `dominance`, `posdef`: strict diagonal dominance. If every off-diagonal entry of a
  unit-diagonal `4 × 4` Gram matrix has `|g| ≤ c < 1/3`, its form is at least `(1 − 3c) Σ xᵢ²`, so
  positive on every nonzero `x` (from `c(x² + y²) + 2gxy = ½[(c + g)(x + y)² + (c − g)(x − y)²]`).
* `gram_is_norm`, `cofactor_relation`, `expand`, `bac_cab`, `four_dependent`: four vectors of
  `ℚ³` are dependent, so their Gram form vanishes at some nonzero `x`.
* `one_qubit_bound`: **on one qubit, four ports cannot all have `|{Uᵢ, Uⱼ}| < 2/3`.**
* `tetrahedron`, `tetrahedron_psd`: the bound is sharp: `g = −1/3` gives the positive semidefinite
  form `(4/3) Σ xᵢ² − (1/3)(Σ xᵢ)²` of rank 3, vanishing at `(1, 1, 1, 1)`: the regular tetrahedron.

So a tolerance on the anticommutators that does not shrink with the number of ports cannot hold:
`2/(n − 1)` at `n = 4` is already forced on one qubit. **Not proved here** (cited in the source
conversation): the rounding theorem (leakage `ℓ_ij` gives exact ports within
`√k[√(1 + η) − 1 + 5k²η/(1 + η)]` when `η < 1/(500k² − 1)`, with Slofstra and Adams–Lax–Phillips),
the divisibility `2^{⌊n/2⌋} | d` below `2/(n − 1)`, and its sharpness for even `n ≥ 4`.

**Prior work.** Strict diagonal dominance (Gershgorin) and the regular simplex as the extremal
equiangular configuration are classical. This module adds their reading for sharp ports.
-/
namespace ObeliskV6.Forms.QubitPortBound

theorem sq_nn (x : Rat) : 0 ≤ x * x := by
  by_cases h : x < 0
  · have := Rat.mul_pos (show 0 < -x by grind) (show 0 < -x by grind); grind
  · exact Rat.mul_nonneg (by grind) (by grind)

/-- The quadratic form of a unit-diagonal `4 × 4` Gram matrix with off-diagonal `g`. -/
def Q4 (g : Nat → Nat → Rat) (x : Nat → Rat) : Rat :=
  x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + x 3 * x 3 +
    2 * (g 0 1 * x 0 * x 1 + g 0 2 * x 0 * x 2 + g 0 3 * x 0 * x 3 +
      g 1 2 * x 1 * x 2 + g 1 3 * x 1 * x 3 + g 2 3 * x 2 * x 3)

/-- One pair: `2gxy ≥ −c(x² + y²)` when `|g| ≤ c`. -/
theorem pair_bound (g c x y : Rat) (h1 : -c ≤ g) (h2 : g ≤ c) :
    -(c * (x * x + y * y)) ≤ 2 * g * x * y := by
  have e : c * (x * x + y * y) + 2 * g * x * y =
      ((c + g) * ((x + y) * (x + y)) + (c - g) * ((x - y) * (x - y))) / 2 := by grind
  have a := Rat.mul_nonneg (show 0 ≤ c + g by grind) (sq_nn (x + y))
  have b := Rat.mul_nonneg (show 0 ≤ c - g by grind) (sq_nn (x - y))
  grind

/-- **Strict diagonal dominance.** If every `|g_ij| ≤ c` then `Q(x) ≥ (1 − 3c) Σ xᵢ²`. -/
theorem dominance (g : Nat → Nat → Rat) (c : Rat) (x : Nat → Rat)
    (hg : ∀ i j, -c ≤ g i j ∧ g i j ≤ c) :
    (1 - 3 * c) * (x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + x 3 * x 3) ≤ Q4 g x := by
  have p01 := pair_bound (g 0 1) c (x 0) (x 1) (hg 0 1).1 (hg 0 1).2
  have p02 := pair_bound (g 0 2) c (x 0) (x 2) (hg 0 2).1 (hg 0 2).2
  have p03 := pair_bound (g 0 3) c (x 0) (x 3) (hg 0 3).1 (hg 0 3).2
  have p12 := pair_bound (g 1 2) c (x 1) (x 2) (hg 1 2).1 (hg 1 2).2
  have p13 := pair_bound (g 1 3) c (x 1) (x 3) (hg 1 3).1 (hg 1 3).2
  have p23 := pair_bound (g 2 3) c (x 2) (x 3) (hg 2 3).1 (hg 2 3).2
  simp only [Q4]; grind

/-- With `c < 1/3` the Gram form is positive on every nonzero `x`. -/
theorem posdef (g : Nat → Nat → Rat) (c : Rat) (hc : c < 1 / 3)
    (hg : ∀ i j, -c ≤ g i j ∧ g i j ≤ c) (x : Nat → Rat)
    (hx : x 0 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0 ∨ x 3 ≠ 0) : 0 < Q4 g x := by
  have d := dominance g c x hg
  have s0 := sq_nn (x 0); have s1 := sq_nn (x 1); have s2 := sq_nn (x 2); have s3 := sq_nn (x 3)
  have pos : 0 < x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + x 3 * x 3 := by
    have sp : ∀ y : Rat, y ≠ 0 → 0 < y * y := fun y hy => by
      by_cases h : y < 0
      · have := Rat.mul_pos (show 0 < -y by grind) (show 0 < -y by grind); grind
      · exact Rat.mul_pos (by grind) (by grind)
    rcases hx with h | h | h | h
    · have := sp _ h; grind
    · have := sp _ h; grind
    · have := sp _ h; grind
    · have := sp _ h; grind
  have := Rat.mul_pos (show 0 < 1 - 3 * c by grind) pos
  grind

/-- **The tetrahedron.** `g = −1/3` off the diagonal: the Gram form is
`(4/3) Σ xᵢ² − (1/3)(Σ xᵢ)² ≥ 0` (positive semidefinite) and vanishes at `(1, 1, 1, 1)` (rank 3):
four Bloch vectors in `ℝ³` with all `|g| = 1/3`. -/
theorem tetrahedron (x : Nat → Rat) :
    Q4 (fun _ _ => -1 / 3) x =
      (4 / 3) * (x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + x 3 * x 3) -
        (1 / 3) * ((x 0 + x 1 + x 2 + x 3) * (x 0 + x 1 + x 2 + x 3)) ∧
    Q4 (fun _ _ => -1 / 3) (fun _ => 1) = 0 := by
  simp only [Q4]; constructor <;> grind

/-- The tetrahedron's form is nonnegative: `4 Σ xᵢ² − (Σ xᵢ)² = Σ_{i<j} (xᵢ − xⱼ)²`. -/
theorem tetrahedron_psd (x : Nat → Rat) : 0 ≤ Q4 (fun _ _ => -1 / 3) x := by
  rw [(tetrahedron x).1]
  have e : (4 / 3) * (x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + x 3 * x 3) -
      (1 / 3) * ((x 0 + x 1 + x 2 + x 3) * (x 0 + x 1 + x 2 + x 3)) =
      (1 / 3) * ((x 0 - x 1) * (x 0 - x 1) + (x 0 - x 2) * (x 0 - x 2) + (x 0 - x 3) * (x 0 - x 3) +
        (x 1 - x 2) * (x 1 - x 2) + (x 1 - x 3) * (x 1 - x 3) + (x 2 - x 3) * (x 2 - x 3)) := by grind
  rw [e]
  have := sq_nn (x 0 - x 1); have := sq_nn (x 0 - x 2); have := sq_nn (x 0 - x 3)
  have := sq_nn (x 1 - x 2); have := sq_nn (x 1 - x 3); have := sq_nn (x 2 - x 3)
  grind

/-! ## Four Bloch vectors in `ℚ³` have a singular Gram matrix -/

def dot (u v : Nat → Rat) : Rat := u 0 * v 0 + u 1 * v 1 + u 2 * v 2
def det3 (u v w : Nat → Rat) : Rat :=
  u 0 * (v 1 * w 2 - v 2 * w 1) - u 1 * (v 0 * w 2 - v 2 * w 0) + u 2 * (v 0 * w 1 - v 1 * w 0)

/-- The Gram form of four vectors is `|Σ xᵢ vᵢ|²`. -/
theorem gram_is_norm (v : Nat → Nat → Rat) (hu : ∀ i, dot (v i) (v i) = 1) (x : Nat → Rat) :
    Q4 (fun i j => dot (v i) (v j)) x =
      dot (fun k => x 0 * v 0 k + x 1 * v 1 k + x 2 * v 2 k + x 3 * v 3 k)
        (fun k => x 0 * v 0 k + x 1 * v 1 k + x 2 * v 2 k + x 3 * v 3 k) := by
  have h0 := hu 0; have h1 := hu 1; have h2 := hu 2; have h3 := hu 3
  simp only [Q4, dot] at *; grind

/-- The cofactor relation: `det(v₁,v₂,v₃) v₀ − det(v₀,v₂,v₃) v₁ + det(v₀,v₁,v₃) v₂ − det(v₀,v₁,v₂) v₃ = 0`. -/
theorem cofactor_relation (v : Nat → Nat → Rat) (k : Nat) (hk : k < 3) :
    det3 (v 1) (v 2) (v 3) * v 0 k - det3 (v 0) (v 2) (v 3) * v 1 k +
      det3 (v 0) (v 1) (v 3) * v 2 k - det3 (v 0) (v 1) (v 2) * v 3 k = 0 := by
  have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases this with rfl | rfl | rfl <;> simp only [det3] <;> grind

def cross (u v : Nat → Rat) : Nat → Rat := fun k =>
  if k = 0 then u 1 * v 2 - u 2 * v 1 else if k = 1 then u 2 * v 0 - u 0 * v 2 else u 0 * v 1 - u 1 * v 0

/-- Expansion in the basis `v₀, v₁, n = v₀ × v₁`:
`|n|² w = ((w × v₁)·n) v₀ + ((v₀ × w)·n) v₁ + (w·n) n`. -/
theorem expand (u v w : Nat → Rat) (k : Nat) (hk : k < 3) :
    dot (cross u v) (cross u v) * w k =
      dot (cross w v) (cross u v) * u k + dot (cross u w) (cross u v) * v k +
        dot w (cross u v) * cross u v k := by
  have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases this with rfl | rfl | rfl <;> simp only [dot, cross] <;> grind

/-- `v₀ × (v₁ × v₀) = |v₀|² v₁ − (v₀·v₁) v₀`. -/
theorem bac_cab (u v : Nat → Rat) (k : Nat) (hk : k < 3) :
    cross u (cross v u) k = dot u u * v k - dot u v * u k := by
  have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases this with rfl | rfl | rfl <;> simp only [dot, cross] <;> grind

theorem det_is_dot (u v w : Nat → Rat) : det3 u v w = dot w (cross u v) := by
  simp only [det3, dot, cross]; grind

theorem norm_zero (u : Nat → Rat) (h : dot u u = 0) (k : Nat) (hk : k < 3) : u k = 0 := by
  simp only [dot] at h
  have a := sq_nn (u 0); have b := sq_nn (u 1); have c := sq_nn (u 2)
  have z : ∀ y : Rat, y * y = 0 → y = 0 := fun y hy => by
    rcases Rat.mul_eq_zero.mp hy with e | e <;> exact e
  have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases this with rfl | rfl | rfl
  · exact z _ (by grind)
  · exact z _ (by grind)
  · exact z _ (by grind)

/-- **Four Bloch vectors in `ℚ³` are dependent**: some nonzero `x` has `Σ xᵢ vᵢ = 0`. -/
theorem four_dependent (v : Nat → Nat → Rat) (hu : ∀ i, dot (v i) (v i) = 1) :
    ∃ x : Nat → Rat, (x 0 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0 ∨ x 3 ≠ 0) ∧
      ∀ k, k < 3 → x 0 * v 0 k + x 1 * v 1 k + x 2 * v 2 k + x 3 * v 3 k = 0 := by
  by_cases hw : det3 (v 1) (v 2) (v 3) ≠ 0 ∨ det3 (v 0) (v 2) (v 3) ≠ 0 ∨
      det3 (v 0) (v 1) (v 3) ≠ 0 ∨ det3 (v 0) (v 1) (v 2) ≠ 0
  · refine ⟨fun i => if i = 0 then det3 (v 1) (v 2) (v 3) else if i = 1 then -det3 (v 0) (v 2) (v 3)
      else if i = 2 then det3 (v 0) (v 1) (v 3) else -det3 (v 0) (v 1) (v 2), ?_, ?_⟩
    · simp; grind
    · intro k hk
      have := cofactor_relation v k hk
      simp; grind
  · have d012 : det3 (v 0) (v 1) (v 2) = 0 := by grind
    by_cases hn : dot (cross (v 0) (v 1)) (cross (v 0) (v 1)) = 0
    · -- `v₀ ∥ v₁`: `|v₀|² v₁ − (v₀·v₁) v₀ = 0`
      refine ⟨fun i => if i = 0 then -dot (v 0) (v 1) else if i = 1 then 1 else 0, by simp, ?_⟩
      intro k hk
      have hc : cross (v 0) (v 1) k = 0 := norm_zero _ hn k hk
      have b := bac_cab (v 0) (v 1) k hk
      have e : cross (v 0) (cross (v 1) (v 0)) k = 0 := by
        have hz : ∀ j, j < 3 → cross (v 1) (v 0) j = 0 := fun j hj => by
          have := norm_zero _ hn j hj
          have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
          rcases hj' with rfl | rfl | rfl <;> simp only [cross] at this ⊢ <;> grind
        have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by omega
        have z0 := hz 0 (by decide); have z1 := hz 1 (by decide); have z2 := hz 2 (by decide)
        rcases hk' with rfl | rfl | rfl <;> simp only [cross] at z0 z1 z2 ⊢ <;> grind
      rw [e, hu 0] at b
      simp; grind
    · -- `v₂ = a v₀ + b v₁`, from the expansion with `w · n = det(v₀, v₁, v₂) = 0`
      refine ⟨fun i => if i = 0 then dot (cross (v 2) (v 1)) (cross (v 0) (v 1))
        else if i = 1 then dot (cross (v 0) (v 2)) (cross (v 0) (v 1))
        else if i = 2 then -dot (cross (v 0) (v 1)) (cross (v 0) (v 1)) else 0, ?_, ?_⟩
      · right; right; left; simp; intro h; exact hn (by grind)
      · intro k hk
        have ex := expand (v 0) (v 1) (v 2) k hk
        have hd : dot (v 2) (cross (v 0) (v 1)) = 0 := by rw [← det_is_dot]; exact d012
        rw [hd] at ex
        simp; grind

/-- **On one qubit four ports cannot all be nearly orthogonal.** For four Bloch vectors in `ℚ³`
(sharp ports on one qubit, `{Uᵢ, Uⱼ} = 2 vᵢ·vⱼ`), it is impossible that every `|vᵢ·vⱼ| ≤ c` with
`c < 1/3`: some pair has `|{Uᵢ, Uⱼ}| ≥ 2/3`. The tetrahedron attains `1/3`. -/
theorem one_qubit_bound (v : Nat → Nat → Rat) (hu : ∀ i, dot (v i) (v i) = 1) (c : Rat)
    (hc : c < 1 / 3) : ¬ ∀ i j, i ≠ j → -c ≤ dot (v i) (v j) ∧ dot (v i) (v j) ≤ c := by
  intro hall
  obtain ⟨x, hx, hzero⟩ := four_dependent v hu
  have hg : ∀ i j, -c ≤ (fun i j => if i = j then 0 else dot (v i) (v j)) i j ∧
      (fun i j => if i = j then 0 else dot (v i) (v j)) i j ≤ c := by
    intro i j
    by_cases h : i = j
    · subst h; simp
      have : 0 ≤ c ∨ c < 0 := by grind
      rcases this with h0 | h0
      · grind
      · have := hall 0 1 (by decide); grind
    · simp [h]; exact hall i j h
  have pos := posdef _ c hc hg x hx
  have eq : Q4 (fun i j => if i = j then 0 else dot (v i) (v j)) x =
      Q4 (fun i j => dot (v i) (v j)) x := by simp [Q4]
  rw [eq, gram_is_norm v hu x] at pos
  have z0 := hzero 0 (by decide); have z1 := hzero 1 (by decide); have z2 := hzero 2 (by decide)
  simp only [dot] at pos
  rw [z0, z1, z2] at pos
  grind

end ObeliskV6.Forms.QubitPortBound
