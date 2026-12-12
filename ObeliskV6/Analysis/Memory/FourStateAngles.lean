import ObeliskV6.Analysis.Memory.FourStateAngular

/-!
# Supporting lines from four response columns

Work in the Euclidean response plane. The four polar angles may initially coincide.
A maximizing column in any direction is within 50 degrees of that direction, up to
a full turn. Covering the circle then forces gaps between 60 and 100 degrees. This
also excludes redundant columns. Across each gap the support switches between its two
endpoints. A tie gives an incident supporting line and bounds both incidence angles.
-/

namespace ObeliskV6.Analysis.Memory.FourStateAngles

open Real Finset FourStateAngular
open scoped Fin.CommRing

noncomputable section

private def turn (t : Fin 4 → ℝ) (i : ℤ) : ℝ :=
  t (i : Fin 4) + ((i / 4 : ℤ) : ℝ) * (2*π)

private lemma val_cast (i : Fin 4) : ((i.val : ℤ) : Fin 4) = i := by
  fin_cases i <;> rfl

private lemma val_turn (t : Fin 4 → ℝ) (i : Fin 4) : turn t i.val = t i := by
  unfold turn
  rw [val_cast, show (i.val : ℤ) / 4 = 0 by omega]
  simp

private lemma turn_add (t : Fin 4 → ℝ) (i : ℤ) : turn t (i+4) = turn t i + 2*π := by
  unfold turn
  rw [Int.cast_add, Int.cast_ofNat, show (4 : Fin 4) = 0 by decide, add_zero,
      show (i+4)/4 = i/4+1 by omega]
  push_cast
  ring

private lemma cast_lift (i : Fin 4) (z : ℤ) :
    ((↑i.val + 4*z : ℤ) : Fin 4) = i := by
  rw [Int.cast_add, val_cast, Int.cast_mul, Int.cast_ofNat, show (4 : Fin 4) = 0 by decide,
      zero_mul, add_zero]

private lemma turn_lift (t : Fin 4 → ℝ) (i : Fin 4) (z : ℤ) :
    turn t (↑i.val + 4*z) = t i + z*(2*π) := by
  unfold turn
  rw [cast_lift, show (↑i.val + 4*z) / 4 = z by omega]

private lemma turn_next (t : Fin 4 → ℝ) (i : ℤ) :
    turn t (i+1) = turn t (↑(i : Fin 4).val + 1) + ((i/4 : ℤ) : ℝ)*(2*π) := by
  have h : ((i : Fin 4).val : ℤ) + 4*(i/4) = i := by rw [Fin.val_intCast]; omega
  have h' : (i+1)/4 = (↑(i : Fin 4).val + 1 : ℤ)/4 + i/4 := by omega
  unfold turn
  rw [h', Int.cast_add, Int.cast_add (↑(i : Fin 4).val : ℤ) 1, val_cast]
  push_cast
  ring

private lemma turn_mono (t : Fin 4 → ℝ) (hm : Monotone t)
    (ht : ∀ i, 0 ≤ t i ∧ t i < 2*π) : Monotone (turn t) := by
  intro i j hij
  unfold turn
  by_cases h : i/4 = j/4
  · rw [h]
    apply add_le_add_left
    apply hm
    change (i : Fin 4).val ≤ (j : Fin 4).val
    rw [Fin.val_intCast, Fin.val_intCast]
    omega
  have hd : ((i/4 : ℤ) : ℝ) + 1 ≤ ((j/4 : ℤ) : ℝ) := by
    exact_mod_cast (show i/4 + 1 ≤ j/4 by omega)
  linarith [(ht (i : Fin 4)).2, (ht (j : Fin 4)).1, mul_le_mul_of_nonneg_right hd pi_pos.le]

private def score (R T : ℤ → ℝ) (i : ℤ) (u : ℝ) := R i * cos (u - T i)

private def Active (R T : ℤ → ℝ) (u : ℝ) (i : ℤ) : Prop :=
  ∀ j, score R T j u ≤ score R T i u

private def Near (T : ℤ → ℝ) (u : ℝ) (i : ℤ) : Prop :=
  |u - T i| ≤ 5*π/18

private lemma gap_bounds (T : ℤ → ℝ) (hm : Monotone T)
    (hp : ∀ i, T (i+4) = T i + 2*π) (hc : ∀ u, ∃ i, Near T u i) :
    ∀ i, π/3 ≤ T (i+1) - T i ∧ T (i+1) - T i ≤ 5*π/9 := by
  have hu : ∀ i, T (i+1) - T i ≤ 5*π/9 := by
    intro i
    obtain ⟨j, hj⟩ := hc ((T i + T (i+1))/2)
    obtain ⟨hl, hr⟩ := abs_le.mp hj
    rcases le_or_gt j i with h | h
    · linarith [hm h]
    · linarith [hm (show i+1 ≤ j by omega)]
  intro i
  refine ⟨?_, hu i⟩
  have h₁ := hu (i+1)
  have h₂ := hu (i+2)
  have h₃ := hu (i+3)
  rw [show i+1+1 = i+2 by omega] at h₁
  rw [show i+2+1 = i+3 by omega] at h₂
  rw [show i+3+1 = i+4 by omega, hp] at h₃
  linarith

private lemma adjacent {T : ℤ → ℝ} (hm : Monotone T)
    (hl : ∀ i, π/3 ≤ T (i+1) - T i) {u : ℝ} {i j : ℤ}
    (hu : u ∈ Set.Icc (T i) (T (i+1))) (hn : Near T u j) : j = i ∨ j = i+1 := by
  obtain ⟨hu₁, hu₂⟩ := hu
  obtain ⟨h₁, h₂⟩ := abs_le.mp hn
  by_contra h
  rcases (show j+1 ≤ i ∨ i+1 < j by omega) with hj | hj
  · linarith [hl j, hm hj, pi_pos]
  · linarith [hl (i+1), hm (show i+1+1 ≤ j by omega), pi_pos]


private lemma tie (R T : ℤ → ℝ) (hm : Monotone T)
    (hl : ∀ i, π/3 ≤ T (i+1) - T i)
    (hc : ∀ u, ∃ i, Near T u i ∧ Active R T u i)
    (hn : ∀ u i, Active R T u i → ∃ j : ℤ, (j : Fin 4) = (i : Fin 4) ∧ Near T u j)
    (i : ℤ) :
    ∃ u, Near T u i ∧ Near T u (i+1) ∧ Active R T u i ∧
      score R T (i+1) u = score R T i u := by
  have hi : T i ≤ T (i+1) := hm (by omega)
  have axis (j : ℤ) : Active R T (T j) j := by
    obtain ⟨k, hk, hka⟩ := hc (T j)
    rcases adjacent hm hl (i := j) ⟨le_rfl, hm (by omega)⟩ hk with h | h
    · rw [h] at hka
      exact hka
    · rw [h] at hk
      linarith [(abs_le.mp hk).1, hl j, pi_pos]
  let f := fun u => score R T i u - score R T (i+1) u
  have hf : Continuous f := by unfold f score; fun_prop
  have h₀ : (0 : ℝ) ∈ Set.Icc (f (T (i+1))) (f (T i)) :=
    ⟨sub_nonpos.mpr (axis (i+1) i), sub_nonneg.mpr (axis i (i+1))⟩
  obtain ⟨u, hu, he⟩ := intermediate_value_Icc' hi hf.continuousOn h₀
  have he' : score R T i u = score R T (i+1) u := sub_eq_zero.mp he
  obtain ⟨k, hk, hka⟩ := hc u
  have ha : Active R T u i := by
    rcases adjacent hm hl hu hk with h | h
    · rw [h] at hka
      exact hka
    · intro j
      rw [he', ← h]
      exact hka j
  have hb : Active R T u (i+1) := fun j => (ha j).trans_eq he'
  obtain ⟨j, hj, hjn⟩ := hn u i ha
  obtain ⟨l, hl', hln⟩ := hn u (i+1) hb
  have hne : ((i+1 : ℤ) : Fin 4) ≠ (i : Fin 4) := by simp
  have hj' : j = i := (adjacent hm hl hu hjn).resolve_right (fun e => hne (by rw [e] at hj; exact hj))
  have hl'' : l = i+1 := (adjacent hm hl hu hln).resolve_left (fun e => hne (by rw [e] at hl'; exact hl'.symm))
  rw [hj'] at hjn
  rw [hl''] at hln
  exact ⟨u, hjn, hln, ha, he'.symm⟩

private lemma lifted_bound {a : ℝ} (ha : 0 ≤ a)
    (r θ : Fin 4 → ℝ) (hr : ∀ i, 0 ≤ r i) (hm : Monotone (turn θ))
    (hc : ∀ u, ∃ i, Near (turn θ) u i ∧ Active (fun j => r j) (turn θ) u i)
    (hn : ∀ u i, Active (fun j => r j) (turn θ) u i →
      ∃ j : ℤ, (j : Fin 4) = (i : Fin 4) ∧ Near (turn θ) u j)
    (ht : ∀ u i, Active (fun j => r j) (turn θ) u i →
      let h := score (fun j => r j) (turn θ) i u
      0 < h ∧ ∀ l : Fin 4, a*r l*cos (u + θ l) ≤ h ∧ a*r l*cos (u + θ l - π/3) ≤ h) :
    3*a^2 ≤ 2 := by
  let R : ℤ → ℝ := fun j => r j
  let T := turn θ
  have hg := gap_bounds T hm (turn_add θ) (fun u => (hc u).imp fun _ h => h.1)
  choose ψ hn₀ hn₁ hact heq using fun i : Fin 4 =>
    tie R T hm (fun j => (hg j).1) hc hn i.val
  let H (i : Fin 4) := score R T i.val (ψ i)
  have hpos (i : Fin 4) : 0 < H i := (ht _ _ (hact i)).1
  let x (i : Fin 4) := ψ i - T i.val
  let y (i : Fin 4) := T (i.val+1) - ψ i
  have hx (i : Fin 4) : |x i| ≤ 5*π/18 := hn₀ i
  have hy (i : Fin 4) : |y i| ≤ 5*π/18 := by
    rw [show y i = T (i.val+1) - ψ i by rfl, abs_sub_comm]
    exact hn₁ i
  have hφ (j : ℤ) : turn ψ (j+1) - turn ψ j ≤ 5*π/9 := by
    have h₁ : turn ψ (j+1) - T (j+1) ≤ 5*π/18 := by
      dsimp only [T, turn]
      rw [add_sub_add_right_eq_sub]
      have e := (abs_le.mp (hx (↑(j+1) : Fin 4))).2
      dsimp only [x, T] at e
      rw [val_turn] at e
      exact e
    have h₂ : T (j+1) - turn ψ j ≤ 5*π/18 := by
      rw [show T = turn θ by rfl, turn_next]
      change _ - (ψ j + _ * (2*π)) ≤ _
      rw [add_sub_add_right_eq_sub]
      exact (abs_le.mp (hy j)).2
    linarith
  have hsum : ∑ i, (x i + y i) = 2*π := by
    simp only [x, y, sub_add_sub_cancel', Fin.sum_univ_four]
    norm_num
    have h₄ : T 4 = T 0 + 2*π := turn_add θ 0
    linarith
  have he₀ (i : Fin 4) : r i * cos (x i) = H i := by
    unfold H score R
    rw [val_cast]
  have he₁ (i : Fin 4) : r (i+1) * cos (y i) = H i := by
    have e := heq i
    change R (↑i.val+1) * cos (ψ i - T (↑i.val+1)) = H i at e
    rw [← cos_neg, neg_sub] at e
    unfold R at e
    rw [Int.cast_add, val_cast, Int.cast_one] at e
    exact e
  refine angular_bound ha T (turn ψ) r (fun i => (H i)⁻¹) x y (Equiv.addRight 1)
    (turn_add θ) (turn_add ψ) (fun i => (hg i).2) hφ hr (fun i => (inv_pos.mpr (hpos i)).le)
    (fun i => (hx i).trans (by linarith [pi_pos])) (fun i => (hy i).trans (by linarith [pi_pos]))
    hsum ?_ ?_ ?_
  · intro i
    rw [mul_right_comm, he₀, mul_inv_cancel₀ (hpos i).ne']
  · intro i
    change r (i+1) * _ * _ = _
    rw [mul_right_comm, he₁, mul_inv_cancel₀ (hpos i).ne']
  · intro i j
    dsimp only [T]
    rw [val_turn, show turn ψ j = ψ j + ((j / 4 : ℤ) : ℝ)*(2*π) by rfl,
      ← add_assoc, add_comm (θ i), add_sub_right_comm, cos_add_int_mul_two_pi,
      cos_add_int_mul_two_pi]
    have t := (ht _ _ (hact (j : Fin 4))).2 i
    rw [← mul_assoc, mul_right_comm (a*r i) _ (cos _), mul_right_comm (a*r i) _ (cos _)]
    constructor
    · exact (mul_le_mul_of_nonneg_right t.1 (inv_pos.mpr (hpos _)).le).trans_eq
        (mul_inv_cancel₀ (hpos _).ne')
    · exact (mul_le_mul_of_nonneg_right t.2 (inv_pos.mpr (hpos _)).le).trans_eq
        (mul_inv_cancel₀ (hpos _).ne')


/-- A support-function certificate for arbitrary four-column data. It requires neither
distinct columns nor an a priori cyclic order, symmetry, or a prescribed contact pattern. -/
theorem of_polar_data (a : ℝ) (ha : 0 ≤ a) (r θ : Fin 4 → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hθ : ∀ i, 0 ≤ θ i ∧ θ i < 2 * π)
    (hpos : ∀ u : ℝ, ∃ i, 0 < r i * cos (u - θ i))
    (ht : ∀ (u : ℝ) (i j : Fin 4), (∀ k, r k * cos (u - θ k) ≤ r i * cos (u - θ i)) →
        a * r j * cos (u + θ j) ≤ r i * cos (u - θ i) ∧
        a * r j * cos (u + θ j - π / 3) ≤ r i * cos (u - θ i))
    (hn : ∀ (u : ℝ) (i : Fin 4), (∀ k, r k * cos (u - θ k) ≤ r i * cos (u - θ i)) →
        ∃ z : ℤ, |u - (θ i + z * (2 * π))| ≤ 5 * π / 18) :
    3*a^2 ≤ 2 := by
  let σ := Tuple.sort θ
  let R (i : ℤ) := r (σ i)
  let T := turn (θ ∘ σ)
  have hs (i : ℤ) (u : ℝ) : score R T i u = r (σ i) * cos (u - θ (σ i)) := by
    unfold score R T turn
    rw [← sub_sub, cos_sub_int_mul_two_pi]
    rfl
  have hmax (u : ℝ) (i : ℤ) (hi : Active R T u i) :
      ∀ k, r k * cos (u - θ k) ≤ r (σ i) * cos (u - θ (σ i)) := by
    intro k
    have e := hi (σ.symm k).val
    rw [hs, hs, val_cast, σ.apply_symm_apply] at e
    exact e
  have hm : Monotone T := turn_mono _ (Tuple.monotone_sort θ) (fun i => hθ (σ i))
  apply lifted_bound ha (r ∘ σ) (θ ∘ σ) (fun i => hr (σ i)) hm
  · intro u
    obtain ⟨k, _, hk⟩ := exists_max_image univ (fun i => r i * cos (u - θ i)) univ_nonempty
    have h := fun i => hk i (mem_univ i)
    obtain ⟨z, hz⟩ := hn u k h
    refine ⟨↑(σ.symm k).val + 4*z, ?_, ?_⟩
    · unfold Near
      rw [turn_lift, Function.comp_apply, σ.apply_symm_apply]
      exact hz
    · intro j
      change score R T j u ≤ score R T (↑(σ.symm k).val + 4*z) u
      rw [hs, hs, cast_lift, σ.apply_symm_apply]
      exact h _
  · intro u i hi
    obtain ⟨z, hz⟩ := hn u (σ i) (hmax u i hi)
    refine ⟨↑(i : Fin 4).val + 4*z, cast_lift _ z, ?_⟩
    unfold Near
    rw [turn_lift]
    exact hz
  · intro u i hi
    have e := hmax u i hi
    have hp : 0 < score R T i u := by
      obtain ⟨j, hj⟩ := hpos u
      rw [hs]
      exact hj.trans_le (e j)
    refine ⟨hp, ?_⟩
    intro l
    have hh := ht u (σ i) (σ l) e
    rw [← hs] at hh
    exact hh

end

end ObeliskV6.Analysis.Memory.FourStateAngles
