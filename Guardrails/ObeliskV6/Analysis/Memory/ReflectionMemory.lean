import ObeliskV6.Analysis.Memory.ReflectionMemory

/-! # Guard entries for `ObeliskV6.Analysis.Memory.ReflectionMemory`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Memory.ReflectionMemory — `ObeliskV6/Analysis/Memory/ReflectionMemory.lean` -/

/--
info: def ObeliskV6.Analysis.Memory.ReflectionMemory.rot : ℝ → ℝ × ℝ → ℝ × ℝ :=
fun (θ : ℝ) (p : ℝ × ℝ) => (p.1 * Real.cos θ - p.2 * Real.sin θ, p.1 * Real.sin θ + p.2 * Real.cos θ)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.ReflectionMemory.rot

/--
info: def ObeliskV6.Analysis.Memory.ReflectionMemory.nsq : ℝ × ℝ → ℝ :=
fun (p : ℝ × ℝ) => p.1 ^ 2 + p.2 ^ 2
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.ReflectionMemory.nsq

/--
info: 'ObeliskV6.Analysis.Memory.ReflectionMemory.nsq_rot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.ReflectionMemory.nsq_rot

/--
info: ObeliskV6.Analysis.Memory.ReflectionMemory.nsq_rot (θ : ℝ) (p : ℝ × ℝ) :
  ObeliskV6.Analysis.Memory.ReflectionMemory.nsq (ObeliskV6.Analysis.Memory.ReflectionMemory.rot θ p) =
    ObeliskV6.Analysis.Memory.ReflectionMemory.nsq p
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.ReflectionMemory.nsq_rot

/--
info: 'ObeliskV6.Analysis.Memory.ReflectionMemory.rot_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.ReflectionMemory.rot_add

/--
info: ObeliskV6.Analysis.Memory.ReflectionMemory.rot_add (θ φ : ℝ) (p : ℝ × ℝ) :
  ObeliskV6.Analysis.Memory.ReflectionMemory.rot θ (ObeliskV6.Analysis.Memory.ReflectionMemory.rot φ p) =
    ObeliskV6.Analysis.Memory.ReflectionMemory.rot (θ + φ) p
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.ReflectionMemory.rot_add

/--
info: 'ObeliskV6.Analysis.Memory.ReflectionMemory.rot_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.ReflectionMemory.rot_zero

/--
info: ObeliskV6.Analysis.Memory.ReflectionMemory.rot_zero (p : ℝ × ℝ) : ObeliskV6.Analysis.Memory.ReflectionMemory.rot 0 p = p
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.ReflectionMemory.rot_zero

/--
info: 'ObeliskV6.Analysis.Memory.ReflectionMemory.rot_fix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.ReflectionMemory.rot_fix

/--
info: ObeliskV6.Analysis.Memory.ReflectionMemory.rot_fix (φ : ℝ) (hφ : Real.cos φ ≠ 1) (p : ℝ × ℝ)
  (h : ObeliskV6.Analysis.Memory.ReflectionMemory.rot φ p = p) : p = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.ReflectionMemory.rot_fix

/--
info: 'ObeliskV6.Analysis.Memory.ReflectionMemory.mixture_extreme' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.ReflectionMemory.mixture_extreme

/--
info: ObeliskV6.Analysis.Memory.ReflectionMemory.mixture_extreme {n : ℕ} (p : Fin n → ℝ × ℝ) (w : Fin n → ℝ)
  (hw : ∀ (i : Fin n), 0 ≤ w i) (h1 : ∑ i : Fin n, w i = 1) (M : ℝ)
  (hM : ∀ (i : Fin n), ObeliskV6.Analysis.Memory.ReflectionMemory.nsq (p i) ≤ M) (q : ℝ × ℝ)
  (hq : q = (∑ i : Fin n, w i * (p i).1, ∑ i : Fin n, w i * (p i).2))
  (hqM : ObeliskV6.Analysis.Memory.ReflectionMemory.nsq q = M) (i : Fin n) (hi : 0 < w i) : p i = q
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.ReflectionMemory.mixture_extreme

/--
info: 'ObeliskV6.Analysis.Memory.ReflectionMemory.states_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.ReflectionMemory.states_ge

/--
info: ObeliskV6.Analysis.Memory.ReflectionMemory.states_ge {n : ℕ} (m : ℕ) (θ : ℝ) (p : Fin n → ℝ × ℝ) (T : Fin n → Fin n → ℝ)
  (hT : ∀ (i j : Fin n), 0 ≤ T i j) (hT1 : ∀ (j : Fin n), ∑ i : Fin n, T i j = 1)
  (hcarry :
    ∀ (j : Fin n),
      ObeliskV6.Analysis.Memory.ReflectionMemory.rot θ (p j) =
        (∑ i : Fin n, T i j * (p i).1, ∑ i : Fin n, T i j * (p i).2))
  (hθ : ∀ (k : ℕ), 0 < k → k < m → Real.cos ((↑k : ℝ) * θ) ≠ 1) (hp : ∃ (j : Fin n), p j ≠ 0) : m ≤ n
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.ReflectionMemory.states_ge

/--
info: def ObeliskV6.Analysis.Memory.ReflectionMemory.lin : ℝ → ℝ → ℝ → ℝ → ℝ × ℝ → ℝ × ℝ :=
fun (a b c d : ℝ) (p : ℝ × ℝ) => (a * p.1 + b * p.2, c * p.1 + d * p.2)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.ReflectionMemory.lin

/--
info: def ObeliskV6.Analysis.Memory.ReflectionMemory.Carries : {n : ℕ} →
  (Fin n → ℝ × ℝ) → (Fin n → Fin n → ℝ) → (ℝ × ℝ → ℝ × ℝ) → Prop :=
fun {n : ℕ} (p : Fin n → ℝ × ℝ) (T : Fin n → Fin n → ℝ) (L : ℝ × ℝ → ℝ × ℝ) =>
  ∀ (j : Fin n), L (p j) = (∑ i : Fin n, T i j * (p i).1, ∑ i : Fin n, T i j * (p i).2)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.ReflectionMemory.Carries

/--
info: def ObeliskV6.Analysis.Memory.ReflectionMemory.tmul : {n : ℕ} →
  (Fin n → Fin n → ℝ) → (Fin n → Fin n → ℝ) → Fin n → Fin n → ℝ :=
fun {n : ℕ} (S T : Fin n → Fin n → ℝ) (i j : Fin n) => ∑ k : Fin n, S i k * T k j
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.ReflectionMemory.tmul

/--
info: 'ObeliskV6.Analysis.Memory.ReflectionMemory.tmul_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.ReflectionMemory.tmul_nonneg

/--
info: ObeliskV6.Analysis.Memory.ReflectionMemory.tmul_nonneg {n : ℕ} (S T : Fin n → Fin n → ℝ)
  (hS : ∀ (i j : Fin n), 0 ≤ S i j) (hT : ∀ (i j : Fin n), 0 ≤ T i j) (i j : Fin n) :
  0 ≤ ObeliskV6.Analysis.Memory.ReflectionMemory.tmul S T i j
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.ReflectionMemory.tmul_nonneg

/--
info: 'ObeliskV6.Analysis.Memory.ReflectionMemory.tmul_col' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.ReflectionMemory.tmul_col

/--
info: ObeliskV6.Analysis.Memory.ReflectionMemory.tmul_col {n : ℕ} (S T : Fin n → Fin n → ℝ)
  (hS : ∀ (j : Fin n), ∑ i : Fin n, S i j = 1) (hT : ∀ (j : Fin n), ∑ i : Fin n, T i j = 1) (j : Fin n) :
  ∑ i : Fin n, ObeliskV6.Analysis.Memory.ReflectionMemory.tmul S T i j = 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.ReflectionMemory.tmul_col

/--
info: 'ObeliskV6.Analysis.Memory.ReflectionMemory.carries_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.ReflectionMemory.carries_comp

/--
info: ObeliskV6.Analysis.Memory.ReflectionMemory.carries_comp {n : ℕ} (p : Fin n → ℝ × ℝ) (S T : Fin n → Fin n → ℝ)
  (a b c d : ℝ) (L : ℝ × ℝ → ℝ × ℝ) (hT : ObeliskV6.Analysis.Memory.ReflectionMemory.Carries p T L)
  (hS :
    ObeliskV6.Analysis.Memory.ReflectionMemory.Carries p S (ObeliskV6.Analysis.Memory.ReflectionMemory.lin a b c d)) :
  ObeliskV6.Analysis.Memory.ReflectionMemory.Carries p (ObeliskV6.Analysis.Memory.ReflectionMemory.tmul S T)
    (ObeliskV6.Analysis.Memory.ReflectionMemory.lin a b c d ∘ L)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.ReflectionMemory.carries_comp

/--
info: def ObeliskV6.Analysis.Memory.ReflectionMemory.refl : ℝ → ℝ × ℝ → ℝ × ℝ :=
fun (φ : ℝ) =>
  ObeliskV6.Analysis.Memory.ReflectionMemory.lin (Real.cos (2 * φ)) (Real.sin (2 * φ)) (Real.sin (2 * φ))
    (-Real.cos (2 * φ))
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.ReflectionMemory.refl

/--
info: 'ObeliskV6.Analysis.Memory.ReflectionMemory.refl_refl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.ReflectionMemory.refl_refl

/--
info: ObeliskV6.Analysis.Memory.ReflectionMemory.refl_refl (φ : ℝ) (p : ℝ × ℝ) :
  ObeliskV6.Analysis.Memory.ReflectionMemory.refl φ (ObeliskV6.Analysis.Memory.ReflectionMemory.refl 0 p) =
    ObeliskV6.Analysis.Memory.ReflectionMemory.rot (2 * φ) p
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.ReflectionMemory.refl_refl

/--
info: 'ObeliskV6.Analysis.Memory.ReflectionMemory.cos_ne_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.ReflectionMemory.cos_ne_one

/--
info: ObeliskV6.Analysis.Memory.ReflectionMemory.cos_ne_one (m k : ℕ) (hk : 0 < k) (hkm : k < m) :
  Real.cos ((↑k : ℝ) * (2 * Real.pi / (↑m : ℝ))) ≠ 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.ReflectionMemory.cos_ne_one

/--
info: 'ObeliskV6.Analysis.Memory.ReflectionMemory.two_reflections' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.ReflectionMemory.two_reflections

/--
info: ObeliskV6.Analysis.Memory.ReflectionMemory.two_reflections {n : ℕ} (m : ℕ) (p : Fin n → ℝ × ℝ)
  (TA TB : Fin n → Fin n → ℝ) (hA : ∀ (i j : Fin n), 0 ≤ TA i j) (hA1 : ∀ (j : Fin n), ∑ i : Fin n, TA i j = 1)
  (hB : ∀ (i j : Fin n), 0 ≤ TB i j) (hB1 : ∀ (j : Fin n), ∑ i : Fin n, TB i j = 1)
  (cA : ObeliskV6.Analysis.Memory.ReflectionMemory.Carries p TA (ObeliskV6.Analysis.Memory.ReflectionMemory.refl 0))
  (cB :
    ObeliskV6.Analysis.Memory.ReflectionMemory.Carries p TB
      (ObeliskV6.Analysis.Memory.ReflectionMemory.refl (Real.pi / (↑m : ℝ))))
  (hp : ∃ (j : Fin n), p j ≠ 0) : m ≤ n
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.ReflectionMemory.two_reflections

/--
info: def ObeliskV6.Analysis.Memory.ReflectionMemory.vtx : ℝ → ℝ → ℝ × ℝ :=
fun (R α : ℝ) => (R * Real.cos α, R * Real.sin α)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.ReflectionMemory.vtx

/--
info: 'ObeliskV6.Analysis.Memory.ReflectionMemory.refl_vtx' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.ReflectionMemory.refl_vtx

/--
info: ObeliskV6.Analysis.Memory.ReflectionMemory.refl_vtx (φ R α : ℝ) :
  ObeliskV6.Analysis.Memory.ReflectionMemory.refl φ (ObeliskV6.Analysis.Memory.ReflectionMemory.vtx R α) =
    ObeliskV6.Analysis.Memory.ReflectionMemory.vtx R (2 * φ - α)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.ReflectionMemory.refl_vtx

/--
info: 'ObeliskV6.Analysis.Memory.ReflectionMemory.vtx_periodic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.ReflectionMemory.vtx_periodic

/--
info: ObeliskV6.Analysis.Memory.ReflectionMemory.vtx_periodic (R α : ℝ) (z : ℤ) :
  ObeliskV6.Analysis.Memory.ReflectionMemory.vtx R (α - (↑z : ℝ) * (2 * Real.pi)) =
    ObeliskV6.Analysis.Memory.ReflectionMemory.vtx R α
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.ReflectionMemory.vtx_periodic

/--
info: def ObeliskV6.Analysis.Memory.ReflectionMemory.perm : {n : ℕ} → (Fin n → Fin n) → Fin n → Fin n → ℝ :=
fun {n : ℕ} (σ : Fin n → Fin n) (i j : Fin n) => if i = σ j then 1 else 0
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.ReflectionMemory.perm

/--
info: 'ObeliskV6.Analysis.Memory.ReflectionMemory.perm_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.ReflectionMemory.perm_nonneg

/--
info: ObeliskV6.Analysis.Memory.ReflectionMemory.perm_nonneg {n : ℕ} (σ : Fin n → Fin n) (i j : Fin n) :
  0 ≤ ObeliskV6.Analysis.Memory.ReflectionMemory.perm σ i j
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.ReflectionMemory.perm_nonneg

/--
info: 'ObeliskV6.Analysis.Memory.ReflectionMemory.perm_col' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.ReflectionMemory.perm_col

/--
info: ObeliskV6.Analysis.Memory.ReflectionMemory.perm_col {n : ℕ} (σ : Fin n → Fin n) (j : Fin n) :
  ∑ i : Fin n, ObeliskV6.Analysis.Memory.ReflectionMemory.perm σ i j = 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.ReflectionMemory.perm_col

/--
info: 'ObeliskV6.Analysis.Memory.ReflectionMemory.perm_carries' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.ReflectionMemory.perm_carries

/--
info: ObeliskV6.Analysis.Memory.ReflectionMemory.perm_carries {n : ℕ} (σ : Fin n → Fin n) (p : Fin n → ℝ × ℝ)
  (L : ℝ × ℝ → ℝ × ℝ) (h : ∀ (j : Fin n), L (p j) = p (σ j)) :
  ObeliskV6.Analysis.Memory.ReflectionMemory.Carries p (ObeliskV6.Analysis.Memory.ReflectionMemory.perm σ) L
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.ReflectionMemory.perm_carries

/--
info: 'ObeliskV6.Analysis.Memory.ReflectionMemory.one_reflection_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.ReflectionMemory.one_reflection_three

/--
info: ObeliskV6.Analysis.Memory.ReflectionMemory.one_reflection_three (R φ : ℝ) :
  have p :=
    ![ObeliskV6.Analysis.Memory.ReflectionMemory.vtx R φ,
      ObeliskV6.Analysis.Memory.ReflectionMemory.vtx R (φ + 2 * Real.pi / 3),
      ObeliskV6.Analysis.Memory.ReflectionMemory.vtx R (φ - 2 * Real.pi / 3)];
  ObeliskV6.Analysis.Memory.ReflectionMemory.Carries p (ObeliskV6.Analysis.Memory.ReflectionMemory.perm ![0, 2, 1])
    (ObeliskV6.Analysis.Memory.ReflectionMemory.refl φ)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.ReflectionMemory.one_reflection_three

/--
info: def ObeliskV6.Analysis.Memory.ReflectionMemory.gon : ℕ → ℝ → ℕ → ℝ × ℝ :=
fun (m : ℕ) (R : ℝ) (j : ℕ) => ObeliskV6.Analysis.Memory.ReflectionMemory.vtx R (2 * Real.pi * (↑j : ℝ) / (↑m : ℝ))
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.ReflectionMemory.gon

/--
info: 'ObeliskV6.Analysis.Memory.ReflectionMemory.gon_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.ReflectionMemory.gon_neg

/--
info: ObeliskV6.Analysis.Memory.ReflectionMemory.gon_neg (m : ℕ) (hm : 0 < m) (R : ℝ) (j : ℕ) (hj : j < m) :
  ObeliskV6.Analysis.Memory.ReflectionMemory.gon m R ((m - j) % m) =
    ObeliskV6.Analysis.Memory.ReflectionMemory.vtx R (2 * 0 - 2 * Real.pi * (↑j : ℝ) / (↑m : ℝ))
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.ReflectionMemory.gon_neg

/--
info: 'ObeliskV6.Analysis.Memory.ReflectionMemory.gon_one_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.ReflectionMemory.gon_one_sub

/--
info: ObeliskV6.Analysis.Memory.ReflectionMemory.gon_one_sub (m : ℕ) (hm : 1 < m) (R : ℝ) (j : ℕ) (hj : j < m) :
  ObeliskV6.Analysis.Memory.ReflectionMemory.gon m R ((m + 1 - j) % m) =
    ObeliskV6.Analysis.Memory.ReflectionMemory.vtx R (2 * (Real.pi / (↑m : ℝ)) - 2 * Real.pi * (↑j : ℝ) / (↑m : ℝ))
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.ReflectionMemory.gon_one_sub

/--
info: 'ObeliskV6.Analysis.Memory.ReflectionMemory.polygon_carries' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.ReflectionMemory.polygon_carries

/--
info: ObeliskV6.Analysis.Memory.ReflectionMemory.polygon_carries (m : ℕ) (hm : 1 < m) (R : ℝ) :
  ObeliskV6.Analysis.Memory.ReflectionMemory.Carries
      (fun (j : Fin m) => ObeliskV6.Analysis.Memory.ReflectionMemory.gon m R (↑j : ℕ))
      (ObeliskV6.Analysis.Memory.ReflectionMemory.perm fun (j : Fin m) => ⟨(m - (↑j : ℕ)) % m, ⋯⟩)
      (ObeliskV6.Analysis.Memory.ReflectionMemory.refl 0) ∧
    ObeliskV6.Analysis.Memory.ReflectionMemory.Carries
      (fun (j : Fin m) => ObeliskV6.Analysis.Memory.ReflectionMemory.gon m R (↑j : ℕ))
      (ObeliskV6.Analysis.Memory.ReflectionMemory.perm fun (j : Fin m) => ⟨(m + 1 - (↑j : ℕ)) % m, ⋯⟩)
      (ObeliskV6.Analysis.Memory.ReflectionMemory.refl (Real.pi / (↑m : ℝ)))
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.ReflectionMemory.polygon_carries

/--
info: 'ObeliskV6.Analysis.Memory.ReflectionMemory.two_reflections_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.ReflectionMemory.two_reflections_exact

/--
info: ObeliskV6.Analysis.Memory.ReflectionMemory.two_reflections_exact (m : ℕ) (hm : 1 < m) (R : ℝ) (hR : R ≠ 0) :
  (∀ (n : ℕ) (p : Fin n → ℝ × ℝ) (TA TB : Fin n → Fin n → ℝ),
      (∀ (i j : Fin n), 0 ≤ TA i j) →
        (∀ (j : Fin n), ∑ i : Fin n, TA i j = 1) →
          (∀ (i j : Fin n), 0 ≤ TB i j) →
            (∀ (j : Fin n), ∑ i : Fin n, TB i j = 1) →
              ObeliskV6.Analysis.Memory.ReflectionMemory.Carries p TA
                  (ObeliskV6.Analysis.Memory.ReflectionMemory.refl 0) →
                ObeliskV6.Analysis.Memory.ReflectionMemory.Carries p TB
                    (ObeliskV6.Analysis.Memory.ReflectionMemory.refl (Real.pi / (↑m : ℝ))) →
                  (∃ (j : Fin n), p j ≠ 0) → m ≤ n) ∧
    ∃ (p : Fin m → ℝ × ℝ) (TA : Fin m → Fin m → ℝ) (TB : Fin m → Fin m → ℝ),
      (∀ (i j : Fin m), 0 ≤ TA i j) ∧
        (∀ (j : Fin m), ∑ i : Fin m, TA i j = 1) ∧
          (∀ (i j : Fin m), 0 ≤ TB i j) ∧
            (∀ (j : Fin m), ∑ i : Fin m, TB i j = 1) ∧
              ObeliskV6.Analysis.Memory.ReflectionMemory.Carries p TA
                  (ObeliskV6.Analysis.Memory.ReflectionMemory.refl 0) ∧
                ObeliskV6.Analysis.Memory.ReflectionMemory.Carries p TB
                    (ObeliskV6.Analysis.Memory.ReflectionMemory.refl (Real.pi / (↑m : ℝ))) ∧
                  ∃ (j : Fin m), p j ≠ 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.ReflectionMemory.two_reflections_exact
