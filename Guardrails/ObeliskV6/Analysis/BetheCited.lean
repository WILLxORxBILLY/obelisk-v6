import ObeliskV6.Analysis.BetheCited

/-! # Guard entries for `ObeliskV6.Analysis.BetheCited`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## Cited lemmas as hypotheses, Theorem A (only if) and Theorem B — `ObeliskV6/Analysis/BetheCited.lean` -/

/--
info: def ObeliskV6.Analysis.Bethe.marg : {n : ℕ} → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ :=
fun {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) =>
  (∑ σ : Equiv.Perm (Fin n) with (σ : Fin n → Fin n) i = j, ObeliskV6.Analysis.Bethe.wt A σ) /
    ∑ σ : Equiv.Perm (Fin n), ObeliskV6.Analysis.Bethe.wt A σ
-/
#guard_msgs in
#print ObeliskV6.Analysis.Bethe.marg

/--
info: def ObeliskV6.Analysis.Bethe.thr : {n : ℕ} → Matrix (Fin n) (Fin n) ℝ → ℝ → Fin n → Fin n → Prop :=
fun {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (δ : ℝ) (i j : Fin n) =>
  A i j ≠ 0 ∧ |ObeliskV6.Analysis.Bethe.marg A i j - 1 / 2| ≤ δ
-/
#guard_msgs in
#print ObeliskV6.Analysis.Bethe.thr

/--
info: def ObeliskV6.Analysis.Bethe.C4At : {n : ℕ} → (Fin n → Fin n → Prop) → Fin n → Fin n → Fin n → Fin n → Prop :=
fun {n : ℕ} (G : Fin n → Fin n → Prop) (i i' j j' : Fin n) =>
  i ≠ i' ∧
    j ≠ j' ∧
      G i j ∧
        G i j' ∧
          G i' j ∧
            G i' j' ∧ (∀ (b : Fin n), G i b ∨ G i' b → b = j ∨ b = j') ∧ ∀ (a : Fin n), G a j ∨ G a j' → a = i ∨ a = i'
-/
#guard_msgs in
#print ObeliskV6.Analysis.Bethe.C4At

/--
info: def ObeliskV6.Analysis.Bethe.Covered : {n : ℕ} → (Fin n → Fin n → Prop) → Fin n → Prop :=
fun {n : ℕ} (G : Fin n → Fin n → Prop) (i : Fin n) =>
  ∃ (i' : Fin n) (j : Fin n) (j' : Fin n), ObeliskV6.Analysis.Bethe.C4At G i i' j j'
-/
#guard_msgs in
#print ObeliskV6.Analysis.Bethe.Covered

/--
info: def ObeliskV6.Analysis.Bethe.coveredCount : {n : ℕ} → (Fin n → Fin n → Prop) → ℕ :=
fun {n : ℕ} (G : Fin n → Fin n → Prop) => (Finset.filter (ObeliskV6.Analysis.Bethe.Covered G) Finset.univ).card
-/
#guard_msgs in
#print ObeliskV6.Analysis.Bethe.coveredCount

/--
info: def ObeliskV6.Analysis.Bethe.NarangPerkins45 : Prop :=
∀ (α : ℝ),
  0 < α →
    α < 1 →
      ∃ (δ₀ : ℝ),
        0 < δ₀ ∧
          ∀ (δ : ℝ),
            0 < δ →
              δ ≤ δ₀ →
                ∃ (c : ℝ),
                  0 < c ∧
                    c < √2 ∧
                      ∀ (m : ℕ) (A : Matrix (Fin m) (Fin m) ℝ),
                        (∀ (i j : Fin m), 0 ≤ A i j) →
                          0 < A.permanent →
                            (√2 - c) ^ m < A.permanent / ObeliskV6.Analysis.Bethe.bethe A →
                              (1 - α) * (↑m : ℝ) ≤
                                (↑(ObeliskV6.Analysis.Bethe.coveredCount (ObeliskV6.Analysis.Bethe.thr A δ)) : ℝ)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Bethe.NarangPerkins45

/--
info: 'ObeliskV6.Analysis.Bethe.sum_wt_eq_permanent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Bethe.sum_wt_eq_permanent

/--
info: ObeliskV6.Analysis.Bethe.sum_wt_eq_permanent {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
  ∑ σ : Equiv.Perm (Fin n), ObeliskV6.Analysis.Bethe.wt A σ = A.permanent
-/
#guard_msgs in
#check ObeliskV6.Analysis.Bethe.sum_wt_eq_permanent

/--
info: 'ObeliskV6.Analysis.Bethe.wt_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Bethe.wt_nonneg

/--
info: ObeliskV6.Analysis.Bethe.wt_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ (i j : Fin n), 0 ≤ A i j)
  (σ : Equiv.Perm (Fin n)) : 0 ≤ ObeliskV6.Analysis.Bethe.wt A σ
-/
#guard_msgs in
#check ObeliskV6.Analysis.Bethe.wt_nonneg

/--
info: 'ObeliskV6.Analysis.Bethe.wt_pos_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Bethe.wt_pos_iff

/--
info: ObeliskV6.Analysis.Bethe.wt_pos_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ (i j : Fin n), 0 ≤ A i j)
  (σ : Equiv.Perm (Fin n)) : 0 < ObeliskV6.Analysis.Bethe.wt A σ ↔ ∀ (k : Fin n), A k ((σ : Fin n → Fin n) k) ≠ 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Bethe.wt_pos_iff

/--
info: 'ObeliskV6.Analysis.Bethe.marg_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Bethe.marg_nonneg

/--
info: ObeliskV6.Analysis.Bethe.marg_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ (i j : Fin n), 0 ≤ A i j)
  (i j : Fin n) : 0 ≤ ObeliskV6.Analysis.Bethe.marg A i j
-/
#guard_msgs in
#check ObeliskV6.Analysis.Bethe.marg_nonneg

/--
info: 'ObeliskV6.Analysis.Bethe.marg_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Bethe.marg_mul

/--
info: ObeliskV6.Analysis.Bethe.marg_mul {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
  (hT : ∑ σ : Equiv.Perm (Fin n), ObeliskV6.Analysis.Bethe.wt A σ ≠ 0) (i j : Fin n) :
  ObeliskV6.Analysis.Bethe.marg A i j * ∑ σ : Equiv.Perm (Fin n), ObeliskV6.Analysis.Bethe.wt A σ =
    ∑ σ : Equiv.Perm (Fin n) with (σ : Fin n → Fin n) i = j, ObeliskV6.Analysis.Bethe.wt A σ
-/
#guard_msgs in
#check ObeliskV6.Analysis.Bethe.marg_mul

/--
info: 'ObeliskV6.Analysis.Bethe.marg_row_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Bethe.marg_row_sum

/--
info: ObeliskV6.Analysis.Bethe.marg_row_sum {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
  (hT : ∑ σ : Equiv.Perm (Fin n), ObeliskV6.Analysis.Bethe.wt A σ ≠ 0) (i : Fin n) :
  ∑ j : Fin n, ObeliskV6.Analysis.Bethe.marg A i j = 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Bethe.marg_row_sum

/--
info: 'ObeliskV6.Analysis.Bethe.marg_col_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Bethe.marg_col_sum

/--
info: ObeliskV6.Analysis.Bethe.marg_col_sum {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
  (hT : ∑ σ : Equiv.Perm (Fin n), ObeliskV6.Analysis.Bethe.wt A σ ≠ 0) (j : Fin n) :
  ∑ i : Fin n, ObeliskV6.Analysis.Bethe.marg A i j = 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Bethe.marg_col_sum

/--
info: 'ObeliskV6.Analysis.Bethe.marg_pos_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Bethe.marg_pos_iff

/--
info: ObeliskV6.Analysis.Bethe.marg_pos_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ (i j : Fin n), 0 ≤ A i j)
  (hT : 0 < ∑ σ : Equiv.Perm (Fin n), ObeliskV6.Analysis.Bethe.wt A σ) {i j : Fin n} :
  0 < ObeliskV6.Analysis.Bethe.marg A i j ↔ ObeliskV6.Analysis.Bethe.InM A i j
-/
#guard_msgs in
#check ObeliskV6.Analysis.Bethe.marg_pos_iff

/--
info: 'ObeliskV6.Analysis.Bethe.eq_zero_of_two_half' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Bethe.eq_zero_of_two_half

/--
info: ObeliskV6.Analysis.Bethe.eq_zero_of_two_half {n : ℕ} {f : Fin n → ℝ} (hf : ∀ (b : Fin n), 0 ≤ f b)
  (hs : ∑ b : Fin n, f b = 1) {j j' : Fin n} (hjj : j ≠ j') (h1 : f j = 1 / 2) (h2 : f j' = 1 / 2) {b : Fin n}
  (hb : b ≠ j ∧ b ≠ j') : f b = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Bethe.eq_zero_of_two_half

/--
info: 'ObeliskV6.Analysis.Bethe.sum_outside' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Bethe.sum_outside

/--
info: ObeliskV6.Analysis.Bethe.sum_outside {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (i' : Fin n) {j j' : Fin n} (hjj : j ≠ j') :
  ∑ σ : Equiv.Perm (Fin n) with (σ : Fin n → Fin n) i' ≠ j ∧ (σ : Fin n → Fin n) i' ≠ j',
      ObeliskV6.Analysis.Bethe.wt A σ =
    ∑ σ : Equiv.Perm (Fin n), ObeliskV6.Analysis.Bethe.wt A σ -
        ∑ σ : Equiv.Perm (Fin n) with (σ : Fin n → Fin n) i' = j, ObeliskV6.Analysis.Bethe.wt A σ -
      ∑ σ : Equiv.Perm (Fin n) with (σ : Fin n → Fin n) i' = j', ObeliskV6.Analysis.Bethe.wt A σ
-/
#guard_msgs in
#check ObeliskV6.Analysis.Bethe.sum_outside

/--
info: 'ObeliskV6.Analysis.Bethe.angle_of_C4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Bethe.angle_of_C4

/--
info: ObeliskV6.Analysis.Bethe.angle_of_C4 {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ (i j : Fin n), 0 ≤ A i j)
  (hper : 0 < A.permanent) {δ : ℝ} (hδ : δ < 1 / 6) {i i' j j' : Fin n}
  (h : ObeliskV6.Analysis.Bethe.C4At (ObeliskV6.Analysis.Bethe.thr A δ) i i' j j') :
  (1 - 6 * δ) / (1 + 2 * δ) ≤ min (A i j * A i' j') (A i j' * A i' j) / max (A i j * A i' j') (A i j' * A i' j)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Bethe.angle_of_C4

/--
info: 'ObeliskV6.Analysis.Bethe.block_angle_stability' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Bethe.block_angle_stability

/--
info: ObeliskV6.Analysis.Bethe.block_angle_stability (hNP : ObeliskV6.Analysis.Bethe.NarangPerkins45) {α : ℝ} (hα0 : 0 < α)
  (hα1 : α < 1) :
  ∃ (δ₀ : ℝ),
    0 < δ₀ ∧
      ∀ (δ : ℝ),
        0 < δ →
          δ ≤ δ₀ →
            δ < 1 / 6 →
              ∃ (c : ℝ),
                0 < c ∧
                  c < √2 ∧
                    ∀ (m : ℕ) (A : Matrix (Fin m) (Fin m) ℝ),
                      (∀ (i j : Fin m), 0 ≤ A i j) →
                        0 < A.permanent →
                          (√2 - c) ^ m < A.permanent / ObeliskV6.Analysis.Bethe.bethe A →
                            (1 - α) * (↑m : ℝ) ≤
                                (↑(ObeliskV6.Analysis.Bethe.coveredCount (ObeliskV6.Analysis.Bethe.thr A δ)) : ℝ) ∧
                              ∀ (i i' j j' : Fin m),
                                ObeliskV6.Analysis.Bethe.C4At (ObeliskV6.Analysis.Bethe.thr A δ) i i' j j' →
                                  (1 - 6 * δ) / (1 + 2 * δ) ≤
                                    min (A i j * A i' j') (A i j' * A i' j) / max (A i j * A i' j') (A i j' * A i' j)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Bethe.block_angle_stability

/--
info: 'ObeliskV6.Analysis.Bethe.exists_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Bethe.exists_gap

/--
info: ObeliskV6.Analysis.Bethe.exists_gap {n : ℕ} (f : Fin n → Fin n → ℝ) (x : ℝ) :
  ∃ ε > 0, ∀ (i j : Fin n), f i j ≠ x → ε ≤ |f i j - x|
-/
#guard_msgs in
#check ObeliskV6.Analysis.Bethe.exists_gap

/--
info: 'ObeliskV6.Analysis.Bethe.all_covered' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Bethe.all_covered

/--
info: ObeliskV6.Analysis.Bethe.all_covered {n : ℕ} {G : Fin n → Fin n → Prop} (hn : 0 < n)
  (h : (1 - 1 / (2 * (↑n : ℝ))) * (↑n : ℝ) ≤ (↑(ObeliskV6.Analysis.Bethe.coveredCount G) : ℝ)) (i : Fin n) :
  ObeliskV6.Analysis.Bethe.Covered G i
-/
#guard_msgs in
#check ObeliskV6.Analysis.Bethe.all_covered

/--
info: 'ObeliskV6.Analysis.Bethe.one_le_of_forall_angle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Bethe.one_le_of_forall_angle

/--
info: ObeliskV6.Analysis.Bethe.one_le_of_forall_angle {x δ : ℝ} (hδ : 0 < δ)
  (h : ∀ (δ' : ℝ), 0 < δ' → δ' ≤ δ → (1 - 6 * δ') / (1 + 2 * δ') ≤ x) : 1 ≤ x
-/
#guard_msgs in
#check ObeliskV6.Analysis.Bethe.one_le_of_forall_angle

/--
info: 'ObeliskV6.Analysis.Bethe.perm_eq_two_pow_mul_bethe_only_if' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Bethe.perm_eq_two_pow_mul_bethe_only_if

/--
info: ObeliskV6.Analysis.Bethe.perm_eq_two_pow_mul_bethe_only_if {n : ℕ} (hNP : ObeliskV6.Analysis.Bethe.NarangPerkins45)
  (A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ (i j : Fin n), 0 ≤ A i j) (hper : 0 < A.permanent)
  (heq : A.permanent = √2 ^ n * ObeliskV6.Analysis.Bethe.bethe A) :
  Even n ∧
    ∀ (i : Fin n),
      ∃ (i' : Fin n) (j : Fin n) (j' : Fin n),
        i ≠ i' ∧
          j ≠ j' ∧
            ObeliskV6.Analysis.Bethe.InM A i j ∧
              ObeliskV6.Analysis.Bethe.InM A i j' ∧
                ObeliskV6.Analysis.Bethe.InM A i' j ∧
                  ObeliskV6.Analysis.Bethe.InM A i' j' ∧
                    (∀ (a b : Fin n), ObeliskV6.Analysis.Bethe.InM A a b → (a = i ∨ a = i' ↔ b = j ∨ b = j')) ∧
                      A i j * A i' j' = A i j' * A i' j
-/
#guard_msgs in
#check ObeliskV6.Analysis.Bethe.perm_eq_two_pow_mul_bethe_only_if
