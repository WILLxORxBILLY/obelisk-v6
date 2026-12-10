import ObeliskV6.Analysis.Information.Shannon

/-! # Guard entries for `ObeliskV6.Analysis.Information.Shannon`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Information.Shannon — `ObeliskV6/Analysis/Information/Shannon.lean` -/

/--
info: def ObeliskV6.Analysis.Information.Shannon.relEnt.{u_1} : {ι : Type u_1} → [Fintype ι] → (ι → ℝ) → (ι → ℝ) → ℝ :=
fun {ι : Type u_1} [Fintype ι] (p q : ι → ℝ) => ∑ i : ι, p i * Real.log (p i / q i)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.Shannon.relEnt

/--
info: 'ObeliskV6.Analysis.Information.Shannon.gibbs_pt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Shannon.gibbs_pt

/--
info: ObeliskV6.Analysis.Information.Shannon.gibbs_pt {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : 0 < s → 0 < t) :
  s - t ≤ s * Real.log (s / t)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Shannon.gibbs_pt

/--
info: 'ObeliskV6.Analysis.Information.Shannon.gibbs_pt_strict' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Shannon.gibbs_pt_strict

/--
info: ObeliskV6.Analysis.Information.Shannon.gibbs_pt_strict {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hne : s ≠ t) :
  s - t < s * Real.log (s / t)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Shannon.gibbs_pt_strict

/--
info: 'ObeliskV6.Analysis.Information.Shannon.relEnt_ge_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Shannon.relEnt_ge_sub

/--
info: ObeliskV6.Analysis.Information.Shannon.relEnt_ge_sub.{u_1} {ι : Type u_1} [Fintype ι] {p q : ι → ℝ}
  (hp : ∀ (i : ι), 0 ≤ p i) (hq : ∀ (i : ι), 0 ≤ q i) (hpq : ∀ (i : ι), 0 < p i → 0 < q i) :
  ∑ i : ι, p i - ∑ i : ι, q i ≤ ObeliskV6.Analysis.Information.Shannon.relEnt p q
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Shannon.relEnt_ge_sub

/--
info: 'ObeliskV6.Analysis.Information.Shannon.relEnt_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Shannon.relEnt_nonneg

/--
info: ObeliskV6.Analysis.Information.Shannon.relEnt_nonneg.{u_1} {ι : Type u_1} [Fintype ι] {p q : ι → ℝ}
  (hp : ∀ (i : ι), 0 ≤ p i) (hq : ∀ (i : ι), 0 ≤ q i) (hpq : ∀ (i : ι), 0 < p i → 0 < q i)
  (htot : ∑ i : ι, p i = ∑ i : ι, q i) : 0 ≤ ObeliskV6.Analysis.Information.Shannon.relEnt p q
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Shannon.relEnt_nonneg

/--
info: 'ObeliskV6.Analysis.Information.Shannon.relEnt_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Shannon.relEnt_eq_zero_iff

/--
info: ObeliskV6.Analysis.Information.Shannon.relEnt_eq_zero_iff.{u_1} {ι : Type u_1} [Fintype ι] {p q : ι → ℝ}
  (hp : ∀ (i : ι), 0 < p i) (hq : ∀ (i : ι), 0 < q i) (htot : ∑ i : ι, p i = ∑ i : ι, q i) :
  ObeliskV6.Analysis.Information.Shannon.relEnt p q = 0 ↔ p = q
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Shannon.relEnt_eq_zero_iff

/--
info: 'ObeliskV6.Analysis.Information.Shannon.relEnt_eq_games' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Shannon.relEnt_eq_games

/--
info: ObeliskV6.Analysis.Information.Shannon.relEnt_eq_games {n : ℕ} (p x : Fin n → ℝ) :
  ObeliskV6.Analysis.Games.relEntropy p x = ObeliskV6.Analysis.Information.Shannon.relEnt p x
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Shannon.relEnt_eq_games

/--
info: def ObeliskV6.Analysis.Information.Shannon.Stochastic.{u_1, u_2} : {ι : Type u_1} →
  {κ : Type u_2} → [Fintype κ] → (ι → κ → ℝ) → Prop :=
fun {ι : Type u_1} {κ : Type u_2} [Fintype κ] (M : ι → κ → ℝ) =>
  (∀ (i : ι) (k : κ), 0 ≤ M i k) ∧ ∀ (i : ι), ∑ k : κ, M i k = 1
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.Shannon.Stochastic

/--
info: def ObeliskV6.Analysis.Information.Shannon.push.{u_1, u_2} : {ι : Type u_1} →
  {κ : Type u_2} → [Fintype ι] → (ι → κ → ℝ) → (ι → ℝ) → κ → ℝ :=
fun {ι : Type u_1} {κ : Type u_2} [Fintype ι] (M : ι → κ → ℝ) (p : ι → ℝ) (k : κ) => ∑ i : ι, p i * M i k
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.Shannon.push

/--
info: 'ObeliskV6.Analysis.Information.Shannon.push_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Shannon.push_nonneg

/--
info: ObeliskV6.Analysis.Information.Shannon.push_nonneg.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι] {M : ι → κ → ℝ}
  (hM : ∀ (i : ι) (k : κ), 0 ≤ M i k) {p : ι → ℝ} (hp : ∀ (i : ι), 0 ≤ p i) (k : κ) :
  0 ≤ ObeliskV6.Analysis.Information.Shannon.push M p k
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Shannon.push_nonneg

/--
info: 'ObeliskV6.Analysis.Information.Shannon.sum_push' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Shannon.sum_push

/--
info: ObeliskV6.Analysis.Information.Shannon.sum_push.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι] [Fintype κ]
  {M : ι → κ → ℝ} (hM : ∀ (i : ι), ∑ k : κ, M i k = 1) (p : ι → ℝ) :
  ∑ k : κ, ObeliskV6.Analysis.Information.Shannon.push M p k = ∑ i : ι, p i
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Shannon.sum_push

/--
info: 'ObeliskV6.Analysis.Information.Shannon.push_pos_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Shannon.push_pos_of

/--
info: ObeliskV6.Analysis.Information.Shannon.push_pos_of.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι] {M : ι → κ → ℝ}
  (hM : ∀ (i : ι) (k : κ), 0 ≤ M i k) {p : ι → ℝ} (hp : ∀ (i : ι), 0 ≤ p i) {i : ι} {k : κ} (hpi : 0 < p i)
  (hik : 0 < M i k) : 0 < ObeliskV6.Analysis.Information.Shannon.push M p k
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Shannon.push_pos_of

/--
info: 'ObeliskV6.Analysis.Information.Shannon.push_ac' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Shannon.push_ac

/--
info: ObeliskV6.Analysis.Information.Shannon.push_ac.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι] {M : ι → κ → ℝ}
  (hM : ∀ (i : ι) (k : κ), 0 ≤ M i k) {p q : ι → ℝ} (hp : ∀ (i : ι), 0 ≤ p i) (hq : ∀ (i : ι), 0 ≤ q i)
  (hpq : ∀ (i : ι), 0 < p i → 0 < q i) (k : κ) :
  0 < ObeliskV6.Analysis.Information.Shannon.push M p k → 0 < ObeliskV6.Analysis.Information.Shannon.push M q k
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Shannon.push_ac

/--
info: 'ObeliskV6.Analysis.Information.Shannon.dpi_term' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Shannon.dpi_term

/--
info: ObeliskV6.Analysis.Information.Shannon.dpi_term {a b m c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a → 0 < b)
  (hm : 0 ≤ m) (hc : 0 ≤ c) (hd : 0 ≤ d) (hcd : 0 < a → 0 < m → 0 < c ∧ 0 < d) :
  a * m - b * m * (c / d) ≤ a * m * (Real.log (a / b) - Real.log (c / d))
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Shannon.dpi_term

/--
info: 'ObeliskV6.Analysis.Information.Shannon.relEnt_push_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Shannon.relEnt_push_le

/--
info: ObeliskV6.Analysis.Information.Shannon.relEnt_push_le.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι] [Fintype κ]
  {M : ι → κ → ℝ} (hM : ObeliskV6.Analysis.Information.Shannon.Stochastic M) {p q : ι → ℝ} (hp : ∀ (i : ι), 0 ≤ p i)
  (hq : ∀ (i : ι), 0 ≤ q i) (hpq : ∀ (i : ι), 0 < p i → 0 < q i) :
  ObeliskV6.Analysis.Information.Shannon.relEnt (ObeliskV6.Analysis.Information.Shannon.push M p)
      (ObeliskV6.Analysis.Information.Shannon.push M q) ≤
    ObeliskV6.Analysis.Information.Shannon.relEnt p q
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Shannon.relEnt_push_le

/--
info: def ObeliskV6.Analysis.Information.Shannon.ent.{u_1} : {ι : Type u_1} → [Fintype ι] → (ι → ℝ) → ℝ :=
fun {ι : Type u_1} [Fintype ι] (p : ι → ℝ) => ∑ i : ι, (p i).negMulLog
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.Shannon.ent

/--
info: 'ObeliskV6.Analysis.Information.Shannon.relEnt_eq_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Shannon.relEnt_eq_sub

/--
info: ObeliskV6.Analysis.Information.Shannon.relEnt_eq_sub.{u_1} {ι : Type u_1} [Fintype ι] {p q : ι → ℝ}
  (hp : ∀ (i : ι), 0 ≤ p i) (hpq : ∀ (i : ι), 0 < p i → 0 < q i) :
  ObeliskV6.Analysis.Information.Shannon.relEnt p q =
    -ObeliskV6.Analysis.Information.Shannon.ent p - ∑ i : ι, p i * Real.log (q i)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Shannon.relEnt_eq_sub

/--
info: def ObeliskV6.Analysis.Information.Shannon.rowTot.{u_1, u_2} : {I : Type u_1} →
  {J : Type u_2} → [Fintype J] → (I × J → ℝ) → I → ℝ :=
fun {I : Type u_1} {J : Type u_2} [Fintype J] (P : I × J → ℝ) (i : I) => ∑ j : J, P (i, j)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.Shannon.rowTot

/--
info: def ObeliskV6.Analysis.Information.Shannon.colTot.{u_1, u_2} : {I : Type u_1} →
  {J : Type u_2} → [Fintype I] → (I × J → ℝ) → J → ℝ :=
fun {I : Type u_1} {J : Type u_2} [Fintype I] (P : I × J → ℝ) (j : J) => ∑ i : I, P (i, j)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.Shannon.colTot

/--
info: def ObeliskV6.Analysis.Information.Shannon.grand.{u_1, u_2} : {I : Type u_1} →
  {J : Type u_2} → [Fintype I] → [Fintype J] → (I × J → ℝ) → ℝ :=
fun {I : Type u_1} {J : Type u_2} [Fintype I] [Fintype J] (P : I × J → ℝ) => ∑ z : I × J, P z
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.Shannon.grand

/--
info: def ObeliskV6.Analysis.Information.Shannon.productPart.{u_1, u_2} : {I : Type u_1} →
  {J : Type u_2} → [Fintype I] → [Fintype J] → (I × J → ℝ) → I × J → ℝ :=
fun {I : Type u_1} {J : Type u_2} [Fintype I] [Fintype J] (P : I × J → ℝ) (z : I × J) =>
  ObeliskV6.Analysis.Information.Shannon.rowTot P z.1 * ObeliskV6.Analysis.Information.Shannon.colTot P z.2 /
    ObeliskV6.Analysis.Information.Shannon.grand P
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.Shannon.productPart

/--
info: def ObeliskV6.Analysis.Information.Shannon.sharedInfo.{u_1, u_2} : {I : Type u_1} →
  {J : Type u_2} → [Fintype I] → [Fintype J] → (I × J → ℝ) → ℝ :=
fun {I : Type u_1} {J : Type u_2} [Fintype I] [Fintype J] (P : I × J → ℝ) =>
  ObeliskV6.Analysis.Information.Shannon.relEnt P (ObeliskV6.Analysis.Information.Shannon.productPart P)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.Shannon.sharedInfo

/--
info: def ObeliskV6.Analysis.Information.Shannon.kron.{u_1, u_2, u_3, u_4} : {I : Type u_1} →
  {J : Type u_2} → {K : Type u_3} → {L : Type u_4} → (I → K → ℝ) → (J → L → ℝ) → I × J → K × L → ℝ :=
fun {I : Type u_1} {J : Type u_2} {K : Type u_3} {L : Type u_4} (M₁ : I → K → ℝ) (M₂ : J → L → ℝ) (a : I × J)
    (k : K × L) =>
  M₁ a.1 k.1 * M₂ a.2 k.2
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.Shannon.kron

/--
info: 'ObeliskV6.Analysis.Information.Shannon.stochastic_kron' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Shannon.stochastic_kron

/--
info: ObeliskV6.Analysis.Information.Shannon.stochastic_kron.{u_1, u_2, u_3, u_4} {I : Type u_1} {J : Type u_2} {K : Type u_3}
  {L : Type u_4} [Fintype K] [Fintype L] {M₁ : I → K → ℝ} {M₂ : J → L → ℝ}
  (h1 : ObeliskV6.Analysis.Information.Shannon.Stochastic M₁)
  (h2 : ObeliskV6.Analysis.Information.Shannon.Stochastic M₂) :
  ObeliskV6.Analysis.Information.Shannon.Stochastic (ObeliskV6.Analysis.Information.Shannon.kron M₁ M₂)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Shannon.stochastic_kron

/--
info: 'ObeliskV6.Analysis.Information.Shannon.rowTot_push_kron' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Shannon.rowTot_push_kron

/--
info: ObeliskV6.Analysis.Information.Shannon.rowTot_push_kron.{u_1, u_2, u_3, u_4} {I : Type u_1} {J : Type u_2}
  {K : Type u_3} {L : Type u_4} [Fintype I] [Fintype J] [Fintype L] {M₁ : I → K → ℝ} {M₂ : J → L → ℝ}
  (h2 : ∀ (b : J), ∑ j : L, M₂ b j = 1) (P : I × J → ℝ) (i : K) :
  ObeliskV6.Analysis.Information.Shannon.rowTot
      (ObeliskV6.Analysis.Information.Shannon.push (ObeliskV6.Analysis.Information.Shannon.kron M₁ M₂) P) i =
    ObeliskV6.Analysis.Information.Shannon.push M₁ (ObeliskV6.Analysis.Information.Shannon.rowTot P) i
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Shannon.rowTot_push_kron

/--
info: 'ObeliskV6.Analysis.Information.Shannon.colTot_push_kron' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Shannon.colTot_push_kron

/--
info: ObeliskV6.Analysis.Information.Shannon.colTot_push_kron.{u_1, u_2, u_3, u_4} {I : Type u_1} {J : Type u_2}
  {K : Type u_3} {L : Type u_4} [Fintype I] [Fintype J] [Fintype K] {M₁ : I → K → ℝ} {M₂ : J → L → ℝ}
  (h1 : ∀ (a : I), ∑ i : K, M₁ a i = 1) (P : I × J → ℝ) (j : L) :
  ObeliskV6.Analysis.Information.Shannon.colTot
      (ObeliskV6.Analysis.Information.Shannon.push (ObeliskV6.Analysis.Information.Shannon.kron M₁ M₂) P) j =
    ObeliskV6.Analysis.Information.Shannon.push M₂ (ObeliskV6.Analysis.Information.Shannon.colTot P) j
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Shannon.colTot_push_kron

/--
info: 'ObeliskV6.Analysis.Information.Shannon.grand_push_kron' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Shannon.grand_push_kron

/--
info: ObeliskV6.Analysis.Information.Shannon.grand_push_kron.{u_1, u_2, u_3, u_4} {I : Type u_1} {J : Type u_2} {K : Type u_3}
  {L : Type u_4} [Fintype I] [Fintype J] [Fintype K] [Fintype L] {M₁ : I → K → ℝ} {M₂ : J → L → ℝ}
  (h1 : ObeliskV6.Analysis.Information.Shannon.Stochastic M₁)
  (h2 : ObeliskV6.Analysis.Information.Shannon.Stochastic M₂) (P : I × J → ℝ) :
  ObeliskV6.Analysis.Information.Shannon.grand
      (ObeliskV6.Analysis.Information.Shannon.push (ObeliskV6.Analysis.Information.Shannon.kron M₁ M₂) P) =
    ObeliskV6.Analysis.Information.Shannon.grand P
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Shannon.grand_push_kron

/--
info: 'ObeliskV6.Analysis.Information.Shannon.productPart_push_kron' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Shannon.productPart_push_kron

/--
info: ObeliskV6.Analysis.Information.Shannon.productPart_push_kron.{u_1, u_2, u_3, u_4} {I : Type u_1} {J : Type u_2}
  {K : Type u_3} {L : Type u_4} [Fintype I] [Fintype J] [Fintype K] [Fintype L] {M₁ : I → K → ℝ} {M₂ : J → L → ℝ}
  (h1 : ObeliskV6.Analysis.Information.Shannon.Stochastic M₁)
  (h2 : ObeliskV6.Analysis.Information.Shannon.Stochastic M₂) (P : I × J → ℝ) :
  ObeliskV6.Analysis.Information.Shannon.productPart
      (ObeliskV6.Analysis.Information.Shannon.push (ObeliskV6.Analysis.Information.Shannon.kron M₁ M₂) P) =
    ObeliskV6.Analysis.Information.Shannon.push (ObeliskV6.Analysis.Information.Shannon.kron M₁ M₂)
      (ObeliskV6.Analysis.Information.Shannon.productPart P)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Shannon.productPart_push_kron

/--
info: 'ObeliskV6.Analysis.Information.Shannon.le_rowTot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Shannon.le_rowTot

/--
info: ObeliskV6.Analysis.Information.Shannon.le_rowTot.{u_1, u_2} {I : Type u_1} {J : Type u_2} [Fintype J] {P : I × J → ℝ}
  (hP : ∀ (z : I × J), 0 ≤ P z) (z : I × J) : P z ≤ ObeliskV6.Analysis.Information.Shannon.rowTot P z.1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Shannon.le_rowTot

/--
info: 'ObeliskV6.Analysis.Information.Shannon.le_colTot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Shannon.le_colTot

/--
info: ObeliskV6.Analysis.Information.Shannon.le_colTot.{u_1, u_2} {I : Type u_1} {J : Type u_2} [Fintype I] {P : I × J → ℝ}
  (hP : ∀ (z : I × J), 0 ≤ P z) (z : I × J) : P z ≤ ObeliskV6.Analysis.Information.Shannon.colTot P z.2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Shannon.le_colTot

/--
info: 'ObeliskV6.Analysis.Information.Shannon.le_grand' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Shannon.le_grand

/--
info: ObeliskV6.Analysis.Information.Shannon.le_grand.{u_1, u_2} {I : Type u_1} {J : Type u_2} [Fintype I] [Fintype J]
  {P : I × J → ℝ} (hP : ∀ (z : I × J), 0 ≤ P z) (z : I × J) : P z ≤ ObeliskV6.Analysis.Information.Shannon.grand P
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Shannon.le_grand

/--
info: 'ObeliskV6.Analysis.Information.Shannon.productPart_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Shannon.productPart_nonneg

/--
info: ObeliskV6.Analysis.Information.Shannon.productPart_nonneg.{u_1, u_2} {I : Type u_1} {J : Type u_2} [Fintype I]
  [Fintype J] {P : I × J → ℝ} (hP : ∀ (z : I × J), 0 ≤ P z) (z : I × J) :
  0 ≤ ObeliskV6.Analysis.Information.Shannon.productPart P z
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Shannon.productPart_nonneg

/--
info: 'ObeliskV6.Analysis.Information.Shannon.productPart_pos_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Shannon.productPart_pos_of

/--
info: ObeliskV6.Analysis.Information.Shannon.productPart_pos_of.{u_1, u_2} {I : Type u_1} {J : Type u_2} [Fintype I]
  [Fintype J] {P : I × J → ℝ} (hP : ∀ (z : I × J), 0 ≤ P z) {z : I × J} (hz : 0 < P z) :
  0 < ObeliskV6.Analysis.Information.Shannon.productPart P z
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Shannon.productPart_pos_of

/--
info: 'ObeliskV6.Analysis.Information.Shannon.grand_productPart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Shannon.grand_productPart

/--
info: ObeliskV6.Analysis.Information.Shannon.grand_productPart.{u_1, u_2} {I : Type u_1} {J : Type u_2} [Fintype I]
  [Fintype J] (P : I × J → ℝ) :
  ObeliskV6.Analysis.Information.Shannon.grand (ObeliskV6.Analysis.Information.Shannon.productPart P) =
    ObeliskV6.Analysis.Information.Shannon.grand P
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Shannon.grand_productPart

/--
info: 'ObeliskV6.Analysis.Information.Shannon.sharedInfo_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Shannon.sharedInfo_nonneg

/--
info: ObeliskV6.Analysis.Information.Shannon.sharedInfo_nonneg.{u_1, u_2} {I : Type u_1} {J : Type u_2} [Fintype I]
  [Fintype J] {P : I × J → ℝ} (hP : ∀ (z : I × J), 0 ≤ P z) : 0 ≤ ObeliskV6.Analysis.Information.Shannon.sharedInfo P
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Shannon.sharedInfo_nonneg

/--
info: 'ObeliskV6.Analysis.Information.Shannon.sharedInfo_push_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Shannon.sharedInfo_push_le

/--
info: ObeliskV6.Analysis.Information.Shannon.sharedInfo_push_le.{u_1, u_2, u_3, u_4} {I : Type u_1} {J : Type u_2}
  {K : Type u_3} {L : Type u_4} [Fintype I] [Fintype J] [Fintype K] [Fintype L] {M₁ : I → K → ℝ} {M₂ : J → L → ℝ}
  (h1 : ObeliskV6.Analysis.Information.Shannon.Stochastic M₁)
  (h2 : ObeliskV6.Analysis.Information.Shannon.Stochastic M₂) {P : I × J → ℝ} (hP : ∀ (z : I × J), 0 ≤ P z) :
  ObeliskV6.Analysis.Information.Shannon.sharedInfo
      (ObeliskV6.Analysis.Information.Shannon.push (ObeliskV6.Analysis.Information.Shannon.kron M₁ M₂) P) ≤
    ObeliskV6.Analysis.Information.Shannon.sharedInfo P
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Shannon.sharedInfo_push_le

/--
info: 'ObeliskV6.Analysis.Information.Shannon.sharedInfo_antitone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Shannon.sharedInfo_antitone

/--
info: ObeliskV6.Analysis.Information.Shannon.sharedInfo_antitone.{u_1, u_2} {I : Type u_1} {J : Type u_2} [Fintype I]
  [Fintype J] {M₁ : I → I → ℝ} {M₂ : J → J → ℝ} (h1 : ObeliskV6.Analysis.Information.Shannon.Stochastic M₁)
  (h2 : ObeliskV6.Analysis.Information.Shannon.Stochastic M₂) (Ps : ℕ → I × J → ℝ) (h0 : ∀ (z : I × J), 0 ≤ Ps 0 z)
  (hstep :
    ∀ (t : ℕ),
      Ps (t + 1) =
        ObeliskV6.Analysis.Information.Shannon.push (ObeliskV6.Analysis.Information.Shannon.kron M₁ M₂) (Ps t)) :
  Antitone fun (t : ℕ) => ObeliskV6.Analysis.Information.Shannon.sharedInfo (Ps t)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Shannon.sharedInfo_antitone

/--
info: 'ObeliskV6.Analysis.Information.Shannon.sharedInfo_eq_zero_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Shannon.sharedInfo_eq_zero_iff

/--
info: ObeliskV6.Analysis.Information.Shannon.sharedInfo_eq_zero_iff.{u_1, u_2} {I : Type u_1} {J : Type u_2} [Fintype I]
  [Fintype J] {P : I × J → ℝ} (hP : ∀ (z : I × J), 0 < P z) :
  ObeliskV6.Analysis.Information.Shannon.sharedInfo P = 0 ↔
    ∃ (a : I → ℝ) (b : J → ℝ), ∀ (z : I × J), P z = a z.1 * b z.2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Shannon.sharedInfo_eq_zero_iff

/--
info: def ObeliskV6.Analysis.Information.Shannon.fibre.{u_1, u_2} : {ι : Type u_1} →
  {κ : Type u_2} → [Fintype ι] → [DecidableEq κ] → (ι → κ) → ι → Finset ι :=
fun {ι : Type u_1} {κ : Type u_2} [Fintype ι] [DecidableEq κ] (f : ι → κ) (x : ι) => {y : ι | f y = f x}
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.Shannon.fibre

/--
info: def ObeliskV6.Analysis.Information.Shannon.avg.{u_1, u_2} : {ι : Type u_1} →
  {κ : Type u_2} → [Fintype ι] → [DecidableEq κ] → (ι → κ) → (ι → ℝ) → ι → ℝ :=
fun {ι : Type u_1} {κ : Type u_2} [Fintype ι] [DecidableEq κ] (f : ι → κ) (p : ι → ℝ) (x : ι) =>
  (∑ y ∈ ObeliskV6.Analysis.Information.Shannon.fibre f x, p y) /
    (↑(ObeliskV6.Analysis.Information.Shannon.fibre f x).card : ℝ)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.Shannon.avg

/--
info: def ObeliskV6.Analysis.Information.Shannon.loss.{u_1, u_2} : {ι : Type u_1} →
  {κ : Type u_2} → [Fintype ι] → [DecidableEq κ] → (ι → κ) → (ι → ℝ) → ℝ :=
fun {ι : Type u_1} {κ : Type u_2} [Fintype ι] [DecidableEq κ] (f : ι → κ) (p : ι → ℝ) =>
  ObeliskV6.Analysis.Information.Shannon.relEnt p (ObeliskV6.Analysis.Information.Shannon.avg f p)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.Shannon.loss

/--
info: 'ObeliskV6.Analysis.Information.Shannon.mem_fibre_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Shannon.mem_fibre_self

/--
info: ObeliskV6.Analysis.Information.Shannon.mem_fibre_self.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι] [Fintype κ]
  [DecidableEq κ] (f : ι → κ) (x : ι) : x ∈ ObeliskV6.Analysis.Information.Shannon.fibre f x
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Shannon.mem_fibre_self

/--
info: 'ObeliskV6.Analysis.Information.Shannon.fibre_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Shannon.fibre_eq

/--
info: ObeliskV6.Analysis.Information.Shannon.fibre_eq.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι] [Fintype κ]
  [DecidableEq κ] {f : ι → κ} {x y : ι} (h : f y = f x) :
  ObeliskV6.Analysis.Information.Shannon.fibre f y = ObeliskV6.Analysis.Information.Shannon.fibre f x
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Shannon.fibre_eq

/--
info: 'ObeliskV6.Analysis.Information.Shannon.card_fibre_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Shannon.card_fibre_pos

/--
info: ObeliskV6.Analysis.Information.Shannon.card_fibre_pos.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι] [Fintype κ]
  [DecidableEq κ] (f : ι → κ) (x : ι) : 0 < (↑(ObeliskV6.Analysis.Information.Shannon.fibre f x).card : ℝ)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Shannon.card_fibre_pos

/--
info: 'ObeliskV6.Analysis.Information.Shannon.avg_const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Shannon.avg_const

/--
info: ObeliskV6.Analysis.Information.Shannon.avg_const.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι] [Fintype κ]
  [DecidableEq κ] {f : ι → κ} (p : ι → ℝ) {x y : ι} (h : f y = f x) :
  ObeliskV6.Analysis.Information.Shannon.avg f p y = ObeliskV6.Analysis.Information.Shannon.avg f p x
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Shannon.avg_const

/--
info: 'ObeliskV6.Analysis.Information.Shannon.sum_avg_fibre' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Shannon.sum_avg_fibre

/--
info: ObeliskV6.Analysis.Information.Shannon.sum_avg_fibre.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι] [Fintype κ]
  [DecidableEq κ] (f : ι → κ) (p : ι → ℝ) (x : ι) :
  ∑ y ∈ ObeliskV6.Analysis.Information.Shannon.fibre f x, ObeliskV6.Analysis.Information.Shannon.avg f p y =
    ∑ y ∈ ObeliskV6.Analysis.Information.Shannon.fibre f x, p y
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Shannon.sum_avg_fibre

/--
info: 'ObeliskV6.Analysis.Information.Shannon.sum_mul_avg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Shannon.sum_mul_avg

/--
info: ObeliskV6.Analysis.Information.Shannon.sum_mul_avg.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι] [Fintype κ]
  [DecidableEq κ] (f : ι → κ) (p : ι → ℝ) (h : κ → ℝ) :
  ∑ x : ι, p x * h (f x) = ∑ x : ι, ObeliskV6.Analysis.Information.Shannon.avg f p x * h (f x)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Shannon.sum_mul_avg

/--
info: 'ObeliskV6.Analysis.Information.Shannon.avg_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Shannon.avg_nonneg

/--
info: ObeliskV6.Analysis.Information.Shannon.avg_nonneg.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι] [Fintype κ]
  [DecidableEq κ] (f : ι → κ) {p : ι → ℝ} (hp : ∀ (x : ι), 0 ≤ p x) (x : ι) :
  0 ≤ ObeliskV6.Analysis.Information.Shannon.avg f p x
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Shannon.avg_nonneg

/--
info: 'ObeliskV6.Analysis.Information.Shannon.avg_pos_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Shannon.avg_pos_of

/--
info: ObeliskV6.Analysis.Information.Shannon.avg_pos_of.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι] [Fintype κ]
  [DecidableEq κ] (f : ι → κ) {p : ι → ℝ} (hp : ∀ (x : ι), 0 ≤ p x) {x : ι} (hx : 0 < p x) :
  0 < ObeliskV6.Analysis.Information.Shannon.avg f p x
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Shannon.avg_pos_of

/--
info: 'ObeliskV6.Analysis.Information.Shannon.sum_avg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Shannon.sum_avg

/--
info: ObeliskV6.Analysis.Information.Shannon.sum_avg.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι] [Fintype κ]
  [DecidableEq κ] (f : ι → κ) (p : ι → ℝ) : ∑ x : ι, ObeliskV6.Analysis.Information.Shannon.avg f p x = ∑ x : ι, p x
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Shannon.sum_avg

/--
info: 'ObeliskV6.Analysis.Information.Shannon.loss_eq_ent_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Shannon.loss_eq_ent_sub

/--
info: ObeliskV6.Analysis.Information.Shannon.loss_eq_ent_sub.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι] [Fintype κ]
  [DecidableEq κ] (f : ι → κ) {p : ι → ℝ} (hp : ∀ (x : ι), 0 ≤ p x) :
  ObeliskV6.Analysis.Information.Shannon.loss f p =
    ObeliskV6.Analysis.Information.Shannon.ent (ObeliskV6.Analysis.Information.Shannon.avg f p) -
      ObeliskV6.Analysis.Information.Shannon.ent p
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Shannon.loss_eq_ent_sub

/--
info: 'ObeliskV6.Analysis.Information.Shannon.loss_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Shannon.loss_nonneg

/--
info: ObeliskV6.Analysis.Information.Shannon.loss_nonneg.{u_1, u_2} {ι : Type u_1} {κ : Type u_2} [Fintype ι] [Fintype κ]
  [DecidableEq κ] (f : ι → κ) {p : ι → ℝ} (hp : ∀ (x : ι), 0 ≤ p x) :
  0 ≤ ObeliskV6.Analysis.Information.Shannon.loss f p
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Shannon.loss_nonneg

/--
info: 'ObeliskV6.Analysis.Information.Shannon.avg_avg_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Shannon.avg_avg_comp

/--
info: ObeliskV6.Analysis.Information.Shannon.avg_avg_comp.{u_1, u_2, u_3} {ι : Type u_1} {κ : Type u_2} {μ : Type u_3}
  [Fintype ι] [Fintype κ] [Fintype μ] [DecidableEq κ] [DecidableEq μ] (f : ι → κ) (g : κ → μ) (p : ι → ℝ) :
  ObeliskV6.Analysis.Information.Shannon.avg (g ∘ f) (ObeliskV6.Analysis.Information.Shannon.avg f p) =
    ObeliskV6.Analysis.Information.Shannon.avg (g ∘ f) p
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Shannon.avg_avg_comp

/--
info: 'ObeliskV6.Analysis.Information.Shannon.loss_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Shannon.loss_comp

/--
info: ObeliskV6.Analysis.Information.Shannon.loss_comp.{u_1, u_2, u_3} {ι : Type u_1} {κ : Type u_2} {μ : Type u_3}
  [Fintype ι] [Fintype κ] [Fintype μ] [DecidableEq κ] [DecidableEq μ] (f : ι → κ) (g : κ → μ) {p : ι → ℝ}
  (hp : ∀ (x : ι), 0 ≤ p x) :
  ObeliskV6.Analysis.Information.Shannon.loss (g ∘ f) p =
    ObeliskV6.Analysis.Information.Shannon.loss f p +
      ObeliskV6.Analysis.Information.Shannon.loss (g ∘ f) (ObeliskV6.Analysis.Information.Shannon.avg f p)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Shannon.loss_comp

/--
info: 'ObeliskV6.Analysis.Information.Shannon.loss_le_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Shannon.loss_le_comp

/--
info: ObeliskV6.Analysis.Information.Shannon.loss_le_comp.{u_1, u_2, u_3} {ι : Type u_1} {κ : Type u_2} {μ : Type u_3}
  [Fintype ι] [Fintype κ] [Fintype μ] [DecidableEq κ] [DecidableEq μ] (f : ι → κ) (g : κ → μ) {p : ι → ℝ}
  (hp : ∀ (x : ι), 0 ≤ p x) :
  ObeliskV6.Analysis.Information.Shannon.loss f p ≤ ObeliskV6.Analysis.Information.Shannon.loss (g ∘ f) p
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Shannon.loss_le_comp

/--
info: def ObeliskV6.Analysis.Information.Shannon.Refines.{u_1, u_2} : {ι : Type u_1} → {κ : Type u_2} → (ℕ → ι → κ) → Prop :=
fun {ι : Type u_1} {κ : Type u_2} (c : ℕ → ι → κ) => ∀ (k : ℕ), ∃ (g : κ → κ), c (k + 1) = g ∘ c k
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.Shannon.Refines

/--
info: 'ObeliskV6.Analysis.Information.Shannon.avg_avg_of_refines' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Shannon.avg_avg_of_refines

/--
info: ObeliskV6.Analysis.Information.Shannon.avg_avg_of_refines.{u_1, u_2} {ι : Type u_1} [Fintype ι] {κ : Type u_2}
  [Fintype κ] [DecidableEq κ] {c : ℕ → ι → κ} (hc : ObeliskV6.Analysis.Information.Shannon.Refines c) (k : ℕ)
  (p : ι → ℝ) :
  ObeliskV6.Analysis.Information.Shannon.avg (c (k + 1)) (ObeliskV6.Analysis.Information.Shannon.avg (c k) p) =
    ObeliskV6.Analysis.Information.Shannon.avg (c (k + 1)) p
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Shannon.avg_avg_of_refines

/--
info: 'ObeliskV6.Analysis.Information.Shannon.loss_chain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Shannon.loss_chain

/--
info: ObeliskV6.Analysis.Information.Shannon.loss_chain.{u_1, u_2} {ι : Type u_1} [Fintype ι] {κ : Type u_2} [Fintype κ]
  [DecidableEq κ] {c : ℕ → ι → κ} (hc : ObeliskV6.Analysis.Information.Shannon.Refines c) {p : ι → ℝ}
  (hp : ∀ (x : ι), 0 ≤ p x) (n : ℕ) :
  ObeliskV6.Analysis.Information.Shannon.loss (c n) p =
    ObeliskV6.Analysis.Information.Shannon.loss (c 0) p +
      ∑ k ∈ Finset.range n,
        ObeliskV6.Analysis.Information.Shannon.loss (c (k + 1)) (ObeliskV6.Analysis.Information.Shannon.avg (c k) p)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Shannon.loss_chain

/--
info: def ObeliskV6.Analysis.Information.Shannon.forget : Fin 2 → Unit :=
fun (x : Fin 2) => ()
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.Shannon.forget

/--
info: 'ObeliskV6.Analysis.Information.Shannon.avg_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Shannon.avg_pair

/--
info: ObeliskV6.Analysis.Information.Shannon.avg_pair (p : Fin 2 → ℝ) (x : Fin 2) :
  ObeliskV6.Analysis.Information.Shannon.avg ObeliskV6.Analysis.Information.Shannon.forget p x = (p 0 + p 1) / 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Shannon.avg_pair

/--
info: 'ObeliskV6.Analysis.Information.Shannon.fold_loss_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Shannon.fold_loss_two

/--
info: ObeliskV6.Analysis.Information.Shannon.fold_loss_two {p : Fin 2 → ℝ} (hp : ∀ (x : Fin 2), 0 ≤ p x)
  (h1 : p 0 + p 1 = 1) :
  ObeliskV6.Analysis.Information.Shannon.loss ObeliskV6.Analysis.Information.Shannon.forget p =
    Real.log 2 - ObeliskV6.Analysis.Information.Shannon.ent p
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Shannon.fold_loss_two

/--
info: 'ObeliskV6.Analysis.Information.Shannon.fold_loss_point' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.Shannon.fold_loss_point

/--
info: ObeliskV6.Analysis.Information.Shannon.fold_loss_point :
  (ObeliskV6.Analysis.Information.Shannon.loss ObeliskV6.Analysis.Information.Shannon.forget fun (x : Fin 2) =>
      if x = 0 then 1 else 0) =
    Real.log 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.Shannon.fold_loss_point
