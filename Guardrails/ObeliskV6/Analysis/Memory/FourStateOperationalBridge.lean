import ObeliskV6.Analysis.Memory.FourStateOperationalBridge

/-! # Guard entries for `ObeliskV6.Analysis.Memory.FourStateOperationalBridge`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Memory.FourStateOperationalBridge — `ObeliskV6/Analysis/Memory/FourStateOperationalBridge.lean` -/

/--
info: def ObeliskV6.Analysis.Memory.FourStateOperationalBridge.matWord.{u_1} : {α : Type u_1} →
  {n : ℕ} → (α → Matrix (Fin n) (Fin n) ℝ) → List α → Matrix (Fin n) (Fin n) ℝ :=
fun {α : Type u_1} {n : ℕ} (T : α → Matrix (Fin n) (Fin n) ℝ) (w : List α) => (List.map T w).prod
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.FourStateOperationalBridge.matWord

/--
info: 'ObeliskV6.Analysis.Memory.FourStateOperationalBridge.matWord_nil' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateOperationalBridge.matWord_nil

/--
info: ObeliskV6.Analysis.Memory.FourStateOperationalBridge.matWord_nil.{u_1} {α : Type u_1} {n : ℕ}
  (T : α → Matrix (Fin n) (Fin n) ℝ) : ObeliskV6.Analysis.Memory.FourStateOperationalBridge.matWord T [] = 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateOperationalBridge.matWord_nil

/--
info: 'ObeliskV6.Analysis.Memory.FourStateOperationalBridge.matWord_cons' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateOperationalBridge.matWord_cons

/--
info: ObeliskV6.Analysis.Memory.FourStateOperationalBridge.matWord_cons.{u_1} {α : Type u_1} {n : ℕ}
  (T : α → Matrix (Fin n) (Fin n) ℝ) (a : α) (w : List α) :
  ObeliskV6.Analysis.Memory.FourStateOperationalBridge.matWord T (a :: w) =
    T a * ObeliskV6.Analysis.Memory.FourStateOperationalBridge.matWord T w
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateOperationalBridge.matWord_cons

/--
info: 'ObeliskV6.Analysis.Memory.FourStateOperationalBridge.matWord_eq_word' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateOperationalBridge.matWord_eq_word

/--
info: ObeliskV6.Analysis.Memory.FourStateOperationalBridge.matWord_eq_word (T : Fin 2 → Matrix (Fin 4) (Fin 4) ℝ)
  (w : List (Fin 2)) :
  ObeliskV6.Analysis.Memory.FourStateOperationalBridge.matWord T w = ObeliskV6.Analysis.Memory.FourStatePolygon.word T w
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateOperationalBridge.matWord_eq_word

/--
info: 'ObeliskV6.Analysis.Memory.FourStateOperationalBridge.matWord_eq_gword' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateOperationalBridge.matWord_eq_gword

/--
info: ObeliskV6.Analysis.Memory.FourStateOperationalBridge.matWord_eq_gword (G : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ)
  (w : List (Fin 2)) :
  ObeliskV6.Analysis.Memory.FourStateOperationalBridge.matWord G w =
    ObeliskV6.Analysis.Memory.FourStateOperationalBound.gword G w
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateOperationalBridge.matWord_eq_gword

/--
info: def ObeliskV6.Analysis.Memory.FourStateOperationalBridge.krylov.{u_1, u_2} : {α : Type u_1} →
  {σ : Type u_2} → {h : ℕ} → (α → Matrix (Fin h) (Fin h) ℝ) → (σ → Fin h → ℝ) → ℕ → Submodule ℝ (Fin h → ℝ) :=
fun {α : Type u_1} {σ : Type u_2} {h : ℕ} (T : α → Matrix (Fin h) (Fin h) ℝ) (p : σ → Fin h → ℝ) (x : ℕ) =>
  Nat.brecOn x (ObeliskV6.Analysis.Memory.FourStateOperationalBridge.krylov._f T p)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.FourStateOperationalBridge.krylov

/--
info: 'ObeliskV6.Analysis.Memory.FourStateOperationalBridge.krylov_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateOperationalBridge.krylov_mono

/--
info: ObeliskV6.Analysis.Memory.FourStateOperationalBridge.krylov_mono.{u_1, u_2} {α : Type u_1} {σ : Type u_2} {h : ℕ}
  (T : α → Matrix (Fin h) (Fin h) ℝ) (p : σ → Fin h → ℝ) (k : ℕ) :
  ObeliskV6.Analysis.Memory.FourStateOperationalBridge.krylov T p k ≤
    ObeliskV6.Analysis.Memory.FourStateOperationalBridge.krylov T p (k + 1)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateOperationalBridge.krylov_mono

/--
info: 'ObeliskV6.Analysis.Memory.FourStateOperationalBridge.krylov_zero_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateOperationalBridge.krylov_zero_le

/--
info: ObeliskV6.Analysis.Memory.FourStateOperationalBridge.krylov_zero_le.{u_1, u_2} {α : Type u_1} {σ : Type u_2} {h : ℕ}
  (T : α → Matrix (Fin h) (Fin h) ℝ) (p : σ → Fin h → ℝ) (k : ℕ) :
  ObeliskV6.Analysis.Memory.FourStateOperationalBridge.krylov T p 0 ≤
    ObeliskV6.Analysis.Memory.FourStateOperationalBridge.krylov T p k
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateOperationalBridge.krylov_zero_le

/--
info: 'ObeliskV6.Analysis.Memory.FourStateOperationalBridge.krylov_le_of_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateOperationalBridge.krylov_le_of_le

/--
info: ObeliskV6.Analysis.Memory.FourStateOperationalBridge.krylov_le_of_le.{u_1, u_2} {α : Type u_1} {σ : Type u_2} {h : ℕ}
  (T : α → Matrix (Fin h) (Fin h) ℝ) (p : σ → Fin h → ℝ) {j k : ℕ} (hjk : j ≤ k) :
  ObeliskV6.Analysis.Memory.FourStateOperationalBridge.krylov T p j ≤
    ObeliskV6.Analysis.Memory.FourStateOperationalBridge.krylov T p k
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateOperationalBridge.krylov_le_of_le

/--
info: 'ObeliskV6.Analysis.Memory.FourStateOperationalBridge.krylov_step_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateOperationalBridge.krylov_step_mem

/--
info: ObeliskV6.Analysis.Memory.FourStateOperationalBridge.krylov_step_mem.{u_1, u_2} {α : Type u_1} {σ : Type u_2} {h : ℕ}
  (T : α → Matrix (Fin h) (Fin h) ℝ) (p : σ → Fin h → ℝ) (k : ℕ) (a : α) {x : Fin h → ℝ}
  (hx : x ∈ ObeliskV6.Analysis.Memory.FourStateOperationalBridge.krylov T p k) :
  (T a).mulVec x ∈ ObeliskV6.Analysis.Memory.FourStateOperationalBridge.krylov T p (k + 1)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateOperationalBridge.krylov_step_mem

/--
info: 'ObeliskV6.Analysis.Memory.FourStateOperationalBridge.matWord_mem_krylov' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateOperationalBridge.matWord_mem_krylov

/--
info: ObeliskV6.Analysis.Memory.FourStateOperationalBridge.matWord_mem_krylov.{u_1, u_2} {α : Type u_1} {σ : Type u_2} {h : ℕ}
  (T : α → Matrix (Fin h) (Fin h) ℝ) (p : σ → Fin h → ℝ) (w : List α) {k : ℕ} :
  w.length ≤ k →
    ∀ (s : σ),
      (ObeliskV6.Analysis.Memory.FourStateOperationalBridge.matWord T w).mulVec (p s) ∈
        ObeliskV6.Analysis.Memory.FourStateOperationalBridge.krylov T p k
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateOperationalBridge.matWord_mem_krylov

/--
info: 'ObeliskV6.Analysis.Memory.FourStateOperationalBridge.krylov_le_span_words' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateOperationalBridge.krylov_le_span_words

/--
info: ObeliskV6.Analysis.Memory.FourStateOperationalBridge.krylov_le_span_words.{u_1, u_2} {α : Type u_1} {σ : Type u_2}
  {h : ℕ} (T : α → Matrix (Fin h) (Fin h) ℝ) (p : σ → Fin h → ℝ) (k : ℕ) :
  ObeliskV6.Analysis.Memory.FourStateOperationalBridge.krylov T p k ≤
    Submodule.span ℝ
      {x : Fin h → ℝ |
        ∃ (w : List α) (s : σ),
          w.length ≤ k ∧ (ObeliskV6.Analysis.Memory.FourStateOperationalBridge.matWord T w).mulVec (p s) = x}
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateOperationalBridge.krylov_le_span_words

/--
info: 'ObeliskV6.Analysis.Memory.FourStateOperationalBridge.krylov_eq_of_eq_succ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateOperationalBridge.krylov_eq_of_eq_succ

/--
info: ObeliskV6.Analysis.Memory.FourStateOperationalBridge.krylov_eq_of_eq_succ.{u_1, u_2} {α : Type u_1} {σ : Type u_2}
  {h : ℕ} (T : α → Matrix (Fin h) (Fin h) ℝ) (p : σ → Fin h → ℝ) {j : ℕ}
  (hj :
    ObeliskV6.Analysis.Memory.FourStateOperationalBridge.krylov T p j =
      ObeliskV6.Analysis.Memory.FourStateOperationalBridge.krylov T p (j + 1))
  (m : ℕ) :
  ObeliskV6.Analysis.Memory.FourStateOperationalBridge.krylov T p (j + m) =
    ObeliskV6.Analysis.Memory.FourStateOperationalBridge.krylov T p j
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateOperationalBridge.krylov_eq_of_eq_succ

/--
info: 'ObeliskV6.Analysis.Memory.FourStateOperationalBridge.krylov_stabilizes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateOperationalBridge.krylov_stabilizes

/--
info: ObeliskV6.Analysis.Memory.FourStateOperationalBridge.krylov_stabilizes.{u_1, u_2} {α : Type u_1} {σ : Type u_2} {h : ℕ}
  (T : α → Matrix (Fin h) (Fin h) ℝ) (p : σ → Fin h → ℝ) :
  have r := Module.finrank ℝ ↥(ObeliskV6.Analysis.Memory.FourStateOperationalBridge.krylov T p 0);
  ObeliskV6.Analysis.Memory.FourStateOperationalBridge.krylov T p (h - r) =
    ObeliskV6.Analysis.Memory.FourStateOperationalBridge.krylov T p (h - r + 1)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateOperationalBridge.krylov_stabilizes

/--
info: 'ObeliskV6.Analysis.Memory.FourStateOperationalBridge.krylov_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateOperationalBridge.krylov_invariant

/--
info: ObeliskV6.Analysis.Memory.FourStateOperationalBridge.krylov_invariant.{u_1, u_2} {α : Type u_1} {σ : Type u_2} {h : ℕ}
  (T : α → Matrix (Fin h) (Fin h) ℝ) (p : σ → Fin h → ℝ) (a : α) {x : Fin h → ℝ}
  (hx :
    x ∈
      ObeliskV6.Analysis.Memory.FourStateOperationalBridge.krylov T p
        (h - Module.finrank ℝ ↥(ObeliskV6.Analysis.Memory.FourStateOperationalBridge.krylov T p 0))) :
  (T a).mulVec x ∈
    ObeliskV6.Analysis.Memory.FourStateOperationalBridge.krylov T p
      (h - Module.finrank ℝ ↥(ObeliskV6.Analysis.Memory.FourStateOperationalBridge.krylov T p 0))
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateOperationalBridge.krylov_invariant

/--
info: 'ObeliskV6.Analysis.Memory.FourStateOperationalBridge.krylov_invariant_of_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateOperationalBridge.krylov_invariant_of_ge

/--
info: ObeliskV6.Analysis.Memory.FourStateOperationalBridge.krylov_invariant_of_ge.{u_1, u_2} {α : Type u_1} {σ : Type u_2}
  {h : ℕ} (T : α → Matrix (Fin h) (Fin h) ℝ) (p : σ → Fin h → ℝ) {k : ℕ}
  (hk : h - Module.finrank ℝ ↥(ObeliskV6.Analysis.Memory.FourStateOperationalBridge.krylov T p 0) ≤ k) :
  ObeliskV6.Analysis.Memory.FourStateOperationalBridge.krylov T p k =
      ObeliskV6.Analysis.Memory.FourStateOperationalBridge.krylov T p
        (h - Module.finrank ℝ ↥(ObeliskV6.Analysis.Memory.FourStateOperationalBridge.krylov T p 0)) ∧
    ∀ (a : α),
      ∀ x ∈ ObeliskV6.Analysis.Memory.FourStateOperationalBridge.krylov T p k,
        (T a).mulVec x ∈ ObeliskV6.Analysis.Memory.FourStateOperationalBridge.krylov T p k
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateOperationalBridge.krylov_invariant_of_ge

/--
info: 'ObeliskV6.Analysis.Memory.FourStateOperationalBridge.matWord_mem_krylov_stable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateOperationalBridge.matWord_mem_krylov_stable

/--
info: ObeliskV6.Analysis.Memory.FourStateOperationalBridge.matWord_mem_krylov_stable.{u_1, u_2} {α : Type u_1} {σ : Type u_2}
  {h : ℕ} (T : α → Matrix (Fin h) (Fin h) ℝ) (p : σ → Fin h → ℝ) (w : List α) (s : σ) :
  (ObeliskV6.Analysis.Memory.FourStateOperationalBridge.matWord T w).mulVec (p s) ∈
    ObeliskV6.Analysis.Memory.FourStateOperationalBridge.krylov T p
      (h - Module.finrank ℝ ↥(ObeliskV6.Analysis.Memory.FourStateOperationalBridge.krylov T p 0))
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateOperationalBridge.matWord_mem_krylov_stable

/--
info: 'ObeliskV6.Analysis.Memory.FourStateOperationalBridge.krylov_intertwines' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateOperationalBridge.krylov_intertwines

/--
info: ObeliskV6.Analysis.Memory.FourStateOperationalBridge.krylov_intertwines.{u_1, u_2} {α : Type u_1} {σ : Type u_2}
  {d h : ℕ} (W : Matrix (Fin d) (Fin h) ℝ) (T : α → Matrix (Fin h) (Fin h) ℝ) (G : α → Matrix (Fin d) (Fin d) ℝ)
  (p : σ → Fin h → ℝ) (p_vis : σ → Fin d → ℝ) (k : ℕ)
  (hagree :
    ∀ (w : List α),
      w.length ≤ k + 1 →
        ∀ (s : σ),
          W.mulVec ((ObeliskV6.Analysis.Memory.FourStateOperationalBridge.matWord T w).mulVec (p s)) =
            (ObeliskV6.Analysis.Memory.FourStateOperationalBridge.matWord G w).mulVec (p_vis s))
  (a : α) {x : Fin h → ℝ} (hx : x ∈ ObeliskV6.Analysis.Memory.FourStateOperationalBridge.krylov T p k) :
  W.mulVec ((T a).mulVec x) = (G a).mulVec (W.mulVec x)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateOperationalBridge.krylov_intertwines

/--
info: 'ObeliskV6.Analysis.Memory.FourStateOperationalBridge.all_words_of_short_words' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateOperationalBridge.all_words_of_short_words

/--
info: ObeliskV6.Analysis.Memory.FourStateOperationalBridge.all_words_of_short_words.{u_1, u_2} {α : Type u_1} {σ : Type u_2}
  {d h : ℕ} (W : Matrix (Fin d) (Fin h) ℝ) (T : α → Matrix (Fin h) (Fin h) ℝ) (G : α → Matrix (Fin d) (Fin d) ℝ)
  (p : σ → Fin h → ℝ) (p_vis : σ → Fin d → ℝ) {k : ℕ}
  (hk : h - Module.finrank ℝ ↥(ObeliskV6.Analysis.Memory.FourStateOperationalBridge.krylov T p 0) ≤ k)
  (hagree :
    ∀ (w : List α),
      w.length ≤ k + 1 →
        ∀ (s : σ),
          W.mulVec ((ObeliskV6.Analysis.Memory.FourStateOperationalBridge.matWord T w).mulVec (p s)) =
            (ObeliskV6.Analysis.Memory.FourStateOperationalBridge.matWord G w).mulVec (p_vis s))
  (w : List α) (s : σ) :
  W.mulVec ((ObeliskV6.Analysis.Memory.FourStateOperationalBridge.matWord T w).mulVec (p s)) =
    (ObeliskV6.Analysis.Memory.FourStateOperationalBridge.matWord G w).mulVec (p_vis s)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateOperationalBridge.all_words_of_short_words

/--
info: 'ObeliskV6.Analysis.Memory.FourStateOperationalBridge.finrank_span_vis_le_krylov_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateOperationalBridge.finrank_span_vis_le_krylov_zero

/--
info: ObeliskV6.Analysis.Memory.FourStateOperationalBridge.finrank_span_vis_le_krylov_zero.{u_1, u_2} {α : Type u_1}
  {σ : Type u_2} {d h : ℕ} (W : Matrix (Fin d) (Fin h) ℝ) (T : α → Matrix (Fin h) (Fin h) ℝ) (p : σ → Fin h → ℝ)
  (p_vis : σ → Fin d → ℝ) (hvis : ∀ (s : σ), W.mulVec (p s) = p_vis s) :
  Module.finrank ℝ ↥(Submodule.span ℝ (Set.range p_vis)) ≤
    Module.finrank ℝ ↥(ObeliskV6.Analysis.Memory.FourStateOperationalBridge.krylov T p 0)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateOperationalBridge.finrank_span_vis_le_krylov_zero

/--
info: 'ObeliskV6.Analysis.Memory.FourStateOperationalBridge.part_four_bound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateOperationalBridge.part_four_bound

/--
info: ObeliskV6.Analysis.Memory.FourStateOperationalBridge.part_four_bound {z p n : ℕ} (h : z + p + n ≤ 4) : z + p * n ≤ 4
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateOperationalBridge.part_four_bound

/--
info: def ObeliskV6.Analysis.Memory.FourStateOperationalBridge.Simplex4 : Set (Fin 4 → ℝ) :=
{x : Fin 4 → ℝ | (∀ (j : Fin 4), 0 ≤ x j) ∧ ∑ j : Fin 4, x j = 1}
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.FourStateOperationalBridge.Simplex4

/--
info: def ObeliskV6.Analysis.Memory.FourStateOperationalBridge.SimplexSection : (Fin 4 → ℝ) → Set (Fin 4 → ℝ) :=
fun (α : Fin 4 → ℝ) => {x : Fin 4 → ℝ | (∀ (j : Fin 4), 0 ≤ x j) ∧ ∑ j : Fin 4, x j = 1 ∧ α ⬝ᵥ x = 0}
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.FourStateOperationalBridge.SimplexSection

/--
info: def ObeliskV6.Analysis.Memory.FourStateOperationalBridge.edgePt : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ :=
fun (α : Fin 4 → ℝ) (j k : Fin 4) => (-α k / (α j - α k)) • Pi.single j 1 + (α j / (α j - α k)) • Pi.single k 1
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.FourStateOperationalBridge.edgePt

/--
info: def ObeliskV6.Analysis.Memory.FourStateOperationalBridge.sectionIdx : (Fin 4 → ℝ) → Finset (Fin 4 ⊕ Fin 4 × Fin 4) :=
fun (α : Fin 4 → ℝ) =>
  Finset.map Function.Embedding.inl {i : Fin 4 | α i = 0} ∪
    Finset.map Function.Embedding.inr ({j : Fin 4 | 0 < α j} ×ˢ {k : Fin 4 | α k < 0})
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.FourStateOperationalBridge.sectionIdx

/--
info: def ObeliskV6.Analysis.Memory.FourStateOperationalBridge.sectionPt : (Fin 4 → ℝ) → Fin 4 ⊕ Fin 4 × Fin 4 → Fin 4 → ℝ :=
fun (α : Fin 4 → ℝ) (x : Fin 4 ⊕ Fin 4 × Fin 4) =>
  match (motive := Fin 4 ⊕ Fin 4 × Fin 4 → Fin 4 → ℝ) x with
  | Sum.inl i => Pi.single i 1
  | Sum.inr jk => ObeliskV6.Analysis.Memory.FourStateOperationalBridge.edgePt α jk.1 jk.2
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.FourStateOperationalBridge.sectionPt

/--
info: 'ObeliskV6.Analysis.Memory.FourStateOperationalBridge.sectionIdx_card_le_four' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateOperationalBridge.sectionIdx_card_le_four

/--
info: ObeliskV6.Analysis.Memory.FourStateOperationalBridge.sectionIdx_card_le_four (α : Fin 4 → ℝ) :
  (ObeliskV6.Analysis.Memory.FourStateOperationalBridge.sectionIdx α).card ≤ 4
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateOperationalBridge.sectionIdx_card_le_four

/--
info: 'ObeliskV6.Analysis.Memory.FourStateOperationalBridge.sectionPt_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateOperationalBridge.sectionPt_mem

/--
info: ObeliskV6.Analysis.Memory.FourStateOperationalBridge.sectionPt_mem (α : Fin 4 → ℝ) {u : Fin 4 ⊕ Fin 4 × Fin 4}
  (hu : u ∈ ObeliskV6.Analysis.Memory.FourStateOperationalBridge.sectionIdx α) :
  ObeliskV6.Analysis.Memory.FourStateOperationalBridge.sectionPt α u ∈
    ObeliskV6.Analysis.Memory.FourStateOperationalBridge.SimplexSection α
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateOperationalBridge.sectionPt_mem

/--
info: 'ObeliskV6.Analysis.Memory.FourStateOperationalBridge.simplexSection_subset_hull_idx' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateOperationalBridge.simplexSection_subset_hull_idx

/--
info: ObeliskV6.Analysis.Memory.FourStateOperationalBridge.simplexSection_subset_hull_idx (α : Fin 4 → ℝ) :
  ObeliskV6.Analysis.Memory.FourStateOperationalBridge.SimplexSection α ⊆
    (convexHull ℝ : Set (Fin 4 → ℝ) → Set (Fin 4 → ℝ))
      (ObeliskV6.Analysis.Memory.FourStateOperationalBridge.sectionPt α ''
        (↑(ObeliskV6.Analysis.Memory.FourStateOperationalBridge.sectionIdx α) : Set (Fin 4 ⊕ Fin 4 × Fin 4)))
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateOperationalBridge.simplexSection_subset_hull_idx

/--
info: 'ObeliskV6.Analysis.Memory.FourStateOperationalBridge.simplexSection_eq_hull_four' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateOperationalBridge.simplexSection_eq_hull_four

/--
info: ObeliskV6.Analysis.Memory.FourStateOperationalBridge.simplexSection_eq_hull_four (α : Fin 4 → ℝ)
  (hne : (ObeliskV6.Analysis.Memory.FourStateOperationalBridge.SimplexSection α).Nonempty) :
  ∃ (q : Fin 4 → Fin 4 → ℝ),
    (∀ (m : Fin 4), q m ∈ ObeliskV6.Analysis.Memory.FourStateOperationalBridge.SimplexSection α) ∧
      (convexHull ℝ : Set (Fin 4 → ℝ) → Set (Fin 4 → ℝ)) (Set.range q) =
        ObeliskV6.Analysis.Memory.FourStateOperationalBridge.SimplexSection α
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateOperationalBridge.simplexSection_eq_hull_four

/--
info: 'ObeliskV6.Analysis.Memory.FourStateOperationalBridge.submodule_eq_ker_dot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateOperationalBridge.submodule_eq_ker_dot

/--
info: ObeliskV6.Analysis.Memory.FourStateOperationalBridge.submodule_eq_ker_dot (R : Submodule ℝ (Fin 4 → ℝ))
  (hR : 3 ≤ Module.finrank ℝ ↥R) : ∃ (α : Fin 4 → ℝ), ∀ (x : Fin 4 → ℝ), x ∈ R ↔ α ⬝ᵥ x = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateOperationalBridge.submodule_eq_ker_dot

/--
info: def ObeliskV6.Analysis.Memory.FourStateOperationalBridge.BoundedReadout : {n : ℕ} → Matrix (Fin 3) (Fin n) ℝ → Prop :=
fun {n : ℕ} (W : Matrix (Fin 3) (Fin n) ℝ) => ∀ (j : Fin n), W 0 j = 1 ∧ |W 1 j| ≤ 1 ∧ |W 2 j| ≤ 1
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.FourStateOperationalBridge.BoundedReadout

/--
info: def ObeliskV6.Analysis.Memory.FourStateOperationalBridge.ColStoch : {m n : ℕ} → Matrix (Fin m) (Fin n) ℝ → Prop :=
fun {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) =>
  (∀ (i : Fin m) (j : Fin n), 0 ≤ M i j) ∧ ∀ (j : Fin n), ∑ i : Fin m, M i j = 1
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.FourStateOperationalBridge.ColStoch

/--
info: 'ObeliskV6.Analysis.Memory.FourStateOperationalBridge.colStoch_mulVec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateOperationalBridge.colStoch_mulVec

/--
info: ObeliskV6.Analysis.Memory.FourStateOperationalBridge.colStoch_mulVec {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ}
  (hT : ObeliskV6.Analysis.Memory.FourStateOperationalBridge.ColStoch T) {x : Fin n → ℝ} (hx0 : ∀ (j : Fin n), 0 ≤ x j)
  (hx1 : ∑ j : Fin n, x j = 1) : (∀ (i : Fin n), 0 ≤ T.mulVec x i) ∧ ∑ i : Fin n, T.mulVec x i = 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateOperationalBridge.colStoch_mulVec

/--
info: def ObeliskV6.Analysis.Memory.FourStateOperationalBridge.BoundedOperational4 : (Fin 2 → Matrix (Fin 3) (Fin 3) ℝ) →
  Matrix (Fin 3) (Fin 4) ℝ → ObeliskV6.Analysis.Memory.FourStatePolygon.Model → Prop :=
fun (G : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ) (P_vis : Matrix (Fin 3) (Fin 4) ℝ)
    (M : ObeliskV6.Analysis.Memory.FourStatePolygon.Model) =>
  ObeliskV6.Analysis.Memory.FourStateOperationalBridge.BoundedReadout M.W ∧
    (∀ (a : Fin 2), ObeliskV6.Analysis.Memory.FourStateOperationalBridge.ColStoch (M.T a)) ∧
      ObeliskV6.Analysis.Memory.FourStateOperationalBridge.ColStoch M.P ∧
        ∀ (w : List (Fin 2)),
          w.length ≤ 2 → M.record w = ObeliskV6.Analysis.Memory.FourStateOperationalBound.gword G w * P_vis
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.FourStateOperationalBridge.BoundedOperational4

/--
info: def ObeliskV6.Analysis.Memory.FourStateOperationalBridge.BoundedRealizesN.{u_1} : ℕ →
  (Fin 2 → Matrix (Fin 3) (Fin 3) ℝ) → {ι : Type u_1} → (ι → Fin 3 → ℝ) → Prop :=
fun (n : ℕ) (G : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ) {ι : Type u_1} (p : ι → Fin 3 → ℝ) =>
  ∃ (W : Matrix (Fin 3) (Fin n) ℝ) (T : Fin 2 → Matrix (Fin n) (Fin n) ℝ),
    ObeliskV6.Analysis.Memory.FourStateOperationalBridge.BoundedReadout W ∧
      (∀ (a : Fin 2), ObeliskV6.Analysis.Memory.FourStateOperationalBridge.ColStoch (T a)) ∧
        (∀ (a : Fin 2), W * T a = G a * W) ∧
          ∀ (i : ι), ∃ (μ : Fin n → ℝ), (∀ (j : Fin n), 0 ≤ μ j) ∧ ∑ j : Fin n, μ j = 1 ∧ W.mulVec μ = p i
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.FourStateOperationalBridge.BoundedRealizesN

/--
info: 'ObeliskV6.Analysis.Memory.FourStateOperationalBridge.boundedRealizesN_to_realizesN' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateOperationalBridge.boundedRealizesN_to_realizesN

/--
info: ObeliskV6.Analysis.Memory.FourStateOperationalBridge.boundedRealizesN_to_realizesN.{u_1} {n : ℕ}
  {G : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ} {ι : Type u_1} {p : ι → Fin 3 → ℝ}
  (h : ObeliskV6.Analysis.Memory.FourStateOperationalBridge.BoundedRealizesN n G p) :
  ObeliskV6.Analysis.Memory.FourStateOperationalBound.RealizesN n G p
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateOperationalBridge.boundedRealizesN_to_realizesN

/--
info: def ObeliskV6.Analysis.Memory.FourStateOperationalBridge.BoundedPolygonN.{u_1} : ℕ →
  (Fin 2 → Matrix (Fin 3) (Fin 3) ℝ) → {ι : Type u_1} → (ι → Fin 3 → ℝ) → Prop :=
fun (n : ℕ) (G : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ) {ι : Type u_1} (p : ι → Fin 3 → ℝ) =>
  ∃ (v : Fin n → Fin 3 → ℝ),
    (∀ (j : Fin n), v j 0 = 1 ∧ |v j 1| ≤ 1 ∧ |v j 2| ≤ 1) ∧
      (∀ (a : Fin 2),
          ∀ x ∈ (convexHull ℝ : Set (Fin 3 → ℝ) → Set (Fin 3 → ℝ)) (Set.range v),
            (G a).mulVec x ∈ (convexHull ℝ : Set (Fin 3 → ℝ) → Set (Fin 3 → ℝ)) (Set.range v)) ∧
        ∀ (i : ι), p i ∈ (convexHull ℝ : Set (Fin 3 → ℝ) → Set (Fin 3 → ℝ)) (Set.range v)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.FourStateOperationalBridge.BoundedPolygonN

/--
info: 'ObeliskV6.Analysis.Memory.FourStateOperationalBridge.boundedRealizesN_iff_boundedPolygonN' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateOperationalBridge.boundedRealizesN_iff_boundedPolygonN

/--
info: ObeliskV6.Analysis.Memory.FourStateOperationalBridge.boundedRealizesN_iff_boundedPolygonN.{u_1} (n : ℕ)
  (G : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ) {ι : Type u_1} (p : ι → Fin 3 → ℝ) :
  ObeliskV6.Analysis.Memory.FourStateOperationalBridge.BoundedRealizesN n G p ↔
    ObeliskV6.Analysis.Memory.FourStateOperationalBridge.BoundedPolygonN n G p
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateOperationalBridge.boundedRealizesN_iff_boundedPolygonN

/--
info: 'ObeliskV6.Analysis.Memory.FourStateOperationalBridge.bounded_operational_all_words' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateOperationalBridge.bounded_operational_all_words

/--
info: ObeliskV6.Analysis.Memory.FourStateOperationalBridge.bounded_operational_all_words
  (G : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ) (P_vis : Matrix (Fin 3) (Fin 4) ℝ) (hrank : P_vis.rank = 3)
  (M : ObeliskV6.Analysis.Memory.FourStatePolygon.Model)
  (hshort :
    ∀ (w : List (Fin 2)),
      w.length ≤ 2 → M.record w = ObeliskV6.Analysis.Memory.FourStateOperationalBound.gword G w * P_vis)
  (w : List (Fin 2)) : M.record w = ObeliskV6.Analysis.Memory.FourStateOperationalBound.gword G w * P_vis
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateOperationalBridge.bounded_operational_all_words

/--
info: 'ObeliskV6.Analysis.Memory.FourStateOperationalBridge.bounded_operational_to_polygon' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateOperationalBridge.bounded_operational_to_polygon

/--
info: ObeliskV6.Analysis.Memory.FourStateOperationalBridge.bounded_operational_to_polygon
  (G : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ) (P_vis : Matrix (Fin 3) (Fin 4) ℝ) (hrank : P_vis.rank = 3)
  (M : ObeliskV6.Analysis.Memory.FourStatePolygon.Model)
  (hM : ObeliskV6.Analysis.Memory.FourStateOperationalBridge.BoundedOperational4 G P_vis M) :
  ObeliskV6.Analysis.Memory.FourStateOperationalBridge.BoundedPolygonN 4 G fun (s : Fin 4) (r : Fin 3) => P_vis r s
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateOperationalBridge.bounded_operational_to_polygon

/--
info: 'ObeliskV6.Analysis.Memory.FourStateOperationalBridge.bounded_operational_replacement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateOperationalBridge.bounded_operational_replacement

/--
info: ObeliskV6.Analysis.Memory.FourStateOperationalBridge.bounded_operational_replacement
  (G : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ) (P_vis : Matrix (Fin 3) (Fin 4) ℝ) (hrank : P_vis.rank = 3)
  (M : ObeliskV6.Analysis.Memory.FourStatePolygon.Model)
  (hM : ObeliskV6.Analysis.Memory.FourStateOperationalBridge.BoundedOperational4 G P_vis M) :
  ∃ (M' : ObeliskV6.Analysis.Memory.FourStatePolygon.Model),
    ObeliskV6.Analysis.Memory.FourStateOperationalBridge.BoundedReadout M'.W ∧
      (∀ (a : Fin 2), ObeliskV6.Analysis.Memory.FourStateOperationalBridge.ColStoch (M'.T a)) ∧
        ObeliskV6.Analysis.Memory.FourStateOperationalBridge.ColStoch M'.P ∧
          (∀ (a : Fin 2), M'.W * M'.T a = G a * M'.W) ∧
            M'.W * M'.P = P_vis ∧
              ∀ (w : List (Fin 2)),
                M'.record w = M.record w ∧
                  M'.record w = ObeliskV6.Analysis.Memory.FourStateOperationalBound.gword G w * P_vis
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateOperationalBridge.bounded_operational_replacement

/--
info: 'ObeliskV6.Analysis.Memory.FourStateOperationalBridge.exists_bounded_operational_iff_polygon' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateOperationalBridge.exists_bounded_operational_iff_polygon

/--
info: ObeliskV6.Analysis.Memory.FourStateOperationalBridge.exists_bounded_operational_iff_polygon
  (G : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ) (P_vis : Matrix (Fin 3) (Fin 4) ℝ) (hrank : P_vis.rank = 3) :
  (∃ (M : ObeliskV6.Analysis.Memory.FourStatePolygon.Model),
      ObeliskV6.Analysis.Memory.FourStateOperationalBridge.BoundedOperational4 G P_vis M) ↔
    ObeliskV6.Analysis.Memory.FourStateOperationalBridge.BoundedPolygonN 4 G fun (s : Fin 4) (r : Fin 3) => P_vis r s
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateOperationalBridge.exists_bounded_operational_iff_polygon

/--
info: 'ObeliskV6.Analysis.Memory.FourStateOperationalBridge.diamond_operational_iff_polygon' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateOperationalBridge.diamond_operational_iff_polygon

/--
info: ObeliskV6.Analysis.Memory.FourStateOperationalBridge.diamond_operational_iff_polygon
  (G : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ) (l : ℝ) (hl : l ≠ 0) :
  ((∃ (M : ObeliskV6.Analysis.Memory.FourStatePolygon.Model),
        ObeliskV6.Analysis.Memory.FourStateOperationalBridge.BoundedOperational4 G
          (ObeliskV6.Analysis.Memory.FourStateOperationalBound.diamondMat l) M) ↔
      ObeliskV6.Analysis.Memory.FourStateOperationalBridge.BoundedRealizesN 4 G
        (ObeliskV6.Analysis.Memory.FourStateOperationalBound.diamond l)) ∧
    (ObeliskV6.Analysis.Memory.FourStateOperationalBridge.BoundedRealizesN 4 G
        (ObeliskV6.Analysis.Memory.FourStateOperationalBound.diamond l) ↔
      ObeliskV6.Analysis.Memory.FourStateOperationalBridge.BoundedPolygonN 4 G
        (ObeliskV6.Analysis.Memory.FourStateOperationalBound.diamond l))
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateOperationalBridge.diamond_operational_iff_polygon
