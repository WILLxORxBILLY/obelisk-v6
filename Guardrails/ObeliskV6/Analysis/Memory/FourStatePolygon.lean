import ObeliskV6.Analysis.Memory.FourStatePolygon

/-! # Guard entries for `ObeliskV6.Analysis.Memory.FourStatePolygon`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Memory.FourStatePolygon — `ObeliskV6/Analysis/Memory/FourStatePolygon.lean` -/

/--
info: structure ObeliskV6.Analysis.Memory.FourStatePolygon.Model : Type
number of parameters: 0
fields:
  ObeliskV6.Analysis.Memory.FourStatePolygon.Model.W : Matrix (Fin 3) (Fin 4) ℝ
  ObeliskV6.Analysis.Memory.FourStatePolygon.Model.T : Fin 2 → Matrix (Fin 4) (Fin 4) ℝ
  ObeliskV6.Analysis.Memory.FourStatePolygon.Model.P : Matrix (Fin 4) (Fin 4) ℝ
constructor:
  ObeliskV6.Analysis.Memory.FourStatePolygon.Model.mk (W : Matrix (Fin 3) (Fin 4) ℝ)
    (T : Fin 2 → Matrix (Fin 4) (Fin 4) ℝ) (P : Matrix (Fin 4) (Fin 4) ℝ) :
    ObeliskV6.Analysis.Memory.FourStatePolygon.Model
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.FourStatePolygon.Model

/--
info: def ObeliskV6.Analysis.Memory.FourStatePolygon.word : (Fin 2 → Matrix (Fin 4) (Fin 4) ℝ) →
  List (Fin 2) → Matrix (Fin 4) (Fin 4) ℝ :=
fun (T : Fin 2 → Matrix (Fin 4) (Fin 4) ℝ) (w : List (Fin 2)) => (List.map T w).prod
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.FourStatePolygon.word

/--
info: def ObeliskV6.Analysis.Memory.FourStatePolygon.Model.record : ObeliskV6.Analysis.Memory.FourStatePolygon.Model →
  List (Fin 2) → Matrix (Fin 3) (Fin 4) ℝ :=
fun (M : ObeliskV6.Analysis.Memory.FourStatePolygon.Model) (w : List (Fin 2)) =>
  M.W * ObeliskV6.Analysis.Memory.FourStatePolygon.word M.T w * M.P
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.FourStatePolygon.Model.record

/--
info: 'ObeliskV6.Analysis.Memory.FourStatePolygon.word_nil' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStatePolygon.word_nil

/--
info: ObeliskV6.Analysis.Memory.FourStatePolygon.word_nil (T : Fin 2 → Matrix (Fin 4) (Fin 4) ℝ) :
  ObeliskV6.Analysis.Memory.FourStatePolygon.word T [] = 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStatePolygon.word_nil

/--
info: 'ObeliskV6.Analysis.Memory.FourStatePolygon.word_cons' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStatePolygon.word_cons

/--
info: ObeliskV6.Analysis.Memory.FourStatePolygon.word_cons (T : Fin 2 → Matrix (Fin 4) (Fin 4) ℝ) (a : Fin 2)
  (w : List (Fin 2)) :
  ObeliskV6.Analysis.Memory.FourStatePolygon.word T (a :: w) = T a * ObeliskV6.Analysis.Memory.FourStatePolygon.word T w
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStatePolygon.word_cons

/--
info: def ObeliskV6.Analysis.Memory.FourStatePolygon.shortWords : List (List (Fin 2)) :=
[[], [0], [1], [0, 0], [0, 1], [1, 0], [1, 1]]
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.FourStatePolygon.shortWords

/--
info: 'ObeliskV6.Analysis.Memory.FourStatePolygon.mem_shortWords' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStatePolygon.mem_shortWords

/--
info: ObeliskV6.Analysis.Memory.FourStatePolygon.mem_shortWords {w : List (Fin 2)} :
  w ∈ ObeliskV6.Analysis.Memory.FourStatePolygon.shortWords ↔ w.length ≤ 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStatePolygon.mem_shortWords

/--
info: 'ObeliskV6.Analysis.Memory.FourStatePolygon.record_count' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStatePolygon.record_count

/--
info: ObeliskV6.Analysis.Memory.FourStatePolygon.record_count :
  ObeliskV6.Analysis.Memory.FourStatePolygon.shortWords.length * 4 * 2 = 56
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStatePolygon.record_count

/--
info: def ObeliskV6.Analysis.Memory.FourStatePolygon.perp : (Fin 4 → ℝ) → Submodule ℝ (Fin 4 → ℝ) :=
fun (v : Fin 4 → ℝ) => { carrier := {u : Fin 4 → ℝ | u ⬝ᵥ v = 0}, add_mem' := ⋯, zero_mem' := ⋯, smul_mem' := ⋯ }
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.FourStatePolygon.perp

/--
info: 'ObeliskV6.Analysis.Memory.FourStatePolygon.closure_core' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStatePolygon.closure_core

/--
info: ObeliskV6.Analysis.Memory.FourStatePolygon.closure_core (W W' : Matrix (Fin 3) (Fin 4) ℝ)
  (T T' : Fin 2 → Matrix (Fin 4) (Fin 4) ℝ) (hrank : W.rank = 3)
  (hagree :
    ∀ (w : List (Fin 2)),
      w.length ≤ 2 →
        W * ObeliskV6.Analysis.Memory.FourStatePolygon.word T w =
          W' * ObeliskV6.Analysis.Memory.FourStatePolygon.word T' w)
  (w : List (Fin 2)) :
  W * ObeliskV6.Analysis.Memory.FourStatePolygon.word T w = W' * ObeliskV6.Analysis.Memory.FourStatePolygon.word T' w
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStatePolygon.closure_core

/--
info: 'ObeliskV6.Analysis.Memory.FourStatePolygon.word_conj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStatePolygon.word_conj

/--
info: ObeliskV6.Analysis.Memory.FourStatePolygon.word_conj (T : Fin 2 → Matrix (Fin 4) (Fin 4) ℝ)
  (P : Matrix (Fin 4) (Fin 4) ℝ) (hP : IsUnit P.det) (w : List (Fin 2)) :
  ObeliskV6.Analysis.Memory.FourStatePolygon.word T w * P =
    P * ObeliskV6.Analysis.Memory.FourStatePolygon.word (fun (a : Fin 2) => P⁻¹ * T a * P) w
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStatePolygon.word_conj

/--
info: 'ObeliskV6.Analysis.Memory.FourStatePolygon.closure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStatePolygon.closure

/--
info: ObeliskV6.Analysis.Memory.FourStatePolygon.closure (M M' : ObeliskV6.Analysis.Memory.FourStatePolygon.Model)
  (hP : IsUnit M.P.det) (hP' : IsUnit M'.P.det) (hrank : (M.W * M.P).rank = 3)
  (hagree : ∀ (w : List (Fin 2)), w.length ≤ 2 → M.record w = M'.record w) (w : List (Fin 2)) : M.record w = M'.record w
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStatePolygon.closure

/--
info: 'ObeliskV6.Analysis.Memory.FourStatePolygon.mem_hull_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStatePolygon.mem_hull_iff

/--
info: ObeliskV6.Analysis.Memory.FourStatePolygon.mem_hull_iff.{u_1, u_2} {ι : Type u_1} {E : Type u_2} [Fintype ι]
  [AddCommGroup E] [Module ℝ E] (v : ι → E) (x : E) :
  x ∈ (convexHull ℝ : Set E → Set E) (Set.range v) ↔
    ∃ (w : ι → ℝ), (∀ (i : ι), 0 ≤ w i) ∧ ∑ i : ι, w i = 1 ∧ ∑ i : ι, w i • v i = x
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStatePolygon.mem_hull_iff

/--
info: def ObeliskV6.Analysis.Memory.FourStatePolygon.Realizes4.{u_1} : (Fin 2 → Matrix (Fin 3) (Fin 3) ℝ) →
  {ι : Type u_1} → (ι → Fin 3 → ℝ) → Prop :=
fun (G : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ) {ι : Type u_1} (p : ι → Fin 3 → ℝ) =>
  ∃ (W : Matrix (Fin 3) (Fin 4) ℝ) (T : Fin 2 → Matrix (Fin 4) (Fin 4) ℝ),
    (∀ (j : Fin 4), W 0 j = 1) ∧
      (∀ (a : Fin 2) (i j : Fin 4), 0 ≤ T a i j) ∧
        (∀ (a : Fin 2) (j : Fin 4), ∑ i : Fin 4, T a i j = 1) ∧
          (∀ (a : Fin 2), W * T a = G a * W) ∧
            ∀ (i : ι), ∃ (μ : Fin 4 → ℝ), (∀ (j : Fin 4), 0 ≤ μ j) ∧ ∑ j : Fin 4, μ j = 1 ∧ W.mulVec μ = p i
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.FourStatePolygon.Realizes4

/--
info: def ObeliskV6.Analysis.Memory.FourStatePolygon.InvariantPolygon4.{u_1} : (Fin 2 → Matrix (Fin 3) (Fin 3) ℝ) →
  {ι : Type u_1} → (ι → Fin 3 → ℝ) → Prop :=
fun (G : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ) {ι : Type u_1} (p : ι → Fin 3 → ℝ) =>
  ∃ (v : Fin 4 → Fin 3 → ℝ),
    (∀ (j : Fin 4), v j 0 = 1) ∧
      (∀ (a : Fin 2),
          ∀ x ∈ (convexHull ℝ : Set (Fin 3 → ℝ) → Set (Fin 3 → ℝ)) (Set.range v),
            (G a).mulVec x ∈ (convexHull ℝ : Set (Fin 3 → ℝ) → Set (Fin 3 → ℝ)) (Set.range v)) ∧
        ∀ (i : ι), p i ∈ (convexHull ℝ : Set (Fin 3 → ℝ) → Set (Fin 3 → ℝ)) (Set.range v)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.FourStatePolygon.InvariantPolygon4

/--
info: 'ObeliskV6.Analysis.Memory.FourStatePolygon.realizes_iff_polygon' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStatePolygon.realizes_iff_polygon

/--
info: ObeliskV6.Analysis.Memory.FourStatePolygon.realizes_iff_polygon.{u_1} (G : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ)
  {ι : Type u_1} (p : ι → Fin 3 → ℝ) :
  ObeliskV6.Analysis.Memory.FourStatePolygon.Realizes4 G p ↔
    ObeliskV6.Analysis.Memory.FourStatePolygon.InvariantPolygon4 G p
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStatePolygon.realizes_iff_polygon

/--
info: 'ObeliskV6.Analysis.Memory.FourStatePolygon.vertices_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStatePolygon.vertices_subset

/--
info: ObeliskV6.Analysis.Memory.FourStatePolygon.vertices_subset (v : Fin 4 → Fin 3 → ℝ) :
  Set.extremePoints ℝ ((convexHull ℝ : Set (Fin 3 → ℝ) → Set (Fin 3 → ℝ)) (Set.range v)) ⊆ Set.range v
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStatePolygon.vertices_subset

/--
info: 'ObeliskV6.Analysis.Memory.FourStatePolygon.vertices_le_four' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStatePolygon.vertices_le_four

/--
info: ObeliskV6.Analysis.Memory.FourStatePolygon.vertices_le_four (v : Fin 4 → Fin 3 → ℝ) :
  (Set.extremePoints ℝ ((convexHull ℝ : Set (Fin 3 → ℝ) → Set (Fin 3 → ℝ)) (Set.range v))).ncard ≤ 4
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStatePolygon.vertices_le_four
