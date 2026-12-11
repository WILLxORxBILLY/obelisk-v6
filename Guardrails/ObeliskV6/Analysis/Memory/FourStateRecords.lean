import ObeliskV6.Analysis.Memory.FourStateRecords

/-! # Guard entries for `ObeliskV6.Analysis.Memory.FourStateRecords`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Memory.FourStateRecords — `ObeliskV6/Analysis/Memory/FourStateRecords.lean` -/

/--
info: structure ObeliskV6.Analysis.Memory.FourStateRecords.Device (n : ℕ) : Type
number of parameters: 1
fields:
  ObeliskV6.Analysis.Memory.FourStateRecords.Device.E : Matrix (Fin 2) (Fin n) ℝ
  ObeliskV6.Analysis.Memory.FourStateRecords.Device.T : Fin 2 → Matrix (Fin n) (Fin n) ℝ
  ObeliskV6.Analysis.Memory.FourStateRecords.Device.P : Matrix (Fin n) (Fin 4) ℝ
constructor:
  ObeliskV6.Analysis.Memory.FourStateRecords.Device.mk {n : ℕ} (E : Matrix (Fin 2) (Fin n) ℝ)
    (T : Fin 2 → Matrix (Fin n) (Fin n) ℝ) (P : Matrix (Fin n) (Fin 4) ℝ) :
    ObeliskV6.Analysis.Memory.FourStateRecords.Device n
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.FourStateRecords.Device

/--
info: def ObeliskV6.Analysis.Memory.FourStateRecords.Device.Valid : {n : ℕ} →
  ObeliskV6.Analysis.Memory.FourStateRecords.Device n → Prop :=
fun {n : ℕ} (D : ObeliskV6.Analysis.Memory.FourStateRecords.Device n) =>
  (∀ (i : Fin 2) (j : Fin n), |D.E i j| ≤ 1) ∧
    (∀ (a : Fin 2), ObeliskV6.Analysis.Memory.FourStateOperationalBridge.ColStoch (D.T a)) ∧
      ObeliskV6.Analysis.Memory.FourStateOperationalBridge.ColStoch D.P
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.FourStateRecords.Device.Valid

/--
info: def ObeliskV6.Analysis.Memory.FourStateRecords.Device.prob : {n : ℕ} →
  ObeliskV6.Analysis.Memory.FourStateRecords.Device n → List (Fin 2) → Fin 2 → Fin 4 → ℝ :=
fun {n : ℕ} (D : ObeliskV6.Analysis.Memory.FourStateRecords.Device n) (w : List (Fin 2)) (i : Fin 2) (s : Fin 4) =>
  1 / 2 * (1 + (D.E * ObeliskV6.Analysis.Memory.FourStateOperationalBridge.matWord D.T w * D.P) i s)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.FourStateRecords.Device.prob

/--
info: def ObeliskV6.Analysis.Memory.FourStateRecords.targetProb : (Fin 2 → Matrix (Fin 3) (Fin 3) ℝ) →
  ℝ → List (Fin 2) → Fin 2 → Fin 4 → ℝ :=
fun (G : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ) (l : ℝ) (w : List (Fin 2)) (i : Fin 2) (s : Fin 4) =>
  1 / 2 *
    (1 +
      (ObeliskV6.Analysis.Memory.FourStateOperationalBound.gword G w *
          ObeliskV6.Analysis.Memory.FourStateOperationalBound.diamondMat l)
        i.succ s)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.FourStateRecords.targetProb

/--
info: def ObeliskV6.Analysis.Memory.FourStateRecords.ShortRecords : (Fin 2 → Matrix (Fin 3) (Fin 3) ℝ) → ℝ → Prop :=
fun (G : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ) (l : ℝ) =>
  ∃ n ≤ 4,
    ∃ (D : ObeliskV6.Analysis.Memory.FourStateRecords.Device n),
      D.Valid ∧
        ∀ w ∈ ObeliskV6.Analysis.Memory.FourStatePolygon.shortWords,
          ∀ (i : Fin 2) (s : Fin 4), D.prob w i s = ObeliskV6.Analysis.Memory.FourStateRecords.targetProb G l w i s
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.FourStateRecords.ShortRecords

/--
info: def ObeliskV6.Analysis.Memory.FourStateRecords.AllRecords : (Fin 2 → Matrix (Fin 3) (Fin 3) ℝ) → ℝ → Prop :=
fun (G : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ) (l : ℝ) =>
  ∃ n ≤ 4,
    ∃ (D : ObeliskV6.Analysis.Memory.FourStateRecords.Device n),
      D.Valid ∧
        ∀ (w : List (Fin 2)) (i : Fin 2) (s : Fin 4),
          D.prob w i s = ObeliskV6.Analysis.Memory.FourStateRecords.targetProb G l w i s
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.FourStateRecords.AllRecords

/--
info: 'ObeliskV6.Analysis.Memory.FourStateRecords.pad' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateRecords.pad

/--
info: ObeliskV6.Analysis.Memory.FourStateRecords.pad {n m : ℕ} (hn : n ≤ m)
  (D : ObeliskV6.Analysis.Memory.FourStateRecords.Device n) (hD : D.Valid) :
  ∃ (D' : ObeliskV6.Analysis.Memory.FourStateRecords.Device m),
    D'.Valid ∧ ∀ (w : List (Fin 2)) (i : Fin 2) (s : Fin 4), D'.prob w i s = D.prob w i s
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateRecords.pad

/--
info: 'ObeliskV6.Analysis.Memory.FourStateRecords.Device.prob_mem_Icc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateRecords.Device.prob_mem_Icc

/--
info: ObeliskV6.Analysis.Memory.FourStateRecords.Device.prob_mem_Icc {n : ℕ}
  (D : ObeliskV6.Analysis.Memory.FourStateRecords.Device n) (hD : D.Valid) (w : List (Fin 2)) (i : Fin 2) (s : Fin 4) :
  D.prob w i s ∈ Set.Icc 0 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateRecords.Device.prob_mem_Icc

/--
info: 'ObeliskV6.Analysis.Memory.FourStateRecords.Device.all_of_short' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateRecords.Device.all_of_short

/--
info: ObeliskV6.Analysis.Memory.FourStateRecords.Device.all_of_short {n : ℕ}
  (D : ObeliskV6.Analysis.Memory.FourStateRecords.Device n) (hn : n ≤ 4) (hD : D.Valid)
  (G : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ) (l : ℝ) (hG : ∀ (a : Fin 2) (j : Fin 3), G a 0 j = if j = 0 then 1 else 0)
  (hl : l ≠ 0)
  (he :
    ∀ w ∈ ObeliskV6.Analysis.Memory.FourStatePolygon.shortWords,
      ∀ (i : Fin 2) (s : Fin 4), D.prob w i s = ObeliskV6.Analysis.Memory.FourStateRecords.targetProb G l w i s)
  (w : List (Fin 2)) (i : Fin 2) (s : Fin 4) :
  D.prob w i s = ObeliskV6.Analysis.Memory.FourStateRecords.targetProb G l w i s
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateRecords.Device.all_of_short

/--
info: 'ObeliskV6.Analysis.Memory.FourStateRecords.shortRecords_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateRecords.shortRecords_iff

/--
info: ObeliskV6.Analysis.Memory.FourStateRecords.shortRecords_iff (G : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ) (l : ℝ)
  (hG : ∀ (a : Fin 2) (j : Fin 3), G a 0 j = if j = 0 then 1 else 0) :
  ObeliskV6.Analysis.Memory.FourStateRecords.ShortRecords G l ↔
    ∃ (M : ObeliskV6.Analysis.Memory.FourStatePolygon.Model),
      ObeliskV6.Analysis.Memory.FourStateOperationalBridge.BoundedOperational4 G
        (ObeliskV6.Analysis.Memory.FourStateOperationalBound.diamondMat l) M
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateRecords.shortRecords_iff

/--
info: 'ObeliskV6.Analysis.Memory.FourStateRecords.shortRecords_iff_polygon' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateRecords.shortRecords_iff_polygon

/--
info: ObeliskV6.Analysis.Memory.FourStateRecords.shortRecords_iff_polygon (G : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ) (l : ℝ)
  (hG : ∀ (a : Fin 2) (j : Fin 3), G a 0 j = if j = 0 then 1 else 0) (hl : l ≠ 0) :
  ObeliskV6.Analysis.Memory.FourStateRecords.ShortRecords G l ↔
    ObeliskV6.Analysis.Memory.FourStateOperationalBridge.BoundedPolygonN 4 G
      (ObeliskV6.Analysis.Memory.FourStateOperationalBound.diamond l)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateRecords.shortRecords_iff_polygon

/--
info: 'ObeliskV6.Analysis.Memory.FourStateRecords.allRecords_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.FourStateRecords.allRecords_iff

/--
info: ObeliskV6.Analysis.Memory.FourStateRecords.allRecords_iff (G : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ) (l : ℝ)
  (hG : ∀ (a : Fin 2) (j : Fin 3), G a 0 j = if j = 0 then 1 else 0) (hl : l ≠ 0) :
  ObeliskV6.Analysis.Memory.FourStateRecords.AllRecords G l ↔
    ∃ (M : ObeliskV6.Analysis.Memory.FourStatePolygon.Model),
      ObeliskV6.Analysis.Memory.FourStateOperationalBridge.BoundedOperational4 G
        (ObeliskV6.Analysis.Memory.FourStateOperationalBound.diamondMat l) M
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.FourStateRecords.allRecords_iff
