import ObeliskV6.Analysis.Memory.ExteriorCheck

/-! # Guard entries for `ObeliskV6.Analysis.Memory.ExteriorCheck`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Memory.ExteriorCheck — `ObeliskV6/Analysis/Memory/ExteriorCheck.lean` -/

/--
info: structure ObeliskV6.Analysis.Memory.ExteriorCheck.QModel : Type
number of parameters: 0
fields:
  ObeliskV6.Analysis.Memory.ExteriorCheck.QModel.P : Fin 4 → Fin 3 → ℚ
  ObeliskV6.Analysis.Memory.ExteriorCheck.QModel.U : Fin 3 → Fin 3 → ℚ
  ObeliskV6.Analysis.Memory.ExteriorCheck.QModel.V : Fin 3 → Fin 3 → ℚ
  ObeliskV6.Analysis.Memory.ExteriorCheck.QModel.Q : Fin 3 → Fin 2 → ℚ
constructor:
  ObeliskV6.Analysis.Memory.ExteriorCheck.QModel.mk (P : Fin 4 → Fin 3 → ℚ) (U V : Fin 3 → Fin 3 → ℚ)
    (Q : Fin 3 → Fin 2 → ℚ) : ObeliskV6.Analysis.Memory.ExteriorCheck.QModel
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.ExteriorCheck.QModel

/--
info: structure ObeliskV6.Analysis.Memory.ExteriorCheck.QEntry : Type
number of parameters: 0
fields:
  ObeliskV6.Analysis.Memory.ExteriorCheck.QEntry.M : ObeliskV6.Analysis.Memory.ExteriorCheck.QModel
  ObeliskV6.Analysis.Memory.ExteriorCheck.QEntry.aL : ℚ
  ObeliskV6.Analysis.Memory.ExteriorCheck.QEntry.aU : ℚ
  ObeliskV6.Analysis.Memory.ExteriorCheck.QEntry.bL : ℚ
  ObeliskV6.Analysis.Memory.ExteriorCheck.QEntry.bU : ℚ
  ObeliskV6.Analysis.Memory.ExteriorCheck.QEntry.il : ℚ
  ObeliskV6.Analysis.Memory.ExteriorCheck.QEntry.ih : ℚ
constructor:
  ObeliskV6.Analysis.Memory.ExteriorCheck.QEntry.mk (M : ObeliskV6.Analysis.Memory.ExteriorCheck.QModel)
    (aL aU bL bU il ih : ℚ) : ObeliskV6.Analysis.Memory.ExteriorCheck.QEntry
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.ExteriorCheck.QEntry

/--
info: def ObeliskV6.Analysis.Memory.ExteriorCheck.sum3 : (Fin 3 → ℚ) → ℚ :=
fun (f : Fin 3 → ℚ) => f 0 + f 1 + f 2
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.ExteriorCheck.sum3

/--
info: def ObeliskV6.Analysis.Memory.ExteriorCheck.gateQ : ObeliskV6.Analysis.Memory.ExteriorCheck.QModel →
  Fin 3 → Fin 3 → Fin 3 → ℚ :=
fun (M : ObeliskV6.Analysis.Memory.ExteriorCheck.QModel) => ![fun (j k : Fin 3) => if j = k then 1 else 0, M.U, M.V]
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.ExteriorCheck.gateQ

/--
info: def ObeliskV6.Analysis.Memory.ExteriorCheck.predQ : ObeliskV6.Analysis.Memory.ExteriorCheck.QModel →
  Fin 4 → Fin 3 → Fin 2 → ℚ :=
fun (M : ObeliskV6.Analysis.Memory.ExteriorCheck.QModel) (i : Fin 4) (g : Fin 3) (c : Fin 2) =>
  (1 +
      ObeliskV6.Analysis.Memory.ExteriorCheck.sum3 fun (j : Fin 3) =>
        ObeliskV6.Analysis.Memory.ExteriorCheck.sum3 fun (k : Fin 3) =>
          M.P i j * ObeliskV6.Analysis.Memory.ExteriorCheck.gateQ M g j k * M.Q k c) /
    2
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.ExteriorCheck.predQ

/--
info: def ObeliskV6.Analysis.Memory.ExteriorCheck.uQ : Fin 4 → Fin 2 → ℚ :=
![![1, 0], ![-1, 0], ![0, 1], ![0, -1]]
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.ExteriorCheck.uQ

/--
info: def ObeliskV6.Analysis.Memory.ExteriorCheck.LQ : ℚ → ℚ → Fin 3 → Fin 2 → Fin 2 → ℚ :=
fun (a b : ℚ) => ![![![1, 0], ![0, 1]], ![![a, 0], ![0, -a]], ![![0, b], ![b, 0]]]
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.ExteriorCheck.LQ

/--
info: def ObeliskV6.Analysis.Memory.ExteriorCheck.targetQ : ℚ → ℚ → Fin 4 → Fin 3 → Fin 2 → ℚ :=
fun (a b : ℚ) (i : Fin 4) (g : Fin 3) (c : Fin 2) =>
  (1 +
      1 / 2 *
        (ObeliskV6.Analysis.Memory.ExteriorCheck.uQ i 0 * ObeliskV6.Analysis.Memory.ExteriorCheck.LQ a b g 0 c +
          ObeliskV6.Analysis.Memory.ExteriorCheck.uQ i 1 * ObeliskV6.Analysis.Memory.ExteriorCheck.LQ a b g 1 c)) /
    2
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.ExteriorCheck.targetQ

/--
info: def ObeliskV6.Analysis.Memory.ExteriorCheck.fin4 : List (Fin 4) :=
[0, 1, 2, 3]
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.ExteriorCheck.fin4

/--
info: def ObeliskV6.Analysis.Memory.ExteriorCheck.fin3 : List (Fin 3) :=
[0, 1, 2]
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.ExteriorCheck.fin3

/--
info: def ObeliskV6.Analysis.Memory.ExteriorCheck.fin2 : List (Fin 2) :=
[0, 1]
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.ExteriorCheck.fin2

/--
info: 'ObeliskV6.Analysis.Memory.ExteriorCheck.mem_fin4' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.ExteriorCheck.mem_fin4

/--
info: ObeliskV6.Analysis.Memory.ExteriorCheck.mem_fin4 (i : Fin 4) : i ∈ ObeliskV6.Analysis.Memory.ExteriorCheck.fin4
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.ExteriorCheck.mem_fin4

/--
info: 'ObeliskV6.Analysis.Memory.ExteriorCheck.mem_fin3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.ExteriorCheck.mem_fin3

/--
info: ObeliskV6.Analysis.Memory.ExteriorCheck.mem_fin3 (i : Fin 3) : i ∈ ObeliskV6.Analysis.Memory.ExteriorCheck.fin3
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.ExteriorCheck.mem_fin3

/--
info: 'ObeliskV6.Analysis.Memory.ExteriorCheck.mem_fin2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.ExteriorCheck.mem_fin2

/--
info: ObeliskV6.Analysis.Memory.ExteriorCheck.mem_fin2 (i : Fin 2) : i ∈ ObeliskV6.Analysis.Memory.ExteriorCheck.fin2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.ExteriorCheck.mem_fin2

/--
info: def ObeliskV6.Analysis.Memory.ExteriorCheck.cornerOK : ObeliskV6.Analysis.Memory.ExteriorCheck.QModel →
  ℚ → ℚ → ℚ → Bool :=
fun (M : ObeliskV6.Analysis.Memory.ExteriorCheck.QModel) (B a b : ℚ) =>
  ObeliskV6.Analysis.Memory.ExteriorCheck.fin4.all fun (i : Fin 4) =>
    ObeliskV6.Analysis.Memory.ExteriorCheck.fin3.all fun (g : Fin 3) =>
      ObeliskV6.Analysis.Memory.ExteriorCheck.fin2.all fun (c : Fin 2) =>
        decide
          (|ObeliskV6.Analysis.Memory.ExteriorCheck.predQ M i g c -
                ObeliskV6.Analysis.Memory.ExteriorCheck.targetQ a b i g c| ≤
            B)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.ExteriorCheck.cornerOK

/--
info: def ObeliskV6.Analysis.Memory.ExteriorCheck.rowOK : {n : ℕ} → (Fin n → ℚ) → List (Fin n) → Bool :=
fun {n : ℕ} (r : Fin n → ℚ) (l : List (Fin n)) =>
  (l.all fun (j : Fin n) => decide (0 ≤ r j)) && decide ((List.map r l).sum = 1)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.ExteriorCheck.rowOK

/--
info: def ObeliskV6.Analysis.Memory.ExteriorCheck.modelOK : ObeliskV6.Analysis.Memory.ExteriorCheck.QModel → Bool :=
fun (M : ObeliskV6.Analysis.Memory.ExteriorCheck.QModel) =>
  (((ObeliskV6.Analysis.Memory.ExteriorCheck.fin4.all fun (i : Fin 4) =>
          ObeliskV6.Analysis.Memory.ExteriorCheck.rowOK (M.P i) ObeliskV6.Analysis.Memory.ExteriorCheck.fin3) &&
        ObeliskV6.Analysis.Memory.ExteriorCheck.fin3.all fun (i : Fin 3) =>
          ObeliskV6.Analysis.Memory.ExteriorCheck.rowOK (M.U i) ObeliskV6.Analysis.Memory.ExteriorCheck.fin3) &&
      ObeliskV6.Analysis.Memory.ExteriorCheck.fin3.all fun (i : Fin 3) =>
        ObeliskV6.Analysis.Memory.ExteriorCheck.rowOK (M.V i) ObeliskV6.Analysis.Memory.ExteriorCheck.fin3) &&
    ObeliskV6.Analysis.Memory.ExteriorCheck.fin3.all fun (j : Fin 3) =>
      ObeliskV6.Analysis.Memory.ExteriorCheck.fin2.all fun (c : Fin 2) => decide (-1 ≤ M.Q j c ∧ M.Q j c ≤ 1)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.ExteriorCheck.modelOK

/--
info: def ObeliskV6.Analysis.Memory.ExteriorCheck.checkEntry : ℚ → ObeliskV6.Analysis.Memory.ExteriorCheck.QEntry → Bool :=
fun (B : ℚ) (e : ObeliskV6.Analysis.Memory.ExteriorCheck.QEntry) =>
  ObeliskV6.Analysis.Memory.ExteriorCheck.modelOK e.M && decide (0 < e.bL) && decide (0 < e.bU) &&
        ObeliskV6.Analysis.Memory.ExteriorCheck.cornerOK e.M B e.aL e.bL &&
      ObeliskV6.Analysis.Memory.ExteriorCheck.cornerOK e.M B e.aU e.bL &&
    ObeliskV6.Analysis.Memory.ExteriorCheck.cornerOK e.M B e.aL e.bU
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.ExteriorCheck.checkEntry

/--
info: def ObeliskV6.Analysis.Memory.ExteriorCheck.B6 : ℚ :=
1165775747724296819970738526948388924237 / 240000000000000000000000000000000000000000
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.ExteriorCheck.B6

/--
info: def ObeliskV6.Analysis.Memory.ExteriorCheck.clo6 : ℚ :=
10000000000000000000000000000000000000000 / 17320508075688772935274463415058723669429
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.ExteriorCheck.clo6

/--
info: def ObeliskV6.Analysis.Memory.ExteriorCheck.chi6 : ℚ :=
2500000000000000000000000000000000000000 / 4330127018922193233818615853764680917357
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.ExteriorCheck.chi6

/--
info: def ObeliskV6.Analysis.Memory.ExteriorCheck.patchOK : ℚ → ℚ → ObeliskV6.Analysis.Memory.ExteriorCheck.QEntry → Bool :=
fun (clo chi : ℚ) (e : ObeliskV6.Analysis.Memory.ExteriorCheck.QEntry) =>
  decide (e.aL ≤ clo) && decide (chi ≤ e.aU) && decide (e.bL * chi ≤ clo) && decide (1 ≤ e.bU)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.ExteriorCheck.patchOK

/--
info: def ObeliskV6.Analysis.Memory.ExteriorCheck.QModel.toModel : ObeliskV6.Analysis.Memory.ExteriorCheck.QModel →
  ObeliskV6.Analysis.Memory.BoundaryMemory.Model :=
fun (M : ObeliskV6.Analysis.Memory.ExteriorCheck.QModel) =>
  { P := fun (i : Fin 4) (j : Fin 3) => (↑(M.P i j) : ℝ), U := fun (i j : Fin 3) => (↑(M.U i j) : ℝ),
    V := fun (i j : Fin 3) => (↑(M.V i j) : ℝ), Q := fun (i : Fin 3) (j : Fin 2) => (↑(M.Q i j) : ℝ) }
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.ExteriorCheck.QModel.toModel

/--
info: def ObeliskV6.Analysis.Memory.ExteriorCheck.QEntry.toEntry : ObeliskV6.Analysis.Memory.ExteriorCheck.QEntry →
  ObeliskV6.Analysis.Memory.ExteriorCover.Entry :=
fun (e : ObeliskV6.Analysis.Memory.ExteriorCheck.QEntry) =>
  { M := e.M.toModel, aL := (↑e.aL : ℝ), aU := (↑e.aU : ℝ), bL := (↑e.bL : ℝ), bU := (↑e.bU : ℝ) }
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.ExteriorCheck.QEntry.toEntry

/--
info: 'ObeliskV6.Analysis.Memory.ExteriorCheck.pred_cast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.ExteriorCheck.pred_cast

/--
info: ObeliskV6.Analysis.Memory.ExteriorCheck.pred_cast (M : ObeliskV6.Analysis.Memory.ExteriorCheck.QModel) (i : Fin 4)
  (g : Fin 3) (c : Fin 2) :
  ObeliskV6.Analysis.Memory.BoundaryMemory.pred M.toModel i g c =
    (↑(ObeliskV6.Analysis.Memory.ExteriorCheck.predQ M i g c) : ℝ)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.ExteriorCheck.pred_cast

/--
info: 'ObeliskV6.Analysis.Memory.ExteriorCheck.target_cast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.ExteriorCheck.target_cast

/--
info: ObeliskV6.Analysis.Memory.ExteriorCheck.target_cast (a b : ℚ) (i : Fin 4) (g : Fin 3) (c : Fin 2) :
  ObeliskV6.Analysis.Memory.BoundaryMemory.target (↑a : ℝ) (↑b : ℝ) (1 / 2) i g c =
    (↑(ObeliskV6.Analysis.Memory.ExteriorCheck.targetQ a b i g c) : ℝ)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.ExteriorCheck.target_cast

/--
info: 'ObeliskV6.Analysis.Memory.ExteriorCheck.cornerOK_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.ExteriorCheck.cornerOK_sound

/--
info: ObeliskV6.Analysis.Memory.ExteriorCheck.cornerOK_sound (M : ObeliskV6.Analysis.Memory.ExteriorCheck.QModel) (B a b : ℚ)
  (h : ObeliskV6.Analysis.Memory.ExteriorCheck.cornerOK M B a b = true) :
  ObeliskV6.Analysis.Memory.BoundaryMemory.err (↑a : ℝ) (↑b : ℝ) (1 / 2) M.toModel ≤ (↑B : ℝ)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.ExteriorCheck.cornerOK_sound

/--
info: 'ObeliskV6.Analysis.Memory.ExteriorCheck.rowOK_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.ExteriorCheck.rowOK_sound

/--
info: ObeliskV6.Analysis.Memory.ExteriorCheck.rowOK_sound {n : ℕ} (r : Fin n → ℚ) (l : List (Fin n))
  (hl : ∀ (j : Fin n), j ∈ l) (hnd : l.Nodup) (h : ObeliskV6.Analysis.Memory.ExteriorCheck.rowOK r l = true) :
  (∀ (j : Fin n), 0 ≤ r j) ∧ ∑ j : Fin n, r j = 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.ExteriorCheck.rowOK_sound

/--
info: 'ObeliskV6.Analysis.Memory.ExteriorCheck.modelOK_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.ExteriorCheck.modelOK_sound

/--
info: ObeliskV6.Analysis.Memory.ExteriorCheck.modelOK_sound (M : ObeliskV6.Analysis.Memory.ExteriorCheck.QModel)
  (h : ObeliskV6.Analysis.Memory.ExteriorCheck.modelOK M = true) :
  ObeliskV6.Analysis.Memory.BoundaryMemory.Admissible M.toModel
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.ExteriorCheck.modelOK_sound

/--
info: 'ObeliskV6.Analysis.Memory.ExteriorCheck.checkEntry_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.ExteriorCheck.checkEntry_sound

/--
info: ObeliskV6.Analysis.Memory.ExteriorCheck.checkEntry_sound (B : ℚ) (e : ObeliskV6.Analysis.Memory.ExteriorCheck.QEntry)
  (h : ObeliskV6.Analysis.Memory.ExteriorCheck.checkEntry B e = true) : e.toEntry.Valid (↑B : ℝ)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.ExteriorCheck.checkEntry_sound

/--
info: def ObeliskV6.Analysis.Memory.ExteriorCheck.chainOK : ℚ →
  ℚ → List ObeliskV6.Analysis.Memory.ExteriorCheck.QEntry → Bool :=
fun (lo hi : ℚ) (x : List ObeliskV6.Analysis.Memory.ExteriorCheck.QEntry) =>
  List.brecOn (motive := fun (x : List ObeliskV6.Analysis.Memory.ExteriorCheck.QEntry) => ℚ → Bool) x
    (ObeliskV6.Analysis.Memory.ExteriorCheck.chainOK._f hi) lo
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.ExteriorCheck.chainOK

/--
info: 'ObeliskV6.Analysis.Memory.ExteriorCheck.chain_covers'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.ExteriorCheck.chain_covers'

/--
info: ObeliskV6.Analysis.Memory.ExteriorCheck.chain_covers' (es : List ObeliskV6.Analysis.Memory.ExteriorCheck.QEntry)
  (lo hi : ℚ) (h : ObeliskV6.Analysis.Memory.ExteriorCheck.chainOK lo hi es = true) (a : ℝ) (h1 : (↑lo : ℝ) ≤ a)
  (h2 : a ≤ (↑hi : ℝ)) (hne : es = [] → (↑lo : ℝ) < a) : ∃ e ∈ es, (↑e.il : ℝ) ≤ a ∧ a ≤ (↑e.ih : ℝ)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.ExteriorCheck.chain_covers'

/--
info: 'ObeliskV6.Analysis.Memory.ExteriorCheck.chain_covers' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.ExteriorCheck.chain_covers

/--
info: ObeliskV6.Analysis.Memory.ExteriorCheck.chain_covers (es : List ObeliskV6.Analysis.Memory.ExteriorCheck.QEntry)
  (lo hi : ℚ) (h : ObeliskV6.Analysis.Memory.ExteriorCheck.chainOK lo hi es = true) (hne : es ≠ []) (a : ℝ)
  (h1 : (↑lo : ℝ) ≤ a) (h2 : a ≤ (↑hi : ℝ)) : ∃ e ∈ es, (↑e.il : ℝ) ≤ a ∧ a ≤ (↑e.ih : ℝ)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.ExteriorCheck.chain_covers

/--
info: 'ObeliskV6.Analysis.Memory.ExteriorCheck.chainOK_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.ExteriorCheck.chainOK_mono

/--
info: ObeliskV6.Analysis.Memory.ExteriorCheck.chainOK_mono (es : List ObeliskV6.Analysis.Memory.ExteriorCheck.QEntry)
  (lo lo' hi : ℚ) (h : ObeliskV6.Analysis.Memory.ExteriorCheck.chainOK lo hi es = true) (hl : lo ≤ lo') :
  ObeliskV6.Analysis.Memory.ExteriorCheck.chainOK lo' hi es = true
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.ExteriorCheck.chainOK_mono

/--
info: 'ObeliskV6.Analysis.Memory.ExteriorCheck.chainOK_append' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.ExteriorCheck.chainOK_append

/--
info: ObeliskV6.Analysis.Memory.ExteriorCheck.chainOK_append (l1 l2 : List ObeliskV6.Analysis.Memory.ExteriorCheck.QEntry)
  (lo x hi : ℚ) (h1 : ObeliskV6.Analysis.Memory.ExteriorCheck.chainOK lo x l1 = true)
  (h2 : ObeliskV6.Analysis.Memory.ExteriorCheck.chainOK x hi l2 = true) :
  ObeliskV6.Analysis.Memory.ExteriorCheck.chainOK lo hi (l1 ++ l2) = true
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.ExteriorCheck.chainOK_append

/--
info: 'ObeliskV6.Analysis.Memory.ExteriorCheck.all_append' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.ExteriorCheck.all_append

/--
info: ObeliskV6.Analysis.Memory.ExteriorCheck.all_append (l1 l2 : List ObeliskV6.Analysis.Memory.ExteriorCheck.QEntry)
  (f : ObeliskV6.Analysis.Memory.ExteriorCheck.QEntry → Bool) (h1 : l1.all f = true) (h2 : l2.all f = true) :
  (l1 ++ l2).all f = true
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.ExteriorCheck.all_append

/--
info: def ObeliskV6.Analysis.Memory.ExteriorCheck.intervalOK : ℚ →
  ℚ → ObeliskV6.Analysis.Memory.ExteriorCheck.QEntry → Bool :=
fun (clo chi : ℚ) (e : ObeliskV6.Analysis.Memory.ExteriorCheck.QEntry) =>
  decide (e.aL ≤ e.il) && decide (e.ih ≤ e.aU) && decide (0 < e.il) && decide (e.bL * e.ih ≤ clo) &&
    decide (chi ≤ e.bU * e.il)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.ExteriorCheck.intervalOK

/--
info: 'ObeliskV6.Analysis.Memory.ExteriorCheck.serves_of_interval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.ExteriorCheck.serves_of_interval

/--
info: ObeliskV6.Analysis.Memory.ExteriorCheck.serves_of_interval (clo chi : ℚ) (hlo : (↑clo : ℝ) ≤ 1 / √3)
  (hhi : 1 / √3 ≤ (↑chi : ℝ)) (e : ObeliskV6.Analysis.Memory.ExteriorCheck.QEntry)
  (h : ObeliskV6.Analysis.Memory.ExteriorCheck.intervalOK clo chi e = true) (a : ℝ) (h1 : (↑e.il : ℝ) ≤ a)
  (h2 : a ≤ (↑e.ih : ℝ)) (hbL : 0 < (↑e.bL : ℝ)) (hbU : 0 < (↑e.bU : ℝ)) : e.toEntry.Serves a
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.ExteriorCheck.serves_of_interval

/--
info: 'ObeliskV6.Analysis.Memory.ExteriorCheck.serves_of_patch' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.ExteriorCheck.serves_of_patch

/--
info: ObeliskV6.Analysis.Memory.ExteriorCheck.serves_of_patch (clo chi : ℚ) (hlo : (↑clo : ℝ) ≤ 1 / √3)
  (e : ObeliskV6.Analysis.Memory.ExteriorCheck.QEntry)
  (h : ObeliskV6.Analysis.Memory.ExteriorCheck.patchOK clo chi e = true) (hbL : 0 < (↑e.bL : ℝ)) (a : ℝ)
  (h1 : 1 / √3 ≤ a) (h2 : a ≤ (↑chi : ℝ)) : e.toEntry.Serves a
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.ExteriorCheck.serves_of_patch

/--
info: 'ObeliskV6.Analysis.Memory.ExteriorCheck.clo6_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.ExteriorCheck.clo6_le

/--
info: ObeliskV6.Analysis.Memory.ExteriorCheck.clo6_le : (↑ObeliskV6.Analysis.Memory.ExteriorCheck.clo6 : ℝ) ≤ 1 / √3
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.ExteriorCheck.clo6_le

/--
info: 'ObeliskV6.Analysis.Memory.ExteriorCheck.chi6_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.ExteriorCheck.chi6_ge

/--
info: ObeliskV6.Analysis.Memory.ExteriorCheck.chi6_ge : 1 / √3 ≤ (↑ObeliskV6.Analysis.Memory.ExteriorCheck.chi6 : ℝ)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.ExteriorCheck.chi6_ge

/--
info: 'ObeliskV6.Analysis.Memory.ExteriorCheck.B6_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.ExteriorCheck.B6_eq

/--
info: ObeliskV6.Analysis.Memory.ExteriorCheck.B6_eq :
  (↑ObeliskV6.Analysis.Memory.ExteriorCheck.B6 : ℝ) = ObeliskV6.Analysis.Memory.DesignGap.Bext
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.ExteriorCheck.B6_eq
