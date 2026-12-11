import ObeliskV6.Analysis.Memory.ExteriorCover

/-! # Guard entries for `ObeliskV6.Analysis.Memory.ExteriorCover`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Memory.ExteriorCover — `ObeliskV6/Analysis/Memory/ExteriorCover.lean` -/

/--
info: 'ObeliskV6.Analysis.Memory.ExteriorCover.affine_abs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.ExteriorCover.affine_abs

/--
info: ObeliskV6.Analysis.Memory.ExteriorCover.affine_abs (p α β tL tU t B : ℝ) (hL : tL ≤ t) (hU : t ≤ tU)
  (h1 : |p - (α + β * tL)| ≤ B) (h2 : |p - (α + β * tU)| ≤ B) : |p - (α + β * t)| ≤ B
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.ExteriorCover.affine_abs

/--
info: 'ObeliskV6.Analysis.Memory.ExteriorCover.target_I' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.ExteriorCover.target_I

/--
info: ObeliskV6.Analysis.Memory.ExteriorCover.target_I (a b a' b' l : ℝ) (i : Fin 4) (c : Fin 2) :
  ObeliskV6.Analysis.Memory.BoundaryMemory.target a b l i 0 c =
    ObeliskV6.Analysis.Memory.BoundaryMemory.target a' b' l i 0 c
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.ExteriorCover.target_I

/--
info: 'ObeliskV6.Analysis.Memory.ExteriorCover.target_A' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.ExteriorCover.target_A

/--
info: ObeliskV6.Analysis.Memory.ExteriorCover.target_A (a b b' l : ℝ) (i : Fin 4) (c : Fin 2) :
  ObeliskV6.Analysis.Memory.BoundaryMemory.target a b l i 1 c =
    ObeliskV6.Analysis.Memory.BoundaryMemory.target 0 b' l i 1 c +
      (ObeliskV6.Analysis.Memory.BoundaryMemory.target 1 b' l i 1 c -
          ObeliskV6.Analysis.Memory.BoundaryMemory.target 0 b' l i 1 c) *
        a
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.ExteriorCover.target_A

/--
info: 'ObeliskV6.Analysis.Memory.ExteriorCover.target_B' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.ExteriorCover.target_B

/--
info: ObeliskV6.Analysis.Memory.ExteriorCover.target_B (a a' b l : ℝ) (i : Fin 4) (c : Fin 2) :
  ObeliskV6.Analysis.Memory.BoundaryMemory.target a b l i 2 c =
    ObeliskV6.Analysis.Memory.BoundaryMemory.target a' 0 l i 2 c +
      (ObeliskV6.Analysis.Memory.BoundaryMemory.target a' 1 l i 2 c -
          ObeliskV6.Analysis.Memory.BoundaryMemory.target a' 0 l i 2 c) *
        b
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.ExteriorCover.target_B

/--
info: 'ObeliskV6.Analysis.Memory.ExteriorCover.err_rect' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.ExteriorCover.err_rect

/--
info: ObeliskV6.Analysis.Memory.ExteriorCover.err_rect (M : ObeliskV6.Analysis.Memory.BoundaryMemory.Model)
  (l aL aU bL bU B : ℝ) (c1 : ObeliskV6.Analysis.Memory.BoundaryMemory.err aL bL l M ≤ B)
  (c2 : ObeliskV6.Analysis.Memory.BoundaryMemory.err aU bL l M ≤ B)
  (c3 : ObeliskV6.Analysis.Memory.BoundaryMemory.err aL bU l M ≤ B) (a b : ℝ) (ha : aL ≤ a ∧ a ≤ aU)
  (hb : bL ≤ b ∧ b ≤ bU) : ObeliskV6.Analysis.Memory.BoundaryMemory.err a b l M ≤ B
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.ExteriorCover.err_rect

/--
info: 'ObeliskV6.Analysis.Memory.ExteriorCover.dist_on_boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.ExteriorCover.dist_on_boundary

/--
info: ObeliskV6.Analysis.Memory.ExteriorCover.dist_on_boundary (M : ObeliskV6.Analysis.Memory.BoundaryMemory.Model)
  (hM : ObeliskV6.Analysis.Memory.BoundaryMemory.Admissible M) (aL aU bL bU B : ℝ) (hbL : 0 < bL) (hbU : 0 < bU)
  (c1 : ObeliskV6.Analysis.Memory.BoundaryMemory.err aL bL (1 / 2) M ≤ B)
  (c2 : ObeliskV6.Analysis.Memory.BoundaryMemory.err aU bL (1 / 2) M ≤ B)
  (c3 : ObeliskV6.Analysis.Memory.BoundaryMemory.err aL bU (1 / 2) M ≤ B) (a : ℝ) (h1 : aL ≤ a) (h2 : a ≤ aU)
  (h3 : 1 / √3 / bU ≤ a) (h4 : a ≤ 1 / √3 / bL) :
  ObeliskV6.Analysis.Memory.BoundaryMemory.dist a (1 / √3 / a) (1 / 2) ≤ B
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.ExteriorCover.dist_on_boundary

/--
info: structure ObeliskV6.Analysis.Memory.ExteriorCover.Entry : Type
number of parameters: 0
fields:
  ObeliskV6.Analysis.Memory.ExteriorCover.Entry.M : ObeliskV6.Analysis.Memory.BoundaryMemory.Model
  ObeliskV6.Analysis.Memory.ExteriorCover.Entry.aL : ℝ
  ObeliskV6.Analysis.Memory.ExteriorCover.Entry.aU : ℝ
  ObeliskV6.Analysis.Memory.ExteriorCover.Entry.bL : ℝ
  ObeliskV6.Analysis.Memory.ExteriorCover.Entry.bU : ℝ
constructor:
  ObeliskV6.Analysis.Memory.ExteriorCover.Entry.mk (M : ObeliskV6.Analysis.Memory.BoundaryMemory.Model)
    (aL aU bL bU : ℝ) : ObeliskV6.Analysis.Memory.ExteriorCover.Entry
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.ExteriorCover.Entry

/--
info: def ObeliskV6.Analysis.Memory.ExteriorCover.Entry.Valid : ObeliskV6.Analysis.Memory.ExteriorCover.Entry → ℝ → Prop :=
fun (e : ObeliskV6.Analysis.Memory.ExteriorCover.Entry) (B : ℝ) =>
  ObeliskV6.Analysis.Memory.BoundaryMemory.Admissible e.M ∧
    0 < e.bL ∧
      0 < e.bU ∧
        ObeliskV6.Analysis.Memory.BoundaryMemory.err e.aL e.bL (1 / 2) e.M ≤ B ∧
          ObeliskV6.Analysis.Memory.BoundaryMemory.err e.aU e.bL (1 / 2) e.M ≤ B ∧
            ObeliskV6.Analysis.Memory.BoundaryMemory.err e.aL e.bU (1 / 2) e.M ≤ B
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.ExteriorCover.Entry.Valid

/--
info: def ObeliskV6.Analysis.Memory.ExteriorCover.Entry.Serves : ObeliskV6.Analysis.Memory.ExteriorCover.Entry → ℝ → Prop :=
fun (e : ObeliskV6.Analysis.Memory.ExteriorCover.Entry) (a : ℝ) =>
  e.aL ≤ a ∧ a ≤ e.aU ∧ 1 / √3 / e.bU ≤ a ∧ a ≤ 1 / √3 / e.bL
-/
#guard_msgs in
#print ObeliskV6.Analysis.Memory.ExteriorCover.Entry.Serves

/--
info: 'ObeliskV6.Analysis.Memory.ExteriorCover.exteriorBank_of_bank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Memory.ExteriorCover.exteriorBank_of_bank

/--
info: ObeliskV6.Analysis.Memory.ExteriorCover.exteriorBank_of_bank (bank : List ObeliskV6.Analysis.Memory.ExteriorCover.Entry)
  (hv : ∀ e ∈ bank, e.Valid ObeliskV6.Analysis.Memory.DesignGap.Bext)
  (hcover : ∀ (a : ℝ), 1 / √3 ≤ a → a ≤ 1 → a ≤ 0.754 ∨ 0.766 ≤ a → ∃ e ∈ bank, e.Serves a) :
  ObeliskV6.Analysis.Memory.DesignGap.ExteriorBank
-/
#guard_msgs in
#check ObeliskV6.Analysis.Memory.ExteriorCover.exteriorBank_of_bank
