import ObeliskV6.Bridges.ShadowLemma

/-! # Guard entries for `ObeliskV6.Bridges.ShadowLemma`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.ShadowLemma — `core/ObeliskV6/Bridges/ShadowLemma.lean` -/

/--
info: def ObeliskV6.Bridges.ShadowLemma.fsum : {α : Type} → [Lean.Grind.CommRing α] → Nat → (Nat → α) → α :=
fun {α : Type} [Lean.Grind.CommRing α] (x : Nat) (x_1 : Nat → α) =>
  Nat.brecOn (motive := fun (x : Nat) => (Nat → α) → α) x ObeliskV6.Bridges.ShadowLemma.fsum._f x_1
-/
#guard_msgs in
#print ObeliskV6.Bridges.ShadowLemma.fsum

/--
info: 'ObeliskV6.Bridges.ShadowLemma.fsum_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ShadowLemma.fsum_zero

/--
info: ObeliskV6.Bridges.ShadowLemma.fsum_zero {α : Type} [Lean.Grind.CommRing α] (n : Nat) (f : Nat → α)
  (h : ∀ (j : Nat), j < n → f j = 0) : ObeliskV6.Bridges.ShadowLemma.fsum n f = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.ShadowLemma.fsum_zero

/--
info: 'ObeliskV6.Bridges.ShadowLemma.sum_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ShadowLemma.sum_single

/--
info: ObeliskV6.Bridges.ShadowLemma.sum_single {α : Type} [Lean.Grind.CommRing α] (n j₀ : Nat) (hj₀ : j₀ < n) (f : Nat → α)
  (h : ∀ (j : Nat), j < n → j ≠ j₀ → f j = 0) : ObeliskV6.Bridges.ShadowLemma.fsum n f = f j₀
-/
#guard_msgs in
#check ObeliskV6.Bridges.ShadowLemma.sum_single

/--
info: def ObeliskV6.Bridges.ShadowLemma.gmul : Nat →
  (Nat → Nat → ObeliskV6.Forms.Gauss.GQ) →
    (Nat → Nat → ObeliskV6.Forms.Gauss.GQ) → Nat → Nat → ObeliskV6.Forms.Gauss.GQ :=
fun (n : Nat) (V W : Nat → Nat → ObeliskV6.Forms.Gauss.GQ) (i k : Nat) =>
  ObeliskV6.Bridges.ShadowLemma.fsum n fun (j : Nat) => V i j * W j k
-/
#guard_msgs in
#print ObeliskV6.Bridges.ShadowLemma.gmul

/--
info: def ObeliskV6.Bridges.ShadowLemma.absSq : (Nat → Nat → ObeliskV6.Forms.Gauss.GQ) → Nat → Nat → Rat :=
fun (M : Nat → Nat → ObeliskV6.Forms.Gauss.GQ) (i j : Nat) => (M i j).normSq
-/
#guard_msgs in
#print ObeliskV6.Bridges.ShadowLemma.absSq

/--
info: def ObeliskV6.Bridges.ShadowLemma.rmul : Nat → (Nat → Nat → Rat) → (Nat → Nat → Rat) → Nat → Nat → Rat :=
fun (n : Nat) (A B : Nat → Nat → Rat) (i k : Nat) => ObeliskV6.Bridges.ShadowLemma.fsum n fun (j : Nat) => A i j * B j k
-/
#guard_msgs in
#print ObeliskV6.Bridges.ShadowLemma.rmul

/--
info: def ObeliskV6.Bridges.ShadowLemma.RowMonomial : Nat → (Nat → Nat → ObeliskV6.Forms.Gauss.GQ) → Prop :=
fun (n : Nat) (V : Nat → Nat → ObeliskV6.Forms.Gauss.GQ) =>
  ∀ (i j j' : Nat), j < n → j' < n → V i j ≠ 0 → V i j' ≠ 0 → j = j'
-/
#guard_msgs in
#print ObeliskV6.Bridges.ShadowLemma.RowMonomial

/--
info: 'ObeliskV6.Bridges.ShadowLemma.normSq_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ShadowLemma.normSq_mul

/--
info: ObeliskV6.Bridges.ShadowLemma.normSq_mul (a b : ObeliskV6.Forms.Gauss.GQ) : (a * b).normSq = a.normSq * b.normSq
-/
#guard_msgs in
#check ObeliskV6.Bridges.ShadowLemma.normSq_mul

/--
info: 'ObeliskV6.Bridges.ShadowLemma.normSq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ShadowLemma.normSq_zero

/--
info: ObeliskV6.Bridges.ShadowLemma.normSq_zero : ObeliskV6.Forms.Gauss.GQ.normSq 0 = 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.ShadowLemma.normSq_zero

/--
info: 'ObeliskV6.Bridges.ShadowLemma.shadow_mul_of_rowMonomial' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ShadowLemma.shadow_mul_of_rowMonomial

/--
info: ObeliskV6.Bridges.ShadowLemma.shadow_mul_of_rowMonomial (n : Nat) (V W : Nat → Nat → ObeliskV6.Forms.Gauss.GQ)
  (hV : ObeliskV6.Bridges.ShadowLemma.RowMonomial n V) (i k : Nat) :
  ObeliskV6.Bridges.ShadowLemma.absSq (ObeliskV6.Bridges.ShadowLemma.gmul n V W) i k =
    ObeliskV6.Bridges.ShadowLemma.rmul n (ObeliskV6.Bridges.ShadowLemma.absSq V) (ObeliskV6.Bridges.ShadowLemma.absSq W)
      i k
-/
#guard_msgs in
#check ObeliskV6.Bridges.ShadowLemma.shadow_mul_of_rowMonomial

/--
info: 'ObeliskV6.Bridges.ShadowLemma.rowMonomial_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ShadowLemma.rowMonomial_mul

/--
info: ObeliskV6.Bridges.ShadowLemma.rowMonomial_mul (n : Nat) (V W : Nat → Nat → ObeliskV6.Forms.Gauss.GQ)
  (hV : ObeliskV6.Bridges.ShadowLemma.RowMonomial n V) (hW : ObeliskV6.Bridges.ShadowLemma.RowMonomial n W) :
  ObeliskV6.Bridges.ShadowLemma.RowMonomial n (ObeliskV6.Bridges.ShadowLemma.gmul n V W)
-/
#guard_msgs in
#check ObeliskV6.Bridges.ShadowLemma.rowMonomial_mul

/--
info: def ObeliskV6.Bridges.ShadowLemma.DG : Nat → Nat → Nat → ObeliskV6.Forms.Gauss.GQ :=
fun (N i j : Nat) => (↑(ObeliskV6.Fusion.KramersWannier.D N i j) : ObeliskV6.Forms.Gauss.GQ)
-/
#guard_msgs in
#print ObeliskV6.Bridges.ShadowLemma.DG

/--
info: 'ObeliskV6.Bridges.ShadowLemma.DG_ne_zero' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ShadowLemma.DG_ne_zero

/--
info: ObeliskV6.Bridges.ShadowLemma.DG_ne_zero (N i j : Nat) : ObeliskV6.Bridges.ShadowLemma.DG N i j ≠ 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.ShadowLemma.DG_ne_zero

/--
info: 'ObeliskV6.Bridges.ShadowLemma.defect_not_rowMonomial' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ShadowLemma.defect_not_rowMonomial

/--
info: ObeliskV6.Bridges.ShadowLemma.defect_not_rowMonomial (N : Nat) (hN : 1 ≤ N) :
  ¬ObeliskV6.Bridges.ShadowLemma.RowMonomial (2 ^ N) (ObeliskV6.Bridges.ShadowLemma.DG N)
-/
#guard_msgs in
#check ObeliskV6.Bridges.ShadowLemma.defect_not_rowMonomial

/--
info: def ObeliskV6.Bridges.ShadowLemma.cmp : Nat → Nat → Nat :=
fun (N s : Nat) => 2 ^ N - 1 ^^^ s
-/
#guard_msgs in
#print ObeliskV6.Bridges.ShadowLemma.cmp

/--
info: 'ObeliskV6.Bridges.ShadowLemma.cmp_lt' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ShadowLemma.cmp_lt

/--
info: ObeliskV6.Bridges.ShadowLemma.cmp_lt (N s : Nat) (hs : s < 2 ^ N) : ObeliskV6.Bridges.ShadowLemma.cmp N s < 2 ^ N
-/
#guard_msgs in
#check ObeliskV6.Bridges.ShadowLemma.cmp_lt

/--
info: 'ObeliskV6.Bridges.ShadowLemma.cmp_cmp' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ShadowLemma.cmp_cmp

/--
info: ObeliskV6.Bridges.ShadowLemma.cmp_cmp (N s : Nat) :
  ObeliskV6.Bridges.ShadowLemma.cmp N (ObeliskV6.Bridges.ShadowLemma.cmp N s) = s
-/
#guard_msgs in
#check ObeliskV6.Bridges.ShadowLemma.cmp_cmp

/--
info: 'ObeliskV6.Bridges.ShadowLemma.cmp_ne' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ShadowLemma.cmp_ne

/--
info: ObeliskV6.Bridges.ShadowLemma.cmp_ne (N s : Nat) (hN : 1 ≤ N) : ObeliskV6.Bridges.ShadowLemma.cmp N s ≠ s
-/
#guard_msgs in
#check ObeliskV6.Bridges.ShadowLemma.cmp_ne

/--
info: def ObeliskV6.Bridges.ShadowLemma.onePlusEta : Nat → Nat → Nat → Int :=
fun (N i j : Nat) => ObeliskV6.Fusion.KramersWannier.one i j + ObeliskV6.Fusion.KramersWannier.eta N i j
-/
#guard_msgs in
#print ObeliskV6.Bridges.ShadowLemma.onePlusEta

/--
info: 'ObeliskV6.Bridges.ShadowLemma.cond_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ShadowLemma.cond_iff

/--
info: ObeliskV6.Bridges.ShadowLemma.cond_iff (N i j : Nat) : i = 2 ^ N - 1 ^^^ j ↔ j = ObeliskV6.Bridges.ShadowLemma.cmp N i
-/
#guard_msgs in
#check ObeliskV6.Bridges.ShadowLemma.cond_iff

/--
info: 'ObeliskV6.Bridges.ShadowLemma.onePlusEta_eq' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ShadowLemma.onePlusEta_eq

/--
info: ObeliskV6.Bridges.ShadowLemma.onePlusEta_eq (N i j : Nat) :
  ObeliskV6.Bridges.ShadowLemma.onePlusEta N i j =
    (if j = i then 1 else 0) + if j = ObeliskV6.Bridges.ShadowLemma.cmp N i then 1 else 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.ShadowLemma.onePlusEta_eq

/--
info: 'ObeliskV6.Bridges.ShadowLemma.isum_add2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ShadowLemma.isum_add2

/--
info: ObeliskV6.Bridges.ShadowLemma.isum_add2 (n : Nat) (f g : Nat → Int) :
  (ObeliskV6.Bridges.DefectShadowAll.isum n fun (j : Nat) => f j + g j) =
    ObeliskV6.Bridges.DefectShadowAll.isum n f + ObeliskV6.Bridges.DefectShadowAll.isum n g
-/
#guard_msgs in
#check ObeliskV6.Bridges.ShadowLemma.isum_add2

/--
info: 'ObeliskV6.Bridges.ShadowLemma.isum_ite' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ShadowLemma.isum_ite

/--
info: ObeliskV6.Bridges.ShadowLemma.isum_ite (n a : Nat) (x : Int) :
  (ObeliskV6.Bridges.DefectShadowAll.isum n fun (j : Nat) => if j = a then x else 0) = if a < n then x else 0
-/
#guard_msgs in
#check ObeliskV6.Bridges.ShadowLemma.isum_ite

/--
info: 'ObeliskV6.Bridges.ShadowLemma.isum_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ShadowLemma.isum_two

/--
info: ObeliskV6.Bridges.ShadowLemma.isum_two (n a b : Nat) (ha : a < n) (hb : b < n) (x y : Int) :
  (ObeliskV6.Bridges.DefectShadowAll.isum n fun (j : Nat) => (if j = a then x else 0) + if j = b then y else 0) = x + y
-/
#guard_msgs in
#check ObeliskV6.Bridges.ShadowLemma.isum_two

/--
info: 'ObeliskV6.Bridges.ShadowLemma.isum_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ShadowLemma.isum_one

/--
info: ObeliskV6.Bridges.ShadowLemma.isum_one (m : Nat) :
  (ObeliskV6.Bridges.DefectShadowAll.isum m fun (x : Nat) => 1) = (↑m : Int)
-/
#guard_msgs in
#check ObeliskV6.Bridges.ShadowLemma.isum_one

/--
info: 'ObeliskV6.Bridges.ShadowLemma.projector_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ShadowLemma.projector_sq

/--
info: ObeliskV6.Bridges.ShadowLemma.projector_sq (N : Nat) (hN : 1 ≤ N) (i k : Nat) (hi : i < 2 ^ N) :
  ObeliskV6.Fusion.KramersWannier.mul (2 ^ N) (ObeliskV6.Bridges.ShadowLemma.onePlusEta N)
      (ObeliskV6.Bridges.ShadowLemma.onePlusEta N) i k =
    2 * ObeliskV6.Bridges.ShadowLemma.onePlusEta N i k
-/
#guard_msgs in
#check ObeliskV6.Bridges.ShadowLemma.projector_sq

/--
info: 'ObeliskV6.Bridges.ShadowLemma.projector_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ShadowLemma.projector_trace

/--
info: ObeliskV6.Bridges.ShadowLemma.projector_trace (N : Nat) (hN : 1 ≤ N) :
  (ObeliskV6.Bridges.DefectShadowAll.isum (2 ^ N) fun (i : Nat) => ObeliskV6.Bridges.ShadowLemma.onePlusEta N i i) =
    2 ^ N
-/
#guard_msgs in
#check ObeliskV6.Bridges.ShadowLemma.projector_trace

/--
info: 'ObeliskV6.Bridges.ShadowLemma.DD_eq_projector' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.ShadowLemma.DD_eq_projector

/--
info: ObeliskV6.Bridges.ShadowLemma.DD_eq_projector (N : Nat) (hN : 1 ≤ N) (s'' s : Nat) (hs'' : s'' < 2 ^ N) :
  ObeliskV6.Bridges.DefectShadow.DD N s'' s =
    2 ^ N * ObeliskV6.Bridges.ShadowLemma.onePlusEta N s'' (ObeliskV6.Fusion.KramersWannier.shiftState N s)
-/
#guard_msgs in
#check ObeliskV6.Bridges.ShadowLemma.DD_eq_projector
