import ObeliskV6.Analysis.Games.SharedPortKelly

/-! # Guard entries for `ObeliskV6.Analysis.Games.SharedPortKelly`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Games.SharedPortKelly — `ObeliskV6/Analysis/Games/SharedPortKelly.lean` -/

/--
info: def ObeliskV6.Analysis.Games.SharedPortKelly.pi : {n : ℕ} → (Fin n → Bool → ℝ) → (Fin n → Bool) → ℝ :=
fun {n : ℕ} (μ : Fin n → Bool → ℝ) (x : Fin n → Bool) => ∏ v : Fin n, μ v (x v)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Games.SharedPortKelly.pi

/--
info: def ObeliskV6.Analysis.Games.SharedPortKelly.ind : Bool → Bool → ℝ :=
fun (b a : Bool) => if b = a then 1 else 0
-/
#guard_msgs in
#print ObeliskV6.Analysis.Games.SharedPortKelly.ind

/--
info: def ObeliskV6.Analysis.Games.SharedPortKelly.joint : {n : ℕ} →
  (Fin n → Bool → ℝ) → Fin n → Fin n → Fin n → Bool × Bool × Bool → ℝ :=
fun {n : ℕ} (μ : Fin n → Bool → ℝ) (p r t : Fin n) (z : Bool × Bool × Bool) =>
  ∑ x : Fin n → Bool,
    ObeliskV6.Analysis.Games.SharedPortKelly.pi μ x *
      (ObeliskV6.Analysis.Games.SharedPortKelly.ind (x p) z.1 *
          ObeliskV6.Analysis.Games.SharedPortKelly.ind (x r) z.2.1 *
        ObeliskV6.Analysis.Games.SharedPortKelly.ind (x t) z.2.2)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Games.SharedPortKelly.joint

/--
info: def ObeliskV6.Analysis.Games.SharedPortKelly.w : {n : ℕ} →
  Fin n → Fin n → Fin n → Bool → Bool → Bool → Fin n → Bool → ℝ :=
fun {n : ℕ} (p r t : Fin n) (a b1 b2 : Bool) (v : Fin n) (b : Bool) =>
  ((if v = p then ObeliskV6.Analysis.Games.SharedPortKelly.ind b a else 1) *
      if v = r then ObeliskV6.Analysis.Games.SharedPortKelly.ind b b1 else 1) *
    if v = t then ObeliskV6.Analysis.Games.SharedPortKelly.ind b b2 else 1
-/
#guard_msgs in
#print ObeliskV6.Analysis.Games.SharedPortKelly.w

/--
info: 'ObeliskV6.Analysis.Games.SharedPortKelly.ind_prod' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.SharedPortKelly.ind_prod

/--
info: ObeliskV6.Analysis.Games.SharedPortKelly.ind_prod {n : ℕ} (p r t : Fin n) (a b1 b2 : Bool) (x : Fin n → Bool) :
  ObeliskV6.Analysis.Games.SharedPortKelly.ind (x p) a * ObeliskV6.Analysis.Games.SharedPortKelly.ind (x r) b1 *
      ObeliskV6.Analysis.Games.SharedPortKelly.ind (x t) b2 =
    ∏ v : Fin n, ObeliskV6.Analysis.Games.SharedPortKelly.w p r t a b1 b2 v (x v)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.SharedPortKelly.ind_prod

/--
info: 'ObeliskV6.Analysis.Games.SharedPortKelly.joint_factor' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.SharedPortKelly.joint_factor

/--
info: ObeliskV6.Analysis.Games.SharedPortKelly.joint_factor {n : ℕ} (μ : Fin n → Bool → ℝ) (p r t : Fin n) (a b1 b2 : Bool) :
  ObeliskV6.Analysis.Games.SharedPortKelly.joint μ p r t (a, b1, b2) =
    ∏ v : Fin n, ∑ b : Bool, μ v b * ObeliskV6.Analysis.Games.SharedPortKelly.w p r t a b1 b2 v b
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.SharedPortKelly.joint_factor

/--
info: 'ObeliskV6.Analysis.Games.SharedPortKelly.sum_bool' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.SharedPortKelly.sum_bool

/--
info: ObeliskV6.Analysis.Games.SharedPortKelly.sum_bool (f : Bool → ℝ) : ∑ b : Bool, f b = f false + f true
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.SharedPortKelly.sum_bool

/--
info: 'ObeliskV6.Analysis.Games.SharedPortKelly.joint_shared' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.SharedPortKelly.joint_shared

/--
info: ObeliskV6.Analysis.Games.SharedPortKelly.joint_shared {n : ℕ} (μ : Fin n → Bool → ℝ)
  (hμ : ∀ (v : Fin n), μ v false + μ v true = 1) (p t : Fin n) (htp : t ≠ p) (a b1 b2 : Bool) :
  ObeliskV6.Analysis.Games.SharedPortKelly.joint μ p p t (a, b1, b2) =
    ObeliskV6.Analysis.Games.SharedPortKelly.ind a b1 * μ p a * μ t b2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.SharedPortKelly.joint_shared

/--
info: 'ObeliskV6.Analysis.Games.SharedPortKelly.joint_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.SharedPortKelly.joint_disjoint

/--
info: ObeliskV6.Analysis.Games.SharedPortKelly.joint_disjoint {n : ℕ} (μ : Fin n → Bool → ℝ)
  (hμ : ∀ (v : Fin n), μ v false + μ v true = 1) (p r t : Fin n) (hpr : p ≠ r) (hpt : p ≠ t) (hrt : r ≠ t)
  (a b1 b2 : Bool) : ObeliskV6.Analysis.Games.SharedPortKelly.joint μ p r t (a, b1, b2) = μ p a * μ r b1 * μ t b2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.SharedPortKelly.joint_disjoint

/--
info: 'ObeliskV6.Analysis.Games.SharedPortKelly.rowTot_shared' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.SharedPortKelly.rowTot_shared

/--
info: ObeliskV6.Analysis.Games.SharedPortKelly.rowTot_shared {n : ℕ} (μ : Fin n → Bool → ℝ)
  (hμ : ∀ (v : Fin n), μ v false + μ v true = 1) (p t : Fin n) (htp : t ≠ p) (a : Bool) :
  ObeliskV6.Analysis.Information.Shannon.rowTot (ObeliskV6.Analysis.Games.SharedPortKelly.joint μ p p t) a = μ p a
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.SharedPortKelly.rowTot_shared

/--
info: 'ObeliskV6.Analysis.Games.SharedPortKelly.colTot_shared' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.SharedPortKelly.colTot_shared

/--
info: ObeliskV6.Analysis.Games.SharedPortKelly.colTot_shared {n : ℕ} (μ : Fin n → Bool → ℝ)
  (hμ : ∀ (v : Fin n), μ v false + μ v true = 1) (p t : Fin n) (htp : t ≠ p) (b1 b2 : Bool) :
  ObeliskV6.Analysis.Information.Shannon.colTot (ObeliskV6.Analysis.Games.SharedPortKelly.joint μ p p t) (b1, b2) =
    μ p b1 * μ t b2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.SharedPortKelly.colTot_shared

/--
info: 'ObeliskV6.Analysis.Games.SharedPortKelly.shared_gain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.SharedPortKelly.shared_gain

/--
info: ObeliskV6.Analysis.Games.SharedPortKelly.shared_gain {n : ℕ} (μ : Fin n → Bool → ℝ)
  (hμ : ∀ (v : Fin n), μ v false + μ v true = 1) (p t : Fin n) (htp : t ≠ p)
  (hpos : ∀ (v : Fin n) (b : Bool), 0 < μ v b) (o : Bool → ℝ) (ho : ∀ (i : Bool), 0 < o i) :
  ObeliskV6.Analysis.Games.informedGrowth (ObeliskV6.Analysis.Games.SharedPortKelly.joint μ p p t) o -
      ObeliskV6.Analysis.Games.growth
        (ObeliskV6.Analysis.Information.Shannon.rowTot (ObeliskV6.Analysis.Games.SharedPortKelly.joint μ p p t)) o
        (ObeliskV6.Analysis.Information.Shannon.rowTot (ObeliskV6.Analysis.Games.SharedPortKelly.joint μ p p t)) =
    ObeliskV6.Analysis.Information.Shannon.ent (μ p)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.SharedPortKelly.shared_gain

/--
info: 'ObeliskV6.Analysis.Games.SharedPortKelly.shared_gain_half' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.SharedPortKelly.shared_gain_half

/--
info: ObeliskV6.Analysis.Games.SharedPortKelly.shared_gain_half {n : ℕ} (μ : Fin n → Bool → ℝ)
  (hμ : ∀ (v : Fin n), μ v false + μ v true = 1) (p t : Fin n) (htp : t ≠ p)
  (hpos : ∀ (v : Fin n) (b : Bool), 0 < μ v b) (hhalf : ∀ (b : Bool), μ p b = 1 / 2) (o : Bool → ℝ)
  (ho : ∀ (i : Bool), 0 < o i) :
  ObeliskV6.Analysis.Games.informedGrowth (ObeliskV6.Analysis.Games.SharedPortKelly.joint μ p p t) o -
      ObeliskV6.Analysis.Games.growth
        (ObeliskV6.Analysis.Information.Shannon.rowTot (ObeliskV6.Analysis.Games.SharedPortKelly.joint μ p p t)) o
        (ObeliskV6.Analysis.Information.Shannon.rowTot (ObeliskV6.Analysis.Games.SharedPortKelly.joint μ p p t)) =
    Real.log 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.SharedPortKelly.shared_gain_half

/--
info: 'ObeliskV6.Analysis.Games.SharedPortKelly.disjoint_gain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.SharedPortKelly.disjoint_gain

/--
info: ObeliskV6.Analysis.Games.SharedPortKelly.disjoint_gain {n : ℕ} (μ : Fin n → Bool → ℝ)
  (hμ : ∀ (v : Fin n), μ v false + μ v true = 1) (p r t : Fin n) (hpr : p ≠ r) (hpt : p ≠ t) (hrt : r ≠ t)
  (hpos : ∀ (v : Fin n) (b : Bool), 0 < μ v b) (o : Bool → ℝ) (ho : ∀ (i : Bool), 0 < o i) :
  ObeliskV6.Analysis.Games.informedGrowth (ObeliskV6.Analysis.Games.SharedPortKelly.joint μ p r t) o -
      ObeliskV6.Analysis.Games.growth
        (ObeliskV6.Analysis.Information.Shannon.rowTot (ObeliskV6.Analysis.Games.SharedPortKelly.joint μ p r t)) o
        (ObeliskV6.Analysis.Information.Shannon.rowTot (ObeliskV6.Analysis.Games.SharedPortKelly.joint μ p r t)) =
    0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.SharedPortKelly.disjoint_gain
