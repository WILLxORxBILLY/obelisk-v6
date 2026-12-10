import ObeliskV6.Bridges.SwapShadow

/-! # Guard entries for `ObeliskV6.Bridges.SwapShadow`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Bridges.SwapShadow — `ObeliskV6/Bridges/SwapShadow.lean` -/

/--
info: def ObeliskV6.Bridges.SwapShadow.norm : {Θ L : Type} → [DecidableEq L] → Θ → L → Θ × L × L → Θ × L × L :=
fun {Θ L : Type} [DecidableEq L] (θ₀ : Θ) (z : L) (p : Θ × L × L) => if p.snd.fst = z then (θ₀, z, p.snd.snd) else p
-/
#guard_msgs in
#print ObeliskV6.Bridges.SwapShadow.norm

/--
info: def ObeliskV6.Bridges.SwapShadow.sigma : {Θ L : Type} → Θ × L × L → Θ × L × L :=
fun {Θ L : Type} (p : Θ × L × L) => (p.fst, p.snd.snd, p.snd.fst)
-/
#guard_msgs in
#print ObeliskV6.Bridges.SwapShadow.sigma

/--
info: 'ObeliskV6.Bridges.SwapShadow.sigma_invol' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SwapShadow.sigma_invol

/--
info: ObeliskV6.Bridges.SwapShadow.sigma_invol {Θ L : Type} [DecidableEq L] (p : Θ × L × L) :
  ObeliskV6.Bridges.SwapShadow.sigma (ObeliskV6.Bridges.SwapShadow.sigma p) = p
-/
#guard_msgs in
#check ObeliskV6.Bridges.SwapShadow.sigma_invol

/--
info: def ObeliskV6.Bridges.SwapShadow.R : {Θ L : Type} → [DecidableEq L] → Θ → L → Θ × L × L → Θ × L × L → Prop :=
fun {Θ L : Type} [DecidableEq L] (θ₀ : Θ) (z : L) (p q : Θ × L × L) =>
  ∃ (s : Θ × L × L),
    ObeliskV6.Bridges.SwapShadow.norm θ₀ z s = p ∧
      ObeliskV6.Bridges.SwapShadow.norm θ₀ z (ObeliskV6.Bridges.SwapShadow.sigma s) = q
-/
#guard_msgs in
#print ObeliskV6.Bridges.SwapShadow.R

/--
info: def ObeliskV6.Bridges.SwapShadow.R2 : {Θ L : Type} → [DecidableEq L] → Θ → L → Θ × L × L → Θ × L × L → Prop :=
fun {Θ L : Type} [DecidableEq L] (θ₀ : Θ) (z : L) (p q : Θ × L × L) =>
  ∃ (m : Θ × L × L), ObeliskV6.Bridges.SwapShadow.R θ₀ z p m ∧ ObeliskV6.Bridges.SwapShadow.R θ₀ z m q
-/
#guard_msgs in
#print ObeliskV6.Bridges.SwapShadow.R2

/--
info: def ObeliskV6.Bridges.SwapShadow.R3 : {Θ L : Type} → [DecidableEq L] → Θ → L → Θ × L × L → Θ × L × L → Prop :=
fun {Θ L : Type} [DecidableEq L] (θ₀ : Θ) (z : L) (p q : Θ × L × L) =>
  ∃ (m : Θ × L × L), ObeliskV6.Bridges.SwapShadow.R θ₀ z p m ∧ ObeliskV6.Bridges.SwapShadow.R2 θ₀ z m q
-/
#guard_msgs in
#print ObeliskV6.Bridges.SwapShadow.R3

/--
info: 'ObeliskV6.Bridges.SwapShadow.R_symm' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SwapShadow.R_symm

/--
info: ObeliskV6.Bridges.SwapShadow.R_symm {Θ L : Type} [DecidableEq L] (θ₀ : Θ) (z : L) (p q : Θ × L × L) :
  ObeliskV6.Bridges.SwapShadow.R θ₀ z p q → ObeliskV6.Bridges.SwapShadow.R θ₀ z q p
-/
#guard_msgs in
#check ObeliskV6.Bridges.SwapShadow.R_symm

/--
info: 'ObeliskV6.Bridges.SwapShadow.norm_idem' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SwapShadow.norm_idem

/--
info: ObeliskV6.Bridges.SwapShadow.norm_idem {Θ L : Type} [DecidableEq L] (θ₀ : Θ) (z : L) (p : Θ × L × L) :
  ObeliskV6.Bridges.SwapShadow.norm θ₀ z (ObeliskV6.Bridges.SwapShadow.norm θ₀ z p) =
    ObeliskV6.Bridges.SwapShadow.norm θ₀ z p
-/
#guard_msgs in
#check ObeliskV6.Bridges.SwapShadow.norm_idem

/--
info: def ObeliskV6.Bridges.SwapShadow.Cyl : {Θ L : Type} → [DecidableEq L] → Θ → L → Θ × L × L → Prop :=
fun {Θ L : Type} [DecidableEq L] (θ₀ : Θ) (z : L) (p : Θ × L × L) => ObeliskV6.Bridges.SwapShadow.norm θ₀ z p = p
-/
#guard_msgs in
#print ObeliskV6.Bridges.SwapShadow.Cyl

/--
info: 'ObeliskV6.Bridges.SwapShadow.R_left_cyl' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SwapShadow.R_left_cyl

/--
info: ObeliskV6.Bridges.SwapShadow.R_left_cyl {Θ L : Type} [DecidableEq L] (θ₀ : Θ) (z : L) (p q : Θ × L × L)
  (h : ObeliskV6.Bridges.SwapShadow.R θ₀ z p q) : ObeliskV6.Bridges.SwapShadow.Cyl θ₀ z p
-/
#guard_msgs in
#check ObeliskV6.Bridges.SwapShadow.R_left_cyl

/--
info: 'ObeliskV6.Bridges.SwapShadow.R_refl_two' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SwapShadow.R_refl_two

/--
info: ObeliskV6.Bridges.SwapShadow.R_refl_two {Θ L : Type} [DecidableEq L] (θ₀ : Θ) (z : L) (p : Θ × L × L)
  (hp : ObeliskV6.Bridges.SwapShadow.Cyl θ₀ z p) : ObeliskV6.Bridges.SwapShadow.R2 θ₀ z p p
-/
#guard_msgs in
#check ObeliskV6.Bridges.SwapShadow.R_refl_two

/--
info: def ObeliskV6.Bridges.SwapShadow.Face : {Θ L : Type} → L → Θ × L × L → Θ × L × L → Prop :=
fun {Θ L : Type} (z : L) (p q : Θ × L × L) => p.snd.snd = z ∧ p.snd.fst ≠ z ∧ q.snd = p.snd
-/
#guard_msgs in
#print ObeliskV6.Bridges.SwapShadow.Face

/--
info: 'ObeliskV6.Bridges.SwapShadow.R_two_cases' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SwapShadow.R_two_cases

/--
info: ObeliskV6.Bridges.SwapShadow.R_two_cases {Θ L : Type} [DecidableEq L] (θ₀ : Θ) (z : L) (p m q : Θ × L × L)
  (h1 : ObeliskV6.Bridges.SwapShadow.R θ₀ z p m) (h2 : ObeliskV6.Bridges.SwapShadow.R θ₀ z m q) :
  q = p ∨ ObeliskV6.Bridges.SwapShadow.Face z p q
-/
#guard_msgs in
#check ObeliskV6.Bridges.SwapShadow.R_two_cases

/--
info: 'ObeliskV6.Bridges.SwapShadow.R_two_iff' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SwapShadow.R_two_iff

/--
info: ObeliskV6.Bridges.SwapShadow.R_two_iff {Θ L : Type} [DecidableEq L] (θ₀ : Θ) (z : L) (p q : Θ × L × L) :
  ObeliskV6.Bridges.SwapShadow.R2 θ₀ z p q ↔
    ObeliskV6.Bridges.SwapShadow.Cyl θ₀ z p ∧ (q = p ∨ ObeliskV6.Bridges.SwapShadow.Face z p q)
-/
#guard_msgs in
#check ObeliskV6.Bridges.SwapShadow.R_two_iff

/--
info: 'ObeliskV6.Bridges.SwapShadow.R_three' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SwapShadow.R_three

/--
info: ObeliskV6.Bridges.SwapShadow.R_three {Θ L : Type} [DecidableEq L] (θ₀ : Θ) (z : L) (p q : Θ × L × L) :
  ObeliskV6.Bridges.SwapShadow.R3 θ₀ z p q ↔ ObeliskV6.Bridges.SwapShadow.R θ₀ z p q
-/
#guard_msgs in
#check ObeliskV6.Bridges.SwapShadow.R_three

/--
info: 'ObeliskV6.Bridges.SwapShadow.R_two_not_id' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SwapShadow.R_two_not_id

/--
info: ObeliskV6.Bridges.SwapShadow.R_two_not_id {Θ L : Type} [DecidableEq L] (θ₀ : Θ) (z : L) (θ₁ : Θ) (hθ : θ₁ ≠ θ₀) (l : L)
  (hl : l ≠ z) : ObeliskV6.Bridges.SwapShadow.R2 θ₀ z (θ₀, l, z) (θ₁, l, z) ∧ (θ₁, l, z) ≠ (θ₀, l, z)
-/
#guard_msgs in
#check ObeliskV6.Bridges.SwapShadow.R_two_not_id

/--
info: 'ObeliskV6.Bridges.SwapShadow.R_not_function' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SwapShadow.R_not_function

/--
info: ObeliskV6.Bridges.SwapShadow.R_not_function {Θ L : Type} [DecidableEq L] (θ₀ : Θ) (z : L) (θ : Θ) (l : L) (hl : l ≠ z) :
  ObeliskV6.Bridges.SwapShadow.R θ₀ z (θ₀, z, l) (θ, l, z)
-/
#guard_msgs in
#check ObeliskV6.Bridges.SwapShadow.R_not_function

/--
info: def ObeliskV6.Bridges.SwapShadow.idx : Nat → Nat → Nat → Nat :=
fun (θ r t : Nat) => θ + 2 * r + 4 * t
-/
#guard_msgs in
#print ObeliskV6.Bridges.SwapShadow.idx

/--
info: def ObeliskV6.Bridges.SwapShadow.swapIdx : Nat → Nat :=
fun (j : Nat) => j % 2 + 2 * (j / 4 % 2) + 4 * (j / 2 % 2)
-/
#guard_msgs in
#print ObeliskV6.Bridges.SwapShadow.swapIdx

/--
info: def ObeliskV6.Bridges.SwapShadow.swapTable : Obelisk.Readings.Dynamics.ChanceTable :=
fun (i j : Nat) => if i = ObeliskV6.Bridges.SwapShadow.swapIdx j then 1 else 0
-/
#guard_msgs in
#print ObeliskV6.Bridges.SwapShadow.swapTable

/--
info: def ObeliskV6.Bridges.SwapShadow.pooling : Nat → Nat :=
fun (j : Nat) => if j / 2 % 2 = 0 then j / 4 % 2 else 2 + j % 2 + 2 * (j / 4 % 2)
-/
#guard_msgs in
#print ObeliskV6.Bridges.SwapShadow.pooling

/--
info: 'ObeliskV6.Bridges.SwapShadow.swapIdx_invol' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SwapShadow.swapIdx_invol

/--
info: ObeliskV6.Bridges.SwapShadow.swapIdx_invol :
  ((List.range 8).all fun (j : Nat) =>
      ObeliskV6.Bridges.SwapShadow.swapIdx (ObeliskV6.Bridges.SwapShadow.swapIdx j) == j) =
    true
-/
#guard_msgs in
#check ObeliskV6.Bridges.SwapShadow.swapIdx_invol

/--
info: 'ObeliskV6.Bridges.SwapShadow.pooling_lt' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SwapShadow.pooling_lt

/--
info: ObeliskV6.Bridges.SwapShadow.pooling_lt (j : Nat) : j < 8 → ObeliskV6.Bridges.SwapShadow.pooling j < 6
-/
#guard_msgs in
#check ObeliskV6.Bridges.SwapShadow.pooling_lt

/--
info: 'ObeliskV6.Bridges.SwapShadow.swap_stochastic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SwapShadow.swap_stochastic

/--
info: ObeliskV6.Bridges.SwapShadow.swap_stochastic :
  Obelisk.Readings.Dynamics.Stochastic 8 ObeliskV6.Bridges.SwapShadow.swapTable
-/
#guard_msgs in
#check ObeliskV6.Bridges.SwapShadow.swap_stochastic

/--
info: 'ObeliskV6.Bridges.SwapShadow.swap_not_lumpable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SwapShadow.swap_not_lumpable

/--
info: ObeliskV6.Bridges.SwapShadow.swap_not_lumpable :
  ¬Obelisk.Readings.Dynamics.Lumpable 8 ObeliskV6.Bridges.SwapShadow.pooling ObeliskV6.Bridges.SwapShadow.swapTable
-/
#guard_msgs in
#check ObeliskV6.Bridges.SwapShadow.swap_not_lumpable

/--
info: 'ObeliskV6.Bridges.SwapShadow.swap_reading_not_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Bridges.SwapShadow.swap_reading_not_closed

/--
info: ObeliskV6.Bridges.SwapShadow.swap_reading_not_closed :
  ¬Obelisk.Readings.Dynamics.Closes 8 6 ObeliskV6.Bridges.SwapShadow.pooling ObeliskV6.Bridges.SwapShadow.swapTable
-/
#guard_msgs in
#check ObeliskV6.Bridges.SwapShadow.swap_reading_not_closed
