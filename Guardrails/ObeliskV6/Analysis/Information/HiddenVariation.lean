import ObeliskV6.Analysis.Information.HiddenVariation

/-! # Guard entries for `ObeliskV6.Analysis.Information.HiddenVariation`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Information.HiddenVariation — `ObeliskV6/Analysis/Information/HiddenVariation.lean` -/

/--
info: 'ObeliskV6.Analysis.Information.HiddenVariation.compress_plus' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.HiddenVariation.compress_plus

/--
info: ObeliskV6.Analysis.Information.HiddenVariation.compress_plus.{u_1} {R : Type u_1} [Ring R] (U V : R) (hU : U * U = 1) :
  (1 + U) * (U * V + V * U) * (1 + U) = (1 + U) * V * (1 + U) + (1 + U) * V * (1 + U)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.HiddenVariation.compress_plus

/--
info: 'ObeliskV6.Analysis.Information.HiddenVariation.compress_minus' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.HiddenVariation.compress_minus

/--
info: ObeliskV6.Analysis.Information.HiddenVariation.compress_minus.{u_1} {R : Type u_1} [Ring R] (U V : R) (hU : U * U = 1) :
  (1 - U) * (U * V + V * U) * (1 - U) = -((1 - U) * V * (1 - U) + (1 - U) * V * (1 - U))
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.HiddenVariation.compress_minus

/--
info: 'ObeliskV6.Analysis.Information.HiddenVariation.C_comm_U' does not depend on any axioms
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.HiddenVariation.C_comm_U

/--
info: ObeliskV6.Analysis.Information.HiddenVariation.C_comm_U.{u_1} {R : Type u_1} [Ring R] (U V : R) (hU : U * U = 1) :
  U * (U * V + V * U) = (U * V + V * U) * U
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.HiddenVariation.C_comm_U

/--
info: def ObeliskV6.Analysis.Information.HiddenVariation.resp.{u_1} : {κ : Type u_1} →
  [Fintype κ] → ℝ → (κ → ℝ) → (κ → ℝ) → ℝ :=
fun {κ : Type u_1} [Fintype κ] (a : ℝ) (c w : κ → ℝ) => (1 + a * ∑ k : κ, w k * c k) / 2
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.HiddenVariation.resp

/--
info: 'ObeliskV6.Analysis.Information.HiddenVariation.variation_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.HiddenVariation.variation_le

/--
info: ObeliskV6.Analysis.Information.HiddenVariation.variation_le.{u_1} {κ : Type u_1} [Fintype κ] {a M m : ℝ} (ha : |a| = 1)
  {c w w' : κ → ℝ} (hc : ∀ (k : κ), m ≤ c k ∧ c k ≤ M) (hw : ∀ (k : κ), 0 ≤ w k) (hw' : ∀ (k : κ), 0 ≤ w' k)
  (hs : ∑ k : κ, w k = 1) (hs' : ∑ k : κ, w' k = 1) :
  |ObeliskV6.Analysis.Information.HiddenVariation.resp a c w -
        ObeliskV6.Analysis.Information.HiddenVariation.resp a c w'| ≤
    (M - m) / 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.HiddenVariation.variation_le

/--
info: 'ObeliskV6.Analysis.Information.HiddenVariation.variation_attained' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.HiddenVariation.variation_attained

/--
info: ObeliskV6.Analysis.Information.HiddenVariation.variation_attained.{u_1} {κ : Type u_1} [Fintype κ] [DecidableEq κ]
  {a : ℝ} (ha : |a| = 1) (c : κ → ℝ) (i j : κ) :
  |ObeliskV6.Analysis.Information.HiddenVariation.resp a c (Pi.single i 1) -
        ObeliskV6.Analysis.Information.HiddenVariation.resp a c (Pi.single j 1)| =
    |c i - c j| / 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.HiddenVariation.variation_attained

/--
info: def ObeliskV6.Analysis.Information.HiddenVariation.condEnt : ℝ → ℝ → ℝ :=
fun (p q : ℝ) => (p + q) / 2 * Real.binEntropy (p / (p + q)) + (2 - p - q) / 2 * Real.binEntropy ((1 - p) / (2 - p - q))
-/
#guard_msgs in
#print ObeliskV6.Analysis.Information.HiddenVariation.condEnt

/--
info: 'ObeliskV6.Analysis.Information.HiddenVariation.binEntropy_max' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.HiddenVariation.binEntropy_max

/--
info: ObeliskV6.Analysis.Information.HiddenVariation.binEntropy_max (x : ℝ) :
  Real.binEntropy x = Real.binEntropy (max x (1 - x))
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.HiddenVariation.binEntropy_max

/--
info: 'ObeliskV6.Analysis.Information.HiddenVariation.condEnt_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.HiddenVariation.condEnt_le

/--
info: ObeliskV6.Analysis.Information.HiddenVariation.condEnt_le {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q)
  (hq1 : q < 1) : ObeliskV6.Analysis.Information.HiddenVariation.condEnt p q ≤ Real.binEntropy ((1 + |p - q|) / 2)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.HiddenVariation.condEnt_le

/--
info: 'ObeliskV6.Analysis.Information.HiddenVariation.condEnt_centred' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Information.HiddenVariation.condEnt_centred

/--
info: ObeliskV6.Analysis.Information.HiddenVariation.condEnt_centred {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) :
  ObeliskV6.Analysis.Information.HiddenVariation.condEnt (1 / 2 + δ / 2) (1 / 2 - δ / 2) =
    Real.binEntropy ((1 + |1 / 2 + δ / 2 - (1 / 2 - δ / 2)|) / 2)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Information.HiddenVariation.condEnt_centred
