import ObeliskV6.Analysis.TransportRobustness

/-! # Guard entries for `ObeliskV6.Analysis.TransportRobustness`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.TransportRobustness — `ObeliskV6/Analysis/TransportRobustness.lean` -/

/--
info: 'ObeliskV6.Analysis.TransportRobustness.telescope' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.TransportRobustness.telescope

/--
info: ObeliskV6.Analysis.TransportRobustness.telescope.{u_1} {A : Type u_1} [NormedRing A] [NormOneClass A]
  (Rs Rhs : List A) :
  Rs.length = Rhs.length →
    (∀ x ∈ Rs, ‖x‖ ≤ 1) →
      (∀ x ∈ Rhs, ‖x‖ ≤ 1) → ‖Rhs.prod - Rs.prod‖ ≤ (List.zipWith (fun (r rh : A) => ‖rh - r‖) Rs Rhs).sum
-/
#guard_msgs in
#check ObeliskV6.Analysis.TransportRobustness.telescope

/--
info: 'ObeliskV6.Analysis.TransportRobustness.edge_error_compensated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.TransportRobustness.edge_error_compensated

/--
info: ObeliskV6.Analysis.TransportRobustness.edge_error_compensated.{u_1} {A : Type u_1} [NormedRing A] (R Rh RhT : A)
  (hinv : Rh * RhT = 1) (hT : ‖RhT‖ ≤ 1) : ‖R * RhT - 1‖ ≤ ‖R - Rh‖
-/
#guard_msgs in
#check ObeliskV6.Analysis.TransportRobustness.edge_error_compensated

/--
info: 'ObeliskV6.Analysis.TransportRobustness.trace_error' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.TransportRobustness.trace_error

/--
info: ObeliskV6.Analysis.TransportRobustness.trace_error.{u_1} {A : Type u_1} [NormedAddCommGroup A] (tr : A → ℝ)
  (htr_sub : ∀ (x y : A), tr x - tr y = tr (x - y)) (htr : ∀ (x : A), |tr x| ≤ 3 * ‖x‖) (H Hh : A) (S : ℝ)
  (hS : ‖Hh - H‖ ≤ S) : |tr Hh - tr H| ≤ 3 * S
-/
#guard_msgs in
#check ObeliskV6.Analysis.TransportRobustness.trace_error

/--
info: 'ObeliskV6.Analysis.TransportRobustness.cos_error' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.TransportRobustness.cos_error

/--
info: ObeliskV6.Analysis.TransportRobustness.cos_error (trH trHh c ch S : ℝ) (h1 : trH = 1 + 2 * c) (h2 : trHh = 1 + 2 * ch)
  (h : |trHh - trH| ≤ 3 * S) : |ch - c| ≤ 3 / 2 * S
-/
#guard_msgs in
#check ObeliskV6.Analysis.TransportRobustness.cos_error

/--
info: def ObeliskV6.Analysis.TransportRobustness.pathProd.{u_1} : {G : Type u_1} → [Group G] → (ℕ → G) → ℕ → G :=
fun {G : Type u_1} [Group G] (R : ℕ → G) (x : ℕ) => Nat.brecOn x (ObeliskV6.Analysis.TransportRobustness.pathProd._f R)
-/
#guard_msgs in
#print ObeliskV6.Analysis.TransportRobustness.pathProd

/--
info: 'ObeliskV6.Analysis.TransportRobustness.gauge_path' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.TransportRobustness.gauge_path

/--
info: ObeliskV6.Analysis.TransportRobustness.gauge_path.{u_1} {G : Type u_1} [Group G] (R Q : ℕ → G) (k : ℕ) :
  ObeliskV6.Analysis.TransportRobustness.pathProd (fun (i : ℕ) => Q (i + 1) * R i * (Q i)⁻¹) k =
    Q k * ObeliskV6.Analysis.TransportRobustness.pathProd R k * (Q 0)⁻¹
-/
#guard_msgs in
#check ObeliskV6.Analysis.TransportRobustness.gauge_path

/--
info: 'ObeliskV6.Analysis.TransportRobustness.gauge_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.TransportRobustness.gauge_trace

/--
info: ObeliskV6.Analysis.TransportRobustness.gauge_trace.{u_1} {n : Type u_1} [Fintype n] [DecidableEq n]
  (H Q Qinv : Matrix n n ℝ) (hQ : Qinv * Q = 1) : (Q * H * Qinv).trace = H.trace
-/
#guard_msgs in
#check ObeliskV6.Analysis.TransportRobustness.gauge_trace

/--
info: def ObeliskV6.Analysis.TransportRobustness.tv : ℝ →
  (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) →
    EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ :=
fun (lam : ℝ) (M : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) (t a b r r' : EuclideanSpace ℝ (Fin 3)) =>
  |(1 + lam * (inner ℝ b ((M : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) a) + inner ℝ a r * inner ℝ b t)) /
        2 -
      (1 +
          lam *
            (inner ℝ b ((M : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) a) + inner ℝ a r' * inner ℝ b t)) /
        2|
-/
#guard_msgs in
#print ObeliskV6.Analysis.TransportRobustness.tv

/--
info: 'ObeliskV6.Analysis.TransportRobustness.tv_formula' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.TransportRobustness.tv_formula

/--
info: ObeliskV6.Analysis.TransportRobustness.tv_formula (lam : ℝ)
  (M : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) (t a b r r' : EuclideanSpace ℝ (Fin 3)) :
  ObeliskV6.Analysis.TransportRobustness.tv lam M t a b r r' = |lam| / 2 * |inner ℝ a (r - r')| * |inner ℝ b t|
-/
#guard_msgs in
#check ObeliskV6.Analysis.TransportRobustness.tv_formula

/--
info: 'ObeliskV6.Analysis.TransportRobustness.tv_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.TransportRobustness.tv_le

/--
info: ObeliskV6.Analysis.TransportRobustness.tv_le (lam : ℝ) (hl : 0 ≤ lam)
  (M : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) (t a b r r' : EuclideanSpace ℝ (Fin 3)) (ha : ‖a‖ = 1)
  (hb : ‖b‖ = 1) (hr : ‖r‖ ≤ 1) (hr' : ‖r'‖ ≤ 1) :
  ObeliskV6.Analysis.TransportRobustness.tv lam M t a b r r' ≤ lam * ‖t‖
-/
#guard_msgs in
#check ObeliskV6.Analysis.TransportRobustness.tv_le

/--
info: 'ObeliskV6.Analysis.TransportRobustness.tv_attained' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.TransportRobustness.tv_attained

/--
info: ObeliskV6.Analysis.TransportRobustness.tv_attained (lam : ℝ) (hl : 0 ≤ lam)
  (M : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) (t a : EuclideanSpace ℝ (Fin 3)) (ha : ‖a‖ = 1)
  (ht : t ≠ 0) : ObeliskV6.Analysis.TransportRobustness.tv lam M t a (‖t‖⁻¹ • t) a (-a) = lam * ‖t‖
-/
#guard_msgs in
#check ObeliskV6.Analysis.TransportRobustness.tv_attained

/--
info: 'ObeliskV6.Analysis.TransportRobustness.compensated_mean_error' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.TransportRobustness.compensated_mean_error

/--
info: ObeliskV6.Analysis.TransportRobustness.compensated_mean_error {n : ℕ} (e : Fin n → ℝ) (lam eps : ℝ) (hl : 0 ≤ lam)
  (he : 0 ≤ eps) (hblock : ∀ (i : Fin n), |e i| ≤ 2 * lam * eps) : √(∑ i : Fin n, e i ^ 2) ≤ 2 * lam * √(↑n : ℝ) * eps
-/
#guard_msgs in
#check ObeliskV6.Analysis.TransportRobustness.compensated_mean_error
