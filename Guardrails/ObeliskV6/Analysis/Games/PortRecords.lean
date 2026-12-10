import ObeliskV6.Analysis.Games.PortRecords

/-! # Guard entries for `ObeliskV6.Analysis.Games.PortRecords`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Games.PortRecords — `ObeliskV6/Analysis/Games/PortRecords.lean` -/

/--
info: def ObeliskV6.Analysis.Games.PortRecords.proj.{u_1} : {R : Type u_1} → [inst : Ring R] → [Algebra ℝ R] → R → R :=
fun {R : Type u_1} [Ring R] [Algebra ℝ R] (N : R) => (1 / 2) • (1 + N)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Games.PortRecords.proj

/--
info: 'ObeliskV6.Analysis.Games.PortRecords.proj_idem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.PortRecords.proj_idem

/--
info: ObeliskV6.Analysis.Games.PortRecords.proj_idem.{u_1} {R : Type u_1} [Ring R] [Algebra ℝ R] (N : R) (hN : N * N = 1) :
  ObeliskV6.Analysis.Games.PortRecords.proj N * ObeliskV6.Analysis.Games.PortRecords.proj N =
    ObeliskV6.Analysis.Games.PortRecords.proj N
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.PortRecords.proj_idem

/--
info: 'ObeliskV6.Analysis.Games.PortRecords.compress' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.PortRecords.compress

/--
info: ObeliskV6.Analysis.Games.PortRecords.compress.{u_1} {R : Type u_1} [Ring R] [Algebra ℝ R] (N M : R) (c : ℝ)
  (hN : N * N = 1) (hNM : N * M + M * N = (2 * c) • 1) :
  ObeliskV6.Analysis.Games.PortRecords.proj N * ObeliskV6.Analysis.Games.PortRecords.proj M *
      ObeliskV6.Analysis.Games.PortRecords.proj N =
    ((1 + c) / 2) • ObeliskV6.Analysis.Games.PortRecords.proj N
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.PortRecords.compress

/--
info: def ObeliskV6.Analysis.Games.PortRecords.pal.{u_1} : {R : Type u_1} → [inst : Ring R] → [Algebra ℝ R] → List R → R :=
fun {R : Type u_1} [Ring R] [Algebra ℝ R] (x : List R) => List.brecOn x ObeliskV6.Analysis.Games.PortRecords.pal._f
-/
#guard_msgs in
#print ObeliskV6.Analysis.Games.PortRecords.pal

/--
info: def ObeliskV6.Analysis.Games.PortRecords.kr.{u_1} : {R : Type u_1} → [inst : Ring R] → [Algebra ℝ R] → List R → R :=
fun {R : Type u_1} [Ring R] [Algebra ℝ R] (x : List R) => List.brecOn x ObeliskV6.Analysis.Games.PortRecords.kr._f
-/
#guard_msgs in
#print ObeliskV6.Analysis.Games.PortRecords.kr

/--
info: def ObeliskV6.Analysis.Games.PortRecords.kd.{u_1} : {R : Type u_1} → [inst : Ring R] → [Algebra ℝ R] → List R → R :=
fun {R : Type u_1} [Ring R] [Algebra ℝ R] (x : List R) => List.brecOn x ObeliskV6.Analysis.Games.PortRecords.kd._f
-/
#guard_msgs in
#print ObeliskV6.Analysis.Games.PortRecords.kd

/--
info: 'ObeliskV6.Analysis.Games.PortRecords.kdk_eq_pal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.PortRecords.kdk_eq_pal

/--
info: ObeliskV6.Analysis.Games.PortRecords.kdk_eq_pal.{u_1} {R : Type u_1} [Ring R] [Algebra ℝ R] (L : List R)
  (hL : ∀ N ∈ L, N * N = 1) :
  ObeliskV6.Analysis.Games.PortRecords.kd L * ObeliskV6.Analysis.Games.PortRecords.kr L =
    ObeliskV6.Analysis.Games.PortRecords.pal L
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.PortRecords.kdk_eq_pal

/--
info: def ObeliskV6.Analysis.Games.PortRecords.Consec.{u_1} : {R : Type u_1} → (R → R → Prop) → List R → Prop :=
fun {R : Type u_1} (rel : R → R → Prop) (x : List R) =>
  List.brecOn x (ObeliskV6.Analysis.Games.PortRecords.Consec._f rel)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Games.PortRecords.Consec

/--
info: def ObeliskV6.Analysis.Games.PortRecords.weight.{u_1} : {R : Type u_1} → (R → R → ℝ) → List R → ℝ :=
fun {R : Type u_1} (corr : R → R → ℝ) (x : List R) =>
  List.brecOn x (ObeliskV6.Analysis.Games.PortRecords.weight._f corr)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Games.PortRecords.weight

/--
info: 'ObeliskV6.Analysis.Games.PortRecords.pal_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.PortRecords.pal_eq

/--
info: ObeliskV6.Analysis.Games.PortRecords.pal_eq.{u_1} {R : Type u_1} [Ring R] [Algebra ℝ R] (corr : R → R → ℝ) (N : R)
  (L : List R) :
  (∀ x ∈ N :: L, x * x = 1) →
    ObeliskV6.Analysis.Games.PortRecords.Consec (fun (A B : R) => A * B + B * A = (2 * corr A B) • 1) (N :: L) →
      ObeliskV6.Analysis.Games.PortRecords.pal (N :: L) =
        ObeliskV6.Analysis.Games.PortRecords.weight corr (N :: L) • ObeliskV6.Analysis.Games.PortRecords.proj N
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.PortRecords.pal_eq

/--
info: 'ObeliskV6.Analysis.Games.PortRecords.blind' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.PortRecords.blind

/--
info: ObeliskV6.Analysis.Games.PortRecords.blind.{u_1} {R : Type u_1} [Ring R] [Algebra ℝ R] (corr : R → R → ℝ)
  (φ : R →ₗ[ℝ] ℝ) (N : R) (L : List R) (hinv : ∀ x ∈ N :: L, x * x = 1)
  (hch : ObeliskV6.Analysis.Games.PortRecords.Consec (fun (A B : R) => A * B + B * A = (2 * corr A B) • 1) (N :: L)) :
  (φ : R → ℝ) (ObeliskV6.Analysis.Games.PortRecords.kd (N :: L) * ObeliskV6.Analysis.Games.PortRecords.kr (N :: L)) =
    ObeliskV6.Analysis.Games.PortRecords.weight corr (N :: L) *
      (φ : R → ℝ) (ObeliskV6.Analysis.Games.PortRecords.proj N)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.PortRecords.blind

/--
info: 'ObeliskV6.Analysis.Games.PortRecords.blind_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.PortRecords.blind_pair

/--
info: ObeliskV6.Analysis.Games.PortRecords.blind_pair.{u_1} {R : Type u_1} [Ring R] [Algebra ℝ R] (corr : R → R → ℝ)
  (φ ψ : R →ₗ[ℝ] ℝ) (N : R) (L : List R) (hinv : ∀ x ∈ N :: L, x * x = 1)
  (hch : ObeliskV6.Analysis.Games.PortRecords.Consec (fun (A B : R) => A * B + B * A = (2 * corr A B) • 1) (N :: L))
  (hfirst :
    (φ : R → ℝ) (ObeliskV6.Analysis.Games.PortRecords.proj N) =
      (ψ : R → ℝ) (ObeliskV6.Analysis.Games.PortRecords.proj N)) :
  (φ : R → ℝ) (ObeliskV6.Analysis.Games.PortRecords.kd (N :: L) * ObeliskV6.Analysis.Games.PortRecords.kr (N :: L)) =
    (ψ : R → ℝ) (ObeliskV6.Analysis.Games.PortRecords.kd (N :: L) * ObeliskV6.Analysis.Games.PortRecords.kr (N :: L))
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.PortRecords.blind_pair

/--
info: def ObeliskV6.Analysis.Games.PortRecords.Zm : Matrix (Fin 2) (Fin 2) ℝ :=
Matrix.diagonal ![1, -1]
-/
#guard_msgs in
#print ObeliskV6.Analysis.Games.PortRecords.Zm

/--
info: def ObeliskV6.Analysis.Games.PortRecords.sec : ℝ → ℝ → ℝ → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
fun (t x y : ℝ) =>
  t • 1 + x • Matrix.kroneckerMap (fun (x1 x2 : ℝ) => x1 * x2) ObeliskV6.Analysis.Games.PortRecords.Zm 1 +
    y • Matrix.kroneckerMap (fun (x1 x2 : ℝ) => x1 * x2) 1 ObeliskV6.Analysis.Games.PortRecords.Zm
-/
#guard_msgs in
#print ObeliskV6.Analysis.Games.PortRecords.sec

/--
info: 'ObeliskV6.Analysis.Games.PortRecords.sec_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.PortRecords.sec_diagonal

/--
info: ObeliskV6.Analysis.Games.PortRecords.sec_diagonal (t x y : ℝ) :
  ObeliskV6.Analysis.Games.PortRecords.sec t x y =
    Matrix.diagonal fun (p : Fin 2 × Fin 2) => t + x * ![1, -1] p.1 + y * ![1, -1] p.2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.PortRecords.sec_diagonal

/--
info: 'ObeliskV6.Analysis.Games.PortRecords.decoder_commutes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.PortRecords.decoder_commutes

/--
info: ObeliskV6.Analysis.Games.PortRecords.decoder_commutes :
  Matrix.kroneckerMap (fun (x1 x2 : ℝ) => x1 * x2) ObeliskV6.Analysis.Games.PortRecords.Zm 1 *
      Matrix.kroneckerMap (fun (x1 x2 : ℝ) => x1 * x2) 1 ObeliskV6.Analysis.Games.PortRecords.Zm =
    Matrix.kroneckerMap (fun (x1 x2 : ℝ) => x1 * x2) 1 ObeliskV6.Analysis.Games.PortRecords.Zm *
      Matrix.kroneckerMap (fun (x1 x2 : ℝ) => x1 * x2) ObeliskV6.Analysis.Games.PortRecords.Zm 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.PortRecords.decoder_commutes

/--
info: 'ObeliskV6.Analysis.Games.PortRecords.decoder_section' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.PortRecords.decoder_section

/--
info: ObeliskV6.Analysis.Games.PortRecords.decoder_section (t x y : ℝ) :
  (ObeliskV6.Analysis.Games.PortRecords.sec t x y).PosSemidef ↔ |x| + |y| ≤ t
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.PortRecords.decoder_section

/--
info: def ObeliskV6.Analysis.Games.PortRecords.respond.{u_1, u_2, u_3} : {M : Type u_1} →
  {J : Type u_2} → {B : Type u_3} → (M × J → ℝ) → (J → B → ℝ) → M × J × B → ℝ :=
fun {M : Type u_1} {J : Type u_2} {B : Type u_3} (Q : M × J → ℝ) (K : J → B → ℝ) (z : M × J × B) =>
  Q (z.1, z.2.1) * K z.2.1 z.2.2
-/
#guard_msgs in
#print ObeliskV6.Analysis.Games.PortRecords.respond

/--
info: 'ObeliskV6.Analysis.Games.PortRecords.port_choice' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.PortRecords.port_choice

/--
info: ObeliskV6.Analysis.Games.PortRecords.port_choice.{u_1, u_2, u_3} {M : Type u_1} {J : Type u_2} {B : Type u_3}
  [Fintype M] [Fintype J] [Fintype B] (Q : M × J → ℝ) (K : J → B → ℝ) (hK : ∀ (j : J) (b : B), 0 ≤ K j b)
  (hK1 : ∀ (j : J), ∑ b : B, K j b = 1) :
  ObeliskV6.Analysis.Information.Shannon.sharedInfo (ObeliskV6.Analysis.Games.PortRecords.respond Q K) =
    ObeliskV6.Analysis.Information.Shannon.sharedInfo Q
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.PortRecords.port_choice

/--
info: 'ObeliskV6.Analysis.Games.PortRecords.fisher_binary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.PortRecords.fisher_binary

/--
info: ObeliskV6.Analysis.Games.PortRecords.fisher_binary (κ κ' : ℝ) (h1 : κ < 1) (h2 : -1 < κ) :
  (κ' / 2) ^ 2 / ((1 + κ) / 2) + (-κ' / 2) ^ 2 / ((1 - κ) / 2) = κ' ^ 2 / (1 - κ ^ 2)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.PortRecords.fisher_binary
