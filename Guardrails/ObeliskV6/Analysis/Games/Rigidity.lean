import ObeliskV6.Analysis.Games.Rigidity

/-! # Guard entries for `ObeliskV6.Analysis.Games.Rigidity`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Games.Rigidity — `ObeliskV6/Analysis/Games/Rigidity.lean` -/

/--
info: 'ObeliskV6.Analysis.Games.Rigidity.trace_sq_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.Rigidity.trace_sq_nonneg

/--
info: ObeliskV6.Analysis.Games.Rigidity.trace_sq_nonneg.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι] {ρ : Matrix ι ι ℝ}
  (hρ : ρ.PosSemidef) {L : Matrix ι ι ℝ} (hL : L.transpose = L) : 0 ≤ (ρ * (L * L)).trace
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.Rigidity.trace_sq_nonneg

/--
info: 'ObeliskV6.Analysis.Games.Rigidity.zero_of_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.Rigidity.zero_of_trace

/--
info: ObeliskV6.Analysis.Games.Rigidity.zero_of_trace.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι] {ρ : Matrix ι ι ℝ}
  (hρ : ρ.PosDef) {L : Matrix ι ι ℝ} (hL : L.transpose = L) (h : (ρ * (L * L)).trace = 0) : L = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.Rigidity.zero_of_trace

/--
info: def ObeliskV6.Analysis.Games.Rigidity.anti.{u_1} : {ι : Type u_1} →
  [Fintype ι] → Matrix ι ι ℝ → Matrix ι ι ℝ → Matrix ι ι ℝ :=
fun {ι : Type u_1} [Fintype ι] (X Y : Matrix ι ι ℝ) => X * Y + Y * X
-/
#guard_msgs in
#print ObeliskV6.Analysis.Games.Rigidity.anti

/--
info: def ObeliskV6.Analysis.Games.Rigidity.SA.{u_1} : {ι : Type u_1} →
  [Fintype ι] → Matrix ι ι ℝ → Matrix ι ι ℝ → Matrix ι ι ℝ → Matrix ι ι ℝ → Matrix ι ι ℝ :=
fun {ι : Type u_1} [Fintype ι] (U₁ U₂ U₃ U₄ : Matrix ι ι ℝ) =>
  ObeliskV6.Analysis.Games.Rigidity.anti U₁ U₂ + ObeliskV6.Analysis.Games.Rigidity.anti U₂ U₃ +
      ObeliskV6.Analysis.Games.Rigidity.anti U₃ U₄ -
    ObeliskV6.Analysis.Games.Rigidity.anti U₁ U₄
-/
#guard_msgs in
#print ObeliskV6.Analysis.Games.Rigidity.SA

/--
info: def ObeliskV6.Analysis.Games.Rigidity.L1.{u_1} : {ι : Type u_1} →
  Matrix ι ι ℝ → Matrix ι ι ℝ → Matrix ι ι ℝ → Matrix ι ι ℝ :=
fun {ι : Type u_1} (U₁ U₂ U₃ : Matrix ι ι ℝ) => U₁ + U₃ - √2 • U₂
-/
#guard_msgs in
#print ObeliskV6.Analysis.Games.Rigidity.L1

/--
info: def ObeliskV6.Analysis.Games.Rigidity.L2.{u_1} : {ι : Type u_1} →
  Matrix ι ι ℝ → Matrix ι ι ℝ → Matrix ι ι ℝ → Matrix ι ι ℝ :=
fun {ι : Type u_1} (U₁ U₃ U₄ : Matrix ι ι ℝ) => U₁ - U₃ + √2 • U₄
-/
#guard_msgs in
#print ObeliskV6.Analysis.Games.Rigidity.L2

/--
info: 'ObeliskV6.Analysis.Games.Rigidity.sqrt2_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.Rigidity.sqrt2_sq

/--
info: ObeliskV6.Analysis.Games.Rigidity.sqrt2_sq : √2 * √2 = 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.Rigidity.sqrt2_sq

/--
info: 'ObeliskV6.Analysis.Games.Rigidity.square_sos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.Rigidity.square_sos

/--
info: ObeliskV6.Analysis.Games.Rigidity.square_sos.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  {U₁ U₂ U₃ U₄ : Matrix ι ι ℝ} (h1 : U₁ * U₁ = 1) (h2 : U₂ * U₂ = 1) (h3 : U₃ * U₃ = 1) (h4 : U₄ * U₄ = 1) :
  ObeliskV6.Analysis.Games.Rigidity.L1 U₁ U₂ U₃ * ObeliskV6.Analysis.Games.Rigidity.L1 U₁ U₂ U₃ +
      ObeliskV6.Analysis.Games.Rigidity.L2 U₁ U₃ U₄ * ObeliskV6.Analysis.Games.Rigidity.L2 U₁ U₃ U₄ =
    8 • 1 - √2 • ObeliskV6.Analysis.Games.Rigidity.SA U₁ U₂ U₃ U₄
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.Rigidity.square_sos

/--
info: 'ObeliskV6.Analysis.Games.Rigidity.symm_L1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.Rigidity.symm_L1

/--
info: ObeliskV6.Analysis.Games.Rigidity.symm_L1.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι] {U₁ U₂ U₃ : Matrix ι ι ℝ}
  (s1 : U₁.transpose = U₁) (s2 : U₂.transpose = U₂) (s3 : U₃.transpose = U₃) :
  (ObeliskV6.Analysis.Games.Rigidity.L1 U₁ U₂ U₃).transpose = ObeliskV6.Analysis.Games.Rigidity.L1 U₁ U₂ U₃
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.Rigidity.symm_L1

/--
info: 'ObeliskV6.Analysis.Games.Rigidity.symm_L2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.Rigidity.symm_L2

/--
info: ObeliskV6.Analysis.Games.Rigidity.symm_L2.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι] {U₁ U₃ U₄ : Matrix ι ι ℝ}
  (s1 : U₁.transpose = U₁) (s3 : U₃.transpose = U₃) (s4 : U₄.transpose = U₄) :
  (ObeliskV6.Analysis.Games.Rigidity.L2 U₁ U₃ U₄).transpose = ObeliskV6.Analysis.Games.Rigidity.L2 U₁ U₃ U₄
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.Rigidity.symm_L2

/--
info: 'ObeliskV6.Analysis.Games.Rigidity.trace_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.Rigidity.trace_identity

/--
info: ObeliskV6.Analysis.Games.Rigidity.trace_identity.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  {U₁ U₂ U₃ U₄ ρ : Matrix ι ι ℝ} (h1 : U₁ * U₁ = 1) (h2 : U₂ * U₂ = 1) (h3 : U₃ * U₃ = 1) (h4 : U₄ * U₄ = 1) :
  (ρ * (ObeliskV6.Analysis.Games.Rigidity.L1 U₁ U₂ U₃ * ObeliskV6.Analysis.Games.Rigidity.L1 U₁ U₂ U₃)).trace +
      (ρ * (ObeliskV6.Analysis.Games.Rigidity.L2 U₁ U₃ U₄ * ObeliskV6.Analysis.Games.Rigidity.L2 U₁ U₃ U₄)).trace =
    8 * ρ.trace - √2 * (ρ * ObeliskV6.Analysis.Games.Rigidity.SA U₁ U₂ U₃ U₄).trace
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.Rigidity.trace_identity

/--
info: 'ObeliskV6.Analysis.Games.Rigidity.square_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.Rigidity.square_bound

/--
info: ObeliskV6.Analysis.Games.Rigidity.square_bound.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  {U₁ U₂ U₃ U₄ ρ : Matrix ι ι ℝ} (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) (s1 : U₁.transpose = U₁)
  (s2 : U₂.transpose = U₂) (s3 : U₃.transpose = U₃) (s4 : U₄.transpose = U₄) (h1 : U₁ * U₁ = 1) (h2 : U₂ * U₂ = 1)
  (h3 : U₃ * U₃ = 1) (h4 : U₄ * U₄ = 1) : √2 * (ρ * ObeliskV6.Analysis.Games.Rigidity.SA U₁ U₂ U₃ U₄).trace ≤ 8
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.Rigidity.square_bound

/--
info: 'ObeliskV6.Analysis.Games.Rigidity.square_rigid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.Rigidity.square_rigid

/--
info: ObeliskV6.Analysis.Games.Rigidity.square_rigid.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  {U₁ U₂ U₃ U₄ ρ : Matrix ι ι ℝ} (hρ : ρ.PosDef) (htr : ρ.trace = 1) (s1 : U₁.transpose = U₁) (s2 : U₂.transpose = U₂)
  (s3 : U₃.transpose = U₃) (s4 : U₄.transpose = U₄) (h1 : U₁ * U₁ = 1) (h2 : U₂ * U₂ = 1) (h3 : U₃ * U₃ = 1)
  (h4 : U₄ * U₄ = 1) (hopt : √2 * (ρ * ObeliskV6.Analysis.Games.Rigidity.SA U₁ U₂ U₃ U₄).trace = 8) :
  √2 • U₂ = U₁ + U₃ ∧ √2 • U₄ = U₃ - U₁ ∧ U₁ * U₃ + U₃ * U₁ = 0
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.Rigidity.square_rigid

/--
info: def ObeliskV6.Analysis.Games.Rigidity.S3.{u_1} : {ι : Type u_1} →
  [Fintype ι] → {U₁ U₂ U₃ : Matrix ι ι ℝ} → Matrix ι ι ℝ :=
fun {ι : Type u_1} [Fintype ι] {U₁ U₂ U₃ : Matrix ι ι ℝ} =>
  ObeliskV6.Analysis.Games.Rigidity.anti U₁ U₂ + ObeliskV6.Analysis.Games.Rigidity.anti U₂ U₃ -
    ObeliskV6.Analysis.Games.Rigidity.anti U₁ U₃
-/
#guard_msgs in
#print ObeliskV6.Analysis.Games.Rigidity.S3

/--
info: 'ObeliskV6.Analysis.Games.Rigidity.triangle_rigid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.Rigidity.triangle_rigid

/--
info: ObeliskV6.Analysis.Games.Rigidity.triangle_rigid.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  {U₁ U₂ U₃ ρ : Matrix ι ι ℝ} (hρ : ρ.PosDef) (htr : ρ.trace = 1) (s1 : U₁.transpose = U₁) (s2 : U₂.transpose = U₂)
  (s3 : U₃.transpose = U₃) (h1 : U₁ * U₁ = 1) (h2 : U₂ * U₂ = 1) (h3 : U₃ * U₃ = 1)
  (hopt : (ρ * ObeliskV6.Analysis.Games.Rigidity.S3).trace = 3) : U₂ = U₁ + U₃ ∧ U₁ * U₃ + U₃ * U₁ = -1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.Rigidity.triangle_rigid

/--
info: 'ObeliskV6.Analysis.Games.Rigidity.bell_is_sequential' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.Rigidity.bell_is_sequential

/--
info: ObeliskV6.Analysis.Games.Rigidity.bell_is_sequential.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι]
  (A B : Matrix ι ι ℝ) (sB : B.transpose = B) :
  ∑ i : ι, ∑ j : ι, A i j * B i j = (A * B).trace ∧ (B * A).trace = (A * B).trace
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.Rigidity.bell_is_sequential

/--
info: 'ObeliskV6.Analysis.Games.Rigidity.chsh_rigid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.Rigidity.chsh_rigid

/--
info: ObeliskV6.Analysis.Games.Rigidity.chsh_rigid.{u_1} {ι : Type u_1} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  (A₀ B₀ A₁ B₁ : Matrix ι ι ℝ) (s1 : A₀.transpose = A₀) (s2 : B₀.transpose = B₀) (s3 : A₁.transpose = A₁)
  (s4 : B₁.transpose = B₁) (h1 : A₀ * A₀ = 1) (h2 : B₀ * B₀ = 1) (h3 : A₁ * A₁ = 1) (h4 : B₁ * B₁ = 1)
  (hopt : √2 * ((↑(Fintype.card ι) : ℝ)⁻¹ • 1 * ObeliskV6.Analysis.Games.Rigidity.SA A₀ B₀ A₁ B₁).trace = 8) :
  A₀ * A₁ + A₁ * A₀ = 0 ∧ √2 • B₀ = A₀ + A₁ ∧ √2 • B₁ = A₁ - A₀
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.Rigidity.chsh_rigid
