import ObeliskV6.Analysis.Substrate.Spectral

/-! # Guard entries for `ObeliskV6.Analysis.Substrate.Spectral`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Substrate.Spectral — `ObeliskV6/Analysis/Substrate/Spectral.lean` -/

/--
info: def Obelisk.Substrate.spectralIdempotent.{u_1} : {E : Type u_1} →
  [inst : AddCommGroup E] → [inst_1 : Module ℝ E] → Obelisk.Substrate.QuadraticLaw E → E → ℝ → E :=
fun {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E) (u : E) (s : ℝ) =>
  (1 / 2) • (J.e + s • u)
-/
#guard_msgs in
#print Obelisk.Substrate.spectralIdempotent

/--
info: 'Obelisk.Substrate.horizontal_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.horizontal_mul

/--
info: Obelisk.Substrate.horizontal_mul.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (u v : E) (hu : (J.trace : E → ℝ) u = 0) (hv : (J.trace : E → ℝ) v = 0) :
  J.mul u v = Obelisk.Substrate.form J u v • J.e
-/
#guard_msgs in
#check Obelisk.Substrate.horizontal_mul

/--
info: 'Obelisk.Substrate.spectral_square' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.spectral_square

/--
info: Obelisk.Substrate.spectral_square.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (u : E) (hu : (J.trace : E → ℝ) u = 0)
  (hn : Obelisk.Substrate.form J u u = 1) : J.mul u u = J.e
-/
#guard_msgs in
#check Obelisk.Substrate.spectral_square

/--
info: 'Obelisk.Substrate.spectral_idempotent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.spectral_idempotent

/--
info: Obelisk.Substrate.spectral_idempotent.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (u : E) (hu : (J.trace : E → ℝ) u = 0) (hn : Obelisk.Substrate.form J u u = 1)
  (s : ℝ) (hs : s = 1 ∨ s = -1) :
  J.mul (Obelisk.Substrate.spectralIdempotent J u s) (Obelisk.Substrate.spectralIdempotent J u s) =
    Obelisk.Substrate.spectralIdempotent J u s
-/
#guard_msgs in
#check Obelisk.Substrate.spectral_idempotent

/--
info: 'Obelisk.Substrate.spectral_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.spectral_sum

/--
info: Obelisk.Substrate.spectral_sum.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E] (J : Obelisk.Substrate.QuadraticLaw E)
  (u : E) : Obelisk.Substrate.spectralIdempotent J u 1 + Obelisk.Substrate.spectralIdempotent J u (-1) = J.e
-/
#guard_msgs in
#check Obelisk.Substrate.spectral_sum

/--
info: 'Obelisk.Substrate.spectral_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.spectral_orthogonal

/--
info: Obelisk.Substrate.spectral_orthogonal.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (u : E) (hu : (J.trace : E → ℝ) u = 0)
  (hn : Obelisk.Substrate.form J u u = 1) :
  J.mul (Obelisk.Substrate.spectralIdempotent J u 1) (Obelisk.Substrate.spectralIdempotent J u (-1)) = 0
-/
#guard_msgs in
#check Obelisk.Substrate.spectral_orthogonal

/--
info: 'Obelisk.Substrate.spectral_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.spectral_trace

/--
info: Obelisk.Substrate.spectral_trace.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (u : E) (hu : (J.trace : E → ℝ) u = 0) (s : ℝ) :
  (J.trace : E → ℝ) (Obelisk.Substrate.spectralIdempotent J u s) = 1 / 2
-/
#guard_msgs in
#check Obelisk.Substrate.spectral_trace

/--
info: 'Obelisk.Substrate.spectral_horizontal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.spectral_horizontal

/--
info: Obelisk.Substrate.spectral_horizontal.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (u : E) (hu : (J.trace : E → ℝ) u = 0) (s : ℝ) :
  Obelisk.Substrate.horizontal J (Obelisk.Substrate.spectralIdempotent J u s) = (s / 2) • u
-/
#guard_msgs in
#check Obelisk.Substrate.spectral_horizontal

/--
info: 'Obelisk.Substrate.spectral_leftTraceForm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.spectral_leftTraceForm

/--
info: Obelisk.Substrate.spectral_leftTraceForm.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (u : E) (hu : (J.trace : E → ℝ) u = 0) (hn : Obelisk.Substrate.form J u u = 1)
  (s t : ℝ) :
  Obelisk.Substrate.leftTraceForm J (Obelisk.Substrate.spectralIdempotent J u s)
      (Obelisk.Substrate.spectralIdempotent J u t) =
    3 * (1 + s * t) / 4
-/
#guard_msgs in
#check Obelisk.Substrate.spectral_leftTraceForm

/--
info: 'Obelisk.Substrate.spectral_leftTraceForm_cross' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.spectral_leftTraceForm_cross

/--
info: Obelisk.Substrate.spectral_leftTraceForm_cross.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (u : E) (hu : (J.trace : E → ℝ) u = 0)
  (hn : Obelisk.Substrate.form J u u = 1) :
  Obelisk.Substrate.leftTraceForm J (Obelisk.Substrate.spectralIdempotent J u 1)
      (Obelisk.Substrate.spectralIdempotent J u (-1)) =
    0
-/
#guard_msgs in
#check Obelisk.Substrate.spectral_leftTraceForm_cross

/--
info: 'Obelisk.Substrate.unit_idempotent_cos_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Substrate.unit_idempotent_cos_sq

/--
info: Obelisk.Substrate.unit_idempotent_cos_sq.{u_1} {E : Type u_1} [AddCommGroup E] [Module ℝ E]
  (J : Obelisk.Substrate.QuadraticLaw E) (u : E) (hu : (J.trace : E → ℝ) u = 0)
  (hn : Obelisk.Substrate.form J u u = 1) :
  Obelisk.Substrate.leftTraceForm J J.e (Obelisk.Substrate.spectralIdempotent J u 1) ^ 2 /
      (Obelisk.Substrate.leftTraceForm J J.e J.e *
        Obelisk.Substrate.leftTraceForm J (Obelisk.Substrate.spectralIdempotent J u 1)
          (Obelisk.Substrate.spectralIdempotent J u 1)) =
    1 / 2
-/
#guard_msgs in
#check Obelisk.Substrate.unit_idempotent_cos_sq
