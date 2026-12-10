import ObeliskV6.Analysis.Games.ParityFit

/-! # Guard entries for `ObeliskV6.Analysis.Games.ParityFit`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## ObeliskV6.Analysis.Games.ParityFit — `ObeliskV6/Analysis/Games/ParityFit.lean` -/

/--
info: 'ObeliskV6.Analysis.Games.ParityFit.mean_of_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityFit.mean_of_pair

/--
info: ObeliskV6.Analysis.Games.ParityFit.mean_of_pair.{u_1} {Ω : Type u_1} [Fintype Ω] (σ : Equiv.Perm Ω) {P g : Ω → ℝ}
  {c : ℝ} (hP : ∀ (s : Ω), P s + P ((σ : Ω → Ω) s) = 2 * c) (hg : ∀ (s : Ω), g ((σ : Ω → Ω) s) = g s) :
  ∑ s : Ω, P s * g s = c * ∑ s : Ω, g s
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityFit.mean_of_pair

/--
info: def ObeliskV6.Analysis.Games.ParityFit.flip : {n : ℕ} → Fin n → (Fin n → Bool) → Fin n → Bool :=
fun {n : ℕ} (k : Fin n) (s : Fin n → Bool) => Function.update s k !s k
-/
#guard_msgs in
#print ObeliskV6.Analysis.Games.ParityFit.flip

/--
info: 'ObeliskV6.Analysis.Games.ParityFit.flip_flip' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityFit.flip_flip

/--
info: ObeliskV6.Analysis.Games.ParityFit.flip_flip {n : ℕ} (k : Fin n) (s : Fin n → Bool) :
  ObeliskV6.Analysis.Games.ParityFit.flip k (ObeliskV6.Analysis.Games.ParityFit.flip k s) = s
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityFit.flip_flip

/--
info: def ObeliskV6.Analysis.Games.ParityFit.flipPerm : {n : ℕ} → Fin n → Equiv.Perm (Fin n → Bool) :=
fun {n : ℕ} (k : Fin n) => Function.Involutive.toPerm (ObeliskV6.Analysis.Games.ParityFit.flip k) ⋯
-/
#guard_msgs in
#print ObeliskV6.Analysis.Games.ParityFit.flipPerm

/--
info: def ObeliskV6.Analysis.Games.ParityFit.sgn : Bool → ℝ :=
fun (b : Bool) => if b = true then -1 else 1
-/
#guard_msgs in
#print ObeliskV6.Analysis.Games.ParityFit.sgn

/--
info: def ObeliskV6.Analysis.Games.ParityFit.chi : {n : ℕ} → (Fin n → Bool) → ℝ :=
fun {n : ℕ} (s : Fin n → Bool) => ∏ i : Fin n, ObeliskV6.Analysis.Games.ParityFit.sgn (s i)
-/
#guard_msgs in
#print ObeliskV6.Analysis.Games.ParityFit.chi

/--
info: 'ObeliskV6.Analysis.Games.ParityFit.chi_flip' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityFit.chi_flip

/--
info: ObeliskV6.Analysis.Games.ParityFit.chi_flip {n : ℕ} (k : Fin n) (s : Fin n → Bool) :
  ObeliskV6.Analysis.Games.ParityFit.chi (ObeliskV6.Analysis.Games.ParityFit.flip k s) =
    -ObeliskV6.Analysis.Games.ParityFit.chi s
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityFit.chi_flip

/--
info: 'ObeliskV6.Analysis.Games.ParityFit.chi_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityFit.chi_sq

/--
info: ObeliskV6.Analysis.Games.ParityFit.chi_sq {n : ℕ} (s : Fin n → Bool) :
  ObeliskV6.Analysis.Games.ParityFit.chi s = 1 ∨ ObeliskV6.Analysis.Games.ParityFit.chi s = -1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityFit.chi_sq

/--
info: def ObeliskV6.Analysis.Games.ParityFit.parity : {n : ℕ} → ℝ → (Fin n → Bool) → ℝ :=
fun {n : ℕ} (ρ : ℝ) (s : Fin n → Bool) => (1 + ρ * ObeliskV6.Analysis.Games.ParityFit.chi s) / 2 ^ n
-/
#guard_msgs in
#print ObeliskV6.Analysis.Games.ParityFit.parity

/--
info: def ObeliskV6.Analysis.Games.ParityFit.unif : {n : ℕ} → (Fin n → Bool) → ℝ :=
fun {n : ℕ} (x : Fin n → Bool) => 1 / 2 ^ n
-/
#guard_msgs in
#print ObeliskV6.Analysis.Games.ParityFit.unif

/--
info: 'ObeliskV6.Analysis.Games.ParityFit.parity_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityFit.parity_pair

/--
info: ObeliskV6.Analysis.Games.ParityFit.parity_pair {n : ℕ} (ρ : ℝ) (k : Fin n) (s : Fin n → Bool) :
  ObeliskV6.Analysis.Games.ParityFit.parity ρ s +
      ObeliskV6.Analysis.Games.ParityFit.parity ρ
        ((ObeliskV6.Analysis.Games.ParityFit.flipPerm k : (Fin n → Bool) → Fin n → Bool) s) =
    2 * (1 / 2 ^ n)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityFit.parity_pair

/--
info: 'ObeliskV6.Analysis.Games.ParityFit.card_conf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityFit.card_conf

/--
info: ObeliskV6.Analysis.Games.ParityFit.card_conf {n : ℕ} : (↑(Fintype.card (Fin n → Bool)) : ℝ) = 2 ^ n
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityFit.card_conf

/--
info: 'ObeliskV6.Analysis.Games.ParityFit.sum_unif' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityFit.sum_unif

/--
info: ObeliskV6.Analysis.Games.ParityFit.sum_unif {n : ℕ} : ∑ s : Fin n → Bool, ObeliskV6.Analysis.Games.ParityFit.unif s = 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityFit.sum_unif

/--
info: 'ObeliskV6.Analysis.Games.ParityFit.sum_of_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityFit.sum_of_pair

/--
info: ObeliskV6.Analysis.Games.ParityFit.sum_of_pair {n : ℕ} (hn : 0 < n) {P : (Fin n → Bool) → ℝ}
  (hP :
    ∀ (k : Fin n) (s : Fin n → Bool),
      P s + P ((ObeliskV6.Analysis.Games.ParityFit.flipPerm k : (Fin n → Bool) → Fin n → Bool) s) = 2 * (1 / 2 ^ n)) :
  ∑ s : Fin n → Bool, P s = 1
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityFit.sum_of_pair

/--
info: 'ObeliskV6.Analysis.Games.ParityFit.cross_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityFit.cross_eq

/--
info: ObeliskV6.Analysis.Games.ParityFit.cross_eq {n : ℕ} {P Q : (Fin n → Bool) → ℝ}
  (hP :
    ∀ (k : Fin n) (s : Fin n → Bool),
      P s + P ((ObeliskV6.Analysis.Games.ParityFit.flipPerm k : (Fin n → Bool) → Fin n → Bool) s) = 2 * (1 / 2 ^ n))
  (g : Fin n → (Fin n → Bool) → ℝ)
  (hg :
    ∀ (k : Fin n) (s : Fin n → Bool),
      g k ((ObeliskV6.Analysis.Games.ParityFit.flipPerm k : (Fin n → Bool) → Fin n → Bool) s) = g k s)
  (hQ : ∀ (s : Fin n → Bool), Real.log (Q s) = ∑ k : Fin n, g k s) :
  ∑ s : Fin n → Bool, P s * Real.log (Q s) =
    ∑ s : Fin n → Bool, ObeliskV6.Analysis.Games.ParityFit.unif s * Real.log (Q s)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityFit.cross_eq

/--
info: 'ObeliskV6.Analysis.Games.ParityFit.ent_unif' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityFit.ent_unif

/--
info: ObeliskV6.Analysis.Games.ParityFit.ent_unif {n : ℕ} :
  ObeliskV6.Analysis.Information.Shannon.ent ObeliskV6.Analysis.Games.ParityFit.unif = -Real.log (1 / 2 ^ n)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityFit.ent_unif

/--
info: 'ObeliskV6.Analysis.Games.ParityFit.pythagoras' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityFit.pythagoras

/--
info: ObeliskV6.Analysis.Games.ParityFit.pythagoras {n : ℕ} (hn : 0 < n) {P Q : (Fin n → Bool) → ℝ}
  (hP0 : ∀ (s : Fin n → Bool), 0 ≤ P s)
  (hP :
    ∀ (k : Fin n) (s : Fin n → Bool),
      P s + P ((ObeliskV6.Analysis.Games.ParityFit.flipPerm k : (Fin n → Bool) → Fin n → Bool) s) = 2 * (1 / 2 ^ n))
  (hQ0 : ∀ (s : Fin n → Bool), 0 < Q s) (g : Fin n → (Fin n → Bool) → ℝ)
  (hg :
    ∀ (k : Fin n) (s : Fin n → Bool),
      g k ((ObeliskV6.Analysis.Games.ParityFit.flipPerm k : (Fin n → Bool) → Fin n → Bool) s) = g k s)
  (hQ : ∀ (s : Fin n → Bool), Real.log (Q s) = ∑ k : Fin n, g k s) :
  ObeliskV6.Analysis.Information.Shannon.relEnt P Q =
    ObeliskV6.Analysis.Information.Shannon.relEnt P ObeliskV6.Analysis.Games.ParityFit.unif +
      ObeliskV6.Analysis.Information.Shannon.relEnt ObeliskV6.Analysis.Games.ParityFit.unif Q
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityFit.pythagoras

/--
info: 'ObeliskV6.Analysis.Games.ParityFit.best_fit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityFit.best_fit

/--
info: ObeliskV6.Analysis.Games.ParityFit.best_fit {n : ℕ} (hn : 0 < n) {P Q : (Fin n → Bool) → ℝ}
  (hP0 : ∀ (s : Fin n → Bool), 0 ≤ P s)
  (hP :
    ∀ (k : Fin n) (s : Fin n → Bool),
      P s + P ((ObeliskV6.Analysis.Games.ParityFit.flipPerm k : (Fin n → Bool) → Fin n → Bool) s) = 2 * (1 / 2 ^ n))
  (hQ0 : ∀ (s : Fin n → Bool), 0 < Q s) (hQ1 : ∑ s : Fin n → Bool, Q s = 1) (g : Fin n → (Fin n → Bool) → ℝ)
  (hg :
    ∀ (k : Fin n) (s : Fin n → Bool),
      g k ((ObeliskV6.Analysis.Games.ParityFit.flipPerm k : (Fin n → Bool) → Fin n → Bool) s) = g k s)
  (hQ : ∀ (s : Fin n → Bool), Real.log (Q s) = ∑ k : Fin n, g k s) :
  ObeliskV6.Analysis.Information.Shannon.relEnt P ObeliskV6.Analysis.Games.ParityFit.unif ≤
    ObeliskV6.Analysis.Information.Shannon.relEnt P Q
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityFit.best_fit

/--
info: def ObeliskV6.Analysis.Games.ParityFit.binEnt : ℝ → ℝ :=
fun (a : ℝ) => a.negMulLog + (1 - a).negMulLog
-/
#guard_msgs in
#print ObeliskV6.Analysis.Games.ParityFit.binEnt

/--
info: 'ObeliskV6.Analysis.Games.ParityFit.negMulLog_div' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityFit.negMulLog_div

/--
info: ObeliskV6.Analysis.Games.ParityFit.negMulLog_div (a m : ℝ) (hm : 0 < m) :
  (a / m).negMulLog = a.negMulLog / m + a / m * Real.log m
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityFit.negMulLog_div

/--
info: 'ObeliskV6.Analysis.Games.ParityFit.ent_parity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityFit.ent_parity

/--
info: ObeliskV6.Analysis.Games.ParityFit.ent_parity {n : ℕ} (hn : 0 < n) (ρ : ℝ) :
  ObeliskV6.Analysis.Information.Shannon.ent (ObeliskV6.Analysis.Games.ParityFit.parity ρ) =
    ((↑n : ℝ) - 1) * Real.log 2 + ObeliskV6.Analysis.Games.ParityFit.binEnt ((1 + ρ) / 2)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityFit.ent_parity

/--
info: 'ObeliskV6.Analysis.Games.ParityFit.gap_parity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityFit.gap_parity

/--
info: ObeliskV6.Analysis.Games.ParityFit.gap_parity {n : ℕ} (hn : 0 < n) (ρ : ℝ) (h1 : -1 ≤ ρ) (h2 : ρ ≤ 1) :
  ObeliskV6.Analysis.Information.Shannon.relEnt (ObeliskV6.Analysis.Games.ParityFit.parity ρ)
      ObeliskV6.Analysis.Games.ParityFit.unif =
    Real.log 2 - ObeliskV6.Analysis.Games.ParityFit.binEnt ((1 + ρ) / 2)
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityFit.gap_parity

/--
info: 'ObeliskV6.Analysis.Games.ParityFit.gap_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ObeliskV6.Analysis.Games.ParityFit.gap_sharp

/--
info: ObeliskV6.Analysis.Games.ParityFit.gap_sharp {n : ℕ} (hn : 0 < n) :
  ObeliskV6.Analysis.Information.Shannon.relEnt (ObeliskV6.Analysis.Games.ParityFit.parity 1)
      ObeliskV6.Analysis.Games.ParityFit.unif =
    Real.log 2
-/
#guard_msgs in
#check ObeliskV6.Analysis.Games.ParityFit.gap_sharp
