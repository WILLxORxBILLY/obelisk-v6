import Obelisk.Readings.Dynamics.InterfaceComposition

/-! # Guard entries for `Obelisk.Readings.Dynamics.InterfaceComposition`. See `Guardrails.lean` for the rules. -/

set_option pp.funBinderTypes true
set_option pp.coercions.types true

/-! ## Obelisk.Readings.Dynamics.InterfaceComposition — `core/Obelisk/Readings/Dynamics/InterfaceComposition.lean` -/

/--
info: structure Obelisk.Readings.Dynamics.InterfaceComposition.MooreComp (S In Out : Type) : Type
number of parameters: 3
fields:
  Obelisk.Readings.Dynamics.InterfaceComposition.MooreComp.init : S
  Obelisk.Readings.Dynamics.InterfaceComposition.MooreComp.step : S → In → S
  Obelisk.Readings.Dynamics.InterfaceComposition.MooreComp.obs : S → Out
constructor:
  Obelisk.Readings.Dynamics.InterfaceComposition.MooreComp.mk {S In Out : Type} (init : S) (step : S → In → S)
    (obs : S → Out) : Obelisk.Readings.Dynamics.InterfaceComposition.MooreComp S In Out
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.InterfaceComposition.MooreComp

/--
info: structure Obelisk.Readings.Dynamics.InterfaceComposition.MooreSim {S S' In Out : Type}
  (C : Obelisk.Readings.Dynamics.InterfaceComposition.MooreComp S In Out)
  (C' : Obelisk.Readings.Dynamics.InterfaceComposition.MooreComp S' In Out) (h : S → S') : Prop
number of parameters: 7
fields:
  Obelisk.Readings.Dynamics.InterfaceComposition.MooreSim.init_eq : h C.init = C'.init
  Obelisk.Readings.Dynamics.InterfaceComposition.MooreSim.obs_eq : ∀ (s : S), C'.obs (h s) = C.obs s
  Obelisk.Readings.Dynamics.InterfaceComposition.MooreSim.step_eq : ∀ (s : S) (i : In), h (C.step s i) = C'.step (h s) i
constructor:
  Obelisk.Readings.Dynamics.InterfaceComposition.MooreSim.mk {S S' In Out : Type}
    {C : Obelisk.Readings.Dynamics.InterfaceComposition.MooreComp S In Out}
    {C' : Obelisk.Readings.Dynamics.InterfaceComposition.MooreComp S' In Out} {h : S → S'}
    (init_eq : h C.init = C'.init) (obs_eq : ∀ (s : S), C'.obs (h s) = C.obs s)
    (step_eq : ∀ (s : S) (i : In), h (C.step s i) = C'.step (h s) i) :
    Obelisk.Readings.Dynamics.InterfaceComposition.MooreSim C C' h
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.InterfaceComposition.MooreSim

/--
info: def Obelisk.Readings.Dynamics.InterfaceComposition.runNetwork : {ι Ext Out : Type} →
  {S : ι → Type} →
    ((k : ι) → Obelisk.Readings.Dynamics.InterfaceComposition.MooreComp (S k) (Ext × (ι → Out)) Out) →
      ((k : ι) → S k) → List Ext → (k : ι) → S k :=
fun {ι Ext Out : Type} {S : ι → Type}
    (C : (k : ι) → Obelisk.Readings.Dynamics.InterfaceComposition.MooreComp (S k) (Ext × (ι → Out)) Out)
    (s : (k : ι) → S k) (x : List Ext) =>
  List.brecOn (motive := fun (x : List Ext) => ((k : ι) → S k) → (k : ι) → S k) x
    (Obelisk.Readings.Dynamics.InterfaceComposition.runNetwork._f C) s
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.InterfaceComposition.runNetwork

/--
info: 'Obelisk.Readings.Dynamics.InterfaceComposition.moore_network_quotient_sound' depends on axioms: [Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.InterfaceComposition.moore_network_quotient_sound

/--
info: Obelisk.Readings.Dynamics.InterfaceComposition.moore_network_quotient_sound {ι Ext Out : Type} {S S' : ι → Type}
  (C : (k : ι) → Obelisk.Readings.Dynamics.InterfaceComposition.MooreComp (S k) (Ext × (ι → Out)) Out)
  (C' : (k : ι) → Obelisk.Readings.Dynamics.InterfaceComposition.MooreComp (S' k) (Ext × (ι → Out)) Out)
  (h : (k : ι) → S k → S' k)
  (hsim : ∀ (k : ι), Obelisk.Readings.Dynamics.InterfaceComposition.MooreSim (C k) (C' k) (h k)) (es : List Ext) :
  (∀ (k : ι),
      h k (Obelisk.Readings.Dynamics.InterfaceComposition.runNetwork C (fun (j : ι) => (C j).init) es k) =
        Obelisk.Readings.Dynamics.InterfaceComposition.runNetwork C' (fun (j : ι) => (C' j).init) es k) ∧
    ∀ (k : ι),
      (C' k).obs (Obelisk.Readings.Dynamics.InterfaceComposition.runNetwork C' (fun (j : ι) => (C' j).init) es k) =
        (C k).obs (Obelisk.Readings.Dynamics.InterfaceComposition.runNetwork C (fun (j : ι) => (C j).init) es k)
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.InterfaceComposition.moore_network_quotient_sound

/--
info: 'Obelisk.Readings.Dynamics.InterfaceComposition.extension_valid_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.InterfaceComposition.extension_valid_iff

/--
info: Obelisk.Readings.Dynamics.InterfaceComposition.extension_valid_iff (N : Nat) (q act' obs' : Nat → Nat)
  (hact : ∀ (j : Nat), j < N → act' j < N) :
  (∀ (i j : Nat), i < N → j < N → q i = q j → obs' i = obs' j ∧ q (act' i) = q (act' j)) ↔
    (∀ (i j : Nat), i < N → j < N → q i = q j → obs' i = obs' j) ∧
      Obelisk.Readings.Dynamics.Lumpable N q (Obelisk.Readings.Dynamics.Observed.detT N act')
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.InterfaceComposition.extension_valid_iff

/--
info: def Obelisk.Readings.Dynamics.InterfaceComposition.runTwoPorts : {S : Type} → (S → S) → (S → S) → List Bool → S → S :=
fun {S : Type} (actA actB : S → S) (x : List Bool) (x_1 : S) =>
  List.brecOn (motive := fun (x : List Bool) => S → S) x
    (Obelisk.Readings.Dynamics.InterfaceComposition.runTwoPorts._f actA actB) x_1
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.InterfaceComposition.runTwoPorts

/--
info: 'Obelisk.Readings.Dynamics.InterfaceComposition.commuting_steps_swap' does not depend on any axioms
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.InterfaceComposition.commuting_steps_swap

/--
info: Obelisk.Readings.Dynamics.InterfaceComposition.commuting_steps_swap {S : Type} (actA actB : S → S)
  (hcomm : ∀ (s : S), actA (actB s) = actB (actA s)) (k : Nat) (s : S) :
  actA (Nat.repeat actB k s) = Nat.repeat actB k (actA s)
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.InterfaceComposition.commuting_steps_swap

/--
info: 'Obelisk.Readings.Dynamics.InterfaceComposition.commuting_ports_orbit_bound' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.InterfaceComposition.commuting_ports_orbit_bound

/--
info: Obelisk.Readings.Dynamics.InterfaceComposition.commuting_ports_orbit_bound {S : Type} (actA actB : S → S)
  (hcomm : ∀ (s : S), actA (actB s) = actB (actA s)) (w : List Bool) (s : S) :
  ∃ (ka : Nat),
    ∃ (kb : Nat),
      Obelisk.Readings.Dynamics.InterfaceComposition.runTwoPorts actA actB w s =
        Nat.repeat actB kb (Nat.repeat actA ka s)
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.InterfaceComposition.commuting_ports_orbit_bound

/--
info: def Obelisk.Readings.Dynamics.InterfaceComposition.h3Encode : Nat → Nat → Nat → Fin 27 :=
fun (x y z : Nat) => ⟨9 * (x % 3) + 3 * (y % 3) + z % 3, ⋯⟩
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.InterfaceComposition.h3Encode

/--
info: def Obelisk.Readings.Dynamics.InterfaceComposition.h3Mul : Fin 27 → Fin 27 → Fin 27 :=
fun (a b : Fin 27) =>
  have ax := (↑a : Nat) / 9;
  have ay := (↑a : Nat) / 3 % 3;
  have az := (↑a : Nat) % 3;
  have bx := (↑b : Nat) / 9;
  have by_ := (↑b : Nat) / 3 % 3;
  have bz := (↑b : Nat) % 3;
  Obelisk.Readings.Dynamics.InterfaceComposition.h3Encode (ax + bx) (ay + by_) (az + bz + ax * by_)
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.InterfaceComposition.h3Mul

/--
info: def Obelisk.Readings.Dynamics.InterfaceComposition.h3GenA : Fin 27 :=
Obelisk.Readings.Dynamics.InterfaceComposition.h3Encode 1 0 0
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.InterfaceComposition.h3GenA

/--
info: def Obelisk.Readings.Dynamics.InterfaceComposition.h3GenB : Fin 27 :=
Obelisk.Readings.Dynamics.InterfaceComposition.h3Encode 0 1 0
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.InterfaceComposition.h3GenB

/--
info: def Obelisk.Readings.Dynamics.InterfaceComposition.h3ActA : Fin 27 → Fin 27 :=
fun (s : Fin 27) =>
  Obelisk.Readings.Dynamics.InterfaceComposition.h3Mul s Obelisk.Readings.Dynamics.InterfaceComposition.h3GenA
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.InterfaceComposition.h3ActA

/--
info: def Obelisk.Readings.Dynamics.InterfaceComposition.h3ActB : Fin 27 → Fin 27 :=
fun (s : Fin 27) =>
  Obelisk.Readings.Dynamics.InterfaceComposition.h3Mul s Obelisk.Readings.Dynamics.InterfaceComposition.h3GenB
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.InterfaceComposition.h3ActB

/--
info: def Obelisk.Readings.Dynamics.InterfaceComposition.h3SingleOrbitSize : Fin 27 → Nat :=
fun (g : Fin 27) =>
  have g2 := Obelisk.Readings.Dynamics.InterfaceComposition.h3Mul g g;
  have g3 := Obelisk.Readings.Dynamics.InterfaceComposition.h3Mul g2 g;
  [⟨0, Obelisk.Readings.Dynamics.InterfaceComposition.h3SingleOrbitSize._proof_1⟩, g, g2, g3].eraseDups.length
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.InterfaceComposition.h3SingleOrbitSize

/--
info: def Obelisk.Readings.Dynamics.InterfaceComposition.h3JointReach : List (Fin 27) :=
have step := fun (xs : List (Fin 27)) =>
  (xs ++ List.map Obelisk.Readings.Dynamics.InterfaceComposition.h3ActA xs ++
      List.map Obelisk.Readings.Dynamics.InterfaceComposition.h3ActB xs).eraseDups;
Nat.repeat step 8 [⟨0, Obelisk.Readings.Dynamics.InterfaceComposition.h3SingleOrbitSize._proof_1⟩]
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.InterfaceComposition.h3JointReach

/--
info: 'Obelisk.Readings.Dynamics.InterfaceComposition.heisenberg_mod3_holonomy_sharp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.InterfaceComposition.heisenberg_mod3_holonomy_sharp

/--
info: Obelisk.Readings.Dynamics.InterfaceComposition.heisenberg_mod3_holonomy_sharp :
  ((List.finRange 27).all fun (a : Fin 27) =>
        (List.finRange 27).all fun (b : Fin 27) =>
          (List.finRange 27).all fun (c : Fin 27) =>
            Obelisk.Readings.Dynamics.InterfaceComposition.h3Mul
                (Obelisk.Readings.Dynamics.InterfaceComposition.h3Mul a b) c ==
              Obelisk.Readings.Dynamics.InterfaceComposition.h3Mul a
                (Obelisk.Readings.Dynamics.InterfaceComposition.h3Mul b c)) =
      true ∧
    ((List.finRange 27).all fun (g : Fin 27) =>
          Obelisk.Readings.Dynamics.InterfaceComposition.h3Mul
              (Obelisk.Readings.Dynamics.InterfaceComposition.h3Mul g g) g ==
            ⟨0, ⋯⟩) =
        true ∧
      Obelisk.Readings.Dynamics.InterfaceComposition.h3SingleOrbitSize
            Obelisk.Readings.Dynamics.InterfaceComposition.h3GenA =
          3 ∧
        Obelisk.Readings.Dynamics.InterfaceComposition.h3SingleOrbitSize
              Obelisk.Readings.Dynamics.InterfaceComposition.h3GenB =
            3 ∧
          ((List.finRange 27).all fun (g : Fin 27) =>
                decide (Obelisk.Readings.Dynamics.InterfaceComposition.h3SingleOrbitSize g ≤ 3)) =
              true ∧
            ((List.finRange 27).all fun (s : Fin 27) =>
                  Obelisk.Readings.Dynamics.InterfaceComposition.h3JointReach.contains s) =
                true ∧
              Obelisk.Readings.Dynamics.InterfaceComposition.h3JointReach.length = 27
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.InterfaceComposition.heisenberg_mod3_holonomy_sharp

/--
info: 'Obelisk.Readings.Dynamics.InterfaceComposition.deterministic_stochastic_lower_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.InterfaceComposition.deterministic_stochastic_lower_bound

/--
info: Obelisk.Readings.Dynamics.InterfaceComposition.deterministic_stochastic_lower_bound (n K : Nat)
  (supportWitness : Nat → Nat) (hsupp_lt : ∀ (i : Nat), i < n → supportWitness i < K) (inSupport : Nat → Nat → Prop)
  (hwit : ∀ (i : Nat), i < n → inSupport i (supportWitness i))
  (hsep :
    ∀ (i j : Nat),
      i < j →
        j < n →
          ∃ (q : Nat → Rat),
            ((∀ (k : Nat), k < K → inSupport i k → q k = 1) ∧ ∀ (k : Nat), k < K → inSupport j k → q k = 0) ∨
              (∀ (k : Nat), k < K → inSupport i k → q k = 0) ∧ ∀ (k : Nat), k < K → inSupport j k → q k = 1) :
  n ≤ K
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.InterfaceComposition.deterministic_stochastic_lower_bound

/--
info: def Obelisk.Readings.Dynamics.InterfaceComposition.approvalStep : Nat → Nat → Nat :=
fun (act s : Nat) =>
  have t := s % 6 / 3;
  have a := s % 6 % 3;
  match act % 4 with
  | 0 => 0 * 3 + a
  | 1 => 1 * 3 + a
  | 2 => t * 3 + (t + 1)
  | x => t * 3 + 0
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.InterfaceComposition.approvalStep

/--
info: def Obelisk.Readings.Dynamics.InterfaceComposition.approvalObs : Nat → Int :=
fun (s : Nat) =>
  have t := s % 6 / 3;
  have a := s % 6 % 3;
  if (a == t + 1) = true then 1 else 0
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.InterfaceComposition.approvalObs

/--
info: def Obelisk.Readings.Dynamics.InterfaceComposition.approvalRun : Nat → List Nat → Nat :=
fun (s : Nat) (x : List Nat) =>
  List.brecOn (motive := fun (x : List Nat) => Nat → Nat) x
    Obelisk.Readings.Dynamics.InterfaceComposition.approvalRun._f s
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.InterfaceComposition.approvalRun

/--
info: def Obelisk.Readings.Dynamics.InterfaceComposition.approvalTestsFull : List (List Nat) :=
[[], [0], [1], [2, 0], [2, 1], [3]]
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.InterfaceComposition.approvalTestsFull

/--
info: def Obelisk.Readings.Dynamics.InterfaceComposition.approvalHankelFull : Nat → Nat → Int :=
fun (s j : Nat) =>
  Obelisk.Readings.Dynamics.InterfaceComposition.approvalObs
    (Obelisk.Readings.Dynamics.InterfaceComposition.approvalRun s
      (Obelisk.Readings.Dynamics.InterfaceComposition.approvalTestsFull.getD j []))
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.InterfaceComposition.approvalHankelFull

/--
info: def Obelisk.Readings.Dynamics.InterfaceComposition.approvalKernelCoeff : Nat → Int :=
fun (x : Nat) =>
  match x with
  | 0 => -2
  | 1 => 1
  | 2 => 1
  | 3 => 2
  | 4 => -1
  | 5 => -1
  | x => 0
-/
#guard_msgs in
#print Obelisk.Readings.Dynamics.InterfaceComposition.approvalKernelCoeff

/--
info: 'Obelisk.Readings.Dynamics.InterfaceComposition.approval_six_states_rank_five' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Obelisk.Readings.Dynamics.InterfaceComposition.approval_six_states_rank_five

/--
info: Obelisk.Readings.Dynamics.InterfaceComposition.approval_six_states_rank_five :
  ((List.range 6).all fun (s₁ : Nat) =>
        (List.range 6).all fun (s₂ : Nat) =>
          s₁ == s₂ ||
            (List.range 6).any fun (j : Nat) =>
              Obelisk.Readings.Dynamics.InterfaceComposition.approvalHankelFull s₁ j !=
                Obelisk.Readings.Dynamics.InterfaceComposition.approvalHankelFull s₂ j) =
      true ∧
    ((List.range 6).all fun (target : Nat) =>
          [[], [2], [1, 2, 0], [1], [2, 1], [1, 2]].any fun (w : List Nat) =>
            Obelisk.Readings.Dynamics.InterfaceComposition.approvalRun 0 w == target) =
        true ∧
      Obelisk.Readings.Dynamics.InterfaceComposition.approvalKernelCoeff 0 ≠ 0 ∧
        ∀ (w : List Nat),
          (List.map
                (fun (s : Nat) =>
                  Obelisk.Readings.Dynamics.InterfaceComposition.approvalKernelCoeff s *
                    Obelisk.Readings.Dynamics.InterfaceComposition.approvalObs
                      (Obelisk.Readings.Dynamics.InterfaceComposition.approvalRun s w))
                (List.range 6)).sum =
            0
-/
#guard_msgs in
#check Obelisk.Readings.Dynamics.InterfaceComposition.approval_six_states_rank_five
