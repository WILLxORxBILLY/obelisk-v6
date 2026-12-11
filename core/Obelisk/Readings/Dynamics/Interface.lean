/-!
# Reading: what a component must remember for an interface, and why that survives composition

Lean core only. No arithmetic beyond `Nat`; the states, actions and observations are arbitrary
types. The added structure is the *interface*: a component is a Moore machine whose actions may be
refused, and what a neighbour may see of it is its output together with which actions it currently
allows (`Component.view`). Permission is part of what is seen.

**The interchange relation.** `Component.Equiv s t`: every action word leads `s` and `t` to states
with the same view. It is the coarsest relation that is constant on the view and closed under every
action (`equiv_view`, `equiv_next`, `equiv_coarsest`), and its quotient is a component
(`quotient`, `quotient_represents`) — the least a component must remember for its interface.

**Proved.**
* `represents_equiv`: any faithful replacement (`Represents`: a map that keeps the view and commutes
  with every action) merges only interchangeable states.
* `compose_valid`: **a replacement is valid in every environment that uses only the interface.**
  An environment with any state and any external input reads the component's view, updates itself
  and may send one action; the observation of the whole reads the component only through its view.
  Replacing the component by a faithful one gives the same observation after every input sequence.
* `network_valid`: **local replacements compose on any network with a delay on every cycle.**
  Components indexed by any type, each receiving at every step an action computed from the external
  input and the views of all components before the step (Moore reads, so every cycle carries a
  delay). Replacing every component by a faithful one at once, each found on its own, gives the
  same views at every step. The product of the components is never formed.
* `bits_mul`, `bits_prod`: the replaced network needs at most the sum of the local bit counts.
* `instant_loop_unsound`: without the delay the conclusion fails: two instantaneous wires
  `y := x`, `x := y`, each replaced under the assumption "my input is always `false`" by the
  constant `false`, admit only `false`, while the original loop also admits `true`.
* `extension_iff`: **the exact break criterion.** For a map `h` onto a candidate state set, a
  faithful component on the candidate states exists iff every two states with the same image have
  the same view and the same image after every action. Applied to the old quotient and an extended
  interface (new actions, new observations), this decides on the component alone whether the old
  memory still suffices.
* `shortest_replay`: when two states are not interchangeable there is a separating word of least
  length; `stable`: if agreeing on words of length `≤ k` already forces agreement on length
  `≤ k + 1`, it forces interchangeability. So partition refinement stops at the first level that
  does not split a class, and a shortest replay is shorter than the number of classes.

**Prior work.** The relation is Myhill–Nerode's (Myhill 1957, Nerode 1958; Moore 1956 for machines
with output), computed by Hopcroft's algorithm (1971). That a faithful quotient is valid in every
context is the congruence property of bisimulation (Park 1981; Milner, *Communication and
Concurrency*, 1989), and reducing components before composing them is compositional minimisation
(Graf and Steffen, CAV 1990; Krimm and Mounier, TACAS 1997, with interface constraints). That
circular reasoning needs a delay on every cycle is the soundness condition of assume–guarantee
reasoning (Misra and Chandy 1981; Abadi and Lamport 1995; McMillan 1999; Alur and Henzinger 1999).
Everything in this module is classical; it states these results for a component with refusable
actions, with permission observed, and proves them in Lean core. The new part of this line is the
per-port accounting (`ObeliskV6.Analysis.Memory.PortHolonomy`).
-/

namespace Obelisk.Readings.Dynamics.Interface

/-- A component: a Moore machine whose actions may be refused. -/
structure Component (S A O : Type) where
  allowed : S → A → Bool
  upd : S → A → S
  out : S → O

namespace Component

variable {S S' A O : Type}

/-- One action: applied if allowed; a refused action changes nothing. -/
def next (C : Component S A O) (s : S) (a : A) : S := if C.allowed s a then C.upd s a else s

/-- What the interface sees: the output and which actions are allowed. -/
def view (C : Component S A O) (s : S) : O × (A → Bool) := (C.out s, C.allowed s)

/-- A word of actions. -/
def run (C : Component S A O) : S → List A → S
  | s, [] => s
  | s, a :: w => C.run (C.next s a) w

/-- **Interchangeable for the interface:** every word leads to the same view. -/
def Equiv (C : Component S A O) (s t : S) : Prop :=
  ∀ w : List A, C.view (C.run s w) = C.view (C.run t w)

/-- A faithful replacement: `h` keeps the output and the permissions and commutes with actions. -/
structure Represents (C : Component S A O) (C' : Component S' A O) (h : S → S') : Prop where
  out : ∀ s, C'.out (h s) = C.out s
  allowed : ∀ s, C'.allowed (h s) = C.allowed s
  step : ∀ s a, h (C.next s a) = C'.next (h s) a

theorem Represents.view {C : Component S A O} {C' : Component S' A O} {h : S → S'}
    (hr : Represents C C' h) (s : S) : C'.view (h s) = C.view s := by
  simp only [Component.view, hr.out, hr.allowed]

theorem Represents.run {C : Component S A O} {C' : Component S' A O} {h : S → S'}
    (hr : Represents C C' h) (s : S) (w : List A) : h (C.run s w) = C'.run (h s) w := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih => simp only [Component.run]; rw [ih, hr.step]

/-- **A faithful replacement merges only interchangeable states.** -/
theorem represents_equiv {C : Component S A O} {C' : Component S' A O} {h : S → S'}
    (hr : Represents C C' h) (s t : S) (hst : h s = h t) : C.Equiv s t := by
  intro w
  rw [← hr.view, ← hr.view, hr.run, hr.run, hst]

theorem equiv_view {C : Component S A O} {s t : S} (h : C.Equiv s t) : C.view s = C.view t :=
  h []

theorem equiv_next {C : Component S A O} {s t : S} (h : C.Equiv s t) (a : A) :
    C.Equiv (C.next s a) (C.next t a) := fun w => h (a :: w)

theorem equiv_refl (C : Component S A O) (s : S) : C.Equiv s s := fun _ => rfl

theorem equiv_symm {C : Component S A O} {s t : S} (h : C.Equiv s t) : C.Equiv t s :=
  fun w => (h w).symm

theorem equiv_trans {C : Component S A O} {s t u : S} (h₁ : C.Equiv s t) (h₂ : C.Equiv t u) :
    C.Equiv s u := fun w => (h₁ w).trans (h₂ w)

/-- **The coarsest such relation:** any relation constant on the view and closed under every
action lies inside `Equiv`. -/
theorem equiv_coarsest (C : Component S A O) (R : S → S → Prop)
    (hv : ∀ s t, R s t → C.view s = C.view t)
    (hn : ∀ s t a, R s t → R (C.next s a) (C.next t a)) (s t : S) (h : R s t) : C.Equiv s t := by
  intro w
  induction w generalizing s t with
  | nil => exact hv s t h
  | cons a w ih => exact ih _ _ (hn s t a h)

theorem allowed_eq {C : Component S A O} {s t : S} (h : C.Equiv s t) :
    C.allowed s = C.allowed t := congrArg Prod.snd (equiv_view h)

theorem out_eq {C : Component S A O} {s t : S} (h : C.Equiv s t) : C.out s = C.out t :=
  congrArg Prod.fst (equiv_view h)

/-- The states up to interchange. -/
def Q (C : Component S A O) : Type := Quot C.Equiv

/-- **The quotient component:** the least the component must remember. -/
def quotient (C : Component S A O) : Component C.Q A O where
  allowed q a := Quot.lift (fun s => C.allowed s a) (fun _ _ h => by rw [allowed_eq h]) q
  upd q a := Quot.lift (fun s => Quot.mk C.Equiv (C.next s a))
    (fun _ _ h => Quot.sound (equiv_next h a)) q
  out q := Quot.lift C.out (fun _ _ h => out_eq h) q

theorem quotient_represents (C : Component S A O) :
    Represents C C.quotient (Quot.mk C.Equiv) where
  out _ := rfl
  allowed _ := rfl
  step s a := by
    show Quot.mk C.Equiv (C.next s a) =
      (if C.allowed s a then Quot.mk C.Equiv (C.next s a) else Quot.mk C.Equiv s)
    cases hs : C.allowed s a
    · simp only [Component.next, hs]; rfl
    · rfl

end Component

open Component

/-! ## Composition -/

/-- An environment that uses only the interface: state `E`, external input `U`; it reads the
component's view, updates itself and may send one action. Its observation reads the component only
through the view. -/
structure Env (E U A O G : Type) where
  step : E → U → O × (A → Bool) → E × Option A
  obs : E → O × (A → Bool) → G

variable {S S' E U A O G : Type}

/-- Apply an optional action. -/
def Component.apply (C : Component S A O) (s : S) : Option A → S
  | none => s
  | some a => C.next s a

/-- One step of the component in its environment. -/
def sysStep (C : Component S A O) (env : Env E U A O G) (x : S × E) (u : U) : S × E :=
  (C.apply x.1 (env.step x.2 u (C.view x.1)).2, (env.step x.2 u (C.view x.1)).1)

def sysRun (C : Component S A O) (env : Env E U A O G) : S × E → List U → S × E
  | x, [] => x
  | x, u :: us => sysRun C env (sysStep C env x u) us

def sysObs (C : Component S A O) (env : Env E U A O G) (x : S × E) : G := env.obs x.2 (C.view x.1)

theorem run_map {C : Component S A O} {C' : Component S' A O} {h : S → S'}
    (hr : Represents C C' h) (env : Env E U A O G) (us : List U) (s : S) (e : E) :
    sysRun C' env (h s, e) us =
      (h (sysRun C env (s, e) us).1, (sysRun C env (s, e) us).2) := by
  induction us generalizing s e with
  | nil => rfl
  | cons u us ih =>
    simp only [sysRun, sysStep]
    rw [hr.view]
    cases ho : (env.step e u (C.view s)).2 with
    | none => exact ih _ _
    | some a => simp only [Component.apply]; rw [← hr.step]; exact ih _ _

/-- **Theorem 1: a faithful replacement is valid in every environment that uses only the
interface.** After every sequence of external inputs the observation of the whole is the same. -/
theorem compose_valid {C : Component S A O} {C' : Component S' A O} {h : S → S'}
    (hr : Represents C C' h) (env : Env E U A O G) (us : List U) (s : S) (e : E) :
    sysObs C' env (sysRun C' env (h s, e) us) = sysObs C env (sysRun C env (s, e) us) := by
  rw [run_map hr env us s e]
  simp only [sysObs]; rw [hr.view]

/-- In particular the least memory, the quotient, is valid in every such environment. -/
theorem quotient_valid (C : Component S A O) (env : Env E U A O G) (us : List U) (s : S) (e : E) :
    sysObs C.quotient env (sysRun C.quotient env (Quot.mk C.Equiv s, e) us) =
      sysObs C env (sysRun C env (s, e) us) :=
  compose_valid (quotient_represents C) env us s e

/-! ## Networks with a delay on every cycle -/

section Network

variable {ι : Type} {St St' Act Out : ι → Type}

/-- A network: component `i` receives, at each step, an action computed from the external input
and the views of all components before the step. -/
structure Network (ι U : Type) (St Act Out : ι → Type) where
  comp : ∀ i, Component (St i) (Act i) (Out i)
  feed : ∀ i, U → (∀ j, Out j × (Act j → Bool)) → Option (Act i)

def netStep {U : Type} (N : Network ι U St Act Out) (x : ∀ i, St i) (u : U) : ∀ i, St i :=
  fun i => (N.comp i).apply (x i) (N.feed i u (fun j => (N.comp j).view (x j)))

def netRun {U : Type} (N : Network ι U St Act Out) : (∀ i, St i) → List U → ∀ i, St i
  | x, [] => x
  | x, u :: us => netRun N (netStep N x u) us

/-- **Theorem 1 for networks.** Replace every component by a faithful one, each found on its own;
with Moore reads (a delay on every cycle) the replaced network's states are the images of the
original's at every step, so every view, and every observation built from views, agrees. -/
theorem network_valid {U : Type} (N : Network ι U St Act Out) (N' : Network ι U St' Act Out)
    (h : ∀ i, St i → St' i) (hr : ∀ i, Represents (N.comp i) (N'.comp i) (h i))
    (hf : N'.feed = N.feed) (us : List U) (x : ∀ i, St i) :
    netRun N' (fun i => h i (x i)) us = fun i => h i (netRun N x us i) := by
  induction us generalizing x with
  | nil => rfl
  | cons u us ih =>
    simp only [netRun]
    rw [← ih]
    congr 1
    funext i
    simp only [netStep, hf]
    have hv : (fun j => (N'.comp j).view (h j (x j))) = (fun j => (N.comp j).view (x j)) :=
      funext fun j => (hr j).view (x j)
    rw [hv]
    cases N.feed i u (fun j => (N.comp j).view (x j)) with
    | none => rfl
    | some a => simp only [Component.apply]; rw [(hr i).step]

theorem network_views {U : Type} (N : Network ι U St Act Out) (N' : Network ι U St' Act Out)
    (h : ∀ i, St i → St' i) (hr : ∀ i, Represents (N.comp i) (N'.comp i) (h i))
    (hf : N'.feed = N.feed) (us : List U) (x : ∀ i, St i) (i : ι) :
    (N'.comp i).view (netRun N' (fun i => h i (x i)) us i) = (N.comp i).view (netRun N x us i) := by
  rw [network_valid N N' h hr hf us x]; exact (hr i).view _

end Network

/-- **Bits add:** two memories of at most `2^b₁` and `2^b₂` states together have at most
`2^(b₁ + b₂)`. -/
theorem bits_mul (n₁ n₂ b₁ b₂ : Nat) (h₁ : n₁ ≤ 2 ^ b₁) (h₂ : n₂ ≤ 2 ^ b₂) :
    n₁ * n₂ ≤ 2 ^ (b₁ + b₂) := by
  rw [Nat.pow_add]; exact Nat.mul_le_mul h₁ h₂

/-- The same for any number of components. -/
theorem bits_prod (l : List (Nat × Nat)) (h : ∀ p ∈ l, p.1 ≤ 2 ^ p.2) :
    (l.map Prod.fst).foldr (· * ·) 1 ≤ 2 ^ (l.map Prod.snd).foldr (· + ·) 0 := by
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.map, List.foldr]
    exact bits_mul _ _ _ _ (h p (List.mem_cons_self ..))
      (ih fun q hq => h q (List.mem_cons_of_mem _ hq))

/-- **Without a delay the conclusion fails.** The instantaneous loop `y := x`, `x := y` admits
both constant values; the two wires, each replaced under "my input is always `false`" by the
constant `false`, admit only `false`. -/
def loopConsistent (x y : Bool) : Prop := y = x ∧ x = y

def reducedConsistent (x y : Bool) : Prop := y = false ∧ x = false

theorem instant_loop_unsound :
    loopConsistent true true ∧ ¬ reducedConsistent true true ∧ reducedConsistent false false :=
  ⟨⟨rfl, rfl⟩, fun h => Bool.noConfusion h.1, ⟨rfl, rfl⟩⟩

/-! ## The break criterion and the shortest replay -/

/-- **Theorem 2.** For a map `h` onto a candidate state set, a faithful component on the candidate
states exists iff states with the same image have the same view and the same image after every
action. -/
theorem extension_iff (C : Component S A O) (h : S → S') (hs : ∀ q, ∃ s, h s = q) :
    (∃ C' : Component S' A O, Represents C C' h) ↔
      ∀ s t, h s = h t → C.view s = C.view t ∧ ∀ a, h (C.next s a) = h (C.next t a) := by
  constructor
  · rintro ⟨C', hr⟩ s t hst
    refine ⟨by rw [← hr.view, ← hr.view, hst], fun a => by rw [hr.step, hr.step, hst]⟩
  · intro hk
    let pick : S' → S := fun q => Classical.choose (hs q)
    have hpick : ∀ q, h (pick q) = q := fun q => Classical.choose_spec (hs q)
    refine ⟨⟨fun q => C.allowed (pick q), fun q a => h (C.next (pick q) a),
      fun q => C.out (pick q)⟩, ?_⟩
    have hk' : ∀ s, h (pick (h s)) = h s := fun s => hpick _
    refine ⟨fun s => congrArg Prod.fst (hk _ _ (hk' s)).1,
      fun s => congrArg Prod.snd (hk _ _ (hk' s)).1, fun s a => ?_⟩
    have hal : C.allowed (pick (h s)) = C.allowed s := congrArg Prod.snd (hk _ _ (hk' s)).1
    simp only [Component.next]
    rw [hal]
    cases hsa : C.allowed s a
    · rfl
    · simp only [ite_true]
      have := (hk _ _ (hk' s)).2 a
      simp only [Component.next, hal, hsa, ite_true] at this
      exact this.symm

/-- Agreement on all words of length at most `k`. -/
def Component.EqUpTo (C : Component S A O) (k : Nat) (s t : S) : Prop :=
  ∀ w : List A, w.length ≤ k → C.view (C.run s w) = C.view (C.run t w)

/-- **Refinement stops at the first level that does not split.** -/
theorem stable (C : Component S A O) (k : Nat)
    (hk : ∀ s t, C.EqUpTo k s t → C.EqUpTo (k + 1) s t) (s t : S) (h : C.EqUpTo k s t) :
    C.Equiv s t := by
  have key : ∀ m s t, C.EqUpTo k s t → C.EqUpTo (k + m) s t := by
    intro m
    induction m with
    | zero => intro s t h; simpa using h
    | succ m ih =>
      intro s t h w hw
      cases w with
      | nil => exact h [] (Nat.zero_le _)
      | cons a w =>
        have h1 := hk s t h
        have hn : C.EqUpTo k (C.next s a) (C.next t a) := fun w' hw' =>
          h1 (a :: w') (by simp only [List.length_cons]; omega)
        exact ih _ _ hn w (by simp only [List.length_cons] at hw; omega)
  intro w
  exact key w.length s t h w (by omega)

/-- **The shortest replay.** Two states that are not interchangeable are separated by a word of
least length. -/
theorem shortest_replay (C : Component S A O) (s t : S) (h : ¬ C.Equiv s t) :
    ∃ w : List A, C.view (C.run s w) ≠ C.view (C.run t w) ∧
      ∀ w' : List A, w'.length < w.length → C.view (C.run s w') = C.view (C.run t w') := by
  have hex : ∃ w : List A, C.view (C.run s w) ≠ C.view (C.run t w) :=
    Classical.byContradiction fun hne => h fun w =>
      Classical.byContradiction fun hw => hne ⟨w, hw⟩
  obtain ⟨w₀, hw₀⟩ := hex
  have main : ∀ n, ∀ w : List A, w.length = n → C.view (C.run s w) ≠ C.view (C.run t w) →
      ∃ w : List A, C.view (C.run s w) ≠ C.view (C.run t w) ∧
        ∀ w' : List A, w'.length < w.length → C.view (C.run s w') = C.view (C.run t w') := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro w hn hw
      by_cases hshort : ∃ w' : List A, w'.length < w.length ∧
          C.view (C.run s w') ≠ C.view (C.run t w')
      · obtain ⟨w', hl, hw'⟩ := hshort
        exact ih w'.length (by omega) w' rfl hw'
      · refine ⟨w, hw, fun w' hl => Classical.byContradiction fun hne => hshort ⟨w', hl, hne⟩⟩
  exact main w₀.length w₀ rfl hw₀

end Obelisk.Readings.Dynamics.Interface
