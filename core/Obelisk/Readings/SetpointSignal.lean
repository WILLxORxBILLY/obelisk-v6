import Obelisk.Pairs

/-! **Carried into v6** from obelisk-v5 `Obelisk/Bridges/SetpointSignal.lean` (main `cfbdb4f`). Proofs unchanged; only imports changed, and names that v6 had already defined are taken from v6. Adds a signal law: ticks at the two setpoint ports. -/

/-! A hidden exterior difference remains hidden by an endpoint-only port.
These statements concern port and interior observations. The exterior itself can differ.
The explicit tick may be a generator recurrence or a split evolution. The separate
midpoint lemma states the solvability required for an implicit Cayley step. -/
namespace Obelisk

open Lean.Grind

/-- One block update: exterior law plus feedback, interior law driven by the port. -/
def coupledTick {E I P : Type} (port : E → P) (add : E → E → E) (ext : E → E)
    (back : I → E) (inside : I → P → I) (s : E × I) : E × I :=
  (add (ext s.1) (back s.2), inside s.2 (port s.1))

/-- Any number of coupled updates with the same law. -/
def coupledTicks {S : Type} (step : S → S) : Nat → S → S
  | 0, s => s
  | n + 1, s => step (coupledTicks step n s)

/-- Equality on the image of the port is sufficient. For a linear exterior law,
respecting equal port values is precisely invariance of its kernel. For a linear
port, adding common feedback preserves equality. The return map may in particular
be the adjoint. The interior law and the final port instrument are arbitrary. -/
theorem setpoint_signal_factors {E I P R : Type} (port : E → P)
    (add : E → E → E) (ext : E → E) (back : I → E) (inside : I → P → I)
    (ext_respects : ∀ x y, port x = port y → port (ext x) = port (ext y))
    (add_respects : ∀ x y z, port x = port y → port (add x z) = port (add y z))
    (x y : E) (u : I) (equal_port : port x = port y) (n : Nat) (read : P → I → R) :
    let tick := coupledTick port add ext back inside
    let a := coupledTicks tick n (x, u)
    let b := coupledTicks tick n (y, u)
    read (port a.1) a.2 = read (port b.1) b.2 := by
  let tick := coupledTick port add ext back inside
  have h (k : Nat) :
      let a := coupledTicks tick k (x, u)
      let b := coupledTicks tick k (y, u)
      port a.1 = port b.1 ∧ a.2 = b.2 := by
    induction k with
    | zero => exact ⟨equal_port, rfl⟩
    | succ k ih =>
      obtain ⟨hp, hi⟩ := ih
      constructor
      · exact (add_respects _ _ _ (ext_respects _ _ hp)).trans
          (congrArg (fun v => port (add (ext (coupledTicks tick k (y, u)).1) (back v))) hi)
      · change inside _ _ = inside _ _
        exact congr (congrArg inside hi) hp
  exact congr (congrArg read (h n).1) (h n).2

/-- Once the whole exterior has been set to the same value and only the
interior is retained, every common subsequent experiment sees the same state.
In particular the exterior receiver itself may be measured after reset. -/
theorem return_after_exterior_reset {E I P R : Type} (port : E → P)
    (add : E → E → E) (ext : E → E) (back : I → E) (inside : I → P → I)
    (ext_respects : ∀ x y, port x = port y → port (ext x) = port (ext y))
    (add_respects : ∀ x y z, port x = port y → port (add x z) = port (add y z))
    (x y erased : E) (u : I) (equal_port : port x = port y) (writeTicks : Nat)
    (future : E × I → R) :
    let tick := coupledTick port add ext back inside
    future (erased, (coupledTicks tick writeTicks (x,u)).2) =
      future (erased, (coupledTicks tick writeTicks (y,u)).2) :=
  setpoint_signal_factors port add ext back inside ext_respects add_respects
    x y u equal_port writeTicks (fun _ i => future (erased, i))

/-- Endpoint-local weights can differ between the radial and vertical roles. -/
def weightedSetpointPort (wr wv : Nat → Rat) (s : Table) (k : Nat) : Rat :=
  wr k * radialTotal s k + wv k * verticalTotal s k

theorem weightedSetpointPort_swap (wr wv : Nat → Rat) (a b c d : Nat) (m : Rat) :
    weightedSetpointPort wr wv [(a,c,m),(b,d,m)] =
      weightedSetpointPort wr wv [(a,d,m),(b,c,m)] := by
  funext k
  obtain ⟨hr,hv⟩ := swapped_pairs_same_totals a b c d k m
  simp only [weightedSetpointPort, hr, hv]

/-- The signed write difference has zero input to the interior at every pad. -/
theorem weightedSetpointPort_contrast (wr wv : Nat → Rat) (a b c d k : Nat) (m : Rat) :
    weightedSetpointPort wr wv [(a,c,m),(b,d,m)] k -
      weightedSetpointPort wr wv [(a,d,m),(b,c,m)] k = 0 := by
  rw [weightedSetpointPort_swap wr wv a b c d m]
  grind

/-- Combine the actual pairing swap with the all-ticks reset result. A geometry
supplies arbitrary site weights, a representation of finite cell writes, and
its interior update. Any common readout after erasure ties. -/
theorem swapped_writes_return_after_reset {E I R : Type}
    (encode : Table → E) (port : E → Nat → Rat) (wr wv : Nat → Rat)
    (localPort : ∀ s, port (encode s) = weightedSetpointPort wr wv s)
    (add : E → E → E) (ext : E → E) (back : I → E)
    (inside : I → (Nat → Rat) → I)
    (ext_respects : ∀ x y, port x = port y → port (ext x) = port (ext y))
    (add_respects : ∀ x y z, port x = port y → port (add x z) = port (add y z))
    (a b c d : Nat) (m : Rat) (u : I) (erased : E) (n : Nat) (future : E × I → R) :
    let tick := coupledTick port add ext back inside
    let x := encode [(a,c,m),(b,d,m)]
    let y := encode [(a,d,m),(b,c,m)]
    future (erased, (coupledTicks tick n (x,u)).2) =
      future (erased, (coupledTicks tick n (y,u)).2) := by
  apply return_after_exterior_reset port add ext back inside ext_respects add_respects
  rw [localPort, localPort, weightedSetpointPort_swap wr wv a b c d m]

/-- For linear maps the differences of outputs are the images of the input
difference. Thus preserving zero-port differences gives the exterior hypothesis
of `setpoint_signal_factors`. No coordinates or dimension are required. -/
theorem port_respects_of_kernel {E P : Type} [Sub E] [Sub P] [Zero P]
    (port : E → P) (ext : E → E)
    (subzero : ∀ a b : P, a - b = 0 ↔ a = b)
    (port_sub : ∀ a b, port (a-b) = port a - port b)
    (ext_sub : ∀ a b, ext (a-b) = ext a - ext b)
    (kernel : ∀ a, port a = 0 → port (ext a) = 0)
    (x y : E) (eq : port x = port y) : port (ext x) = port (ext y) := by
  apply (subzero _ _).mp
  rw [← port_sub, ← ext_sub]
  apply kernel
  rw [port_sub]
  exact (subzero _ _).mpr eq

/-- Direct kernel formulation for a linear port and an exterior evolution
preserving its kernel. Linearity is used only at the two explicitly stated
additivity/subtraction identities; the return map need not even be linear. -/
theorem linear_setpoint_signals_of_kernel {E I P R : Type} [Add E] [Sub E]
    [Add P] [Sub P] [Zero P] (port : E → P) (ext : E → E) (back : I → E)
    (inside : I → P → I) (subzero : ∀ a b : P, a - b = 0 ↔ a = b)
    (port_add : ∀ a b, port (a+b) = port a + port b)
    (port_sub : ∀ a b, port (a-b) = port a - port b)
    (ext_sub : ∀ a b, ext (a-b) = ext a - ext b)
    (kernel : ∀ a, port a = 0 → port (ext a) = 0)
    (x y : E) (u : I) (hp : port x = port y) (n : Nat) (read : P → I → R) :
    let tick := coupledTick port (· + ·) ext back inside
    let a := coupledTicks tick n (x, u)
    let b := coupledTicks tick n (y, u)
    read (port a.1) a.2 = read (port b.1) b.2 := by
  apply setpoint_signal_factors port (· + ·) ext back inside _ _ x y u hp n read
  · exact port_respects_of_kernel port ext subzero port_sub ext_sub kernel
  · intro a b c hab
    rw [port_add, port_add, hab]

/-- One side of a linear block midpoint equation on real-space labels with
rational amplitudes. The two halves have opposite values of h. -/
def portPencil {X Y Z : Type} (h : Rat) (port : (X → Rat) → (Z → Rat))
    (ext : (X → Rat) → (X → Rat)) (back : (Y → Rat) → (X → Rat))
    (inside : (Y → Rat) → (Y → Rat)) (drive : (Z → Rat) → (Y → Rat))
    (s : (X → Rat) × (Y → Rat)) : (X → Rat) × (Y → Rat) :=
  (fun x => s.1 x + h * (ext s.1 x - back s.2 x),
   fun y => s.2 y + h * (inside s.2 y + drive (port s.1) y))

/-- Concrete Cayley block on differences. Common linear maps send zero to zero.
A kernel-preserving exterior half step has a hidden solution of the exterior
midpoint equation (automatic for a well-posed finite-dimensional Cayley update
whose exterior restriction is invariant). No restriction on the dynamics of a
visible interior state or on the adjoint receiver is needed. -/
theorem cayley_port_hidden {X Y Z : Type} (h : Rat) (port : (X → Rat) → (Z → Rat))
    (ext : (X → Rat) → (X → Rat)) (back : (Y → Rat) → (X → Rat))
    (inside : (Y → Rat) → (Y → Rat)) (drive : (Z → Rat) → (Y → Rat))
    (hb : back (fun _ => 0) = fun _ => 0) (hi : inside (fun _ => 0) = fun _ => 0)
    (hd : drive (fun _ => 0) = fun _ => 0)
    (unique : ∀ a b, portPencil (-h) port ext back inside drive a =
      portPencil (-h) port ext back inside drive b → a = b)
    (e : X → Rat) (dark : port e = fun _ => 0)
    (exteriorSolve : ∀ v, port v = (fun _ => 0) → ∃ w, port w = (fun _ => 0) ∧
      ∀ x, w x - h * ext w x = v x + h * ext v x)
    (t : (X → Rat) × (Y → Rat))
    (step : portPencil (-h) port ext back inside drive t =
      portPencil h port ext back inside drive (e, fun _ => 0)) :
    port t.1 = (fun _ => 0) ∧ t.2 = (fun _ => 0) := by
  obtain ⟨w, hw, he⟩ := exteriorSolve e dark
  have test : portPencil (-h) port ext back inside drive (w, fun _ => 0) =
      portPencil h port ext back inside drive (e, fun _ => 0) := by
    apply Prod.ext
    · funext x
      simp only [portPencil, hb]
      have hx := he x
      grind
    · funext y
      simp only [portPencil, hi, hw, dark, hd]
      grind
  have ht := unique t (w, fun _ => 0) (step.trans test.symm)
  exact ht ▸ ⟨hw, rfl⟩

/-- The exterior solvability hypothesis above holds with witness v itself
when there is no exterior generator, for every size and step. -/
theorem no_exterior_hidden_solve {X Z : Type}
    (port : (X → Rat) → (Z → Rat)) (h : Rat) (v : X → Rat)
    (hv : port v = fun _ => 0) :
    ∃ w, port w = (fun _ => 0) ∧ ∀ x, w x - h * 0 = v x + h * 0 := by
  exact ⟨v, hv, fun _ => by grind⟩

/-- In particular a well-posed midpoint update with a stationary exterior
generator leaves a dark difference invisible for any interior generator. -/
theorem cayley_stationary_exterior {X Y Z : Type} (h : Rat)
    (port : (X → Rat) → (Z → Rat)) (back : (Y → Rat) → (X → Rat))
    (inside : (Y → Rat) → (Y → Rat)) (drive : (Z → Rat) → (Y → Rat))
    (hb : back (fun _ => 0) = fun _ => 0) (hi : inside (fun _ => 0) = fun _ => 0)
    (hd : drive (fun _ => 0) = fun _ => 0)
    (unique : ∀ a b, portPencil (-h) port (fun _ _ => 0) back inside drive a =
      portPencil (-h) port (fun _ _ => 0) back inside drive b → a = b)
    (e : X → Rat) (dark : port e = fun _ => 0) (t : (X → Rat) × (Y → Rat))
    (step : portPencil (-h) port (fun _ _ => 0) back inside drive t =
      portPencil h port (fun _ _ => 0) back inside drive (e, fun _ => 0)) :
    port t.1 = (fun _ => 0) ∧ t.2 = (fun _ => 0) :=
  cayley_port_hidden h port (fun _ _ => 0) back inside drive hb hi hd unique e dark
    (no_exterior_hidden_solve port h) t step

end Obelisk
