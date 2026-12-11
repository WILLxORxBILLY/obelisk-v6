import Obelisk.Readings.Pairing.PairingIsingEndpoints

/-!
# Reading: explicit all-size interval cup states and their coordinate basis

Lean core only. **This file adds one thing the invariants do not give:** the `2^n`-element family
of `Scalar`-valued interval-cup states on the Boolean cube (`BitWord n` internal even-height words)
together with its invertible synthesis and analysis linear transforms.

A BitWord n records the internal even heights of an A3 vacuum path on
2*(n+1) endpoints. The interval states start with the single-cup coefficient
delta. Each new cut contributes (1,1) or (delta,0).

The source gives a complete duplicate-free enumeration of size 2^n,
explicit inverse synthesis/analysis transforms, and the product Gram formula.
Identification with raw partner lists and the general matching Gram theorem
require the separate matching-surgery argument; neither is assumed here.
-/

namespace Obelisk.Readings.Pairing.PairingIsing.Basis

def BitWord : Nat → Type
  | 0 => Unit
  | n + 1 => Bool × BitWord n

def words : (n : Nat) → List (BitWord n)
  | 0 => [()]
  | n + 1 =>
    (words n).map (fun w => (false, w)) ++
      (words n).map (fun w => (true, w))

private theorem tagNodup {α : Type} (b : Bool) (xs : List α) :
    xs.Nodup → (xs.map (fun x => (b, x))).Nodup := by
  induction xs with
  | nil =>
    intro _
    exact List.Pairwise.nil
  | cons x xs ih =>
    intro h
    cases h with
    | cons hhead htail =>
      apply List.Pairwise.cons
      · intro y hy
        rcases List.mem_map.mp hy with ⟨z, hz, rfl⟩
        intro heq
        exact hhead z hz (congrArg Prod.snd heq)
      · exact ih htail

private theorem appendNodup {α : Type} (xs ys : List α) :
    xs.Nodup → ys.Nodup →
      (∀ x, x ∈ xs → ∀ y, y ∈ ys → x ≠ y) →
      (xs ++ ys).Nodup := by
  induction xs with
  | nil =>
    intro _ hy _
    exact hy
  | cons x xs ih =>
    intro hx hy hxy
    cases hx with
    | cons hhead htail =>
      apply List.Pairwise.cons
      · intro z hz
        rcases List.mem_append.mp hz with hz | hz
        · exact hhead z hz
        · exact hxy x (by simp) z hz
      · apply ih htail hy
        intro a ha b hb
        exact hxy a (by simp [ha]) b hb

theorem words_nodup (n : Nat) : (words n).Nodup := by
  induction n with
  | zero =>
    change ([()] : List Unit).Nodup
    decide
  | succ n ih =>
    change
      ((words n).map (fun w => (false, w)) ++
        (words n).map (fun w => (true, w))).Nodup
    apply appendNodup
    · exact tagNodup false (words n) ih
    · exact tagNodup true (words n) ih
    · intro x hx y hy heq
      rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩
      rcases List.mem_map.mp hy with ⟨v, hv, rfl⟩
      have h : (false : Bool) = true := congrArg Prod.fst heq
      cases h

theorem words_complete (n : Nat) (w : BitWord n) : w ∈ words n := by
  induction n with
  | zero =>
    cases w
    change () ∈ ([()] : List Unit)
    decide
  | succ n ih =>
    rcases w with ⟨b, w⟩
    change
      (b, w) ∈ (words n).map (fun u => (false, u)) ++
        (words n).map (fun u => (true, u))
    cases b
    · apply List.mem_append.mpr
      left
      exact List.mem_map.mpr ⟨w, ih w, rfl⟩
    · apply List.mem_append.mpr
      right
      exact List.mem_map.mpr ⟨w, ih w, rfl⟩

theorem words_length (n : Nat) : (words n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ((words n).map (fun w => (false, w)) ++
      (words n).map (fun w => (true, w))).length = 2 ^ (n + 1)
    rw [List.length_append, List.length_map, List.length_map, ih, Nat.pow_succ]
    omega

theorem enumeration (n : Nat) :
    (words n).Nodup ∧ (∀ w : BitWord n, w ∈ words n) ∧
      (words n).length = 2 ^ n :=
  ⟨words_nodup n, words_complete n, words_length n⟩

def sumWords : (n : Nat) → (BitWord n → Scalar) → Scalar
  | 0, f => f ()
  | n + 1, f =>
    sumWords n (fun w => f (false, w)) +
      sumWords n (fun w => f (true, w))

theorem sumWords_mul_left (n : Nat) (a : Scalar) (f : BitWord n → Scalar) :
    sumWords n (fun w => a * f w) = a * sumWords n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change
      sumWords n (fun w => a * f (false, w)) +
          sumWords n (fun w => a * f (true, w)) =
        a * (sumWords n (fun w => f (false, w)) +
          sumWords n (fun w => f (true, w)))
    have hfalse := ih (fun w => f (false, w))
    have htrue := ih (fun w => f (true, w))
    rw [hfalse, htrue]
    grind

def bitFactor : Bool → Bool → Scalar
  | false, _ => 1
  | true, false => Scalar.delta
  | true, true => 0

def state : (n : Nat) → BitWord n → BitWord n → Scalar
  | 0, _, _ => Scalar.delta
  | n + 1, (b, s), (c, x) => bitFactor b c * state n s x

def synth (n : Nat) (a : BitWord n → Scalar) (x : BitWord n) : Scalar :=
  sumWords n (fun s => a s * state n s x)

theorem synth_cons (n : Nat) (a : BitWord (n + 1) → Scalar)
    (b : Bool) (x : BitWord n) :
    synth (n + 1) a (b, x) =
      bitFactor false b * synth n (fun s => a (false, s)) x +
        bitFactor true b * synth n (fun s => a (true, s)) x := by
  change
    sumWords n (fun s => a (false, s) * (bitFactor false b * state n s x)) +
        sumWords n (fun s => a (true, s) * (bitFactor true b * state n s x)) =
      bitFactor false b * sumWords n (fun s => a (false, s) * state n s x) +
        bitFactor true b * sumWords n (fun s => a (true, s) * state n s x)
  have hfalse :
      (fun s : BitWord n => a (false, s) * (bitFactor false b * state n s x)) =
      (fun s : BitWord n => bitFactor false b * (a (false, s) * state n s x)) := by
    funext s
    grind
  have htrue :
      (fun s : BitWord n => a (true, s) * (bitFactor true b * state n s x)) =
      (fun s : BitWord n => bitFactor true b * (a (true, s) * state n s x)) := by
    funext s
    grind
  rw [hfalse, htrue]
  simp only [sumWords_mul_left]

theorem synth_cons_false (n : Nat) (a : BitWord (n + 1) → Scalar)
    (x : BitWord n) :
    synth (n + 1) a (false, x) =
      synth n (fun s => a (false, s)) x +
        Scalar.delta * synth n (fun s => a (true, s)) x := by
  rw [synth_cons]
  change
    1 * synth n (fun s => a (false, s)) x +
        Scalar.delta * synth n (fun s => a (true, s)) x =
      synth n (fun s => a (false, s)) x +
        Scalar.delta * synth n (fun s => a (true, s)) x
  grind

theorem synth_cons_true (n : Nat) (a : BitWord (n + 1) → Scalar)
    (x : BitWord n) :
    synth (n + 1) a (true, x) = synth n (fun s => a (false, s)) x := by
  rw [synth_cons]
  change
    1 * synth n (fun s => a (false, s)) x +
        0 * synth n (fun s => a (true, s)) x =
      synth n (fun s => a (false, s)) x
  grind

/-- The concrete inverse transform; it does not assume a basis theorem. -/
def analyse : (n : Nat) → (BitWord n → Scalar) → BitWord n → Scalar
  | 0, f, _ => Scalar.invDelta * f ()
  | n + 1, f, (false, s) => analyse n (fun x => f (true, x)) s
  | n + 1, f, (true, s) =>
    analyse n (fun x => Scalar.invDelta * (f (false, x) - f (true, x))) s

theorem synth_analyse (n : Nat) (f : BitWord n → Scalar) (x : BitWord n) :
    synth n (analyse n f) x = f x := by
  induction n with
  | zero =>
    cases x
    change (Scalar.invDelta * f ()) * Scalar.delta = f ()
    have hd := Scalar.inv_delta
    grind
  | succ n ih =>
    rcases x with ⟨b, x⟩
    cases b
    · rw [synth_cons_false]
      change
        synth n (analyse n (fun y => f (true, y))) x +
            Scalar.delta *
              synth n
                (analyse n (fun y =>
                  Scalar.invDelta * (f (false, y) - f (true, y)))) x =
          f (false, x)
      have hfalse := ih (fun y => f (true, y)) x
      have htrue :=
        ih (fun y => Scalar.invDelta * (f (false, y) - f (true, y))) x
      rw [hfalse, htrue]
      have hd := Scalar.delta_inv
      grind
    · rw [synth_cons_true]
      change synth n (analyse n (fun y => f (true, y))) x = f (true, x)
      exact ih _ _

theorem analyse_synth (n : Nat) (a : BitWord n → Scalar) (s : BitWord n) :
    analyse n (synth n a) s = a s := by
  induction n with
  | zero =>
    cases s
    change Scalar.invDelta * (a () * Scalar.delta) = a ()
    have hd := Scalar.inv_delta
    grind
  | succ n ih =>
    rcases s with ⟨b, s⟩
    cases b
    · change analyse n (fun x => synth (n + 1) a (true, x)) s = a (false, s)
      have hfun :
          (fun x : BitWord n => synth (n + 1) a (true, x)) =
            synth n (fun t => a (false, t)) := by
        funext x
        exact synth_cons_true n a x
      rw [hfun]
      exact ih _ _
    · change
        analyse n
            (fun x => Scalar.invDelta *
              (synth (n + 1) a (false, x) - synth (n + 1) a (true, x))) s =
          a (true, s)
      have hfun :
          (fun x : BitWord n => Scalar.invDelta *
            (synth (n + 1) a (false, x) - synth (n + 1) a (true, x))) =
            synth n (fun t => a (true, t)) := by
        funext x
        rw [synth_cons_false, synth_cons_true]
        have hd := Scalar.inv_delta
        grind
      rw [hfun]
      exact ih _ _

theorem synthesis_exists (n : Nat) (f : BitWord n → Scalar) :
    ∃ a : BitWord n → Scalar, synth n a = f := by
  refine ⟨analyse n f, ?_⟩
  funext x
  exact synth_analyse n f x

theorem synthesis_unique (n : Nat) (a b : BitWord n → Scalar)
    (h : synth n a = synth n b) : a = b := by
  funext s
  have hs := congrArg (fun f : BitWord n → Scalar => analyse n f s) h
  rw [analyse_synth, analyse_synth] at hs
  exact hs

def bitGram : Bool → Bool → Scalar
  | false, false => 2
  | false, true => Scalar.delta
  | true, false => Scalar.delta
  | true, true => 2

theorem bitGram_eq (b c : Bool) :
    bitFactor b false * bitFactor c false +
        bitFactor b true * bitFactor c true = bitGram b c := by
  cases b <;> cases c
  all_goals
    simp only [bitFactor, bitGram]
    have hd := Scalar.delta_sq
    grind

def gram (n : Nat) (s t : BitWord n) : Scalar :=
  sumWords n (fun x => state n s x * state n t x)

private theorem sumWords_product_factor (n : Nat) (a b : Scalar)
    (f g : BitWord n → Scalar) :
    sumWords n (fun x => (a * f x) * (b * g x)) =
      (a * b) * sumWords n (fun x => f x * g x) := by
  have hfun :
      (fun x : BitWord n => (a * f x) * (b * g x)) =
        (fun x : BitWord n => (a * b) * (f x * g x)) := by
    funext x
    grind
  rw [hfun, sumWords_mul_left]

theorem gram_cons (n : Nat) (b c : Bool) (s t : BitWord n) :
    gram (n + 1) (b, s) (c, t) = bitGram b c * gram n s t := by
  change
    sumWords n (fun x =>
        (bitFactor b false * state n s x) *
          (bitFactor c false * state n t x)) +
      sumWords n (fun x =>
        (bitFactor b true * state n s x) *
          (bitFactor c true * state n t x)) =
      bitGram b c * gram n s t
  rw [sumWords_product_factor, sumWords_product_factor]
  change
    (bitFactor b false * bitFactor c false) * gram n s t +
        (bitFactor b true * bitFactor c true) * gram n s t =
      bitGram b c * gram n s t
  have h := bitGram_eq b c
  grind

def gramProduct : (n : Nat) → BitWord n → BitWord n → Scalar
  | 0, _, _ => 1
  | n + 1, (b, s), (c, t) => bitGram b c * gramProduct n s t

theorem gram_product (n : Nat) (s t : BitWord n) :
    gram n s t = 2 * gramProduct n s t := by
  induction n with
  | zero =>
    cases s
    cases t
    change Scalar.delta * Scalar.delta = 2 * 1
    have hd := Scalar.delta_sq
    grind
  | succ n ih =>
    rcases s with ⟨b, s⟩
    rcases t with ⟨c, t⟩
    rw [gram_cons, ih]
    change bitGram b c * (2 * gramProduct n s t) =
      2 * (bitGram b c * gramProduct n s t)
    grind

/-! The recursive coordinate model is explicitly the same finite cube used by
the all-size operators and the endpoint cups/caps. -/

def toCube : (n : Nat) → BitWord n → Cube n
  | 0, _ => fun i => Fin.elim0 i
  | n + 1, (b, w) => Endpoint.prepend b (toCube n w)

def ofCube : (n : Nat) → Cube n → BitWord n
  | 0, _ => ()
  | n + 1, x => (Endpoint.head x, ofCube n (Endpoint.tail x))

theorem ofCube_toCube (n : Nat) (w : BitWord n) :
    ofCube n (toCube n w) = w := by
  induction n with
  | zero =>
    cases w
    rfl
  | succ n ih =>
    rcases w with ⟨b, w⟩
    simp only [ofCube, toCube, Endpoint.head_prepend, Endpoint.tail_prepend, ih]
    rfl

theorem toCube_ofCube (n : Nat) (x : Cube n) :
    toCube n (ofCube n x) = x := by
  induction n with
  | zero =>
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    simp only [ofCube, toCube, ih]
    exact Endpoint.prepend_head_tail x

theorem sumWords_eq_cubeSum (n : Nat) (f : Cube n → Scalar) :
    sumWords n (fun w => f (toCube n w)) = Endpoint.cubeSum n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change
      sumWords n (fun w => f (Endpoint.prepend false (toCube n w))) +
          sumWords n (fun w => f (Endpoint.prepend true (toCube n w))) =
        Endpoint.cubeSum n (fun x => f (Endpoint.prepend false x)) +
          Endpoint.cubeSum n (fun x => f (Endpoint.prepend true x))
    rw [ih (fun x => f (Endpoint.prepend false x)),
      ih (fun x => f (Endpoint.prepend true x))]

def synthCube (n : Nat) (a : BitWord n → Scalar) (x : Cube n) : Scalar :=
  synth n a (ofCube n x)

/-- The inverse transform supplies a unique basis expansion on the operator cube. -/
theorem synthCube_analyse (n : Nat) (f : Cube n → Scalar) (x : Cube n) :
    synthCube n (analyse n (fun w => f (toCube n w))) x = f x := by
  unfold synthCube
  rw [synth_analyse, toCube_ofCube]

theorem synthCube_unique (n : Nat) (a b : BitWord n → Scalar)
    (h : synthCube n a = synthCube n b) : a = b := by
  apply synthesis_unique n a b
  funext w
  have hw := congrFun h (toCube n w)
  simpa only [synthCube, ofCube_toCube] using hw

end Obelisk.Readings.Pairing.PairingIsing.Basis
