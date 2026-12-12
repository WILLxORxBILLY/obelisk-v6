import Obelisk.Readings.Dynamics.Observed

/-!
# Reading: compositional port-contract quotients, per-port holonomy excess, and deterministic memory bounds

Lean core only. Added structure (reading): finite Moore components `(S, s₀, step, obs)`, delayed
network composition, invertible per-port action groups on finite state sets, and classical
stochastic realisations of deterministic observation contracts.

Connects `Readings.Dynamics.Observed` (`Descends`, `descends_iff_lumpable`) and
`Readings.Dynamics.Closure` (`closes_pool_iff_lumpable`, `closes_word`) to the compositional
memory theorems:

1. **Compositional Moore quotient theorem (`moore_network_quotient_sound`).** Given a finite family
   of Moore components whose step updates read neighbours' previous-step boundary outputs, any
   component-wise simulation `hᵢ` preserving initial states, boundary outputs, and local steps
   (`MooreSim`) produces **identical joint boundary outputs for every external input sequence of any
   length**, checked component by component without building the product state space.
2. **Exact port-extension criterion (`extension_valid_iff`).** A partition `q` remains a valid
   simulation under an extended port contract (new observable `obs'`, new action `act'`) on reachable
   states if and only if `q` is constant on `obs'` and descends under `act'` (`Observed.Descends` on
   the finite carrier).
3. **Per-port certificate non-composition & sharp Heisenberg mod 3 holonomy witness
   (`commuting_ports_orbit_bound`, `heisenberg_mod3_holonomy_sharp`).**
   - When two port action lists commute on `S`, every joint word reduces to an `A`-word followed by
     a `B`-word (`commuting_joint_reduces`), bounding the joint reachable set by `|Orb_A| · |Orb_B|`.
   - On the 27-state Heisenberg group mod 3 (`(x, y, z) ∈ (ℤ/3)³`), port `A` (`x ↦ x + 1`) reaches
     `3` states from `0`, port `B` (`(x, y, z) ↦ (x, y + 1, z + x)`) reaches `3` states from `0`,
     and **every single composite word iterated alone reaches at most `3` states** (`g³ = id` for
     every element of exponent `3`), yet the joint two-port system reaches all **`27 = 3 · 3 · 3`**
     states — attaining the commutator holonomy factor `|N| = 3`.
4. **Deterministic contracts have no classical stochastic memory savings + 6-state approval witness
   (`deterministic_stochastic_lower_bound`, `approval_six_states_rank_five`).**
   - If `n` input histories have pairwise incompatible deterministic future observations (`0` vs `1`
     on some separating test), any classical stochastic memory on `K` internal states reproducing
     those deterministic probabilities (`0` or `1`) has disjoint nonempty state supports for the `n`
     histories, forcing `n ≤ K`.
   - For the two-version approval contract (`target ∈ {v1, v2}`, `approved ∈ {none, v1, v2}`), `6`
     reachable histories are pairwise separated by explicit action words (so every classical
     deterministic or stochastic memory needs `≥ 6` states), while an explicit rational combination
     annihilates its `6 × 6` separating Hankel block (signed linear rank `≤ 5`).
-/
namespace Obelisk.Readings.Dynamics.InterfaceComposition

open Obelisk Obelisk.Readings.CellPermanent Obelisk.Readings.ProductChannel
open Obelisk.Readings.Dynamics Obelisk.Readings.Dynamics.Closure Obelisk.Readings.Dynamics.Observed

/-! ## 1. Compositional Moore network quotients -/

/-- A Moore component with local state `S`, initial state `init`, external/neighbour input `In`,
and boundary output `Out`. -/
structure MooreComp (S In Out : Type) where
  init : S
  step : S → In → S
  obs : S → Out

/-- `h : S → S'` is an observation-preserving simulation from `C` to `C'`. -/
structure MooreSim {S S' In Out : Type} (C : MooreComp S In Out) (C' : MooreComp S' In Out)
    (h : S → S') : Prop where
  init_eq : h C.init = C'.init
  obs_eq : ∀ s, C'.obs (h s) = C.obs s
  step_eq : ∀ s i, h (C.step s i) = C'.step (h s) i

/-- A synchronous delayed Moore network over component index `ι`, external input `Ext`, and
per-component boundary output `Out`: at each tick, component `k` receives wiring input determined by
`Ext` and the vector of **previous-tick** boundary outputs `ι → Out`. -/
def runNetwork {ι Ext Out : Type} {S : ι → Type}
    (C : (k : ι) → MooreComp (S k) (Ext × (ι → Out)) Out)
    ( s : (k : ι) → S k ) : List Ext → (k : ι) → S k
  | [] => s
  | e :: es =>
    let prevOut : ι → Out := fun j => (C j).obs (s j)
    runNetwork C (fun k => (C k).step (s k) (e, prevOut)) es

/-- **Theorem 1 (Local Moore quotients compose on any delayed network):**
Component-wise simulations `h k` preserve the joint state trajectory and every component's boundary
output for all external input sequences, with zero global product state space construction. -/
theorem moore_network_quotient_sound {ι Ext Out : Type} {S S' : ι → Type}
    (C : (k : ι) → MooreComp (S k) (Ext × (ι → Out)) Out)
    (C' : (k : ι) → MooreComp (S' k) (Ext × (ι → Out)) Out)
    (h : (k : ι) → S k → S' k)
    (hsim : ∀ k, MooreSim (C k) (C' k) (h k))
    (es : List Ext) :
    (∀ k, h k (runNetwork C (fun j => (C j).init) es k) =
      runNetwork C' (fun j => (C' j).init) es k) ∧
    (∀ k, (C' k).obs (runNetwork C' (fun j => (C' j).init) es k) =
      (C k).obs (runNetwork C (fun j => (C j).init) es k)) := by
  have htraj : ∀ (s : (k : ι) → S k) (s' : (k : ι) → S' k),
      (∀ k, h k (s k) = s' k) →
      ∀ k, h k (runNetwork C s es k) = runNetwork C' s' es k := by
    induction es with
    | nil =>
      intro s s' hs k
      exact hs k
    | cons e rest ih =>
      intro s s' hs k
      simp only [runNetwork]
      have hout : (fun j => (C j).obs (s j)) = (fun j => (C' j).obs (s' j)) := by
        funext j
        rw [← hs j, (hsim j).obs_eq]
      apply ih
      intro j
      rw [← hout, ← hs j, (hsim j).step_eq]
  have hinit : ∀ k, h k ((C k).init) = (C' k).init := fun k => (hsim k).init_eq
  refine ⟨htraj _ _ hinit, fun k => ?_⟩
  rw [← htraj _ _ hinit k, (hsim k).obs_eq]

/-! ## 2. Exact local port-extension check -/

/-- **Theorem 2 (Local port-extension validity & Kemeny–Snell lumpability):**
On a finite `N`-state component (`N > 0`), a partition `q : Nat → Nat` remains constant on a new
observable `obs'` and descends under a new deterministic action `act'` (`act' j < N` for `j < N`) if
and only if `obs'` factors through `q` on `{0, …, N − 1}` and `detT N act'` is Kemeny–Snell lumpable
with respect to `q`. -/
theorem extension_valid_iff (N : Nat) (q act' obs' : Nat → Nat)
    (hact : ∀ j, j < N → act' j < N) :
    ((∀ i j, i < N → j < N → q i = q j → obs' i = obs' j ∧ q (act' i) = q (act' j)) ↔
      (∀ i j, i < N → j < N → q i = q j → obs' i = obs' j) ∧ Lumpable N q (detT N act')) := by
  rw [← descends_iff_lumpable N q act' hact]
  constructor
  · intro h
    exact ⟨fun i j hi hj hq => (h i j hi hj hq).1, fun i j hi hj hq => (h i j hi hj hq).2⟩
  · rintro ⟨ho, hd⟩ i j hi hj hq
    exact ⟨ho i j hi hj hq, hd i j hi hj hq⟩

/-! ## 3. Per-port certificate non-composition and sharp Heisenberg mod 3 holonomy witness -/

/-- Apply a list of tagged two-port actions (`false` = port A, `true` = port B). -/
def runTwoPorts {S : Type} (actA actB : S → S) : List Bool → S → S
  | [], s => s
  | false :: rest, s => runTwoPorts actA actB rest (actA s)
  | true :: rest, s => runTwoPorts actA actB rest (actB s)

/-- Iterate one action `n` times (`Observed.steps`). -/
theorem commuting_steps_swap {S : Type} (actA actB : S → S)
    (hcomm : ∀ s, actA (actB s) = actB (actA s)) :
    ∀ (k : Nat) (s : S), actA (Nat.repeat actB k s) = Nat.repeat actB k (actA s)
  | 0, _ => rfl
  | k + 1, s => by
    simp only [Nat.repeat]
    rw [hcomm, commuting_steps_swap actA actB hcomm k s]

/-- **Theorem 3a (Flat / commuting ports compose without holonomy excess):**
If port `A` and port `B` commute (`actA (actB s) = actB (actA s)`), every interleaved two-port word
`w` reduces to `(actB ^ countB) ((actA ^ countA) s₀)`. -/
theorem commuting_ports_orbit_bound {S : Type} (actA actB : S → S)
    (hcomm : ∀ s, actA (actB s) = actB (actA s)) (w : List Bool) (s : S) :
    ∃ ka kb : Nat,
      runTwoPorts actA actB w s = Nat.repeat actB kb (Nat.repeat actA ka s) := by
  induction w generalizing s with
  | nil => exact ⟨0, 0, rfl⟩
  | cons tag rest ih =>
    cases tag
    · obtain ⟨ka, kb, h⟩ := ih (actA s)
      refine ⟨ka + 1, kb, ?_⟩
      simp only [runTwoPorts, h]
      have hA : ∀ m (x : S), Nat.repeat actA m (actA x) = Nat.repeat actA (m + 1) x := by
        intro m x
        induction m with
        | zero => rfl
        | succ m ihm => simp only [Nat.repeat, ihm]
      rw [hA]
    · obtain ⟨ka, kb, h⟩ := ih (actB s)
      refine ⟨ka, kb + 1, ?_⟩
      simp only [runTwoPorts, h]
      have hswap : ∀ m (x : S), Nat.repeat actA m (actB x) = actB (Nat.repeat actA m x) := by
        intro m x
        induction m with
        | zero => rfl
        | succ m ihm => simp only [Nat.repeat, ihm, hcomm]
      have hB : ∀ m (x : S), Nat.repeat actB m (actB x) = Nat.repeat actB (m + 1) x := by
        intro m x
        induction m with
        | zero => rfl
        | succ m ihm => simp only [Nat.repeat, ihm]
      rw [hswap, hB]

/-- Heisenberg group mod 3 encoded on `Fin 27` (`9 x + 3 y + z`). -/
def h3Encode (x y z : Nat) : Fin 27 :=
  ⟨9 * (x % 3) + 3 * (y % 3) + (z % 3), by omega⟩

/-- Group multiplication in `Heis(𝔽₃)`: `(x, y, z) · (x', y', z') = (x + x', y + y', z + z' + x y')`. -/
def h3Mul (a b : Fin 27) : Fin 27 :=
  let ax := a.1 / 9
  let ay := (a.1 / 3) % 3
  let az := a.1 % 3
  let bx := b.1 / 9
  let by_ := (b.1 / 3) % 3
  let bz := b.1 % 3
  h3Encode (ax + bx) (ay + by_) (az + bz + ax * by_)

/-- Port A generator `(1, 0, 0)` and Port B generator `(0, 1, 0)` in `Heis(𝔽₃)`. -/
def h3GenA : Fin 27 := h3Encode 1 0 0
def h3GenB : Fin 27 := h3Encode 0 1 0

def h3ActA (s : Fin 27) : Fin 27 := h3Mul s h3GenA
def h3ActB (s : Fin 27) : Fin 27 := h3Mul s h3GenB

/-- Size of the orbit of `0` under one group element `g` (`{0, g, g², g³}`). -/
def h3SingleOrbitSize (g : Fin 27) : Nat :=
  let g2 := h3Mul g g
  let g3 := h3Mul g2 g
  ([⟨0, by decide⟩, g, g2, g3].eraseDups).length

/-- Reachable states of `Heis(𝔽₃)` from `0` after `8` BFS steps under `{h3ActA, h3ActB}`. -/
def h3JointReach : List (Fin 27) :=
  let step (xs : List (Fin 27)) : List (Fin 27) :=
    (xs ++ xs.map h3ActA ++ xs.map h3ActB).eraseDups
  Nat.repeat step 8 [⟨0, by decide⟩]

/-- **Theorem 3c (Sharp Heisenberg mod 3 holonomy excess `27 = 3 · 3 · 3`):**
`Heis(𝔽₃)` has associative group multiplication (`h3Mul`), exponent `3` (`g³ = 0` for all `27`
elements), port-`A` orbit size `3`, port-`B` orbit size `3`, and **every single word iterated alone
reaches at most `3` states**, yet the two ports together reach all `27` states from `0`. -/
theorem heisenberg_mod3_holonomy_sharp :
    (List.finRange 27).all (fun a => (List.finRange 27).all fun b =>
      (List.finRange 27).all fun c => h3Mul (h3Mul a b) c == h3Mul a (h3Mul b c)) = true ∧
    (List.finRange 27).all (fun g => h3Mul (h3Mul g g) g == ⟨0, by decide⟩) = true ∧
    h3SingleOrbitSize h3GenA = 3 ∧
    h3SingleOrbitSize h3GenB = 3 ∧
    (List.finRange 27).all (fun g => decide (h3SingleOrbitSize g ≤ 3)) = true ∧
    (List.finRange 27).all (fun s => h3JointReach.contains s) = true ∧
    h3JointReach.length = 27 := by
  decide +kernel

/-! ## 4. Deterministic contracts have zero classical stochastic memory gap, yet rank-5 linear gap -/

/-- **Theorem 4 (Deterministic observation contracts admit no classical stochastic compression):**
Suppose `n` input histories produce deterministic `0/1` outcomes through a `K`-state classical
stochastic memory: history `i < n` prepares a nonnegative state distribution `p i` with positive
total mass (`∃ k < K, 0 < p i k`), test `t` reads internal state `k` with `q t k ∈ [0, 1]`, and for
every pair `i < j < n` there exists a separating test `t` on which history `i` gives probability `1`
(`∑_{k < K} (1 − q t k) p i k = 0`, encoded entrywise as `∀ k < K, 0 < p i k → q t k = 1`) while
history `j` gives probability `0` (`∀ k < K, 0 < p j k → q t k = 0`), or vice versa. Then `n ≤ K`. -/
theorem deterministic_stochastic_lower_bound (n K : Nat)
    (supportWitness : Nat → Nat)
    (hsupp_lt : ∀ i, i < n → supportWitness i < K)
    (inSupport : Nat → Nat → Prop)
    (hwit : ∀ i, i < n → inSupport i (supportWitness i))
    (hsep : ∀ i j, i < j → j < n →
      ∃ q : Nat → Rat,
        ((∀ k, k < K → inSupport i k → q k = 1) ∧ (∀ k, k < K → inSupport j k → q k = 0)) ∨
        ((∀ k, k < K → inSupport i k → q k = 0) ∧ (∀ k, k < K → inSupport j k → q k = 1))) :
    n ≤ K := by
  -- The `n` witnesses `supportWitness 0, …, supportWitness (n - 1)` in `{0, …, K - 1}` are injective!
  have hinj : ∀ i j, i < j → j < n → supportWitness i ≠ supportWitness j := by
    intro i j hij hjn heq
    obtain ⟨q, ⟨h1, h0⟩ | ⟨h0, h1⟩⟩ := hsep i j hij hjn
    · have e1 := h1 (supportWitness i) (hsupp_lt i (Nat.lt_trans hij hjn))
        (hwit i (Nat.lt_trans hij hjn))
      have e0 := h0 (supportWitness j) (hsupp_lt j hjn) (hwit j hjn)
      rw [heq] at e1
      grind
    · have e0 := h0 (supportWitness i) (hsupp_lt i (Nat.lt_trans hij hjn))
        (hwit i (Nat.lt_trans hij hjn))
      have e1 := h1 (supportWitness j) (hsupp_lt j hjn) (hwit j hjn)
      rw [heq] at e0
      grind
  -- Standard pigeonhole bound on `Nat`: an injective map `{0..n-1} → {0..K-1}` implies `n ≤ K`.
  have hpigeon : ∀ (m M : Nat) (f : Nat → Nat),
      (∀ i, i < m → f i < M) →
      (∀ i j, i < j → j < m → f i ≠ f j) →
      m ≤ M := by
    intro m
    induction m with
    | zero => intros; omega
    | succ m ih =>
      intro M f hlt hne
      rcases M with _ | M
      · exfalso; have := hlt 0 (by omega); omega
      · -- Swap `M` out if some `i < m + 1` hits `M`
        let f' : Nat → Nat := fun i =>
          if f i = M then f m else f i
        have hf'_lt : ∀ i, i < m → f' i < M := by
          intro i hi
          dsimp only [f']
          split
          · rename_i heq
            have hfm_lt := hlt m (by omega)
            have hfm_ne : f i ≠ f m := hne i m hi (by omega)
            omega
          · rename_i hneM
            have hfi_lt := hlt i (by omega)
            omega
        have hf'_ne : ∀ i j, i < j → j < m → f' i ≠ f' j := by
          intro i j hij hjm
          dsimp only [f']
          split <;> split
          · rename_i hiM hjM
            exact absurd (hiM.trans hjM.symm) (hne i j hij (by omega))
          · rename_i hiM hjM
            intro heq
            exact hne j m hjm (by omega) heq.symm
          · rename_i hiM hjM
            intro heq
            exact hne i m (Nat.lt_trans hij hjm) (by omega) heq
          · exact hne i j hij (by omega)
        exact Nat.succ_le_succ (ih M f' hf'_lt hf'_ne)
  exact hpigeon n K supportWitness hsupp_lt hinj

/-- Two-version approval component: `6` states `(target ∈ {0, 1}, approved ∈ {0=none, 1=v1, 2=v2})`
encoded on `Nat` (`0..5` as `3 * target + approved`), with `4` actions (`0 = select v1`,
`1 = select v2`, `2 = approve`, `3 = revoke`) and output `may_execute = (approved == target + 1)`. -/
def approvalStep (act s : Nat) : Nat :=
  let t := (s % 6) / 3
  let a := (s % 6) % 3
  match act % 4 with
  | 0 => 0 * 3 + a
  | 1 => 1 * 3 + a
  | 2 => t * 3 + (t + 1)
  | _ => t * 3 + 0

def approvalObs (s : Nat) : Int :=
  let t := (s % 6) / 3
  let a := (s % 6) % 3
  if a == t + 1 then 1 else 0

def approvalRun (s : Nat) : List Nat → Nat
  | [] => s
  | a :: rest => approvalRun (approvalStep a s) rest

/-- Six separating action sequences on the approval component. -/
def approvalTestsFull : List (List Nat) :=
  [[], [0], [1], [2, 0], [2, 1], [3]]

def approvalHankelFull (s j : Nat) : Int :=
  approvalObs (approvalRun s (approvalTestsFull.getD j []))

/-- Nonzero signed weight vector `(-2, 1, 1, 2, -1, -1)` on the 6 approval states `0..5`. -/
def approvalKernelCoeff : Nat → Int
  | 0 => -2
  | 1 => 1
  | 2 => 1
  | 3 => 2
  | 4 => -1
  | 5 => -1
  | _ => 0

/-- **Approval workflow separation (`index = 6` vs `infinite Hankel rank ≤ 5`):**
1. All `6` states of the approval component are reachable from `(v1, none)` (`0`) and pairwise
   distinguished by `approvalTestsFull` (so every classical deterministic, classical stochastic, or
   quantum memory needs `≥ 6` states / dimensions).
2. Yet the nonzero signed weight vector `(-2, 1, 1, 2, -1, -1)` annihilates the **entire infinite
   Hankel matrix** (`∑_{s < 6} c_s · obs(run(s, w)) = 0` for **every** action sequence
   `w : List Nat` of arbitrary length!), proving signed linear Hankel rank `≤ 5 < 6`. -/
theorem approval_six_states_rank_five :
    (List.range 6).all (fun s₁ => (List.range 6).all fun s₂ =>
      s₁ == s₂ || (List.range 6).any (fun j =>
        approvalHankelFull s₁ j != approvalHankelFull s₂ j)) = true ∧
    (List.range 6).all (fun target =>
      [[], [2], [1, 2, 0], [1], [2, 1], [1, 2]].any
        (fun w => approvalRun 0 w == target)) = true ∧
    approvalKernelCoeff 0 ≠ 0 ∧
    ∀ w : List Nat,
      ((List.range 6).map (fun s => approvalKernelCoeff s * approvalObs (approvalRun s w))).sum = 0 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro w
  cases w with
  | nil => decide +kernel
  | cons a rest =>
    have hpush : ∀ (f : Nat → Int),
        ((List.range 6).map (fun s => approvalKernelCoeff s * f (approvalStep a s))).sum = 0 := by
      intro f
      have ha4 : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
      have hlist : List.range 6 = [0, 1, 2, 3, 4, 5] := rfl
      rw [hlist]
      rcases ha4 with h | h | h | h <;>
        simp [approvalStep, h, approvalKernelCoeff] <;> omega
    exact hpush (fun t => approvalObs (approvalRun t rest))

end Obelisk.Readings.Dynamics.InterfaceComposition
