import Obelisk.Research

/-!
# Deep pass, wave 3, finalist C07 (file F5): the state space as the shared medium

PROPOSED research only. NOTHING here is Obelisk theory (CANON §0 rule 1).

ADDED hypotheses (no ruling supplies them):
* `D : ClosureOperator (Set Point)`: a closure-type drawing rule (extensive, monotone,
  idempotent). The drawing rule stays open (§12; S50); every result holds for the whole class.
  The convex hull is one instance.
* The state space of a configuration of places `X` is `drawn D X := D (X ∪ cone)` (A5, A6 kept).
* Screening: the next places depend on the rest only through the drawn state space.
* `Rsp : Set Point →o Set Point`: a monotone response to the drawn state space ("positive"
  coordination in the literature's word). No driving law is selected (S27).
* Step moments (S46 allows them), indexed by `ℕ`.
* For part 5 only: the rule and the response pass to unions of increasing sequences
  (`ChainUnion`, "finitary"). The convex hull satisfies it (`hull_chainUnion`).

Sections:
1. The state space is exactly the silent region; silence determines the rule; probe identification.
2. Frontier (exposed) places; joint residual (proved strict for the convex hull).
3. The ratchet: under a screened monotone response, one step that keeps every earlier place
   enclosed locks the gap into never decreasing (every later reading ≤ 0); the mirror statement.
4. Cycles: in a periodic orbit, comparable state spaces are equal and their successors coincide;
   a genuine 2-cycle under a monotone response exists (the W2 claim "non-monotonicity is necessary
   for medium-carried cycles" is false as stated).
5. The self-consistent configuration: Kleene form, gap convergence of the build, and one-sided
   attraction (every configuration below it is drawn back to it; its gap returns).
6. Non-vacuity: the convex hull, a two-deposit build, finite volumes.
-/

namespace Obelisk.Deep.F5

open MeasureTheory Obelisk Set Filter Topology

noncomputable section

/-- ADDED: a closure-type drawing rule. -/
abbrev Rule := ClosureOperator (Set Point)

/-- ADDED: the state space drawn around the places `X` and the cone. -/
def drawn (D : Rule) (X : Set Point) : Set Point := D (X ∪ cone)

/-- The gap of the drawn state space (residual volume, D3), real-valued. -/
def gapOf (D : Rule) (X : Set Point) : ℝ := (volume (drawn D X)).toReal - Real.pi / 3

variable (D : Rule)

theorem subset_drawn (X : Set Point) : X ⊆ drawn D X :=
  fun _ hp => D.le_closure _ (Or.inl hp)

theorem cone_subset_drawn (X : Set Point) : cone ⊆ drawn D X :=
  fun _ hp => D.le_closure _ (Or.inr hp)

theorem drawn_mono : Monotone (drawn D) :=
  fun _ _ h => D.monotone (Set.union_subset_union_left cone h)

/-- Covering the places of `X` covers the whole state space of `X`. -/
theorem drawn_subset_of_subset_drawn {X Y : Set Point} (h : X ⊆ drawn D Y) :
    drawn D X ⊆ drawn D Y :=
  (D.le_closure_iff).1 (Set.union_subset h (cone_subset_drawn D Y))

theorem gap_le_of_drawn_subset {X Y : Set Point} (h : drawn D X ⊆ drawn D Y)
    (hY : volume (drawn D Y) ≠ ⊤) : gapOf D X ≤ gapOf D Y := by
  unfold gapOf
  have := ENNReal.toReal_mono hY (measure_mono h)
  linarith

/-! ## 1. The state space is the silent region -/

/-- A probe expression at `p` is silent against `Y` when it leaves the state space unchanged. -/
def Silent (Y : Set Point) (p : Point) : Prop := drawn D (insert p Y) = drawn D Y

/-- **Silence = enclosure.** A probe at `p` is silent iff `p` already lies in the state space. -/
theorem silent_iff_mem (Y : Set Point) (p : Point) : Silent D Y p ↔ p ∈ drawn D Y := by
  constructor
  · intro h
    rw [← h]
    exact subset_drawn D _ (Set.mem_insert p Y)
  · intro hp
    apply le_antisymm
    · exact drawn_subset_of_subset_drawn D (Set.insert_subset hp (subset_drawn D Y))
    · exact drawn_mono D (Set.subset_insert p Y)

/-- **The state space is exactly the silent region.** -/
theorem silentRegion_eq (Y : Set Point) : {p | Silent D Y p} = drawn D Y :=
  Set.ext fun p => silent_iff_mem D Y p

/-- **Silence determines the rule.** Two closure rules with the same silences draw the same
state space around every configuration. -/
theorem drawn_eq_of_silence (D₁ D₂ : Rule) (h : ∀ Y p, Silent D₁ Y p ↔ Silent D₂ Y p)
    (Y : Set Point) : drawn D₁ Y = drawn D₂ Y := by
  ext p
  rw [← silent_iff_mem, ← silent_iff_mem]
  exact h Y p

/-- A rule draws less (is finer) exactly when it silences less. -/
theorem drawn_le_iff_silence_le (D₁ D₂ : Rule) :
    (∀ Y, drawn D₁ Y ⊆ drawn D₂ Y) ↔ (∀ Y p, Silent D₁ Y p → Silent D₂ Y p) := by
  simp only [silent_iff_mem]
  exact ⟨fun h Y p hp => h Y hp, fun h Y p hp => h Y p hp⟩

/-- **Buried places cannot steer a screened response** (any `next`, any own places). -/
theorem buried_cannot_steer (next : Set Point → Set Point → Set Point) (own : Set Point)
    {Q R : Set Point} (h : Q ⊆ drawn D R) : next own (drawn D (Q ∪ R)) = next own (drawn D R) := by
  have : drawn D (Q ∪ R) = drawn D R := by
    apply le_antisymm
    · exact drawn_subset_of_subset_drawn D (Set.union_subset h (subset_drawn D R))
    · exact drawn_mono D Set.subset_union_right
  rw [this]

/-- **Probe identification (measurement).** If a family of screened responses separates state
spaces (ADDED: the medium is fully read), then a place lies in the state space iff a probe there
changes no response. The state space is recovered from responses alone, without selecting the
rule. -/
theorem mem_drawn_iff_probe {ι : Type*} (R : ι → Set Point → Set Point)
    (hsep : ∀ S₁ S₂, (∀ i, R i S₁ = R i S₂) → S₁ = S₂) (Y : Set Point) (p : Point) :
    p ∈ drawn D Y ↔ ∀ i, R i (drawn D (insert p Y)) = R i (drawn D Y) := by
  rw [← silent_iff_mem]
  unfold Silent
  exact ⟨fun h i => by rw [h], fun h => hsep _ _ h⟩

/-- **Steering certifies exteriority** (no separation needed): if a test expression at `p` changes
any screened response, `p` lies outside the state space. -/
theorem steer_certifies_outside (R : Set Point → Set Point) (Y : Set Point) (p : Point)
    (h : R (drawn D (insert p Y)) ≠ R (drawn D Y)) : p ∉ drawn D Y := by
  intro hp
  exact h (by rw [(silent_iff_mem D Y p).2 hp])

/-! ## 2. Frontier places and joint residual -/

/-- `p` is exposed in `X` when removing it changes the state space. -/
def Exposed (X : Set Point) (p : Point) : Prop := drawn D (X \ {p}) ≠ drawn D X

/-- Exposed = an occupied place not enclosed by the rest. -/
theorem exposed_iff (X : Set Point) (p : Point) :
    Exposed D X p ↔ p ∈ X ∧ p ∉ drawn D (X \ {p}) := by
  constructor
  · intro h
    by_cases hp : p ∈ X
    · refine ⟨hp, fun hm => h ?_⟩
      have hs := (silent_iff_mem D (X \ {p}) p).2 hm
      unfold Silent at hs
      rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hp] at hs
      exact hs.symm
    · exact absurd (by rw [Set.sdiff_singleton_eq_self hp]) h
  · rintro ⟨hp, hn⟩ heq
    apply hn
    rw [heq]
    exact subset_drawn D X hp

/-- Coexisting configurations enclose at least what each encloses alone. -/
theorem joint_superadditive (X Y : Set Point) :
    drawn D X ∪ drawn D Y ⊆ drawn D (X ∪ Y) :=
  Set.union_subset (drawn_mono D Set.subset_union_left) (drawn_mono D Set.subset_union_right)

/-! ## 3. The ratchet of monotone screened coordination -/

/-- ADDED: one step, draw the shared state space and respond to it. -/
def stepMap (Rsp : Set Point →o Set Point) : Set Point →o Set Point where
  toFun X := Rsp (drawn D X)
  monotone' := fun _ _ h => Rsp.monotone (drawn_mono D h)

/-- The trajectory from a configuration `X₀` (step moments). -/
def traj (Rsp : Set Point →o Set Point) (X₀ : Set Point) (k : ℕ) : Set Point :=
  (⇑(stepMap D Rsp))^[k] X₀

variable (Rsp : Set Point →o Set Point)

theorem traj_zero (X₀ : Set Point) : traj D Rsp X₀ 0 = X₀ := rfl

theorem traj_succ (X₀ : Set Point) (k : ℕ) :
    traj D Rsp X₀ (k + 1) = Rsp (drawn D (traj D Rsp X₀ k)) :=
  Function.iterate_succ_apply' _ _ _

/-- Screening turns enclosure into containment one step later. -/
theorem step_mono_of_enclosed {X Y : Set Point} (h : X ⊆ drawn D Y) :
    stepMap D Rsp X ⊆ stepMap D Rsp Y :=
  Rsp.monotone (drawn_subset_of_subset_drawn D h)

theorem step_mono_of_drawn {X Y : Set Point} (h : drawn D X ⊆ drawn D Y) :
    stepMap D Rsp X ⊆ stepMap D Rsp Y :=
  Rsp.monotone h

/-- **Ratchet (up).** If one step keeps every earlier place enclosed, every later step contains
its predecessor. -/
theorem ratchet_up (X₀ : Set Point) (k : ℕ)
    (h : traj D Rsp X₀ k ⊆ drawn D (traj D Rsp X₀ (k + 1))) :
    ∀ m, traj D Rsp X₀ (k + 1 + m) ⊆ traj D Rsp X₀ (k + 1 + m + 1) := by
  intro m
  induction m with
  | zero =>
    calc traj D Rsp X₀ (k + 1 + 0) = Rsp (drawn D (traj D Rsp X₀ k)) := traj_succ D Rsp X₀ k
      _ ⊆ Rsp (drawn D (traj D Rsp X₀ (k + 1))) :=
          Rsp.monotone (drawn_subset_of_subset_drawn D h)
      _ = traj D Rsp X₀ (k + 1 + 0 + 1) := (traj_succ D Rsp X₀ (k + 1)).symm
  | succ m ih =>
    have e1 : k + 1 + (m + 1) = (k + 1 + m) + 1 := by omega
    rw [e1]
    calc traj D Rsp X₀ (k + 1 + m + 1) = Rsp (drawn D (traj D Rsp X₀ (k + 1 + m))) :=
          traj_succ D Rsp X₀ _
      _ ⊆ Rsp (drawn D (traj D Rsp X₀ (k + 1 + m + 1))) := Rsp.monotone (drawn_mono D ih)
      _ = traj D Rsp X₀ (k + 1 + m + 1 + 1) := (traj_succ D Rsp X₀ _).symm

/-- After an up-ratchet at step `k`, every step from `k` on keeps the earlier places enclosed. -/
theorem encl_after_ratchet (X₀ : Set Point) (k : ℕ)
    (h : traj D Rsp X₀ k ⊆ drawn D (traj D Rsp X₀ (k + 1))) (n : ℕ) :
    traj D Rsp X₀ (k + n) ⊆ drawn D (traj D Rsp X₀ (k + n + 1)) := by
  cases n with
  | zero => simpa using h
  | succ m =>
    have e1 : k + (m + 1) = k + 1 + m := by omega
    rw [e1]
    exact (ratchet_up D Rsp X₀ k h m).trans (subset_drawn D _)

/-- **Ratchet (up), gap form.** After one enclosing step, the gap never decreases. -/
theorem ratchet_up_gap (X₀ : Set Point) (k : ℕ)
    (h : traj D Rsp X₀ k ⊆ drawn D (traj D Rsp X₀ (k + 1)))
    (hfin : ∀ n, volume (drawn D (traj D Rsp X₀ n)) ≠ ⊤) :
    Monotone (fun n => gapOf D (traj D Rsp X₀ (k + n))) := by
  apply monotone_nat_of_le_succ
  intro n
  have e : k + (n + 1) = k + n + 1 := by omega
  simp only [e]
  exact gap_le_of_drawn_subset D
    (drawn_subset_of_subset_drawn D (encl_after_ratchet D Rsp X₀ k h n)) (hfin _)

/-- **Ratchet (down).** If one step's new places all lie inside the earlier state space, every
later step is contained in its predecessor. -/
theorem ratchet_down (X₀ : Set Point) (k : ℕ)
    (h : traj D Rsp X₀ (k + 1) ⊆ drawn D (traj D Rsp X₀ k)) :
    ∀ m, traj D Rsp X₀ (k + 1 + m + 1) ⊆ traj D Rsp X₀ (k + 1 + m) := by
  intro m
  induction m with
  | zero =>
    calc traj D Rsp X₀ (k + 1 + 0 + 1) = Rsp (drawn D (traj D Rsp X₀ (k + 1))) :=
          traj_succ D Rsp X₀ (k + 1)
      _ ⊆ Rsp (drawn D (traj D Rsp X₀ k)) := Rsp.monotone (drawn_subset_of_subset_drawn D h)
      _ = traj D Rsp X₀ (k + 1 + 0) := (traj_succ D Rsp X₀ k).symm
  | succ m ih =>
    have e1 : k + 1 + (m + 1) = (k + 1 + m) + 1 := by omega
    rw [e1]
    calc traj D Rsp X₀ (k + 1 + m + 1 + 1) = Rsp (drawn D (traj D Rsp X₀ (k + 1 + m + 1))) :=
          traj_succ D Rsp X₀ _
      _ ⊆ Rsp (drawn D (traj D Rsp X₀ (k + 1 + m))) := Rsp.monotone (drawn_mono D ih)
      _ = traj D Rsp X₀ (k + 1 + m + 1) := (traj_succ D Rsp X₀ _).symm

theorem encl_after_ratchet_down (X₀ : Set Point) (k : ℕ)
    (h : traj D Rsp X₀ (k + 1) ⊆ drawn D (traj D Rsp X₀ k)) (n : ℕ) :
    traj D Rsp X₀ (k + n + 1) ⊆ drawn D (traj D Rsp X₀ (k + n)) := by
  cases n with
  | zero => simpa using h
  | succ m =>
    have e1 : k + (m + 1) = k + 1 + m := by omega
    rw [e1]
    exact (ratchet_down D Rsp X₀ k h m).trans (subset_drawn D _)

/-- **Ratchet (down), gap form.** After one step inside the old state space, the gap never
increases. -/
theorem ratchet_down_gap (X₀ : Set Point) (k : ℕ)
    (h : traj D Rsp X₀ (k + 1) ⊆ drawn D (traj D Rsp X₀ k))
    (hfin : ∀ n, volume (drawn D (traj D Rsp X₀ n)) ≠ ⊤) :
    Antitone (fun n => gapOf D (traj D Rsp X₀ (k + n))) := by
  apply antitone_nat_of_succ_le
  intro n
  have e : k + (n + 1) = k + n + 1 := by omega
  simp only [e]
  exact gap_le_of_drawn_subset D
    (drawn_subset_of_subset_drawn D (encl_after_ratchet_down D Rsp X₀ k h n)) (hfin _)

/-- Any admissible normalization of a non-positive raw change is non-positive. -/
theorem n_nonpos_of_le (n : Normalization) {x y : ℝ} (h : x ≤ y) : n.toFun (x - y) ≤ 0 := by
  rcases (sub_nonpos.2 h).lt_or_eq with hlt | heq
  · exact ((n.neg_iff _).2 hlt).le
  · rw [heq, n.map_zero]

theorem n_nonneg_of_le (n : Normalization) {x y : ℝ} (h : y ≤ x) : 0 ≤ n.toFun (x - y) := by
  rcases (sub_nonneg.2 h).lt_or_eq with hlt | heq
  · exact ((n.pos_iff _).2 hlt).le
  · rw [← heq, n.map_zero]

/-- **Ratchet on the State Law's own data.** After an up-ratchet at step `k`, every window whose
two records show the gaps of steps `k ≤ i ≤ j` reads L3 ≤ 0, under every admissible `n`. -/
theorem window_L3_nonpos_after_ratchet {M Ax : Type*} [LinearOrder M] (X₀ : Set Point) (k : ℕ)
    (h : traj D Rsp X₀ k ⊆ drawn D (traj D Rsp X₀ (k + 1)))
    (hfin : ∀ n, volume (drawn D (traj D Rsp X₀ n)) ≠ ⊤)
    (n : Normalization) {i j : ℕ} (hki : k ≤ i) (hij : i ≤ j) (W : WindowData M Ax)
    (h0 : W.gapStart = some (gapOf D (traj D Rsp X₀ i)))
    (h1 : W.gapStop = some (gapOf D (traj D Rsp X₀ j)))
    {y : ℝ} (hy : W.L3 n = some y) : y ≤ 0 := by
  obtain ⟨r, hr, hry⟩ := (W.L3_eq_some_iff n y).1 hy
  have hr' : r = gapOf D (traj D Rsp X₀ i) - gapOf D (traj D Rsp X₀ j) := by
    simp only [WindowData.rawChange, h0, h1, Option.some.injEq] at hr
    exact hr.symm
  have hm := ratchet_up_gap D Rsp X₀ k h hfin (show i - k ≤ j - k by omega)
  simp only [show k + (i - k) = i by omega, show k + (j - k) = j by omega] at hm
  rw [← hry, hr']
  exact n_nonpos_of_le n hm

/-- The mirror: after a down-ratchet, every later window reads L3 ≥ 0. -/
theorem window_L3_nonneg_after_ratchet {M Ax : Type*} [LinearOrder M] (X₀ : Set Point) (k : ℕ)
    (h : traj D Rsp X₀ (k + 1) ⊆ drawn D (traj D Rsp X₀ k))
    (hfin : ∀ n, volume (drawn D (traj D Rsp X₀ n)) ≠ ⊤)
    (n : Normalization) {i j : ℕ} (hki : k ≤ i) (hij : i ≤ j) (W : WindowData M Ax)
    (h0 : W.gapStart = some (gapOf D (traj D Rsp X₀ i)))
    (h1 : W.gapStop = some (gapOf D (traj D Rsp X₀ j)))
    {y : ℝ} (hy : W.L3 n = some y) : 0 ≤ y := by
  obtain ⟨r, hr, hry⟩ := (W.L3_eq_some_iff n y).1 hy
  have hr' : r = gapOf D (traj D Rsp X₀ i) - gapOf D (traj D Rsp X₀ j) := by
    simp only [WindowData.rawChange, h0, h1, Option.some.injEq] at hr
    exact hr.symm
  have hm := ratchet_down_gap D Rsp X₀ k h hfin (show i - k ≤ j - k by omega)
  simp only [show k + (i - k) = i by omega, show k + (j - k) = j by omega] at hm
  rw [← hry, hr']
  exact n_nonneg_of_le n hm

/-- **A positive reading needs erasure at every earlier step.** Under a screened monotone
response, if a window whose records show steps `i ≤ j` reads L3 > 0, then no step `k ≤ i` kept
its earlier places enclosed. -/
theorem positive_needs_erasure_before {M Ax : Type*} [LinearOrder M] (X₀ : Set Point)
    (hfin : ∀ n, volume (drawn D (traj D Rsp X₀ n)) ≠ ⊤)
    (n : Normalization) {i j : ℕ} (hij : i ≤ j) (W : WindowData M Ax)
    (h0 : W.gapStart = some (gapOf D (traj D Rsp X₀ i)))
    (h1 : W.gapStop = some (gapOf D (traj D Rsp X₀ j)))
    {y : ℝ} (hy : W.L3 n = some y) (hpos : 0 < y) :
    ∀ k, k ≤ i → ¬ traj D Rsp X₀ k ⊆ drawn D (traj D Rsp X₀ (k + 1)) := by
  intro k hk hencl
  have := window_L3_nonpos_after_ratchet D Rsp X₀ k hencl hfin n hk hij W h0 h1 hy
  linarith

/-- From a sub-consistent seed (`X₀ ⊆ Φ X₀`), the whole trajectory only adds places. -/
theorem seed_monotone (X₀ : Set Point) (h : X₀ ⊆ stepMap D Rsp X₀) :
    Monotone (traj D Rsp X₀) :=
  Monotone.monotone_iterate_of_le_map (stepMap D Rsp).monotone h

/-! ## 4. Cycles carried by the medium -/

/-- Comparability of state spaces propagates along trajectories. -/
theorem drawn_shift {A B : Set Point} (h : drawn D A ⊆ drawn D B) (m : ℕ) :
    drawn D ((⇑(stepMap D Rsp))^[m] A) ⊆ drawn D ((⇑(stepMap D Rsp))^[m] B) := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact drawn_mono D (step_mono_of_drawn D Rsp ih)

theorem traj_add (X₀ : Set Point) (i m : ℕ) :
    traj D Rsp X₀ (i + m) = (⇑(stepMap D Rsp))^[m] (traj D Rsp X₀ i) := by
  unfold traj
  rw [add_comm, Function.iterate_add_apply]

/-- **Comparable states in a cycle.** In a periodic orbit (period `p > 0`), if the state space at
step `i` is enclosed by the one at step `i + d`, the two are equal and the configurations one step
later coincide. So in an orbit of minimal period `p ≥ 2`, no state space encloses another. -/
theorem cycle_comparable (X₀ : Set Point) (p : ℕ) (hp : 0 < p)
    (hper : ∀ n, traj D Rsp X₀ (n + p) = traj D Rsp X₀ n) (i d : ℕ)
    (h : drawn D (traj D Rsp X₀ i) ⊆ drawn D (traj D Rsp X₀ (i + d))) :
    drawn D (traj D Rsp X₀ i) = drawn D (traj D Rsp X₀ (i + d)) ∧
      traj D Rsp X₀ (i + 1) = traj D Rsp X₀ (i + d + 1) := by
  -- periodicity over multiples
  have hperm : ∀ n c, traj D Rsp X₀ (n + p * c) = traj D Rsp X₀ n := by
    intro n c
    induction c with
    | zero => simp
    | succ c ih =>
      rw [show n + p * (c + 1) = (n + p * c) + p by ring, hper, ih]
  -- one d-step from any i + d*c
  have hstep : ∀ c, drawn D (traj D Rsp X₀ (i + d * c)) ⊆ drawn D (traj D Rsp X₀ (i + d * c + d)) := by
    intro c
    have := drawn_shift D Rsp h (d * c)
    rw [← traj_add, ← traj_add] at this
    rw [show i + d * c + d = i + d + d * c by ring]
    exact this
  have hchain : ∀ a c, drawn D (traj D Rsp X₀ (i + d * a)) ⊆ drawn D (traj D Rsp X₀ (i + d * (a + c))) := by
    intro a c
    induction c with
    | zero => simp
    | succ c ih =>
      refine ih.trans ?_
      have := hstep (a + c)
      rw [show i + d * (a + c) + d = i + d * (a + (c + 1)) by ring] at this
      exact this
  have hback : drawn D (traj D Rsp X₀ (i + d)) ⊆ drawn D (traj D Rsp X₀ i) := by
    have := hchain 1 (p - 1)
    rw [show i + d * (1 + (p - 1)) = i + p * d by
      rw [show 1 + (p - 1) = p by omega]; ring, hperm, mul_one] at this
    exact this
  have heq : drawn D (traj D Rsp X₀ i) = drawn D (traj D Rsp X₀ (i + d)) := le_antisymm h hback
  refine ⟨heq, ?_⟩
  rw [traj_succ, traj_succ, heq]

/-- A cycle in which one step keeps the earlier places enclosed is a fixed point from the next
step on. -/
theorem cycle_step_enclosed_fixed (X₀ : Set Point) (p : ℕ) (hp : 0 < p)
    (hper : ∀ n, traj D Rsp X₀ (n + p) = traj D Rsp X₀ n) (i : ℕ)
    (h : traj D Rsp X₀ i ⊆ drawn D (traj D Rsp X₀ (i + 1))) :
    stepMap D Rsp (traj D Rsp X₀ (i + 1)) = traj D Rsp X₀ (i + 1) := by
  have h2 := (cycle_comparable D Rsp X₀ p hp hper i 1 (drawn_subset_of_subset_drawn D h)).2
  have e : stepMap D Rsp (traj D Rsp X₀ (i + 1)) = traj D Rsp X₀ (i + 1 + 1) :=
    (traj_succ D Rsp X₀ (i + 1)).symm
  rw [e, ← h2]

/-- ADDED for the counterexample: a monotone response that answers `X` with `Y` and `Y` with `X`. -/
def swapRsp (X Y : Set Point) : Set Point →o Set Point where
  toFun S := {q | (X ⊆ S ∧ q ∈ Y) ∨ (Y ⊆ S ∧ q ∈ X)}
  monotone' := fun _ _ h _ hq =>
    hq.elim (fun h1 => Or.inl ⟨h1.1.trans h, h1.2⟩) (fun h1 => Or.inr ⟨h1.1.trans h, h1.2⟩)

/-- **A monotone medium-carried 2-cycle exists** whenever two configurations have incomparable
state spaces (neither encloses the other's places). -/
theorem swap_cycle (X Y : Set Point) (hX : ¬ Y ⊆ drawn D X) (hY : ¬ X ⊆ drawn D Y) :
    stepMap D (swapRsp X Y) X = Y ∧ stepMap D (swapRsp X Y) Y = X := by
  constructor
  · ext q
    simp only [stepMap, swapRsp, OrderHom.coe_mk, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨-, hq⟩ | ⟨h, -⟩)
      · exact hq
      · exact absurd h hX
    · intro hq; exact Or.inl ⟨subset_drawn D X, hq⟩
  · ext q
    simp only [stepMap, swapRsp, OrderHom.coe_mk, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨h, -⟩ | ⟨-, hq⟩)
      · exact absurd h hY
      · exact hq
    · intro hq; exact Or.inr ⟨subset_drawn D Y, hq⟩

/-! ## 5. The self-consistent configuration: existence, limit, one-sided attraction -/

/-- **A self-consistent configuration exists** (Tarski). -/
theorem self_consistent : stepMap D Rsp (OrderHom.lfp (stepMap D Rsp)) =
    OrderHom.lfp (stepMap D Rsp) :=
  OrderHom.map_lfp _

/-- Every trajectory started at or below the self-consistent configuration stays below it. -/
theorem traj_le_lfp {X₀ : Set Point} (h : X₀ ⊆ OrderHom.lfp (stepMap D Rsp)) (k : ℕ) :
    traj D Rsp X₀ k ⊆ OrderHom.lfp (stepMap D Rsp) := by
  have := ((stepMap D Rsp).monotone.iterate k) h
  rwa [Function.iterate_fixed (self_consistent D Rsp)] at this

/-- The build from the cone alone lies below every trajectory started anywhere. -/
theorem build_le_traj (X₀ : Set Point) (k : ℕ) : traj D Rsp ∅ k ⊆ traj D Rsp X₀ k :=
  ((stepMap D Rsp).monotone.iterate k) (Set.empty_subset X₀)

theorem build_monotone : Monotone (traj D Rsp ∅) :=
  seed_monotone D Rsp ∅ (Set.empty_subset _)

/-- ADDED (part 5 only): a map passes to unions of increasing sequences. -/
def ChainUnion (f : Set Point → Set Point) : Prop :=
  ∀ c : ℕ → Set Point, Monotone c → f (⋃ k, c k) = ⋃ k, f (c k)

theorem drawn_chainUnion (hD : ChainUnion D) : ChainUnion (drawn D) := by
  intro c hc
  unfold drawn
  rw [Set.iUnion_union]
  exact hD (fun k => c k ∪ cone) (fun _ _ h => Set.union_subset_union_left cone (hc h))

theorem step_chainUnion (hD : ChainUnion D) (hR : ChainUnion Rsp) :
    ChainUnion (stepMap D Rsp) := by
  intro c hc
  show Rsp (drawn D (⋃ k, c k)) = ⋃ k, Rsp (drawn D (c k))
  rw [drawn_chainUnion D hD c hc]
  exact hR _ (fun _ _ h => drawn_mono D (hc h))

/-- **Kleene form.** For a finitary rule and response, the self-consistent configuration is
exactly the union of the build from the cone alone. -/
theorem lfp_eq_iUnion_build (hD : ChainUnion D) (hR : ChainUnion Rsp) :
    OrderHom.lfp (stepMap D Rsp) = ⋃ k, traj D Rsp ∅ k := by
  apply le_antisymm
  · apply OrderHom.lfp_le
    show stepMap D Rsp (⋃ k, traj D Rsp ∅ k) ⊆ ⋃ k, traj D Rsp ∅ k
    rw [step_chainUnion D Rsp hD hR _ (build_monotone D Rsp)]
    intro q hq
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hq
    refine Set.mem_iUnion.2 ⟨k + 1, ?_⟩
    unfold traj
    rw [Function.iterate_succ_apply']
    exact hk
  · exact Set.iUnion_subset (fun k => traj_le_lfp D Rsp (Set.empty_subset _) k)

/-- **The build's gap converges to the self-consistent gap** (from below). -/
theorem build_gap_tendsto (hD : ChainUnion D) (hR : ChainUnion Rsp)
    (hfin : volume (drawn D (OrderHom.lfp (stepMap D Rsp))) ≠ ⊤) :
    Tendsto (fun k => gapOf D (traj D Rsp ∅ k)) atTop
      (𝓝 (gapOf D (OrderHom.lfp (stepMap D Rsp)))) := by
  have hU : drawn D (OrderHom.lfp (stepMap D Rsp)) = ⋃ k, drawn D (traj D Rsp ∅ k) := by
    rw [lfp_eq_iUnion_build D Rsp hD hR, drawn_chainUnion D hD _ (build_monotone D Rsp)]
  have hmono : Monotone (fun k => drawn D (traj D Rsp ∅ k)) :=
    fun _ _ h => drawn_mono D (build_monotone D Rsp h)
  have hvol := tendsto_measure_iUnion_atTop (μ := volume) hmono
  rw [← hU] at hvol
  have hreal := (ENNReal.tendsto_toReal hfin).comp hvol
  exact hreal.sub_const (Real.pi / 3)

/-- **One-sided attraction.** Every configuration at or below the self-consistent one (any
erasure of its places) is drawn back: its gap converges to the self-consistent gap. -/
theorem attracts_below (hD : ChainUnion D) (hR : ChainUnion Rsp)
    (hfin : volume (drawn D (OrderHom.lfp (stepMap D Rsp))) ≠ ⊤)
    {X₀ : Set Point} (h₀ : X₀ ⊆ OrderHom.lfp (stepMap D Rsp)) :
    Tendsto (fun k => gapOf D (traj D Rsp X₀ k)) atTop
      (𝓝 (gapOf D (OrderHom.lfp (stepMap D Rsp)))) := by
  have hfinX : ∀ k, volume (drawn D (traj D Rsp X₀ k)) ≠ ⊤ := fun k =>
    ne_top_of_le_ne_top hfin (measure_mono (drawn_mono D (traj_le_lfp D Rsp h₀ k)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (build_gap_tendsto D Rsp hD hR hfin)
    tendsto_const_nhds (fun k => ?_) (fun k => ?_)
  · exact gap_le_of_drawn_subset D (drawn_mono D (build_le_traj D Rsp X₀ k)) (hfinX k)
  · exact gap_le_of_drawn_subset D (drawn_mono D (traj_le_lfp D Rsp h₀ k)) hfin

/-- **One-sided attraction, place by place.** Every place of the self-consistent configuration is
eventually occupied for good by any trajectory started below it. -/
theorem attracts_below_places (hD : ChainUnion D) (hR : ChainUnion Rsp)
    {X₀ : Set Point} (q : Point) (hq : q ∈ OrderHom.lfp (stepMap D Rsp)) :
    ∃ K, ∀ k, K ≤ k → q ∈ traj D Rsp X₀ k := by
  rw [lfp_eq_iUnion_build D Rsp hD hR] at hq
  obtain ⟨K, hK⟩ := Set.mem_iUnion.1 hq
  exact ⟨K, fun k hk => build_le_traj D Rsp X₀ k (build_monotone D Rsp hk hK)⟩

/-! ## Multi-agent form (product lattice, ADDED) -/

/-- ADDED: each agent `g` responds to the state space all agents draw together. -/
def jointStep {G : Type*} (Rs : G → Set Point →o Set Point) : (G → Set Point) →o (G → Set Point) where
  toFun X g := Rs g (drawn D (⋃ h, X h))
  monotone' := fun _ _ hXY g =>
    (Rs g).monotone (drawn_mono D (Set.iUnion_mono fun h => hXY h))

/-- A joint self-consistent configuration exists. -/
theorem joint_self_consistent {G : Type*} (Rs : G → Set Point →o Set Point) :
    jointStep D Rs (OrderHom.lfp (jointStep D Rs)) = OrderHom.lfp (jointStep D Rs) :=
  OrderHom.map_lfp _

end

/-! ## 6. Non-vacuity: the convex hull and a two-deposit build -/

section Models

noncomputable section

/-- Two sample places at the material end, four units from the axis, a quarter-turn apart. -/
def ptA : Point := (EuclideanSpace.single 0 4, 0)
def ptB : Point := (EuclideanSpace.single 1 4, 0)

@[simp] theorem ptA_c0 : ptA.1 0 = 4 := by simp [ptA]
@[simp] theorem ptA_c1 : ptA.1 1 = 0 := by simp [ptA]
@[simp] theorem ptB_c0 : ptB.1 0 = 0 := by simp [ptB]
@[simp] theorem ptB_c1 : ptB.1 1 = 4 := by simp [ptB]

theorem ptA_ne_ptB : ptA ≠ ptB := by
  intro h
  have := congrArg (fun q : Point => q.1 0) h
  simp at this

theorem coord_le_of_cone (i : Fin 2) {q : Point} (hq : q ∈ cone) : q.1 i ≤ 1 := by
  obtain ⟨h0, -, hx⟩ := hq
  have := PiLp.norm_apply_le q.1 i
  rw [Real.norm_eq_abs] at this
  linarith [le_abs_self (q.1 i)]

theorem convex_coord_le (i : Fin 2) (c : ℝ) : Convex ℝ {q : Point | q.1 i ≤ c} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul] at hx hy ⊢
  have e : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
  nlinarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]

theorem not_mem_hull_of_coord (i : Fin 2) (S : Set Point) (hS : ∀ q ∈ S, q.1 i ≤ 1) {p : Point}
    (hp : 1 < p.1 i) : p ∉ convexHull ℝ (S ∪ cone) := by
  intro hmem
  have hsub : convexHull ℝ (S ∪ cone) ⊆ {q : Point | q.1 i ≤ 1} :=
    convexHull_min (Set.union_subset (fun q hq => hS q hq) (fun q hq => coord_le_of_cone i hq))
      (convex_coord_le i 1)
  have := hsub hmem
  simp only [Set.mem_ofPred_eq] at this
  linarith

/-- The convex hull is a closure-type rule: one instance of the class (not selected). -/
def hull : Rule := convexHull ℝ

theorem hull_drawn (X : Set Point) : drawn hull X = convexHull ℝ (X ∪ cone) := rfl

/-- The convex hull is finitary: it passes to unions of increasing sequences. -/
theorem hull_chainUnion : ChainUnion hull := by
  intro c hc
  apply le_antisymm
  · apply convexHull_min (Set.iUnion_mono fun k => subset_convexHull ℝ (c k))
    exact Directed.convex_iUnion (fun i j => ⟨max i j,
      convexHull_mono (hc (le_max_left i j)), convexHull_mono (hc (le_max_right i j))⟩)
      (fun _ => convex_convexHull ℝ _)
  · exact Set.iUnion_subset fun k => convexHull_mono (Set.subset_iUnion c k)

/-- **Joint residual is real (convex hull).** The midpoint of `A` and `B` is enclosed when both
are expressed, but by neither alone, and it is not in the cone. -/
def ptT : Point := (1 / 2 : ℝ) • ptA + (1 / 2 : ℝ) • ptB

@[simp] theorem ptT_c0 : ptT.1 0 = 2 := by
  simp [ptT, Prod.fst_add, Prod.smul_fst, PiLp.add_apply, PiLp.smul_apply]; norm_num
@[simp] theorem ptT_c1 : ptT.1 1 = 2 := by
  simp [ptT, Prod.fst_add, Prod.smul_fst, PiLp.add_apply, PiLp.smul_apply]; norm_num

theorem joint_residual_hull :
    ptT ∈ drawn hull ({ptA} ∪ {ptB}) ∧ ptT ∉ drawn hull {ptA} ∧ ptT ∉ drawn hull {ptB} ∧
      ptT ∉ cone := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hull_drawn]
    apply segment_subset_convexHull (x := ptA) (y := ptB)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr rfl)
    · exact ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
  · rw [hull_drawn]
    refine not_mem_hull_of_coord 1 {ptA} (fun q hq => ?_) (by rw [ptT_c1]; norm_num)
    rw [Set.mem_singleton_iff.1 hq, ptA_c1]; norm_num
  · rw [hull_drawn]
    refine not_mem_hull_of_coord 0 {ptB} (fun q hq => ?_) (by rw [ptT_c0]; norm_num)
    rw [Set.mem_singleton_iff.1 hq, ptB_c0]; norm_num
  · intro h
    have := coord_le_of_cone 0 h
    rw [ptT_c0] at this; norm_num at this

/-- **A genuine monotone 2-cycle under the convex hull.** -/
theorem hull_swap_cycle :
    stepMap hull (swapRsp {ptA} {ptB}) {ptA} = {ptB} ∧
      stepMap hull (swapRsp {ptA} {ptB}) {ptB} = {ptA} := by
  apply swap_cycle
  · intro h
    have hb := h (Set.mem_singleton ptB)
    rw [hull_drawn] at hb
    refine not_mem_hull_of_coord 1 {ptA} (fun q hq => ?_) (by rw [ptB_c1]; norm_num) hb
    rw [Set.mem_singleton_iff.1 hq, ptA_c1]; norm_num
  · intro h
    have ha := h (Set.mem_singleton ptA)
    rw [hull_drawn] at ha
    refine not_mem_hull_of_coord 0 {ptB} (fun q hq => ?_) (by rw [ptA_c0]; norm_num) ha
    rw [Set.mem_singleton_iff.1 hq, ptB_c0]; norm_num

/-- ADDED model of positive coordination: a place at `A` is always expressed; a trace at `A`
in the state space stimulates an expression at `B`. -/
def depositRsp : Set Point →o Set Point where
  toFun S := {q | q = ptA ∨ (q = ptB ∧ ptA ∈ S)}
  monotone' := fun _ _ h _ hq => hq.imp id (fun h' => ⟨h'.1, h h'.2⟩)

theorem depositRsp_chain : ChainUnion depositRsp := by
  intro c _
  ext q
  constructor
  · intro hq
    have hq' : q = ptA ∨ (q = ptB ∧ ptA ∈ ⋃ k, c k) := hq
    rcases hq' with h | ⟨h1, hA⟩
    · exact Set.mem_iUnion.2 ⟨0, Or.inl h⟩
    · obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hA
      exact Set.mem_iUnion.2 ⟨k, Or.inr ⟨h1, hk⟩⟩
  · intro hq
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hq
    have hk' : q = ptA ∨ (q = ptB ∧ ptA ∈ c k) := hk
    rcases hk' with h | ⟨h1, hA⟩
    · exact Or.inl h
    · exact Or.inr ⟨h1, Set.mem_iUnion.2 ⟨k, hA⟩⟩

theorem ptA_not_in_drawn_empty : ptA ∉ drawn hull ∅ := by
  rw [hull_drawn]
  exact not_mem_hull_of_coord 0 ∅ (fun q hq => absurd hq (Set.notMem_empty q))
    (by rw [ptA_c0]; norm_num)

/-- The two-deposit build: nothing, then `{A}`, then `{A, B}`, which is self-consistent and is
the least self-consistent configuration. The response genuinely depends on the medium. -/
theorem deposit_build :
    traj hull depositRsp ∅ 1 = {ptA} ∧ traj hull depositRsp ∅ 2 = {ptA, ptB} ∧
      stepMap hull depositRsp {ptA, ptB} = {ptA, ptB} ∧
      OrderHom.lfp (stepMap hull depositRsp) = {ptA, ptB} ∧
      depositRsp (drawn hull ∅) ≠ depositRsp (drawn hull {ptA}) := by
  have h1 : traj hull depositRsp ∅ 1 = {ptA} := by
    rw [traj_succ, traj_zero]
    ext q
    simp only [depositRsp, OrderHom.coe_mk, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro (h | ⟨-, h⟩)
      · exact h
      · exact absurd h ptA_not_in_drawn_empty
    · intro h; exact Or.inl h
  have hfix : stepMap hull depositRsp {ptA, ptB} = {ptA, ptB} := by
    ext q
    simp only [stepMap, depositRsp, OrderHom.coe_mk, Set.mem_ofPred_eq, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    have : ptA ∈ drawn hull {ptA, ptB} := subset_drawn hull _ (Set.mem_insert _ _)
    constructor
    · rintro (h | ⟨h, -⟩)
      · exact Or.inl h
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr ⟨h, this⟩
  have h2 : traj hull depositRsp ∅ 2 = {ptA, ptB} := by
    rw [traj_succ, h1]
    ext q
    simp only [depositRsp, OrderHom.coe_mk, Set.mem_ofPred_eq, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    have : ptA ∈ drawn hull {ptA} := subset_drawn hull _ (Set.mem_singleton _)
    constructor
    · rintro (h | ⟨h, -⟩)
      · exact Or.inl h
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr ⟨h, this⟩
  refine ⟨h1, h2, hfix, ?_, ?_⟩
  · apply le_antisymm (OrderHom.lfp_le_fixed _ hfix)
    rw [← h2]
    exact traj_le_lfp hull depositRsp (Set.empty_subset _) 2
  · intro h
    have hB : ptB ∈ depositRsp (drawn hull {ptA}) :=
      Or.inr ⟨rfl, subset_drawn hull _ (Set.mem_singleton _)⟩
    rw [← h] at hB
    rcases hB with hB | ⟨-, hB⟩
    · exact ptA_ne_ptB hB.symm
    · exact ptA_not_in_drawn_empty hB

/-- The cone is bounded (it lies in the unit ball of the product norm). -/
theorem cone_bounded : Bornology.IsBounded cone := by
  refine (Metric.isBounded_closedBall (x := (0 : Point)) (r := 1)).subset ?_
  intro q hq
  obtain ⟨h0, h1, hx⟩ := hq
  rw [mem_closedBall_zero_iff, Prod.norm_def, Real.norm_eq_abs]
  exact max_le (by linarith) (abs_le.2 ⟨by linarith, h1⟩)

/-- Under the convex hull, any bounded configuration has a finite-volume state space, so the
finiteness hypotheses above are met. -/
theorem hull_finite {X : Set Point} (hX : Bornology.IsBounded X) :
    volume (drawn hull X) ≠ ⊤ := by
  rw [hull_drawn]
  exact (isBounded_convexHull.2 (hX.union cone_bounded)).measure_lt_top.ne

/-- The two-deposit model satisfies every hypothesis of the attraction theorem, so its
conclusion is not vacuous. -/
theorem deposit_attracts {X₀ : Set Point} (h₀ : X₀ ⊆ {ptA, ptB}) :
    Tendsto (fun k => gapOf hull (traj hull depositRsp X₀ k)) atTop
      (𝓝 (gapOf hull {ptA, ptB})) := by
  have hl := (deposit_build).2.2.2.1
  have hfin : volume (drawn hull (OrderHom.lfp (stepMap hull depositRsp))) ≠ ⊤ := by
    rw [hl]
    exact hull_finite (Set.Finite.isBounded (Set.toFinite _))
  have := attracts_below hull depositRsp hull_chainUnion depositRsp_chain hfin (X₀ := X₀)
    (by rw [hl]; exact h₀)
  rwa [hl] at this

end

end Models

#print axioms silent_iff_mem
#print axioms drawn_eq_of_silence
#print axioms mem_drawn_iff_probe
#print axioms steer_certifies_outside
#print axioms exposed_iff
#print axioms ratchet_up_gap
#print axioms window_L3_nonpos_after_ratchet
#print axioms window_L3_nonneg_after_ratchet
#print axioms positive_needs_erasure_before
#print axioms cycle_comparable
#print axioms cycle_step_enclosed_fixed
#print axioms swap_cycle
#print axioms lfp_eq_iUnion_build
#print axioms build_gap_tendsto
#print axioms attracts_below
#print axioms attracts_below_places
#print axioms joint_self_consistent
#print axioms hull_chainUnion
#print axioms joint_residual_hull
#print axioms hull_swap_cycle
#print axioms deposit_build
#print axioms deposit_attracts

end Obelisk.Deep.F5
