import ObeliskV6.Analysis.Information.Shannon

/-!
# Games — communication bounds the dependence agents can create

Mathlib. Natural logarithm (one bit is `log 2`). Two agents hold readings `a ∈ A`, `b ∈ B` with joint
law `P`; their shared information is `I(P) = sharedInfo P` (`ObeliskV6.Analysis.Information.Shannon`).

**One message.** Alice sends Bob a message `m = f(a)` computed from her own view; Bob's view becomes
`(b, m)`. The new law is `send f P (a, (b, m)) = [f a = m] P(a, b)`.
* `send_gain`: `I(send f P) = I(P) + H(M | B)`, where `H(M | B) = Σ_{b,m} Q(b,m) log(c(b)/Q(b,m))`
  with `Q` the law of `(b, m)` and `c` the law of `b` (exactly, for every law).
* `condEnt_le`: `H(M | B) ≤ log |M|` (Gibbs).
* `send_le`: so **one message from an alphabet `M` raises the shared information by at most
  `log |M|`**; one bit by at most `log 2`.
* `swap_sharedInfo`: shared information does not see which agent is first, so the same holds for
  Bob's messages to Alice (`reply_le`).

**A protocol.** `Reach s t c`: stage `t` is reached from stage `s` by `c` one-bit messages, each sent
by either agent as a function of its current view (`Stage` bundles the two view types and the law).
* `protocol_le`: **`I(t) ≤ I(s) + c log 2`**: after `c` exchanged bits, with arbitrary local
  computation, the agents' shared information has grown by at most `c` bits. Local processing never
  raises it (`Shannon.sharedInfo_push_le`), so any final outputs computed from the views obey the
  same bound.
* `bound_sharp`: the bound is attained: from independent fair bits (`I = 0`), Alice sending her bit
  gives `I = log 2`.
-/

namespace ObeliskV6.Analysis.Games.Communication

open Finset Real ObeliskV6.Analysis.Information.Shannon

noncomputable section

set_option linter.unusedSectionVars false

variable {A B M : Type*} [Fintype A] [Fintype B] [Fintype M] [DecidableEq M]

/-- Alice sends `m = f a`; Bob's view becomes `(b, m)`. -/
def send (f : A → M) (P : A × B → ℝ) : A × (B × M) → ℝ :=
  fun z => if f z.1 = z.2.2 then P (z.1, z.2.1) else 0

/-- The law of Bob's new view `(b, m)`. -/
def Q (f : A → M) (P : A × B → ℝ) (b : B) (m : M) : ℝ := ∑ a, if f a = m then P (a, b) else 0

/-- Summing against `send` collapses the message to `f a`. -/
theorem sum_send (f : A → M) (P : A × B → ℝ) (h : A × (B × M) → ℝ) :
    ∑ z, send f P z * h z = ∑ z : A × B, P z * h (z.1, (z.2, f z.1)) := by
  simp only [send, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single (f a)]
  · simp
  · intro m _ hm; simp [Ne.symm hm]
  · simp

theorem rowTot_send (f : A → M) (P : A × B → ℝ) (a : A) : rowTot (send f P) a = rowTot P a := by
  simp only [rowTot, send, Fintype.sum_prod_type]
  refine sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single (f a)] <;> simp (config := { contextual := true }) [eq_comm]

theorem colTot_send (f : A → M) (P : A × B → ℝ) (b : B) (m : M) :
    colTot (send f P) (b, m) = Q f P b m := by
  simp only [colTot, send, Q]

theorem grand_send (f : A → M) (P : A × B → ℝ) : grand (send f P) = grand P := by
  have := sum_send f P (fun _ => 1)
  simp only [mul_one] at this
  simpa [grand] using this

theorem sum_Q (f : A → M) (P : A × B → ℝ) (b : B) : ∑ m, Q f P b m = colTot P b := by
  simp only [Q, colTot]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (f a)] <;> simp (config := { contextual := true }) [eq_comm]

theorem le_Q (f : A → M) {P : A × B → ℝ} (hP : ∀ z, 0 ≤ P z) (a : A) (b : B) :
    P (a, b) ≤ Q f P b (f a) := by
  unfold Q
  have := Finset.single_le_sum (f := fun a' => if f a' = f a then P (a', b) else 0)
    (fun a' _ => by split <;> [exact hP _; exact le_rfl]) (mem_univ a)
  simpa using this

theorem Q_nonneg (f : A → M) {P : A × B → ℝ} (hP : ∀ z, 0 ≤ P z) (b : B) (m : M) :
    0 ≤ Q f P b m :=
  sum_nonneg fun a _ => by split <;> [exact hP _; exact le_rfl]

/-- `H(M | B)` for the message law. -/
def condMsg (f : A → M) (P : A × B → ℝ) : ℝ :=
  ∑ b, ∑ m, Q f P b m * Real.log (colTot P b / Q f P b m)

/-- **One message adds exactly `H(M | B)`.** -/
theorem send_gain (f : A → M) {P : A × B → ℝ} (hP : ∀ z, 0 ≤ P z) :
    sharedInfo (send f P) = sharedInfo P + condMsg f P := by
  have hg := grand_send f P
  unfold sharedInfo relEnt productPart
  rw [sum_send f P (fun z => Real.log (send f P z / (rowTot (send f P) z.1 * colTot (send f P) z.2 /
    grand (send f P))))]
  -- `send f P (a, (b, f a)) = P (a, b)`
  have hs : ∀ z : A × B, send f P (z.1, (z.2, f z.1)) = P z := fun z => by simp [send]
  simp only [hs, rowTot_send, colTot_send, hg]
  -- the difference, term by term
  have key : ∀ z : A × B, P z * Real.log (P z / (rowTot P z.1 * Q f P z.2 (f z.1) / grand P)) =
      P z * Real.log (P z / (rowTot P z.1 * colTot P z.2 / grand P)) +
        P z * Real.log (colTot P z.2 / Q f P z.2 (f z.1)) := by
    intro z
    rcases (hP z).lt_or_eq with hz | hz
    · have hr : 0 < rowTot P z.1 := lt_of_lt_of_le hz (le_rowTot hP z)
      have hc : 0 < colTot P z.2 := lt_of_lt_of_le hz (le_colTot hP z)
      have hq : 0 < Q f P z.2 (f z.1) := lt_of_lt_of_le hz (le_Q f hP z.1 z.2)
      have hG : 0 < grand P := lt_of_lt_of_le hz (le_grand hP z)
      rw [← mul_add, ← Real.log_mul (by positivity) (by positivity)]
      congr 2
      field_simp
    · rw [← hz]; simp
  rw [sum_congr rfl fun z _ => key z, sum_add_distrib]
  congr 1
  -- regroup `Σ_{a,b} P(a,b) log(c b / Q b (f a))` by the message
  unfold condMsg
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine sum_congr rfl fun b _ => ?_
  simp only [Q, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (f a)]
  · simp
  · intro m _ hm; simp [Ne.symm hm]
  · simp

/-- **`H(M | B) ≤ log |M|`.** -/
theorem condMsg_le (f : A → M) {P : A × B → ℝ} (hP : ∀ z, 0 ≤ P z) (hg : grand P = 1) :
    condMsg f P ≤ Real.log (Fintype.card M) := by
  have hb : ∀ b, ∑ m, Q f P b m * Real.log (colTot P b / Q f P b m) ≤
      colTot P b * Real.log (Fintype.card M) := by
    intro b
    rcases (show 0 ≤ colTot P b from sum_nonneg fun a _ => hP _).lt_or_eq with hc | hc
    · have hM : (0 : ℝ) < Fintype.card M := by
        have : Nonempty M := by
          by_contra hne
          rw [not_nonempty_iff] at hne
          have : ∑ m, Q f P b m = 0 := by simp
          rw [sum_Q] at this; linarith
        exact_mod_cast Fintype.card_pos
      -- Gibbs against the uniform split of `c b` over `M`
      have hG := relEnt_nonneg (p := fun m => Q f P b m) (q := fun _ => colTot P b / Fintype.card M)
        (Q_nonneg f hP b) (fun _ => by positivity) (fun _ _ => by positivity)
        (by rw [sum_Q]; simp [sum_const, card_univ]; field_simp)
      unfold relEnt at hG
      simp only at hG
      have : ∀ m, Q f P b m * Real.log (colTot P b / Q f P b m) =
          Q f P b m * Real.log (Fintype.card M) -
            Q f P b m * Real.log (Q f P b m / (colTot P b / Fintype.card M)) := by
        intro m
        rcases (Q_nonneg f hP b m).lt_or_eq with hq | hq
        · rw [← mul_sub, ← Real.log_div (by positivity) (by positivity)]
          congr 2; field_simp
        · rw [← hq]; simp
      rw [sum_congr rfl fun m _ => this m, sum_sub_distrib, ← sum_mul, sum_Q]
      linarith
    · have hq : ∀ m, Q f P b m = 0 := by
        intro m
        have h0 := sum_Q f P b
        rw [← hc] at h0
        exact (sum_eq_zero_iff_of_nonneg fun m _ => Q_nonneg f hP b m).1 h0 m (mem_univ m)
      simp [hq, ← hc]
  calc condMsg f P ≤ ∑ b, colTot P b * Real.log (Fintype.card M) := sum_le_sum fun b _ => hb b
    _ = Real.log (Fintype.card M) := by
      rw [← sum_mul]
      have : ∑ b, colTot P b = grand P := by
        simp only [colTot, grand, Fintype.sum_prod_type]; rw [Finset.sum_comm]
      rw [this, hg, one_mul]

/-- **One message from `M` adds at most `log |M|`.** -/
theorem send_le (f : A → M) {P : A × B → ℝ} (hP : ∀ z, 0 ≤ P z) (hg : grand P = 1) :
    sharedInfo (send f P) ≤ sharedInfo P + Real.log (Fintype.card M) := by
  rw [send_gain f hP]; linarith [condMsg_le f hP hg]

/-! ## Either agent may speak -/

/-- The law with the two agents exchanged. -/
def swapL (P : A × B → ℝ) : B × A → ℝ := fun z => P (z.2, z.1)

theorem grand_swap (P : A × B → ℝ) : grand (swapL P) = grand P := by
  simp only [grand, swapL]
  exact Equiv.sum_comp (Equiv.prodComm B A) P

theorem swap_sharedInfo (P : A × B → ℝ) : sharedInfo (swapL P) = sharedInfo P := by
  unfold sharedInfo relEnt productPart swapL
  have hr : ∀ b, rowTot (fun z : B × A => P (z.2, z.1)) b = colTot P b := fun b => rfl
  have hc : ∀ a, colTot (fun z : B × A => P (z.2, z.1)) a = rowTot P a := fun a => rfl
  have hg : grand (fun z : B × A => P (z.2, z.1)) = grand P := grand_swap P
  simp only [hr, hc, hg]
  rw [← Equiv.sum_comp (Equiv.prodComm A B)]
  refine sum_congr rfl fun z _ => ?_
  simp [mul_comm]

/-- Bob replies with `m = g b`; Alice's view becomes `(a, m)`. -/
def reply (g : B → M) (P : A × B → ℝ) : (A × M) × B → ℝ := swapL (send g (swapL P))

theorem reply_le (g : B → M) {P : A × B → ℝ} (hP : ∀ z, 0 ≤ P z) (hg : grand P = 1) :
    sharedInfo (reply g P) ≤ sharedInfo P + Real.log (Fintype.card M) := by
  unfold reply
  rw [swap_sharedInfo]
  have h1 : ∀ z, 0 ≤ swapL P z := fun z => hP _
  have h2 : grand (swapL P) = 1 := by rw [grand_swap, hg]
  have := send_le g h1 h2
  rwa [swap_sharedInfo] at this

/-! ## A protocol -/

/-- A stage of a protocol: the two agents' view types and their joint law. -/
structure Stage where
  A : Type
  B : Type
  [fA : Fintype A]
  [fB : Fintype B]
  P : A × B → ℝ

attribute [instance] Stage.fA Stage.fB

/-- `Reach s t c`: `t` is reached from `s` by `c` one-bit messages, each from either agent. -/
inductive Reach : Stage → Stage → ℕ → Prop
  | refl (s : Stage) : Reach s s 0
  | alice {s t : Stage} {c : ℕ} (h : Reach s t c) (f : t.A → Bool) :
      Reach s ⟨t.A, t.B × Bool, t.P |> send f⟩ (c + 1)
  | bob {s t : Stage} {c : ℕ} (h : Reach s t c) (g : t.B → Bool) :
      Reach s ⟨t.A × Bool, t.B, t.P |> reply g⟩ (c + 1)

theorem reach_law {s t : Stage} {c : ℕ} (h : Reach s t c) (hP : ∀ z, 0 ≤ s.P z)
    (hg : grand s.P = 1) : (∀ z, 0 ≤ t.P z) ∧ grand t.P = 1 := by
  induction h with
  | refl => exact ⟨hP, hg⟩
  | alice h f ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨fun z => ?_, ?_⟩
    · simp only [send]; split <;> [exact h1 _; exact le_rfl]
    · simp only; rw [grand_send, h2]
  | bob h g ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨fun z => ?_, ?_⟩
    · simp only [reply, swapL, send]; split <;> [exact h1 _; exact le_rfl]
    · simp only [reply]
      rw [grand_swap, grand_send, grand_swap, h2]

/-- **`c` exchanged bits raise the shared information by at most `c` bits.** -/
theorem protocol_le {s t : Stage} {c : ℕ} (h : Reach s t c) (hP : ∀ z, 0 ≤ s.P z)
    (hg : grand s.P = 1) : sharedInfo t.P ≤ sharedInfo s.P + c * Real.log 2 := by
  induction h with
  | refl => simp
  | alice h f ih =>
    obtain ⟨h1, h2⟩ := reach_law h hP hg
    have := send_le f h1 h2
    simp only [Fintype.card_bool, Nat.cast_ofNat] at this
    push_cast
    linarith
  | bob h g ih =>
    obtain ⟨h1, h2⟩ := reach_law h hP hg
    have := reply_le g h1 h2
    simp only [Fintype.card_bool, Nat.cast_ofNat] at this
    push_cast
    linarith

/-! ## The bound is attained -/

/-- Two independent fair bits. -/
def fair : Bool × Bool → ℝ := fun _ => 1 / 4

/-- **Sharp**: Alice sending her fair bit creates exactly one bit of shared information. -/
theorem bound_sharp : sharedInfo fair = 0 ∧ sharedInfo (send id fair) = Real.log 2 := by
  have hP : ∀ z, 0 ≤ fair z := fun _ => by norm_num [fair]
  have h0 : sharedInfo fair = 0 := by
    unfold sharedInfo relEnt productPart
    simp [fair, rowTot, colTot, grand]
    norm_num
  refine ⟨h0, ?_⟩
  rw [send_gain id hP, h0, zero_add]
  unfold condMsg Q
  simp [fair, colTot]
  ring

end

end ObeliskV6.Analysis.Games.Communication
