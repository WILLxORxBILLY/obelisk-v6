import ObeliskV6.Bridges.LagrangianCount

/-!
# Join: the bosonic boundaries on `n` cells number `∏_{i=0}^{n−1} (2^i + 1)`

Lean core only. Continues `Bridges.LagrangianCount` (same coding of words and sets).

**Setting.** A word `⊗ᵢ X^{aᵢ} Z^{bᵢ}` squares to `(−1)^{q(v)} I` with `q(v) = Σᵢ aᵢ bᵢ` mod 2
(`Bridges.SpinBoundary.word_square` on one cell; `Bridges.ManyCells` uses the same `q` for the
bosonic count at two cells). Here `q` is `qf n v` on the coded word. A maximal commuting set is
*bosonic* when every word in it squares to `+I`: `q` vanishes on it (`IsBos`). The others are the
fermionic boundaries.

**Theorems.**
* `qf_xor`: `q(v + w) = q(v) + q(w) + ω(v, w)`: the sign of the square is a quadratic refinement of
  the commutator form, on every number of cells (the step from one cell asked for at
  `Bridges.SpinBoundary`).
* `singular_count`: the words that square to `+I` number `2^(2n−1) + 2^(n−1)`
  (`2 · Z(n) = 4^n + 2^n`).
* `bos_count_succ`, `bos_count`: the bosonic maximal commuting sets number
  `∏_{i=0}^{n−1} (2^i + 1)`: `2` on one cell (`⟨X⟩`, `⟨Z⟩`), `6` on two (`ManyCells.bosonic_count`),
  `30` on three. So the fermionic boundaries number `∏_{i=1}^{n} (2^i + 1) − ∏_{i=0}^{n−1} (2^i + 1)`
  (`fermionic_count`): `1`, `9`, `105`.

**How.** As for `LagrangianCount`, with the transvections `x ↦ x + ω(u, x) u` for words `u` that
square to `−I`: exactly these keep `q` (`tv_qf`), and two of them carry any nonzero word squaring
to `+I` to `X` on the first cell (`transitive_bos`).
-/

namespace ObeliskV6.Bridges.BosonicCount

open ObeliskV6.Bridges.LagrangianCount

/-- The sign of the square on the first cell: `a₀ b₀`. -/
def q1 (v : Nat) : Bool := v.testBit 0 && v.testBit 1

/-- The sign of the square of a word on `n` cells: `Σᵢ aᵢ bᵢ`. -/
def qf : Nat → Nat → Bool
  | 0, _ => false
  | n + 1, v => q1 v ^^ qf n (v / 4)

theorem q1_xor (v w : Nat) : q1 (v ^^^ w) = (q1 v ^^ q1 w ^^ om1 v w) := by
  unfold q1 om1; rw [Nat.testBit_xor, Nat.testBit_xor]
  cases v.testBit 0 <;> cases v.testBit 1 <;> cases w.testBit 0 <;> cases w.testBit 1 <;> rfl

/-- **The sign of the square refines the commutator form.** -/
theorem qf_xor (n v w : Nat) : qf n (v ^^^ w) = (qf n v ^^ qf n w ^^ om n v w) := by
  induction n generalizing v w with
  | zero => rfl
  | succ n ih =>
    simp only [qf, om]; rw [q1_xor, div4_xor, ih]
    cases q1 v <;> cases q1 w <;> cases om1 v w <;> cases qf n (v / 4) <;>
      cases qf n (w / 4) <;> cases om n (v / 4) (w / 4) <;> rfl

theorem qf_zero (n : Nat) : qf n 0 = false := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [qf]; rw [Nat.zero_div, ih]; rfl

theorem qf_four (n x p : Nat) (hp : p < 4) : qf (n + 1) (4 * x + p) = (q1 p ^^ qf n x) := by
  simp only [qf]; rw [div_four x p hp]
  unfold q1; rw [testBit_low x p hp 0 (by decide), testBit_low x p hp 1 (by decide)]

/-! ## Bosonic sets -/

def IsBos (n : Nat) (l : List Bool) : Prop :=
  IsLag n l ∧ ∀ v, v < 4 ^ n → mem l v = true → qf n v = false

instance (n : Nat) (l : List Bool) : Decidable (IsBos n l) := by
  unfold IsBos; exact inferInstance

/-- A map keeping both forms. -/
structure OSymp (n : Nat) extends Symp n where
  qf_f : ∀ v, v < 4 ^ n → qf n (f v) = qf n v

theorem OSymp.qf_g {n : Nat} (σ : OSymp n) (v : Nat) (hv : v < 4 ^ n) :
    qf n (σ.g v) = qf n v := by
  rw [← σ.qf_f _ (σ.g_lt v hv), σ.fg v hv]

def OSymp.comp {n : Nat} (σ τ : OSymp n) : OSymp n where
  toSymp := σ.toSymp.comp τ.toSymp
  qf_f := fun v hv => by
    show qf n (σ.f (τ.f v)) = qf n v
    rw [σ.qf_f _ (τ.f_lt v hv), τ.qf_f v hv]

def OSymp.id (n : Nat) : OSymp n where
  toSymp := Symp.id n
  qf_f := fun _ _ => rfl

def OSymp.inv {n : Nat} (σ : OSymp n) : OSymp n where
  toSymp := σ.toSymp.inv
  qf_f := fun v hv => σ.qf_g v hv

/-- A transvection by a word squaring to `−I` keeps the sign of the square. -/
theorem tv_qf (n u x : Nat) (hu : qf n u = true) : qf n (tv n u x) = qf n x := by
  unfold tv
  cases h : om n u x
  · rfl
  · simp only [↓reduceIte]
    rw [qf_xor, hu, om_symm, h]; cases qf n x <;> rfl

def tvO (n u : Nat) (hu : u < 4 ^ n) (hq : qf n u = true) : OSymp n where
  toSymp := tvS n u hu
  qf_f := fun x _ => tv_qf n u x hq

theorem act_bos {n : Nat} (σ : OSymp n) (l : List Bool) (h : IsBos n l) :
    IsBos n (act σ.toSymp l) := by
  refine ⟨act_lag σ.toSymp l h.1, fun v hv hvS => ?_⟩
  rw [mem_act _ l v hv] at hvS
  rw [← σ.qf_g v hv]
  exact h.2 _ (σ.g_lt v hv) hvS

/-- **Two orthogonal transvections carry any nonzero word squaring to `+I` to `X` on the first
cell.** -/
theorem transitive_bos (n v : Nat) (hv : v < 4 ^ (n + 1)) (h0 : v ≠ 0) (hq : qf (n + 1) v = false) :
    ∃ σ : OSymp (n + 1), σ.f v = 1 := by
  have hpos := Nat.pow_pos (n := n) (show 0 < 4 by decide)
  have h1 : (1 : Nat) < 4 ^ (n + 1) := by rw [four_pow_succ]; omega
  have h2 : (2 : Nat) < 4 ^ (n + 1) := by rw [four_pow_succ]; omega
  have step : ∀ x y, x < 4 ^ (n + 1) → y < 4 ^ (n + 1) → qf (n + 1) x = false →
      qf (n + 1) y = false → om (n + 1) x y = true → ∃ σ : OSymp (n + 1), σ.f x = y := by
    intro x y hx hy hqx hqy hxy
    have hu : qf (n + 1) (x ^^^ y) = true := by rw [qf_xor, hqx, hqy, hxy]; rfl
    refine ⟨tvO (n + 1) (x ^^^ y) (xor_lt _ x y hx hy) hu, ?_⟩
    show tv (n + 1) (x ^^^ y) x = y
    have : om (n + 1) (x ^^^ y) x = true := by
      rw [om_xor_left, om_self, om_symm]; simpa using hxy
    rw [tv_moves _ _ _ this, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  have q1' : qf (n + 1) 1 = false := by
    rw [show (1 : Nat) = 4 * 0 + 1 from rfl, qf_four n 0 1 (by decide), qf_zero]; rfl
  have q2' : qf (n + 1) 2 = false := by
    rw [show (2 : Nat) = 4 * 0 + 2 from rfl, qf_four n 0 2 (by decide), qf_zero]; rfl
  have h21 : om (n + 1) 2 1 = true := by
    rw [show (2 : Nat) = 4 * 0 + 2 from rfl, show (1 : Nat) = 4 * 0 + 1 from rfl,
      om_four n 0 0 2 1 (by decide) (by decide), om_zero_left]; rfl
  by_cases hv1 : v = 1
  · exact ⟨OSymp.id _, hv1⟩
  by_cases hom : om (n + 1) v 1 = true
  · exact step v 1 hv h1 hq q1' hom
  have hd := decomp v
  have hm : v % 4 < 4 := Nat.mod_lt _ (by decide)
  have hx : v / 4 < 4 ^ n := by rw [four_pow_succ] at hv; omega
  have hp : v % 4 = 0 ∨ v % 4 = 1 := by
    have e := om_four n (v / 4) 0 (v % 4) 1 hm (by decide)
    rw [← hd, show 4 * 0 + 1 = 1 from rfl, om_zero_right, om1_one _ hm] at e
    rw [e] at hom; simp at hom; omega
  rcases hp with hp | hp
  · -- `v = 4x`: go through `4y + 2`
    have hx0 : v / 4 ≠ 0 := by omega
    have hqx : qf n (v / 4) = false := by
      have := qf_four n (v / 4) (v % 4) hm
      rw [← hd, hp, hq] at this; simpa [q1] using this.symm
    obtain ⟨y0, hy0, hxy0⟩ := nondeg n (v / 4) hx hx0
    have : ∃ y, y < 4 ^ n ∧ om n (v / 4) y = true ∧ qf n y = false := by
      cases hqy : qf n y0
      · exact ⟨y0, hy0, hxy0, hqy⟩
      · refine ⟨y0 ^^^ v / 4, xor_lt n _ _ hy0 hx, ?_, ?_⟩
        · rw [om_xor_right, om_self, hxy0]; rfl
        · rw [qf_xor, hqy, hqx, om_symm, hxy0]; rfl
    obtain ⟨y, hy, hxy, hqy⟩ := this
    have hw : 4 * y + 2 < 4 ^ (n + 1) := by rw [four_pow_succ]; omega
    have hqw : qf (n + 1) (4 * y + 2) = false := by rw [qf_four n y 2 (by decide), hqy]; rfl
    have hvw : om (n + 1) v (4 * y + 2) = true := by
      rw [hd, om_four n _ _ _ _ hm (by decide), hp, hxy]; rfl
    have hw1 : om (n + 1) (4 * y + 2) 1 = true := by
      rw [show (1 : Nat) = 4 * 0 + 1 from rfl, om_four n _ _ _ _ (by decide) (by decide),
        om_zero_right]; rfl
    obtain ⟨σ, hσ⟩ := step v _ hv hw hq hqw hvw
    obtain ⟨τ, hτ⟩ := step _ 1 hw h1 hqw q1' hw1
    exact ⟨τ.comp σ, by show τ.f (σ.f v) = 1; rw [hσ, hτ]⟩
  · -- `v = 4x + 1`: go through `2`
    have hv2 : om (n + 1) v 2 = true := by
      rw [hd, show (2 : Nat) = 4 * 0 + 2 from rfl, om_four n _ _ _ _ hm (by decide), hp,
        om_zero_right]; rfl
    obtain ⟨σ, hσ⟩ := step v 2 hv h2 hq q2' hv2
    obtain ⟨τ, hτ⟩ := step 2 1 h2 h1 q2' q1' h21
    exact ⟨τ.comp σ, by show τ.f (σ.f v) = 1; rw [hσ, hτ]⟩

/-! ## The sets containing `X` on the first cell -/

theorem lift_bos (n : Nat) (l : List Bool) (h : IsBos n l) :
    IsBos (n + 1) (lift n l) ∧ mem (lift n l) 1 = true := by
  refine ⟨⟨(lift_lag n l h.1).1, fun v hv hvS => ?_⟩, (lift_lag n l h.1).2⟩
  have hm : v % 4 < 4 := Nat.mod_lt _ (by decide)
  have hx : v / 4 < 4 ^ n := by rw [four_pow_succ] at hv; omega
  rw [decomp v, mem_lift n l h.1.1 _ _ hm] at hvS
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hvS
  rw [decomp v, qf_four n _ _ hm, h.2 _ hx hvS.1]
  rcases (show v % 4 = 0 ∨ v % 4 = 1 by omega) with e | e <;> rw [e] <;> rfl

theorem down_bos (n : Nat) (l : List Bool) (h : IsBos (n + 1) l) (h1 : mem l 1 = true) :
    IsBos n (down n l) := by
  refine ⟨down_lag n l h.1 h1, fun x hx hxS => ?_⟩
  rw [mem_down n l x hx] at hxS
  have := h.2 (4 * x + 0) (by rw [four_pow_succ]; omega) hxS
  rw [qf_four n x 0 (by decide)] at this
  simpa [q1] using this

/-- The number of bosonic maximal commuting sets on `n` cells. -/
def bosCount (n : Nat) : Nat := (allBits (4 ^ n)).countP (fun l => decide (IsBos n l))

theorem count_one_bos (n : Nat) :
    (allBits (4 ^ (n + 1))).countP (fun l => decide (IsBos (n + 1) l) && mem l 1) = bosCount n := by
  unfold bosCount
  apply countP_bij _ _ (allBits_nodup _) (allBits_nodup _) _ _ (down n) (lift n)
  · intro l _ hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    exact ⟨mem_allBits _ _ (ofPred_length _ _), by simpa using down_bos n l hp.1 hp.2,
      lift_down n l hp.1.1 hp.2⟩
  · intro l _ hq
    simp only [decide_eq_true_eq] at hq
    refine ⟨mem_allBits _ _ (ofPred_length _ _), ?_, down_lift n l hq.1.1⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact lift_bos n l hq

theorem count_word_bos (n v : Nat) (hv : v < 4 ^ (n + 1)) (hv0 : v ≠ 0)
    (hq : qf (n + 1) v = false) :
    (allBits (4 ^ (n + 1))).countP (fun l => decide (IsBos (n + 1) l) && mem l v) = bosCount n := by
  rw [← count_one_bos]
  obtain ⟨σ, hσ⟩ := transitive_bos n v hv hv0 hq
  have hpos := Nat.pow_pos (n := n) (show 0 < 4 by decide)
  have hone : (1 : Nat) < 4 ^ (n + 1) := by rw [four_pow_succ]; omega
  have hg : σ.g 1 = v := by have := σ.gf v hv; rwa [hσ] at this
  apply countP_bij _ _ (allBits_nodup _) (allBits_nodup _) _ _ (act σ.toSymp) (act σ.inv.toSymp)
  · intro l hl hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    refine ⟨mem_allBits _ _ (ofPred_length _ _), ?_, act_inv σ.toSymp l (allBits_length _ l hl)⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨act_bos σ l hp.1, ?_⟩
    rw [mem_act _ l 1 hone, hg]; exact hp.2
  · intro l hl hq
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hq
    refine ⟨mem_allBits _ _ (ofPred_length _ _), ?_, act_inv σ.inv.toSymp l (allBits_length _ l hl)⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨act_bos σ.inv l hq.1, ?_⟩
    rw [mem_act _ l v hv]; show mem l (σ.f v) = true; rw [hσ]; exact hq.2

/-- A nonsingular word lies in no bosonic set. -/
theorem count_word_nonsingular (n v : Nat) (hv : v < 4 ^ n) (hq : qf n v = true) :
    (allBits (4 ^ n)).countP (fun l => decide (IsBos n l) && mem l v) = 0 := by
  rw [List.countP_eq_zero]
  intro l _ hl
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hl
  rw [hl.1.2 v hv hl.2] at hq; exact absurd hq (by decide)

/-! ## The words squaring to `+I` -/

/-- `Z(n)`: the words on `n` cells that square to `+I`. -/
def singCount (n : Nat) : Nat := cntR (4 ^ n) (fun v => !qf n v)

theorem cntR_not (M : Nat) (p : Nat → Bool) : cntR M p + cntR M (fun v => !p v) = M := by
  unfold cntR
  rw [← sumR_add, sumR_congr M _ (fun _ => 1) (fun v _ => by
    show (if p v = true then 1 else 0) + (if (!p v) = true then 1 else 0) = 1
    cases p v <;> rfl), sumR_const]; simp

theorem singular_succ (n : Nat) : singCount (n + 1) = 2 * singCount n + 4 ^ n := by
  unfold singCount cntR
  rw [four_pow_succ, sumR_four]
  have e : ∀ p, p < 3 → (sumR (4 ^ n) fun x => if (!qf (n + 1) (4 * x + p)) = true then 1 else 0) =
      sumR (4 ^ n) (fun x => if (!qf n x) = true then 1 else 0) := by
    intro p hp; apply sumR_congr; intro x _; rw [qf_four n x p (by omega)]
    have : q1 p = false := by
      rcases (show p = 0 ∨ p = 1 ∨ p = 2 by omega) with rfl | rfl | rfl <;> rfl
    rw [this]; cases qf n x <;> rfl
  have e3 : (sumR (4 ^ n) fun x => if (!qf (n + 1) (4 * x + 3)) = true then 1 else 0) =
      sumR (4 ^ n) (fun x => if qf n x = true then 1 else 0) := by
    apply sumR_congr; intro x _; rw [qf_four n x 3 (by decide)]
    cases qf n x <;> rfl
  have e0 := e 0 (by decide); simp only [Nat.add_zero] at e0
  rw [e0, e 1 (by decide), e 2 (by decide), e3]
  have := cntR_not (4 ^ n) (fun x => qf n x)
  unfold cntR at this
  have hb : (sumR (4 ^ n) fun v => if (fun v => !qf n v) v = true then 1 else 0) =
      sumR (4 ^ n) (fun x => if (!qf n x) = true then 1 else 0) := rfl
  have hb2 : (sumR (4 ^ n) fun v => if (fun x => qf n x) v = true then 1 else 0) =
      sumR (4 ^ n) (fun x => if qf n x = true then 1 else 0) := rfl
  have hb3 : (sumR (4 ^ n) fun v => if (fun v => !(fun x => qf n x) v) v = true then 1 else 0) =
      sumR (4 ^ n) (fun x => if (!qf n x) = true then 1 else 0) := rfl
  omega

/-- **The words squaring to `+I`:** `2 · Z(n) = 4^n + 2^n`. -/
theorem singular_count (n : Nat) : 2 * singCount n = 4 ^ n + 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [singular_succ, four_pow_succ, Nat.pow_succ]
    omega

/-! ## The count -/

/-- **The bosonic count grows by `2^n + 1`.** -/
theorem bos_count_succ (n : Nat) : bosCount (n + 1) = (2 ^ n + 1) * bosCount n := by
  have hpos := Nat.pow_pos (n := n) (show 0 < 2 by decide)
  have key := lsum_swap (allBits (4 ^ (n + 1))) (4 ^ (n + 1))
    (fun l v => decide (IsBos (n + 1) l) && mem l v && decide (v ≠ 0))
  obtain ⟨M, hM'⟩ : ∃ M, 4 ^ (n + 1) = M + 1 := ⟨4 ^ (n + 1) - 1, by
    have := Nat.pow_pos (n := n + 1) (show 0 < 4 by decide); omega⟩
  have hL : lsum (allBits (4 ^ (n + 1)))
      (fun l => cntR (4 ^ (n + 1)) (fun v => decide (IsBos (n + 1) l) && mem l v && decide (v ≠ 0))) =
      (2 ^ (n + 1) - 1) * bosCount (n + 1) := by
    unfold bosCount
    rw [← lsum_ite _ _ (fun l => cntR (4 ^ (n + 1)) (fun v => mem l v && decide (v ≠ 0)))
      (2 ^ (n + 1) - 1)]
    · congr 1; funext l
      cases decide (IsBos (n + 1) l)
      · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        unfold cntR; rw [sumR_const]; simp
      · simp only [Bool.true_and, ↓reduceIte]
    · intro l _ hl
      simp only [decide_eq_true_eq] at hl
      have hc := card_lag (n + 1) l hl.1
      have h0 := lag_zero (n + 1) l hl.1
      unfold card at hc
      rw [hM'] at hc ⊢
      rw [cntR_peel, h0] at hc
      simp only [ite_true] at hc
      omega
  have hR : sumR (4 ^ (n + 1)) (fun v => (allBits (4 ^ (n + 1))).countP
      (fun l => decide (IsBos (n + 1) l) && mem l v && decide (v ≠ 0))) =
      (singCount (n + 1) - 1) * bosCount n := by
    have e : ∀ v, v < 4 ^ (n + 1) → (allBits (4 ^ (n + 1))).countP
        (fun l => decide (IsBos (n + 1) l) && mem l v && decide (v ≠ 0)) =
        bosCount n * (if (!qf (n + 1) v && decide (v ≠ 0)) = true then 1 else 0) := by
      intro v hv
      by_cases h0 : v = 0
      · simp [h0]
      · cases hq : qf (n + 1) v
        · simp only [h0, Bool.not_false, decide_false, decide_not, Bool.true_and, ↓reduceIte,
            Nat.mul_one]
          refine Eq.trans ?_ (count_word_bos n v hv h0 hq)
          congr 1; funext l; simp
        · simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.mul_zero]
          refine Eq.trans ?_ (count_word_nonsingular (n + 1) v hv hq)
          congr 1; funext l; simp [h0]
    rw [sumR_congr _ _ _ e, sumR_mul]
    have hs : singCount (n + 1) = cntR (4 ^ (n + 1)) (fun v => !qf (n + 1) v && decide (v ≠ 0)) + 1 := by
      unfold singCount; rw [hM', cntR_peel]; rw [qf_zero]; rfl
    rw [hs, Nat.add_sub_cancel, Nat.mul_comm]; rfl
  rw [hL, hR] at key
  -- `Z(n+1) − 1 = (2^(n+1) − 1)(2^n + 1)`
  have hZ := singular_count (n + 1)
  have hfac : singCount (n + 1) - 1 = (2 ^ (n + 1) - 1) * (2 ^ n + 1) := by
    rw [four_pow_succ, Nat.pow_succ 2 n] at hZ
    have h4 : 4 ^ n = 2 ^ n * 2 ^ n := by rw [show (4 : Nat) = 2 * 2 from rfl, Nat.mul_pow]
    rw [h4] at hZ
    rw [Nat.pow_succ]
    generalize 2 ^ n = t at hpos hZ ⊢
    rcases t with _ | t
    · omega
    · have : singCount (n + 1) = (t + 1) * (2 * (t + 1) + 1) := by
        rw [Nat.mul_add, Nat.mul_one] at *
        grind
      rw [this]
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
      grind
  rw [hfac, Nat.mul_assoc] at key
  have hp : 0 < 2 ^ (n + 1) - 1 := by
    have : 2 ≤ 2 ^ (n + 1) := by rw [Nat.pow_succ]; omega
    omega
  exact Nat.eq_of_mul_eq_mul_left hp key

theorem bos_count_zero : bosCount 0 = 1 := by decide

/-- `∏_{i=0}^{n−1} (2^i + 1)`. -/
def bosTerm : Nat → Nat
  | 0 => 1
  | n + 1 => bosTerm n * (2 ^ n + 1)

/-- **The bosonic boundaries on `n` cells number `∏_{i=0}^{n−1} (2^i + 1)`.** -/
theorem bos_count (n : Nat) : bosCount n = bosTerm n := by
  induction n with
  | zero => exact bos_count_zero
  | succ n ih => rw [bos_count_succ, ih, bosTerm, Nat.mul_comm]

/-- The fermionic boundaries are the rest. -/
theorem fermionic_count (n : Nat) :
    (allBits (4 ^ n)).countP (fun l => decide (IsLag n l) && !decide (IsBos n l)) =
      prodTerm n - bosTerm n := by
  rw [← lag_count, ← bos_count]
  unfold lagCount bosCount
  have : ∀ L : List (List Bool),
      L.countP (fun l => decide (IsLag n l) && !decide (IsBos n l)) +
        L.countP (fun l => decide (IsBos n l)) = L.countP (fun l => decide (IsLag n l)) := by
    intro L
    induction L with
    | nil => rfl
    | cons l L ih =>
      simp only [List.countP_cons]
      by_cases hb : IsBos n l
      · have hl : IsLag n l := hb.1
        simp [hb, hl]; omega
      · by_cases hl : IsLag n l <;> simp [hb, hl] <;> omega
  have := this (allBits (4 ^ n))
  omega

theorem small_bos : bosTerm 1 = 2 ∧ bosTerm 2 = 6 ∧ bosTerm 3 = 30 ∧
    prodTerm 1 - bosTerm 1 = 1 ∧ prodTerm 2 - bosTerm 2 = 9 ∧ prodTerm 3 - bosTerm 3 = 105 := by
  decide

end ObeliskV6.Bridges.BosonicCount
