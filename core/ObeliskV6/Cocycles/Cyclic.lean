import ObeliskV6.Cocycles.Loop

/-!
# Cocycles — the 3-cocycle `h` on `ℤ/n`, every `n`

Layer `Cocycles`: Lean core only. This is Lemma 8, moved from `lemmas/Lemma8.lean` (§2–§5),
proofs unchanged. The instances are Lemma 0 (`n = 3`) and Lemma 5 §3 (`n = 2`).

Vocabulary: technical terms are used in the sense of `lemmas/DEFINITIONS.md` in this repository
(each with a quoted source and location). Terms it marks UNSOURCED appear only in passages
marked *reading*: physical interpretations, not defined or proved in this file.

Labels `a ∈ D = ℤ/n` (`Fin n`). The 3-cochain, in units of `1/n`, is `h(a,b,c) = −a·⌊(b+c)/n⌋`
(associativity data of `Vec^h_{ℤ/n}`, EGNO Ex. 2.3.8).

Proved for every `n` (general proofs, no case enumeration):
2. `loop_value`: `Σ_b h(a,b,c) = −a·c` exactly (`n ≥ 1`), from `#{b < n : b + c ≥ n} = c`.
3. `h_not_coboundary_at`, `h_not_coboundary` (`n ≥ 2`, integer `β`, compared mod `n`), and
   `h_not_coboundary_Q` (`n ≥ 2`, rational `β`, `h/n − δβ` integer-valued): `h` is not a coboundary.
4. `h_pentagon_exact`: the cocycle sum of `h` equals `−n·⌊(a+b)/n⌋·⌊(c+d)/n⌋` exactly, hence
   `h_pentagon`: it vanishes mod `n` (cocycle condition), every `n ≥ 1`.
5. Instances: `n = 3` recovers Lemma 0 (`lemma0_h`, `lemma0_pentagon`, `lemma0_loop`,
   `lemma0_not_coboundary`); `n = 2` gives `h = −ω` with Lemma 5's `ω = abc` (`lemma5_h`,
   `lemma5_omega_mod2`, `lemma5_not_coboundary_Q`). No case enumeration is used in the general
   proofs (`decide` appears there only for small integer facts); the instance identities are
   checked by `decide`.

Cited, not proved: the `n = 3` setting is Kapustin–Saulina's boundary example (arXiv:1008.0654,
§5.3). That every 3-cocycle with values in ℚ modulo ℤ is a multiple of `h/n` up to a coboundary is
proved downstream, in `ObeliskV6.Cocycles.Hexagon.cocycle_is_multiple_of_h`; here: `[h]` has exact
order `n` (`h_order_exact`).
-/
namespace ObeliskV6.Cocycles.Cyclic
open ObeliskV6.Sums ObeliskV6.Cocycles

variable {n : Nat}

/-! ## 2. The loop value -/

/-- `⌊(x+y)/n⌋`. -/
def Q (n x y : Nat) : Nat := (x + y) / n

/-- The boundary associator `h(a,b,c) = −a·⌊(b+c)/n⌋`, in units of `1/n`. -/
def h (a b c : Fin n) : Int := -((a.val : Int) * ((Q n b.val c.val : Nat) : Int))

theorem div_ind (n x : Nat) (hn : 0 < n) (hx : x < 2 * n) : x / n = if n ≤ x then 1 else 0 := by
  split
  · have e : x = (x - n) + n * 1 := by omega
    rw [e, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt (show x - n < n by omega)]
  · exact Nat.div_eq_of_lt (by omega)

/-- `#{i < m : i + c ≥ n} = m + c − n` (for `c ≤ n`); at `m = n` it is `c`. -/
theorem count_wrap (n c : Nat) (hc : c ≤ n) :
    ∀ m, S m (fun i => if n ≤ i + c then (1 : Int) else 0) = ((m + c - n : Nat) : Int) := by
  intro m
  induction m with
  | zero => show (0 : Int) = ((0 + c - n : Nat) : Int); omega
  | succ m ih =>
    show S m (fun i => if n ≤ i + c then (1 : Int) else 0) + (if n ≤ m + c then (1 : Int) else 0)
      = ((m + 1 + c - n : Nat) : Int)
    rw [ih]
    by_cases hm : n ≤ m + c
    · rw [if_pos hm]; omega
    · rw [if_neg hm]; omega

/-- **2. Value, every `n ≥ 1`.** `I_h(a,c) = −a·c` exactly (in units of `1/n`). -/
theorem loop_value (a c : Fin n) : loop h a c = -((a.val : Int) * c.val) := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt
  have e : S n (lift n (fun b => h a b c)) =
      S n (fun i => -(a.val : Int) * (if n ≤ i + c.val then (1 : Int) else 0)) :=
    S_ext (fun i hi => by
      rw [lift_pt _ i hi]
      show -((a.val : Int) * (((i + c.val) / n : Nat) : Int)) = _
      rw [div_ind n (i + c.val) hn (by omega)]
      by_cases hc : n ≤ i + c.val
      · rw [if_pos hc, if_pos hc]; omega
      · rw [if_neg hc, if_neg hc]; omega)
  have e2 : S n (fun i => -(a.val : Int) * (if n ≤ i + c.val then (1 : Int) else 0)) =
      -(a.val : Int) * S n (fun i => if n ≤ i + c.val then (1 : Int) else 0) :=
    S_mul n _ (fun i => if n ≤ i + c.val then (1 : Int) else 0)
  show S n (lift n (fun b => h a b c)) = _
  rw [e, e2, count_wrap n c.val (Nat.le_of_lt c.isLt) n]
  have : n + c.val - n = c.val := by omega
  rw [this, Int.neg_mul]

/-! ## 3. Not a coboundary -/

/-- **3a. Not a coboundary**, read at any `(a,c)` with `n ∤ a·c`. -/
theorem h_not_coboundary_at (a c : Fin n) (hac : ¬ ((n : Int) ∣ (a.val : Int) * c.val)) :
    ¬ ∃ β : Fin n → Fin n → Int, ∀ b, (h a b c - cob β a b c) % (n : Int) = 0 := by
  rintro ⟨β, hβ⟩
  have hd := fsum_dvd (n : Int) (fun b => h a b c - cob β a b c)
    (fun b => Int.dvd_of_emod_eq_zero (hβ b))
  have hz : fsum n (fun b => cob β a b c) = 0 := loop_kills_coboundary β a c
  have hv : fsum n (fun b => h a b c) = -((a.val : Int) * c.val) := loop_value a c
  have e : fsum n (fun b => h a b c - cob β a b c) = -((a.val : Int) * c.val) := by
    rw [fsum_sub, hz, hv]
    exact Int.sub_zero _
  rw [e] at hd
  exact hac (Int.dvd_neg.mp hd)

/-- **3b. Not a coboundary, every `n ≥ 2`** (integer relabellings, compared mod `n`). -/
theorem h_not_coboundary (hn : 2 ≤ n) :
    ¬ ∃ β : Fin n → Fin n → Int, ∀ a b c, (h a b c - cob β a b c) % (n : Int) = 0 := by
  rintro ⟨β, hβ⟩
  let one : Fin n := ⟨1, by omega⟩
  apply h_not_coboundary_at one one _ ⟨β, fun b => hβ one b one⟩
  intro hd
  have e : ((one.val : Nat) : Int) * ((one.val : Nat) : Int) = 1 := by
    show ((1 : Nat) : Int) * ((1 : Nat) : Int) = 1; rfl
  rw [e] at hd
  have := Int.le_of_dvd (by decide) hd
  omega

/-- **3c. Over ℚ/ℤ, every `n ≥ 2`:** no relabelling with rational values removes `h/n` modulo
integers. -/
theorem h_not_coboundary_Q (hn : 2 ≤ n) :
    ¬ ∃ β : Fin n → Fin n → Rat, ∀ a b c, ∃ m : Int, (h a b c : Rat) / n - cob β a b c = m := by
  rintro ⟨β, hβ⟩
  let one : Fin n := ⟨1, by omega⟩
  have hn0 : (n : Rat) ≠ 0 := by
    have : n ≠ 0 := by omega
    exact_mod_cast this
  have pt : ∀ b, ∃ m : Int,
      ((h one b one : Int) : Rat) = (n : Rat) * cob β one b one + (n : Rat) * (m : Rat) := by
    intro b
    obtain ⟨m, hm⟩ := hβ one b one
    refine ⟨m, ?_⟩
    have hd := Rat.div_mul_cancel (a := ((h one b one : Int) : Rat)) hn0
    grind
  let mf : Fin n → Int := fun b => Classical.choose (pt b)
  have hmf : ∀ b, ((h one b one : Int) : Rat) =
      (n : Rat) * cob β one b one + (n : Rat) * ((mf b : Int) : Rat) :=
    fun b => Classical.choose_spec (pt b)
  have sum1 : ((fsum n (fun b => h one b one) : Int) : Rat) =
      (n : Rat) * fsum n (fun b => cob β one b one) + (n : Rat) * ((fsum n mf : Int) : Rat) := by
    rw [fsum_cast, fsum_cast, ← fsum_mul, ← fsum_mul, ← fsum_add]
    exact congrArg (fsum n) (funext hmf)
  have hz : fsum n (fun b => cob β one b one) = 0 := loop_kills_coboundary β one one
  have hv : fsum n (fun b => h one b one) = -1 := (loop_value one one).trans (by
    show -(((1 : Nat) : Int) * ((1 : Nat) : Int)) = -1; rfl)
  rw [hz, hv] at sum1
  have e : ((-1 : Int) : Rat) = (((n : Int) * fsum n mf : Int) : Rat) := by
    rw [sum1]; push_cast; grind
  have e2 : (-1 : Int) = (n : Int) * fsum n mf := by exact_mod_cast e
  have hd : (n : Int) ∣ 1 := ⟨-(fsum n mf), by rw [Int.mul_neg, ← e2]; decide⟩
  have := Int.le_of_dvd (by decide) hd
  omega

/-! ## 4. The pentagon (cocycle condition), every `n` -/

theorem q_assoc (n b c d : Nat) (hn : 0 < n) :
    Q n b c + Q n ((b + c) % n) d = Q n c d + Q n b ((c + d) % n) := by
  have e1 : (b + c + d) / n = (b + c) / n + ((b + c) % n + d) / n := by
    have m1 := Nat.mod_add_div (b + c) n
    have : b + c + d = ((b + c) % n + d) + n * ((b + c) / n) := by omega
    rw [this, Nat.add_mul_div_left _ _ hn]
    omega
  have e2 : (b + c + d) / n = (c + d) / n + (b + (c + d) % n) / n := by
    have m2 := Nat.mod_add_div (c + d) n
    have : b + c + d = (b + (c + d) % n) + n * ((c + d) / n) := by omega
    rw [this, Nat.add_mul_div_left _ _ hn]
    omega
  unfold Q
  omega

theorem pent_alg (a b n M Qab Qcd Qbc X1 X2 : Int) (h1 : Qbc + X1 = Qcd + X2)
    (h2 : M + n * Qab = a + b) :
    -(b * Qcd) - -(M * Qcd) + -(a * X1) - -(a * X2) + -(a * Qbc) = -(n * Qab * Qcd) := by
  have e1 : X1 = Qcd + X2 - Qbc := by omega
  have e2 : M = a + b - n * Qab := by omega
  subst e1 e2
  grind

/-- **4. Pentagon, exact form.** `δh = −n·⌊(a+b)/n⌋·⌊(c+d)/n⌋`. -/
theorem h_pentagon_exact (a b c d : Fin n) :
    h b c d - h (a + b) c d + h a (b + c) d - h a b (c + d) + h a b c
      = -((n : Int) * ((Q n a.val b.val : Nat) : Int) * ((Q n c.val d.val : Nat) : Int)) := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt
  have h1 : ((Q n b.val c.val : Nat) : Int) + ((Q n ((b.val + c.val) % n) d.val : Nat) : Int)
      = ((Q n c.val d.val : Nat) : Int) + ((Q n b.val ((c.val + d.val) % n) : Nat) : Int) := by
    exact_mod_cast q_assoc n b.val c.val d.val hn
  have h2 : (((a.val + b.val) % n : Nat) : Int) + (n : Int) * ((Q n a.val b.val : Nat) : Int)
      = (a.val : Int) + b.val := by
    have := Nat.mod_add_div (a.val + b.val) n
    unfold Q
    exact_mod_cast this
  unfold h
  rw [Fin.val_add, Fin.val_add, Fin.val_add]
  exact pent_alg _ _ _ _ _ _ _ _ _ h1 h2

/-- **4. Pentagon, every `n`.** `h` is a 3-cocycle mod `n`. -/
theorem h_pentagon (a b c d : Fin n) :
    (h b c d - h (a + b) c d + h a (b + c) d - h a b (c + d) + h a b c) % (n : Int) = 0 := by
  rw [h_pentagon_exact]
  exact Int.emod_eq_zero_of_dvd
    (Int.dvd_neg.mpr (Int.dvd_trans (Int.dvd_mul_right _ _) (Int.dvd_mul_right _ _)))

/-! ## 5. Instances -/

/-- `n = 3`: the associator is Lemma 0's `h`. -/
theorem lemma0_h : ∀ a b c : Fin 3,
    h a b c = -((a.val : Int) * (if b.val + c.val ≥ 3 then 1 else 0)) := by
  decide

/-- `n = 3`: Lemma 0's pentagon, in its ordering. -/
theorem lemma0_pentagon : ∀ a b c d : Fin 3,
    (h b c d + h a (b + c) d + h a b c - (h (a + b) c d + h a b (c + d))) % 3 = 0 := by
  intro a b c d
  have := h_pentagon a b c d
  omega

/-- `n = 3`: Lemma 0's loop value. -/
theorem lemma0_loop (a c : Fin 3) : (loop h a c + (a.val : Int) * c.val) % 3 = 0 := by
  rw [loop_value]
  omega

/-- `n = 3`: Lemma 0's non-triviality. -/
theorem lemma0_not_coboundary :
    ¬ ∃ β : Fin 3 → Fin 3 → Int, ∀ a b c, (h a b c - cob β a b c) % 3 = 0 :=
  h_not_coboundary (by decide)

/-- `n = 2`: `h = −ω` with Lemma 5's `ω(a,b,c) = abc`. -/
theorem lemma5_h : ∀ a b c : Fin 2, h a b c = -((a.val : Int) * b.val * c.val) := by
  decide

/-- `n = 2`: `h ≡ ω (mod 2)`, so `h/2` and `ω/2` agree in ℚ/ℤ. -/
theorem lemma5_omega_mod2 : ∀ a b c : Fin 2, (h a b c - (a.val : Int) * b.val * c.val) % 2 = 0 := by
  decide

/-- `n = 2`: Lemma 5's rational non-triviality, for `h/2` (which differs from `ω/2` by integers). -/
theorem lemma5_not_coboundary_Q :
    ¬ ∃ β : Fin 2 → Fin 2 → Rat, ∀ a b c, ∃ m : Int, (h a b c : Rat) / 2 - cob β a b c = m :=
  h_not_coboundary_Q (by decide)

/-! ## 6. General-`n` chirality and automorphism action (`relabel_k h ≡ k² h + δβ mod n`) -/

/-- Pull back a 3-cochain along multiplication by `k` on `ℤ/n`. -/
def relabel (k : Nat) (f : Fin n → Fin n → Fin n → Int) (a b c : Fin n) : Int :=
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt
  f ⟨(k * a.val) % n, Nat.mod_lt _ hn⟩
    ⟨(k * b.val) % n, Nat.mod_lt _ hn⟩
    ⟨(k * c.val) % n, Nat.mod_lt _ hn⟩

/-- Explicit 2-cochain witness `β_k(x, y) = −k · x · ⌊k y / n⌋` on `Fin n`. -/
def betaRelabel (k : Nat) (x y : Fin n) : Int :=
  -((k : Int) * (x.val : Int) * (((k * y.val) / n : Nat) : Int))

/-- Carry identity for multiplication by `k`:
`⌊((kb mod n) + (kc mod n))/n⌋ + ⌊kb/n⌋ + ⌊kc/n⌋ = k·⌊(b+c)/n⌋ + ⌊k·((b+c) mod n)/n⌋`. -/
theorem carry_mul_identity (n k b c : Nat) (hn : 0 < n) :
    Q n ((k * b) % n) ((k * c) % n) + (k * b) / n + (k * c) / n =
      k * Q n b c + (k * ((b + c) % n)) / n := by
  unfold Q
  have h1 := Nat.mod_add_div (k * b) n
  have h2 := Nat.mod_add_div (k * c) n
  have h3 := Nat.mod_add_div (((k * b) % n) + ((k * c) % n)) n
  have h4 := Nat.mod_add_div (b + c) n
  have h5 := Nat.mod_add_div (k * ((b + c) % n)) n
  have eqL : k * (b + c) =
      (((k * b) % n + (k * c) % n) % n) +
        n * (((k * b) % n + (k * c) % n) / n + (k * b) / n + (k * c) / n) := by
    have step1 : k * (b + c) = ((k * b) % n + n * ((k * b) / n)) + ((k * c) % n + n * ((k * c) / n)) := by
      rw [h1, h2, Nat.mul_add]
    have step2 : (k * b) % n + (k * c) % n =
        ((k * b) % n + (k * c) % n) % n + n * (((k * b) % n + (k * c) % n) / n) := h3.symm
    grind
  have eqR : k * (b + c) =
      ((k * ((b + c) % n)) % n) +
        n * (k * ((b + c) / n) + (k * ((b + c) % n)) / n) := by
    have step1 : k * (b + c) = k * ((b + c) % n + n * ((b + c) / n)) := by rw [h4]
    have step2 : k * ((b + c) % n) =
        (k * ((b + c) % n)) % n + n * ((k * ((b + c) % n)) / n) := h5.symm
    grind
  have dL : (k * (b + c)) / n =
      ((k * b) % n + (k * c) % n) / n + (k * b) / n + (k * c) / n := by
    rw [eqL, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt (Nat.mod_lt _ hn)]
    omega
  have dR : (k * (b + c)) / n =
      k * ((b + c) / n) + (k * ((b + c) % n)) / n := by
    rw [eqR, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt (Nat.mod_lt _ hn)]
    omega
  omega

theorem relabel_alg (n k a b kaMod kaDiv abMod abDiv Qk Qbc kbDiv kcDiv kabDiv : Int)
    (hcarry : Qk + kbDiv + kcDiv = k * Qbc + kabDiv)
    (hka : kaMod + n * kaDiv = k * a)
    (hab : abMod + n * abDiv = a + b) :
    -(kaMod * Qk) -
      (k * k * -(a * Qbc) +
        (-(k * b * kcDiv) - -(k * abMod * kcDiv) + -(k * a * kabDiv) - -(k * a * kbDiv))) =
      n * (kaDiv * Qk + k * abDiv * kcDiv) := by
  have e1 : kaMod = k * a - n * kaDiv := by omega
  have e2 : abMod = a + b - n * abDiv := by omega
  have e3 : Qk = k * Qbc + kabDiv - kbDiv - kcDiv := by omega
  subst e1 e2 e3
  grind

/-- **Every `n ≥ 1`, every `k ≥ 0`:** `relabel_k h ≡ k² h + δ(β_k) (mod n)` at every tuple `(a,b,c)`. -/
theorem relabel_h_cohomologous_sq (k : Nat) (a b c : Fin n) :
    (relabel k h a b c - ((k : Int) * k * h a b c + cob (betaRelabel k) a b c)) % (n : Int) = 0 := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt
  have hcarry : ((Q n ((k * b.val) % n) ((k * c.val) % n) : Nat) : Int) +
      (((k * b.val) / n : Nat) : Int) + (((k * c.val) / n : Nat) : Int) =
      (k : Int) * ((Q n b.val c.val : Nat) : Int) +
        (((k * ((b.val + c.val) % n)) / n : Nat) : Int) := by
    exact_mod_cast carry_mul_identity n k b.val c.val hn
  have hka : (((k * a.val) % n : Nat) : Int) + (n : Int) * (((k * a.val) / n : Nat) : Int) =
      (k : Int) * (a.val : Int) := by
    exact_mod_cast Nat.mod_add_div (k * a.val) n
  have hab : (((a.val + b.val) % n : Nat) : Int) + (n : Int) * (((a.val + b.val) / n : Nat) : Int) =
      (a.val : Int) + (b.val : Int) := by
    exact_mod_cast Nat.mod_add_div (a.val + b.val) n
  unfold relabel h cob betaRelabel
  simp only [Fin.val_add]
  have hdvd : (n : Int) ∣
      (-((((k * a.val) % n : Nat) : Int) * ((Q n ((k * b.val) % n) ((k * c.val) % n) : Nat) : Int)) -
        ((k : Int) * (k : Int) * -((a.val : Int) * ((Q n b.val c.val : Nat) : Int)) +
          (-((k : Int) * (b.val : Int) * (((k * c.val) / n : Nat) : Int)) -
           -((k : Int) * (((a.val + b.val) % n : Nat) : Int) * (((k * c.val) / n : Nat) : Int)) +
           -((k : Int) * (a.val : Int) * (((k * ((b.val + c.val) % n)) / n : Nat) : Int)) -
           -((k : Int) * (a.val : Int) * (((k * b.val) / n : Nat) : Int))))) :=
    ⟨(((k * a.val) / n : Nat) : Int) * ((Q n ((k * b.val) % n) ((k * c.val) % n) : Nat) : Int) +
     (k : Int) * (((a.val + b.val) / n : Nat) : Int) * (((k * c.val) / n : Nat) : Int),
     relabel_alg _ _ _ _ _ _ _ _ _ _ _ _ _ hcarry hka hab⟩
  exact Int.emod_eq_zero_of_dvd hdvd

/-- **Exact order `n` of `[h]` (`n ≥ 1`):** `m · h` is a coboundary mod `n` iff `n ∣ m`. -/
theorem h_order_exact (hn : 0 < n) (m : Int) :
    (∃ β : Fin n → Fin n → Int, ∀ a b c, (m * h a b c - cob β a b c) % (n : Int) = 0) ↔
      (n : Int) ∣ m := by
  constructor
  · rintro ⟨β, hβ⟩
    by_cases hn1 : n = 1
    · subst hn1; exact Int.one_dvd m
    · let one : Fin n := ⟨1, by omega⟩
      have hd := fsum_dvd (n : Int) (fun b => m * h one b one - cob β one b one)
        (fun b => Int.dvd_of_emod_eq_zero (hβ one b one))
      have hz : fsum n (fun b => cob β one b one) = 0 := loop_kills_coboundary β one one
      have hv0 : fsum n (fun b => h one b one) = -1 := (loop_value one one).trans (by
        show -(((1 : Nat) : Int) * ((1 : Nat) : Int)) = -1; rfl)
      have hv : fsum n (fun b => m * h one b one) = -m := by
        rw [fsum_mul, hv0]; omega
      rw [fsum_sub, hz, hv, Int.sub_zero] at hd
      exact Int.dvd_neg.mp hd
  · rintro ⟨q, rfl⟩
    refine ⟨fun _ _ => 0, fun a b c => ?_⟩
    have h0 : cob (fun (_ _ : Fin n) => (0 : Int)) a b c = 0 := by simp [cob]
    rw [h0, Int.sub_zero]
    exact Int.emod_eq_zero_of_dvd ⟨q * h a b c, by grind⟩

/-- **Automorphism vs mirror (`n ≥ 1`, any `k ≥ 0`):** `relabel_k h` is cohomologous to `−h` mod `n`
if and only if `n ∣ (k² + 1)`. -/
theorem relabel_neg_h_iff_sq_neg_one (hn : 0 < n) (k : Nat) :
    (∃ β : Fin n → Fin n → Int, ∀ a b c, (relabel k h a b c - (-h a b c + cob β a b c)) % (n : Int) = 0) ↔
      (k * k + 1) % n = 0 := by
  have hiff : ((n : Int) ∣ (((k : Int) * k + 1) : Int)) ↔ (k * k + 1) % n = 0 := by
    have hcast : (((k * k + 1 : Nat) : Int)) = (k : Int) * k + 1 := by push_cast; rfl
    rw [← hcast, Int.dvd_iff_emod_eq_zero]
    exact_mod_cast Iff.rfl
  rw [← hiff, ← h_order_exact hn ((k : Int) * k + 1)]
  constructor
  · rintro ⟨β, hβ⟩
    refine ⟨fun x y => β x y - betaRelabel k x y, fun a b c => ?_⟩
    have d1 := Int.dvd_of_emod_eq_zero (hβ a b c)
    have d2 := Int.dvd_of_emod_eq_zero (relabel_h_cohomologous_sq k a b c (n := n))
    have hcob : cob (fun x y => β x y - betaRelabel k x y) a b c =
        cob β a b c - cob (betaRelabel k) a b c := by
      unfold cob; grind
    have eq1 : (((k : Int) * k + 1) * h a b c - cob (fun x y => β x y - betaRelabel k x y) a b c) =
        (relabel k h a b c - (-h a b c + cob β a b c)) -
          (relabel k h a b c - ((k : Int) * k * h a b c + cob (betaRelabel k) a b c)) := by
      rw [hcob]; grind
    rw [eq1]
    exact Int.emod_eq_zero_of_dvd (Int.dvd_sub d1 d2)
  · rintro ⟨β, hβ⟩
    refine ⟨fun x y => β x y + betaRelabel k x y, fun a b c => ?_⟩
    have d1 := Int.dvd_of_emod_eq_zero (hβ a b c)
    have d2 := Int.dvd_of_emod_eq_zero (relabel_h_cohomologous_sq k a b c (n := n))
    have hcob : cob (fun x y => β x y + betaRelabel k x y) a b c =
        cob β a b c + cob (betaRelabel k) a b c := by
      unfold cob; grind
    have eq1 : (relabel k h a b c - (-h a b c + cob (fun x y => β x y + betaRelabel k x y) a b c)) =
        (relabel k h a b c - ((k : Int) * k * h a b c + cob (betaRelabel k) a b c)) +
          (((k : Int) * k + 1) * h a b c - cob β a b c) := by
      rw [hcob]; grind
    rw [eq1]
    exact Int.emod_eq_zero_of_dvd (Int.dvd_add d2 d1)

/-- **All-`n` chirality theorem:** no relabelling `a ↦ k a` carries `h` to `−h` modulo coboundaries
mod `n` if and only if `−1` is not a square mod `n` (`∀ k < n, (k² + 1) mod n ≠ 0`). -/
theorem chiral_iff_no_sqrt_neg_one (hn : 0 < n) :
    (∀ k : Nat, ¬ ∃ β : Fin n → Fin n → Int,
      ∀ a b c, (relabel k h a b c - (-h a b c + cob β a b c)) % (n : Int) = 0) ↔
      (∀ k : Nat, k < n → (k * k + 1) % n ≠ 0) := by
  constructor
  · intro hch k _ hk
    exact hch k ((relabel_neg_h_iff_sq_neg_one hn k).mpr hk)
  · intro hns k hrel
    have hk := (relabel_neg_h_iff_sq_neg_one hn k).mp hrel
    let r := k % n
    have hr : r < n := Nat.mod_lt k hn
    have hmod : (r * r + 1) % n = (k * k + 1) % n := by
      have e1 : (r * r) % n = (k * k) % n := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      rw [Nat.add_mod, e1, ← Nat.add_mod]
    exact hns r hr (hmod.trans hk)

end ObeliskV6.Cocycles.Cyclic
