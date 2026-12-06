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
§5.3); that `h/n` generates `H³(ℤ/n, U(1)) ≅ ℤ/n` is standard group cohomology and is not proved
here (only that it is a nontrivial class). Tag: CORE.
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

end ObeliskV6.Cocycles.Cyclic
