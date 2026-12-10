/-!
# Sums — finite sums over `Nat` and over `Fin n`

Layer `Sums`: Lean core only, no imports. Moved from `lemmas/Lemma8.lean` (section "Sums"),
proofs unchanged.

* `S k f = f 0 + … + f (k−1)`, for values in any commutative ring (`Lean.Grind.CommRing`;
  used for `Int` and `Rat`).
* `fsum n f = Σ_{b ∈ Fin n} f b`.
* `S_rot`, `fsum_shift`: reindexing. `Σ_b f(b + k) = Σ_b f(b)` over `ℤ/n`.
* `fsum_dvd`, `fsum_cast`: divisibility of an integer sum; the cast `Int → Rat` of a sum.
-/
namespace ObeliskV6.Sums

section Ring
variable {α : Type} [Lean.Grind.CommRing α]

/-- `S k f = f 0 + … + f (k−1)`. -/
def S : Nat → (Nat → α) → α
  | 0, _ => 0
  | k + 1, f => S k f + f k

theorem S_succ (k : Nat) (f : Nat → α) : S (k + 1) f = S k f + f k := rfl

theorem S_ext {k : Nat} {f g : Nat → α} (h : ∀ i, i < k → f i = g i) : S k f = S k g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [S_succ, S_succ, ih (fun i hi => h i (by omega)), h k (by omega)]

theorem S_add (k : Nat) (f g : Nat → α) : S k (fun i => f i + g i) = S k f + S k g := by
  induction k with
  | zero => show (0 : α) = 0 + 0; grind
  | succ k ih =>
    show S k (fun i => f i + g i) + (f k + g k) = (S k f + f k) + (S k g + g k)
    rw [ih]; grind

theorem S_sub (k : Nat) (f g : Nat → α) : S k (fun i => f i - g i) = S k f - S k g := by
  induction k with
  | zero => show (0 : α) = 0 - 0; grind
  | succ k ih =>
    show S k (fun i => f i - g i) + (f k - g k) = (S k f + f k) - (S k g + g k)
    rw [ih]; grind

theorem S_mul (k : Nat) (c : α) (f : Nat → α) : S k (fun i => c * f i) = c * S k f := by
  induction k with
  | zero => show (0 : α) = c * 0; grind
  | succ k ih =>
    show S k (fun i => c * f i) + c * f k = c * (S k f + f k)
    rw [ih]; grind

theorem S_succ_left (m : Nat) (f : Nat → α) : S (m + 1) f = f 0 + S m (fun i => f (i + 1)) := by
  induction m with
  | zero => show (0 : α) + f 0 = f 0 + 0; grind
  | succ m ih =>
    show S (m + 1) f + f (m + 1) = f 0 + (S m (fun i => f (i + 1)) + f (m + 1))
    rw [ih]; grind

/-- Rotating the index by one step mod `m+1` does not change the sum. -/
theorem S_rot1 (m : Nat) (f : Nat → α) :
    S (m + 1) (fun i => f ((i + 1) % (m + 1))) = S (m + 1) f := by
  have e : S m (fun i => f ((i + 1) % (m + 1))) = S m (fun i => f (i + 1)) :=
    S_ext (fun i hi => by rw [Nat.mod_eq_of_lt (by omega)])
  show S m (fun i => f ((i + 1) % (m + 1))) + f ((m + 1) % (m + 1)) = S (m + 1) f
  rw [S_succ_left m f, e, Nat.mod_self]
  grind

/-- **Reindexing.** `Σ_{i<n} f((i+k) mod n) = Σ_{i<n} f(i)`. -/
theorem S_rot (n : Nat) (hn : 0 < n) (f : Nat → α) (k : Nat) :
    S n (fun i => f ((i + k) % n)) = S n f := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  induction k with
  | zero => exact S_ext (fun i hi => by rw [Nat.add_zero, Nat.mod_eq_of_lt hi])
  | succ k ih =>
    have e : S (m + 1) (fun i => f ((i + (k + 1)) % (m + 1))) =
        S (m + 1) (fun i => (fun x => f ((x + k) % (m + 1))) ((i + 1) % (m + 1))) :=
      S_ext (fun i _ => by
        show f ((i + (k + 1)) % (m + 1)) = f (((i + 1) % (m + 1) + k) % (m + 1))
        rw [Nat.mod_add_mod, show i + (k + 1) = i + 1 + k by omega])
    rw [e, S_rot1 m (fun x => f ((x + k) % (m + 1)))]
    exact ih

/-! Sums over `Fin n`. -/

variable {n : Nat}

def lift (n : Nat) (f : Fin n → α) (i : Nat) : α := if h : i < n then f ⟨i, h⟩ else 0

theorem lift_pt (f : Fin n → α) (i : Nat) (hi : i < n) : lift n f i = f ⟨i, hi⟩ := dif_pos hi

/-- `Σ_{b ∈ Fin n} f b`. -/
def fsum (n : Nat) (f : Fin n → α) : α := S n (lift n f)

theorem fsum_add (f g : Fin n → α) : fsum n (fun b => f b + g b) = fsum n f + fsum n g := by
  unfold fsum
  rw [← S_add]
  exact S_ext (fun i hi => by rw [lift_pt _ i hi, lift_pt _ i hi, lift_pt _ i hi])

theorem fsum_sub (f g : Fin n → α) : fsum n (fun b => f b - g b) = fsum n f - fsum n g := by
  unfold fsum
  rw [← S_sub]
  exact S_ext (fun i hi => by rw [lift_pt _ i hi, lift_pt _ i hi, lift_pt _ i hi])

theorem fsum_mul (c : α) (f : Fin n → α) : fsum n (fun b => c * f b) = c * fsum n f := by
  unfold fsum
  rw [← S_mul]
  exact S_ext (fun i hi => by rw [lift_pt _ i hi, lift_pt _ i hi])

theorem fadd_comm (a b : Fin n) : a + b = b + a :=
  Fin.ext (by rw [Fin.val_add, Fin.val_add, Nat.add_comm])

/-- **Reindexing over `ℤ/n`.** `Σ_b f(b + k) = Σ_b f(b)`. -/
theorem fsum_shift (f : Fin n → α) (k : Fin n) : fsum n (fun b => f (b + k)) = fsum n f := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt
  unfold fsum
  rw [← S_rot n hn (lift n f) k.val]
  exact S_ext (fun i hi => by
    show lift n (fun b => f (b + k)) i = lift n f ((i + k.val) % n)
    rw [lift_pt _ i hi, lift_pt f _ (Nat.mod_lt _ hn)]
    show f (⟨i, hi⟩ + k) = f ⟨(i + k.val) % n, Nat.mod_lt _ hn⟩
    exact congrArg f (Fin.ext (Fin.val_add _ _)))

end Ring

variable {n : Nat}

/-- If `k` divides every term, `k` divides the sum. -/
theorem fsum_dvd (k : Int) (f : Fin n → Int) (hf : ∀ b, k ∣ f b) : k ∣ fsum n f := by
  unfold fsum
  suffices ∀ m, m ≤ n → k ∣ S m (lift n f) from this n (Nat.le_refl n)
  intro m
  induction m with
  | zero => intro _; exact Int.dvd_zero k
  | succ m ih =>
    intro hm
    show k ∣ S m (lift n f) + lift n f m
    rw [lift_pt f m (by omega)]
    exact Int.dvd_add (ih (by omega)) (hf _)

/-- The cast `Int → Rat` commutes with the sum. -/
theorem fsum_cast (f : Fin n → Int) :
    ((fsum n f : Int) : Rat) = fsum n (fun b => ((f b : Int) : Rat)) := by
  unfold fsum
  suffices ∀ m, ((S m (lift n f) : Int) : Rat) = S m (lift n (fun b => ((f b : Int) : Rat))) from
    this n
  intro m
  induction m with
  | zero => show ((0 : Int) : Rat) = (0 : Rat); simp
  | succ m ih =>
    show ((S m (lift n f) + lift n f m : Int) : Rat) =
      S m (lift n (fun b => ((f b : Int) : Rat))) + lift n (fun b => ((f b : Int) : Rat)) m
    push_cast
    rw [ih]
    by_cases hm : m < n
    · rw [lift_pt _ m hm, lift_pt _ m hm]
    · unfold lift
      rw [dif_neg hm, dif_neg hm]
      simp

end ObeliskV6.Sums
