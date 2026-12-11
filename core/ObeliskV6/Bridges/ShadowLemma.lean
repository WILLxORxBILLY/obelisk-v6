import ObeliskV6.Bridges.DefectShadowAll
import ObeliskV6.Forms.Gauss

/-!
# Join: monomial steps have multiplicative shadows, so the defect's memory needs a signed sum

Lean core only. Joins `Bridges.DefectShadowAll` (the Kramers–Wannier defect's shadow is
indivisible on every chain of at least two sites) to a statement about every matrix: the Born
shadow `|V_ij|²` of a product is the product of the shadows whenever the first factor has at most
one nonzero entry in each row. The stated choice is the one of `DefectShadow`: the stochastic
shadow of a matrix is the table of the squared absolute values of its entries. Entries are in
`GQ`, the Gaussian rationals.

**Proved.**
* `sum_single`: a sum with at most one nonzero term is that term.
* `shadow_mul_of_rowMonomial` (the Shadow Lemma): if every row of `V` has at most one nonzero
  entry, `|(VW)_ik|² = Σ_j |V_ij|² |W_jk|²` for every `W`: the shadow of `VW` is the product of
  the shadows. `rowMonomial_mul`: a product of such matrices is again one, so a process whose
  steps are all permutations with phases, or resets, has a shadow that composes: it is divisible.
* `defect_not_rowMonomial`: on every chain (`N ≥ 1`) the defect matrix `D` has every entry `±1`,
  so no row has a single nonzero entry. With `DefectShadowAll.defect_shadow_indivisible`: the
  indivisibility of the defect's shadow lives in the cross terms of a signed sum, which no
  monomial step has.
* `projector_sq`, `projector_trace`: on every chain (`N ≥ 1`), `P = (1 + η)/2` with
  `η s = s xor (2^N − 1)` the complement: `(1 + η)² = 2(1 + η)` (so `P² = P`) and
  `tr(1 + η) = 2^N` (so `tr P = 2^{N−1}`). `DD_eq_projector`: `D · D = 2^N (1 + η) T`
  (`DefectShadowAll.DD_eq`) is `2^{N+1} P T`: the defect squared is a projector of half rank
  times the shift.

Not built here: the minimal Kraus rank of each line of `Fusion.Rings`, the memory cost
`2^{N−1}` in states, and the cited completion as the exchange of Dirichlet and Neumann.
-/
namespace ObeliskV6.Bridges.ShadowLemma

open ObeliskV6.Forms.Gauss
open ObeliskV6.Fusion.KramersWannier
open ObeliskV6.Bridges.DefectShadowAll (isum isum_congr foldl_isum D_sq DD_eq)

/-! ## Sums -/

/-- `Σ_{j < n} f j` in a commutative ring. -/
def fsum {α : Type} [Lean.Grind.CommRing α] : Nat → (Nat → α) → α
  | 0, _ => 0
  | n + 1, f => fsum n f + f n

theorem fsum_zero {α : Type} [Lean.Grind.CommRing α] (n : Nat) (f : Nat → α)
    (h : ∀ j, j < n → f j = 0) : fsum n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [fsum]
    rw [ih (fun j hj => h j (by omega)), h n (by omega)]
    grind

/-- **A sum with at most one nonzero term is that term.** -/
theorem sum_single {α : Type} [Lean.Grind.CommRing α] (n j₀ : Nat) (hj₀ : j₀ < n) (f : Nat → α)
    (h : ∀ j, j < n → j ≠ j₀ → f j = 0) : fsum n f = f j₀ := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [fsum]
    by_cases e : j₀ = n
    · subst e
      rw [fsum_zero j₀ f (fun j hj => h j (by omega) (by omega))]
      grind
    · rw [ih (by omega) (fun j hj hne => h j (by omega) hne), h n (by omega) (fun e' => e e'.symm)]
      grind

/-! ## The Shadow Lemma -/

/-- Matrix product over `GQ`, of size `n`. -/
def gmul (n : Nat) (V W : Nat → Nat → GQ) (i k : Nat) : GQ := fsum n fun j => V i j * W j k

/-- The shadow: `|M_ij|²`. -/
def absSq (M : Nat → Nat → GQ) (i j : Nat) : Rat := GQ.normSq (M i j)

/-- The product of two shadows, of size `n`. -/
def rmul (n : Nat) (A B : Nat → Nat → Rat) (i k : Nat) : Rat := fsum n fun j => A i j * B j k

/-- Every row has at most one nonzero entry. -/
def RowMonomial (n : Nat) (V : Nat → Nat → GQ) : Prop :=
  ∀ i j j', j < n → j' < n → V i j ≠ 0 → V i j' ≠ 0 → j = j'

theorem normSq_mul (a b : GQ) : GQ.normSq (a * b) = GQ.normSq a * GQ.normSq b := by
  simp only [GQ.normSq, GQ.mul_re, GQ.mul_im]; grind

theorem normSq_zero : GQ.normSq 0 = 0 := by simp [GQ.normSq]

/-- **The Shadow Lemma.** -/
theorem shadow_mul_of_rowMonomial (n : Nat) (V W : Nat → Nat → GQ) (hV : RowMonomial n V)
    (i k : Nat) : absSq (gmul n V W) i k = rmul n (absSq V) (absSq W) i k := by
  simp only [absSq, gmul, rmul]
  by_cases hex : ∃ j₀, j₀ < n ∧ V i j₀ ≠ 0
  · obtain ⟨j₀, hj₀, hne⟩ := hex
    have hz : ∀ j, j < n → j ≠ j₀ → V i j = 0 := fun j hj hjne => by
      apply Classical.byContradiction
      intro h'
      exact hjne (hV i j j₀ hj hj₀ h' hne)
    rw [sum_single n j₀ hj₀ (fun j => V i j * W j k) (fun j hj hjne => by rw [hz j hj hjne]; grind),
      sum_single n j₀ hj₀ (fun j => GQ.normSq (V i j) * GQ.normSq (W j k))
        (fun j hj hjne => by rw [hz j hj hjne, normSq_zero]; grind),
      normSq_mul]
  · have hz : ∀ j, j < n → V i j = 0 := fun j hj => by
      apply Classical.byContradiction
      intro h'
      exact hex ⟨j, hj, h'⟩
    rw [fsum_zero n (fun j => V i j * W j k) (fun j hj => by rw [hz j hj]; grind),
      fsum_zero n (fun j => GQ.normSq (V i j) * GQ.normSq (W j k))
        (fun j hj => by rw [hz j hj, normSq_zero]; grind), normSq_zero]

/-- **A product of row-monomial matrices is row-monomial.** -/
theorem rowMonomial_mul (n : Nat) (V W : Nat → Nat → GQ) (hV : RowMonomial n V)
    (hW : RowMonomial n W) : RowMonomial n (gmul n V W) := by
  intro i k k' hk hk' h1 h2
  simp only [gmul] at h1 h2
  by_cases hex : ∃ j₀, j₀ < n ∧ V i j₀ ≠ 0
  · obtain ⟨j₀, hj₀, hne⟩ := hex
    have hz : ∀ j, j < n → j ≠ j₀ → V i j = 0 := fun j hj hjne => by
      apply Classical.byContradiction
      intro h'
      exact hjne (hV i j j₀ hj hj₀ h' hne)
    rw [sum_single n j₀ hj₀ _ (fun j hj hjne => by rw [hz j hj hjne]; grind)] at h1 h2
    have a1 : W j₀ k ≠ 0 := fun e => h1 (by rw [e]; grind)
    have a2 : W j₀ k' ≠ 0 := fun e => h2 (by rw [e]; grind)
    exact hW j₀ k k' hk hk' a1 a2
  · have hz : ∀ j, j < n → V i j = 0 := fun j hj => by
      apply Classical.byContradiction
      intro h'
      exact hex ⟨j, hj, h'⟩
    exact absurd (fsum_zero n _ (fun j hj => by rw [hz j hj]; grind)) h1

/-! ## The defect is not monomial -/

/-- `D` with entries in `GQ`. -/
def DG (N : Nat) (i j : Nat) : GQ := ((D N i j : Int) : GQ)

theorem DG_ne_zero (N i j : Nat) : DG N i j ≠ 0 := by
  intro h
  have hs := D_sq N i j
  have : D N i j = 0 := by
    have h' := congrArg GQ.re h
    simp [DG] at h'
    exact h'
  rw [this] at hs
  exact absurd hs (by decide)

/-- **On every chain the defect has no row with a single nonzero entry.** -/
theorem defect_not_rowMonomial (N : Nat) (hN : 1 ≤ N) : ¬ RowMonomial (2 ^ N) (DG N) := by
  intro h
  have h2 : 2 ≤ 2 ^ N := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) hN
    simpa using this
  have := h 0 0 1 (by omega) (by omega) (DG_ne_zero N 0 0) (DG_ne_zero N 0 1)
  omega

/-! ## `(1 + η)/2` is a projector of half rank -/

/-- The complement `s xor (2^N − 1)`. -/
def cmp (N s : Nat) : Nat := (2 ^ N - 1) ^^^ s

theorem cmp_lt (N s : Nat) (hs : s < 2 ^ N) : cmp N s < 2 ^ N := by
  unfold cmp
  exact Nat.xor_lt_two_pow (by omega) hs

theorem cmp_cmp (N s : Nat) : cmp N (cmp N s) = s := by
  unfold cmp; rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

theorem cmp_ne (N s : Nat) (hN : 1 ≤ N) : cmp N s ≠ s := by
  unfold cmp
  intro h
  have : (2 ^ N - 1) ^^^ s ^^^ s = s ^^^ s := by rw [h]
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at this
  have := Nat.pow_le_pow_right (show 0 < 2 by decide) hN
  omega

/-- `1 + η`. -/
def onePlusEta (N : Nat) (i j : Nat) : Int := one i j + eta N i j

theorem cond_iff (N i j : Nat) : (i = (2 ^ N - 1) ^^^ j) ↔ (j = cmp N i) := by
  unfold cmp
  constructor
  · intro h; rw [h, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  · intro h; rw [h, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

theorem onePlusEta_eq (N i j : Nat) :
    onePlusEta N i j = (if j = i then 1 else 0) + (if j = cmp N i then 1 else 0) := by
  unfold onePlusEta one eta
  have e2 : (i = j) ↔ (j = i) := ⟨Eq.symm, Eq.symm⟩
  by_cases a : j = i
  · by_cases b : j = cmp N i
    · rw [ite_eq_left (e2.mpr a), ite_eq_left ((cond_iff N i j).mpr b), ite_eq_left a, ite_eq_left b]
    · rw [ite_eq_left (e2.mpr a), ite_eq_right (fun h => b ((cond_iff N i j).mp h)), ite_eq_left a, ite_eq_right b]
  · by_cases b : j = cmp N i
    · rw [ite_eq_right (fun h => a (e2.mp h)), ite_eq_left ((cond_iff N i j).mpr b), ite_eq_right a, ite_eq_left b]
    · rw [ite_eq_right (fun h => a (e2.mp h)), ite_eq_right (fun h => b ((cond_iff N i j).mp h)), ite_eq_right a,
        ite_eq_right b]

theorem isum_add2 (n : Nat) (f g : Nat → Int) :
    isum n (fun j => f j + g j) = isum n f + isum n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [isum]; rw [ih]; grind

theorem isum_ite (n a : Nat) (x : Int) :
    isum n (fun j => if j = a then x else 0) = if a < n then x else 0 := by
  induction n with
  | zero => simp [isum]
  | succ n ih =>
    simp only [isum]
    rw [ih]
    by_cases h : a < n
    · rw [ite_eq_left h, ite_eq_right (by omega), ite_eq_left (by omega)]; grind
    · by_cases e : n = a
      · rw [ite_eq_right h, ite_eq_left e, ite_eq_left (by omega)]; grind
      · rw [ite_eq_right h, ite_eq_right e, ite_eq_right (by omega)]; grind

theorem isum_two (n a b : Nat) (ha : a < n) (hb : b < n) (x y : Int) :
    isum n (fun j => (if j = a then x else 0) + (if j = b then y else 0)) = x + y := by
  rw [isum_add2, isum_ite, isum_ite, ite_eq_left ha, ite_eq_left hb]

theorem isum_one (m : Nat) : isum m (fun _ => (1 : Int)) = (m : Int) := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [isum]; rw [ih]; grind

/-- **`(1 + η)² = 2(1 + η)`.** -/
theorem projector_sq (N : Nat) (hN : 1 ≤ N) (i k : Nat) (hi : i < 2 ^ N) :
    mul (2 ^ N) (onePlusEta N) (onePlusEta N) i k = 2 * onePlusEta N i k := by
  simp only [mul]
  rw [foldl_isum, Int.zero_add]
  have hterm : ∀ j, j < 2 ^ N → onePlusEta N i j * onePlusEta N j k =
      (if j = i then onePlusEta N i k else 0) + (if j = cmp N i then onePlusEta N (cmp N i) k else 0) := by
    intro j _
    rw [onePlusEta_eq N i j]
    by_cases a : j = i
    · subst a; simp [Ne.symm (cmp_ne N j hN)]
    · by_cases b : j = cmp N i
      · subst b; simp [a]
      · simp [a, b]
  rw [isum_congr _ _ _ hterm, isum_two _ i (cmp N i) hi (cmp_lt N i hi)]
  rw [onePlusEta_eq N i k, onePlusEta_eq N (cmp N i) k, cmp_cmp]
  by_cases a : k = i <;> by_cases b : k = cmp N i <;> simp [a, b] <;> grind

/-- **`tr(1 + η) = 2^N`.** -/
theorem projector_trace (N : Nat) (hN : 1 ≤ N) :
    isum (2 ^ N) (fun i => onePlusEta N i i) = 2 ^ N := by
  have : ∀ i, i < 2 ^ N → onePlusEta N i i = 1 := fun i _ => by
    rw [onePlusEta_eq]; simp [Ne.symm (cmp_ne N i hN)]
  rw [isum_congr _ _ (fun _ => 1) this, isum_one]
  simp

/-- **`D · D = 2^N (1 + η) T`**, read with the projector: the entry at `(s'', s)` is
`2^N (1 + η)(s'', T s)`. -/
theorem DD_eq_projector (N : Nat) (hN : 1 ≤ N) (s'' s : Nat) (hs'' : s'' < 2 ^ N) :
    ObeliskV6.Bridges.DefectShadow.DD N s'' s = 2 ^ N * onePlusEta N s'' (shiftState N s) := by
  rw [DD_eq N hN s'' s hs'', onePlusEta_eq]
  have e2 : (s'' = shiftState N s) ↔ (shiftState N s = s'') := ⟨Eq.symm, Eq.symm⟩
  have e3 := cond_iff N s'' (shiftState N s)
  by_cases a : shiftState N s = s''
  · rw [ite_eq_left (Or.inl (e2.mpr a)), ite_eq_left a]
    by_cases b : shiftState N s = cmp N s''
    · exact absurd (a.symm.trans b) (Ne.symm (cmp_ne N s'' hN))
    · rw [ite_eq_right b]; grind
  · by_cases b : shiftState N s = cmp N s''
    · rw [ite_eq_left (Or.inr (e3.mpr b)), ite_eq_right a, ite_eq_left b]; grind
    · rw [ite_eq_right (fun h => h.elim (fun h => a (e2.mp h)) (fun h => b (e3.mp h))), ite_eq_right a, ite_eq_right b]
      grind

end ObeliskV6.Bridges.ShadowLemma
