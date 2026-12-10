/-!
# Fusion — term count of the KOZ fusion rule N × N̄ on closed orientable 3-manifolds (Lemma 11)

Lean core only. This module was `lemmas/Lemma11.lean`. Definitions and proofs are unchanged.

`ObeliskV6.Fusion.Convolution` (Lemma 7) proves: a sum over a group with more than one element is
not a unit. Kaidi–Ohmori–Zheng
(arXiv:2209.11062, eq. 5.13–5.14) give the 3+1D duality defect on a closed 3-manifold `M₃` as
`N × N̄ = (1/|H⁰(M₃, ℤ_N)|) Σ_{σ ∈ H₂(M₃, ℤ_N)} η(σ)`. So whether `N × N̄` restricted to `M₃` is a single term
is the question whether `|H₂(M₃, ℤ_N)| = 1`, given two cited inputs used with Lemma 7: the `η(σ)` are
distinct simple defects and multiply by the group law. In the one-term case `N × N̄` restricted to
`M₃` is `(1/|H⁰|)·1`, a multiple of the identity, not the identity itself.

Assumption of this lemma (KOZ say only "codimension-one submanifold"): `M₃` is closed and
orientable. Then `H₂(M₃, ℤ_N) ≅ H¹(M₃, ℤ_N) ≅ Hom(H₁(M₃), ℤ_N)` (Hatcher Thm. 3.30 and Thm. 3.2;
**cited, not proved**). Write `H₁ = ℤ^b ⊕ ℤ/t₁ ⊕ … ⊕ ℤ/t_k`.
Then the number of terms is `N^b · Π gcd(tᵢ, N)`.

Proved here:
1. `#Hom(ℤ/m, ℤ/N) = #{x < N : N ∣ m·x} = gcd(m, N)`, kernel-checked for all `1 ≤ m, N ≤ 12`
   (`hom_count_gcd`). `#Hom(ℤ, ℤ/N) = N` (standard; each map is where `1` goes).
2. Term counts for `N = 2` (the ℤ/2 duality defect of `ObeliskV6.Forms.Mu4`, Lemma 6), via the product formula
   (`terms`):
   homology types `(b, [tᵢ])` = `(0, [])`, `(0, [3])`, `(0, [2])`, `(1, [])`, `(3, [])`, which are `H₁`
   of `S³`, `L(3,1)`, `ℝP³`, `S¹ × S²`, `T³`. Cited from Hatcher, *Algebraic Topology*: `S³` Cor. 2.14;
   `ℝP³` Ex. 2.42; lens spaces Ex. 2.43 and Ex. 3.41 (`H₁(L(p,q)) = ℤ/p`); `T³` Ex. 2.39 and §3.3;
   `H₂(M;ℤ_N) ≅ Hom(H₁(M), ℤ_N)` from Thm. 3.30 (Poincaré duality) and Thm. 3.2 (universal
   coefficients). `H₁(S¹ × S²) = ℤ` is standard but no source location was found: unchecked. Term counts **1, 1, 2, 2, 8**. One term means `N × N̄`
   restricted to `M₃` is a multiple of the identity; more than one means it is a sum of distinct
   simple defects (given the cited inputs), which by Lemma 7 is not a unit.
3. The rule, for `N ≥ 2`: one term iff `b = 0` and `gcd(tᵢ, N) = 1` for all `i` (`one_term_iff`,
   **checked on these 8 homology types and `N = 2, 3` only**; true in general for `N ≥ 2` by the
   product formula, argued, not proved). It fails at `N = 1`, where every space has one term.

So, on the spaces checked, `N × N̄` restricted to `M₃` has more than one term exactly when the
first homology of `M₃` sees `ℤ_N`; on `S³` and on `L(3,1)` with `N = 2` it is a single term. Reading the term
count as the defect's "size" (`d² = terms / |H⁰|`) is not claimed.
-/
namespace ObeliskV6.Fusion.TermCount

/-- `#{x < N : N ∣ m·x}`, the number of homomorphisms `ℤ/m → ℤ/N`. -/
def homCount (m N : Nat) : Nat := ((List.range N).filter (fun x => m * x % N == 0)).length

theorem hom_count_gcd :
    (List.range 12).all (fun i => (List.range 12).all fun j =>
      homCount (i + 1) (j + 1) == Nat.gcd (i + 1) (j + 1)) = true := by
  decide +kernel

/-- `H₁ = ℤ^b ⊕ ⨁ ℤ/tᵢ`, given as `(b, [t₁, …])`; number of terms in `N × N̄`. -/
def terms (N : Nat) (H : Nat × List Nat) : Nat :=
  N ^ H.1 * (H.2.map (fun t => homCount t N)).foldl (· * ·) 1

def S3 : Nat × List Nat := (0, [])
def L31 : Nat × List Nat := (0, [3])
def RP3 : Nat × List Nat := (0, [2])
def S1S2 : Nat × List Nat := (1, [])
def T3 : Nat × List Nat := (3, [])

theorem terms_N2 :
    terms 2 S3 = 1 ∧ terms 2 L31 = 1 ∧ terms 2 RP3 = 2 ∧ terms 2 S1S2 = 2 ∧ terms 2 T3 = 8 := by
  decide +kernel

def oneTermRule (N : Nat) (H : Nat × List Nat) : Bool :=
  H.1 == 0 && H.2.all (fun t => Nat.gcd t N == 1)

theorem one_term_iff :
    [2, 3].all (fun N => [S3, L31, RP3, S1S2, T3, (0, [4]), (0, [5]), (0, [6])].all
      fun H => (terms N H == 1) == oneTermRule N H) = true := by
  decide +kernel

/-! ## General-`(m, N)` `#Hom(ℤ/m, ℤ/N) = gcd(m, N)` and general-`N ≥ 2` one-term theorem -/

theorem count_multiples_step (q d : Nat) (hd : 0 < d) :
    ((List.range ((q + 1) * d)).filter (fun x => x % d == 0)).length =
      ((List.range (q * d)).filter (fun x => x % d == 0)).length + 1 := by
  have hsplit : List.range ((q + 1) * d) =
      List.range (q * d) ++ (List.range d).map (fun r => q * d + r) := by
    rw [Nat.add_mul, Nat.one_mul, List.range_add]
  rw [hsplit, List.filter_append, List.length_append]
  have htail : ((List.range d).map (fun r => q * d + r)).filter (fun x => x % d == 0) = [q * d] := by
    rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd) with ⟨d', rfl⟩
    change ((List.range (d' + 1)).map (fun r => q * (d' + 1) + r)).filter
        (fun x => x % (d' + 1) == 0) = [q * (d' + 1)]
    rw [List.range_succ_eq_map, List.map_cons, List.filter_cons]
    have h0 : ((q * (d' + 1) + 0) % (d' + 1) == 0) = true := by
      simp [Nat.mul_mod_left]
    rw [h0]
    simp only [↓reduceIte, Nat.add_zero]
    have hemp : (((List.range d').map Nat.succ).map (fun r => q * (d' + 1) + r)).filter
        (fun x => x % (d' + 1) == 0) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨r, hr, rfl⟩ := hx
      rw [List.mem_map] at hr
      obtain ⟨j, hj, rfl⟩ := hr
      have hj' : j < d' := List.mem_range.mp hj
      have hmod : (q * (d' + 1) + (j + 1)) % (d' + 1) = j + 1 := by
        rw [Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod,
            Nat.mod_eq_of_lt (by omega)]
      simp [hmod]
    rw [hemp]
  rw [htail]
  rfl

theorem count_multiples (q d : Nat) (hd : 0 < d) :
    ((List.range (q * d)).filter (fun x => x % d == 0)).length = q := by
  induction q with
  | zero => simp
  | succ q ih => rw [count_multiples_step q d hd, ih]

/-- **Every `m ≥ 1`, every `N ≥ 1`:** `#Hom(ℤ/m, ℤ/N) = gcd(m, N)`. -/
theorem homCount_eq_gcd (m N : Nat) (_hm : 0 < m) (hN : 0 < N) :
    homCount m N = Nat.gcd m N := by
  let g := Nat.gcd m N
  have hg : 0 < g := Nat.gcd_pos_of_pos_right m hN
  have hdvdN : g ∣ N := Nat.gcd_dvd_right m N
  have hdvdm : g ∣ m := Nat.gcd_dvd_left m N
  let N' := N / g
  let m' := m / g
  have hN'pos : 0 < N' := Nat.div_pos (Nat.le_of_dvd hN hdvdN) hg
  have hN_eq : g * N' = N := Nat.mul_div_cancel' hdvdN
  have hm_eq : g * m' = m := Nat.mul_div_cancel' hdvdm
  have hcop : Nat.Coprime m' N' := by
    rw [Nat.Coprime]
    have hmul : g * Nat.gcd m' N' = g := by
      rw [← Nat.gcd_mul_left, hm_eq, hN_eq]
    have h1 : g * Nat.gcd m' N' = g * 1 := by rw [hmul, Nat.mul_one]
    exact Nat.eq_of_mul_eq_mul_left hg h1
  have hpred : ∀ x : Nat, (m * x % N == 0) = (x % N' == 0) := by
    intro x
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, ← Nat.dvd_iff_mod_eq_zero]
    constructor
    · intro hd
      have hd' : (g * N') ∣ (g * (m' * x)) := by
        rw [← Nat.mul_assoc, hm_eq, hN_eq]; exact hd
      have hd2 : N' ∣ m' * x := (Nat.mul_dvd_mul_iff_left hg).mp hd'
      exact hcop.symm.dvd_of_dvd_mul_left hd2
    · rintro ⟨k, rfl⟩
      refine ⟨m' * k, ?_⟩
      calc m * (N' * k) = (g * m') * (N' * k) := by rw [hm_eq]
        _ = (g * N') * (m' * k) := by
            rw [Nat.mul_assoc, ← Nat.mul_assoc m' N' k, Nat.mul_comm m' N', Nat.mul_assoc N' m' k,
                ← Nat.mul_assoc]
        _ = N * (m' * k) := by rw [hN_eq]
  unfold homCount
  have hfilt : (List.range N).filter (fun x => m * x % N == 0) =
      (List.range (g * N')).filter (fun x => x % N' == 0) := by
    rw [hN_eq]
    exact List.filter_congr (fun x _ => hpred x)
  rw [hfilt]
  exact count_multiples g N' hN'pos

theorem foldl_mul_eq (acc : Nat) (l : List Nat) :
    l.foldl (· * ·) acc = acc * l.foldl (· * ·) 1 := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.one_mul]
    rw [ih (acc * x), ih x, Nat.mul_assoc]

theorem nat_mul_eq_one_iff (a b : Nat) : a * b = 1 ↔ a = 1 ∧ b = 1 := by
  cases a with
  | zero => simp
  | succ a =>
    cases b with
    | zero => simp
    | succ b =>
      constructor
      · intro h
        have : (a + 1) * (b + 1) = a * b + a + b + 1 := by grind
        omega
      · rintro ⟨h1, h2⟩
        have ha : a = 0 := by omega
        have hb : b = 0 := by omega
        subst ha hb; rfl

theorem foldl_mul_eq_one_iff (l : List Nat) (hpos : ∀ x ∈ l, 0 < x) :
    l.foldl (· * ·) 1 = 1 ↔ ∀ x ∈ l, x = 1 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have ih' := ih (fun y hy => hpos y (List.mem_cons_of_mem x hy))
    simp only [List.foldl_cons, Nat.one_mul, List.mem_cons]
    rw [foldl_mul_eq x xs, nat_mul_eq_one_iff, ih']
    constructor
    · rintro ⟨hx, hxs⟩ y (rfl | hy)
      · exact hx
      · exact hxs y hy
    · intro hall
      exact ⟨hall x (Or.inl rfl), fun y hy => hall y (Or.inr hy)⟩

/-- **Every `N ≥ 2`, every homology type `H = (b, [t₁, …])` with `tᵢ > 0`:**
`terms N H = 1` if and only if `b = 0` and `gcd(tᵢ, N) = 1` for all `tᵢ ∈ H.2`. -/
theorem one_term_iff_all (N : Nat) (hN : 2 ≤ N) (H : Nat × List Nat)
    (ht : ∀ t ∈ H.2, 0 < t) :
    terms N H = 1 ↔ H.1 = 0 ∧ ∀ t ∈ H.2, Nat.gcd t N = 1 := by
  have hNpos : 0 < N := by omega
  unfold terms
  rw [nat_mul_eq_one_iff]
  have hpow : N ^ H.1 = 1 ↔ H.1 = 0 := by
    cases hb : H.1 with
    | zero => simp
    | succ b =>
      constructor
      · intro hpow1
        have hposb : 1 ≤ N ^ b := Nat.one_le_pow b N hNpos
        have : 2 ≤ N ^ (b + 1) := by
          rw [Nat.pow_succ]
          calc 2 = 1 * 2 := rfl
            _ ≤ N ^ b * N := Nat.mul_le_mul hposb hN
        omega
      · intro hb0; omega
  have hlist_pos : ∀ y ∈ H.2.map (fun t => homCount t N), 0 < y := by
    intro y hy
    obtain ⟨t, hmem, rfl⟩ := List.mem_map.mp hy
    rw [homCount_eq_gcd t N (ht t hmem) hNpos]
    exact Nat.gcd_pos_of_pos_right t hNpos
  rw [hpow, foldl_mul_eq_one_iff _ hlist_pos]
  refine and_congr_right fun _ => ?_
  constructor
  · intro hall t hmem
    have := hall (homCount t N) (List.mem_map.mpr ⟨t, hmem, rfl⟩)
    rwa [homCount_eq_gcd t N (ht t hmem) hNpos] at this
  · intro hall y hy
    obtain ⟨t, hmem, rfl⟩ := List.mem_map.mp hy
    rw [homCount_eq_gcd t N (ht t hmem) hNpos]
    exact hall t hmem

end ObeliskV6.Fusion.TermCount
