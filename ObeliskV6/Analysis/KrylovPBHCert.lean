import ObeliskV6.Analysis.KrylovPBHSmall

/-!
# The two-sheet condition from a certificate checked by computation

`KrylovPBHSmall`, `KrylovPBHFive`, `KrylovPBHSix` prove `SheetsDisjoint n` at `n = 3..6` by
combining the sheet eigen-equations with `linear_combination`. The proof terms of that method grow
fast with `n` (the object file at `n = 6` is 286 MB; with this module it is 23 MB). This module does the same
algebra once for every `n` and leaves to each size only integer data, which the kernel checks by
evaluation.

- Polynomials in `λ` with integer coefficients are lists `IPoly` (constant term first), evaluated
  at a complex number by `ev`; `padd`, `pmul` and `psub` are carried by `ev` to `+`, `*`, `-`.
- A linear form in the cell densities `x p q` with polynomial coefficients is a `Row`. The density
  eigen-equations of a sheet, doubled to clear the half on the diagonal, are the rows
  `pencilRow n p q …`, defined for every `n` (`rowsE n`, `rowsI n`); `rowVal_pencilRow_eq_zero`
  turns each density equation of `ConeSpectralPBH` into `rowVal … = 0`.
- `checkSheet` checks that given polynomial coefficients (one list per cell: a row of the adjugate
  of the sheet's pencil) combine the rows into `λ f(λ) x_c` for every cell `c`; `bezCheck` checks
  an integer Bézout identity `S f_E + T f_I = R`.

Main results:
- `checkSheet_sound`, `bezCheck_sound`: what the two checks give.
- `sheetLE_eig_of_cert`, `sheetLIT_eig_of_cert`: a certificate for a sheet makes every nonzero
  eigenvalue of that sheet a root of `f`, for every `n ≥ 1`.
- `sheetsDisjoint_of_cert`: certificates for both sheets and a Bézout identity with `R ≠ 0` give
  `SheetsDisjoint n`.
-/

namespace ObeliskV6.Analysis.KrylovPBH.Cert

open Obelisk.Readings.ProductChannel Obelisk.Readings.ConeReductions
open Obelisk.Readings.ConeSpectralPBH Obelisk.Readings.ConePBHClosure
open Obelisk.Readings.ConeJointPBH

/-! ## Integer polynomials as lists -/

/-- A polynomial with integer coefficients, constant term first. -/
abbrev IPoly := List ℤ

/-- Evaluation at a complex number (Horner). -/
def ev : IPoly → ℂ → ℂ
  | [], _ => 0
  | a :: l, z => (a : ℂ) + z * ev l z

/-- Sum of two polynomials. -/
def padd : IPoly → IPoly → IPoly
  | [], m => m
  | a :: l, [] => a :: l
  | a :: l, b :: m => (a + b) :: padd l m

/-- An integer multiple of a polynomial. -/
def pscale (c : ℤ) : IPoly → IPoly
  | [] => []
  | a :: l => (c * a) :: pscale c l

/-- Product of two polynomials. -/
def pmul : IPoly → IPoly → IPoly
  | [], _ => []
  | a :: l, m => padd (pscale a m) (0 :: pmul l m)

/-- Difference of two polynomials. -/
def psub (l m : IPoly) : IPoly := padd l (pscale (-1) m)

/-- Every coefficient is zero. -/
def isZero : IPoly → Bool
  | [] => true
  | a :: l => a == 0 && isZero l

/-- A polynomial of `len` coefficients packed into one natural number, `B` bits each: the low
bit of each field is the sign, the rest the absolute value. Used to keep the certificate data
small. -/
def unpack (B : ℕ) : ℕ → ℕ → IPoly
  | 0, _ => []
  | len + 1, m =>
    let r := m % 2 ^ B
    (if r % 2 = 0 then ((r / 2 : ℕ) : ℤ) else -((r / 2 : ℕ) : ℤ)) :: unpack B len (m / 2 ^ B)

@[simp] theorem ev_nil (z : ℂ) : ev [] z = 0 := rfl

@[simp] theorem ev_cons (a : ℤ) (l : IPoly) (z : ℂ) : ev (a :: l) z = (a : ℂ) + z * ev l z := rfl

theorem ev_padd (l m : IPoly) (z : ℂ) : ev (padd l m) z = ev l z + ev m z := by
  induction l generalizing m with
  | nil => simp [padd]
  | cons a l ih =>
    cases m with
    | nil => simp [padd]
    | cons b m => simp only [padd, ev_cons, ih]; push_cast; ring

theorem ev_pscale (c : ℤ) (l : IPoly) (z : ℂ) : ev (pscale c l) z = c * ev l z := by
  induction l with
  | nil => simp [pscale]
  | cons a l ih => simp only [pscale, ev_cons, ih]; push_cast; ring

theorem ev_pmul (l m : IPoly) (z : ℂ) : ev (pmul l m) z = ev l z * ev m z := by
  induction l with
  | nil => simp [pmul]
  | cons a l ih => simp only [pmul, ev_padd, ev_pscale, ev_cons, ih]; push_cast; ring

theorem ev_psub (l m : IPoly) (z : ℂ) : ev (psub l m) z = ev l z - ev m z := by
  simp only [psub, ev_padd, ev_pscale]; push_cast; ring

theorem ev_of_isZero (l : IPoly) (h : isZero l = true) (z : ℂ) : ev l z = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [isZero, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, ih h.2]

/-! ## Linear forms in the cell densities -/

/-- A linear form in the densities `x p q`, with polynomial coefficients. -/
abbrev Row := List ((ℕ × ℕ) × IPoly)

/-- The value of a linear form at `λ` and the density `x`. -/
def rowVal (r : Row) (lam : ℂ) (x : ℕ → ℕ → ℂ) : ℂ :=
  (r.map fun e => ev e.2 lam * x e.1.1 e.1.2).sum

/-- The coefficient of the density at `k` in a linear form. -/
def collect (k : ℕ × ℕ) : Row → IPoly
  | [] => []
  | e :: r => if e.1 = k then padd e.2 (collect k r) else collect k r

/-- The rows scaled by the given polynomials, one polynomial per row, and concatenated. -/
def comb : List IPoly → List Row → Row
  | a :: A, r :: R => (r.map fun e => (e.1, pmul a e.2)) ++ comb A R
  | _, _ => []

theorem rowVal_nil (lam : ℂ) (x : ℕ → ℕ → ℂ) : rowVal [] lam x = 0 := rfl

theorem rowVal_cons (e : (ℕ × ℕ) × IPoly) (r : Row) (lam : ℂ) (x : ℕ → ℕ → ℂ) :
    rowVal (e :: r) lam x = ev e.2 lam * x e.1.1 e.1.2 + rowVal r lam x := by
  simp [rowVal]

theorem rowVal_append (r s : Row) (lam : ℂ) (x : ℕ → ℕ → ℂ) :
    rowVal (r ++ s) lam x = rowVal r lam x + rowVal s lam x := by
  simp [rowVal]

theorem rowVal_scale (a : IPoly) (r : Row) (lam : ℂ) (x : ℕ → ℕ → ℂ) :
    rowVal (r.map fun e => (e.1, pmul a e.2)) lam x = ev a lam * rowVal r lam x := by
  induction r with
  | nil => simp [rowVal]
  | cons e r ih =>
    simp only [List.map_cons, rowVal_cons, ih, ev_pmul]
    ring

theorem rowVal_comb_eq_zero (A : List IPoly) (R : List Row) (lam : ℂ) (x : ℕ → ℕ → ℂ)
    (hR : ∀ r ∈ R, rowVal r lam x = 0) : rowVal (comb A R) lam x = 0 := by
  induction A generalizing R with
  | nil => cases R <;> rfl
  | cons a A ih =>
    cases R with
    | nil => rfl
    | cons r R =>
      simp only [comb, rowVal_append, rowVal_scale]
      rw [hR r (by simp), ih R (fun s hs => hR s (by simp [hs]))]
      ring

/-- A linear form, written as a sum over a finite set of cells holding every key whose
coefficient is not the zero polynomial. -/
theorem rowVal_eq_sum_collect (S : Finset (ℕ × ℕ)) (r : Row) (lam : ℂ) (x : ℕ → ℕ → ℂ)
    (hr : ∀ e ∈ r, e.1 ∈ S ∨ isZero e.2 = true) :
    rowVal r lam x = ∑ k ∈ S, ev (collect k r) lam * x k.1 k.2 := by
  induction r with
  | nil => simp [rowVal, collect]
  | cons e r ih =>
    rw [rowVal_cons, ih (fun e' he' => hr e' (by simp [he']))]
    have hsplit : ∀ k ∈ S, ev (collect k (e :: r)) lam * x k.1 k.2 =
        (if e.1 = k then ev e.2 lam * x k.1 k.2 else 0) + ev (collect k r) lam * x k.1 k.2 := by
      intro k _
      by_cases hk : e.1 = k
      · simp only [collect, hk, ite_true, ev_padd]; ring
      · simp [collect, hk]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq]
    rcases hr e (by simp) with he | he
    · simp [he]
    · simp [ev_of_isZero _ he]

/-! ## The checks -/

/-- The polynomials `A` (one per row of `R`) combine the rows into `t · x_c`, with every key of
the combination a cell of `cs` or carrying the zero polynomial. -/
def checkCell (cs : List (ℕ × ℕ)) (A : List IPoly) (R : List Row) (c : ℕ × ℕ) (t : IPoly) :
    Bool :=
  (comb A R).all (fun e => decide (e.1 ∈ cs) || isZero e.2) && decide (c ∈ cs) &&
    cs.all (fun k => isZero (psub (collect k (comb A R)) (if k = c then t else [])))

theorem checkCell_sound (cs : List (ℕ × ℕ)) (A : List IPoly) (R : List Row) (c : ℕ × ℕ)
    (t : IPoly) (h : checkCell cs A R c t = true) (lam : ℂ) (x : ℕ → ℕ → ℂ)
    (hR : ∀ r ∈ R, rowVal r lam x = 0) : ev t lam * x c.1 c.2 = 0 := by
  simp only [checkCell, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨⟨hkeys, hc⟩, hcoef⟩ := h
  have h0 := rowVal_comb_eq_zero A R lam x hR
  rw [rowVal_eq_sum_collect cs.toFinset (comb A R) lam x
    (fun e he => by simpa using hkeys e he)] at h0
  have hk : ∀ k ∈ cs.toFinset, ev (collect k (comb A R)) lam * x k.1 k.2 =
      if c = k then ev t lam * x k.1 k.2 else 0 := by
    intro k hk
    have := ev_of_isZero _ (hcoef k (List.mem_toFinset.mp hk)) lam
    rw [ev_psub, sub_eq_zero] at this
    rw [this]
    by_cases hck : c = k
    · simp [hck]
    · simp [Ne.symm hck, hck]
  rw [Finset.sum_congr rfl hk, Finset.sum_ite_eq] at h0
  simpa [List.mem_toFinset.mpr hc] using h0

/-- One polynomial list per cell of `cs`, in order, each passing `checkCell` for its cell. -/
def checkSheet (cs0 : List (ℕ × ℕ)) (R : List Row) (t : IPoly) :
    List (ℕ × ℕ) → List (List IPoly) → Bool
  | [], _ => true
  | c :: cs, a :: A => checkCell cs0 a R c t && checkSheet cs0 R t cs A
  | _ :: _, [] => false

theorem checkSheet_sound (cs0 : List (ℕ × ℕ)) (R : List Row) (t : IPoly) (cs : List (ℕ × ℕ))
    (A : List (List IPoly)) (h : checkSheet cs0 R t cs A = true) (lam : ℂ) (x : ℕ → ℕ → ℂ)
    (hR : ∀ r ∈ R, rowVal r lam x = 0) : ∀ c ∈ cs, ev t lam * x c.1 c.2 = 0 := by
  induction cs generalizing A with
  | nil => simp
  | cons c cs ih =>
    cases A with
    | nil => simp [checkSheet] at h
    | cons a A =>
      simp only [checkSheet, Bool.and_eq_true] at h
      intro c' hc'
      rcases List.mem_cons.mp hc' with rfl | hc'
      · exact checkCell_sound cs0 a R c' t h.1 lam x hR
      · exact ih A h.2 c' hc'

theorem checkSheet_nil (cs0 : List (ℕ × ℕ)) (R : List Row) (t : IPoly) :
    checkSheet cs0 R t [] [] = true := rfl

/-- `checkSheet` one cell at a time, so that each cell is checked by its own declaration. -/
theorem checkSheet_cons {cs0 : List (ℕ × ℕ)} {R : List Row} {t : IPoly} {c : ℕ × ℕ}
    {cs : List (ℕ × ℕ)} {a : List IPoly} {A : List (List IPoly)}
    (h1 : checkCell cs0 a R c t = true) (h2 : checkSheet cs0 R t cs A = true) :
    checkSheet cs0 R t (c :: cs) (a :: A) = true := by
  simp [checkSheet, h1, h2]

/-- An integer Bézout identity `S f_E + T f_I = R`. -/
def bezCheck (S T fE fI : IPoly) (R : ℤ) : Bool :=
  isZero (psub (padd (pmul S fE) (pmul T fI)) [R])

theorem bezCheck_sound (S T fE fI : IPoly) (R : ℤ) (h : bezCheck S T fE fI R = true) (z : ℂ) :
    ev S z * ev fE z + ev T z * ev fI z = R := by
  have := ev_of_isZero _ h z
  rw [ev_psub, ev_padd, ev_pmul, ev_pmul, sub_eq_zero] at this
  simpa using this

/-! ## The pencil of a sheet, for every size -/

/-- The cells of `T_n`, row by row: `(p, q)` with `q ≤ p < n`. -/
def cells (n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun p => (List.range (p + 1)).map fun q => (p, q)

theorem mem_cells (n p q : ℕ) : (p, q) ∈ cells n ↔ inTri n p q := by
  simp only [cells, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq, inTri]
  constructor
  · rintro ⟨a, ha, b, hb, rfl, rfl⟩; omega
  · rintro ⟨h1, h2⟩; exact ⟨p, h2, q, by omega, rfl, rfl⟩

/-- Twice the density eigen-equation at the cell `(p, q)`, as a row: rate `b` scales the mass
(halved on the diagonal), `u`, `d`, `r`, `l` are the rates to the cells `(p + 1, q)`,
`(p − 1, q)`, `(p, q + 1)`, `(p, q − 1)`. -/
def pencilRow (n p q b u d r l : ℕ) : Row :=
  let cu : ℤ := if p + 1 < n then 2 * (u : ℤ) else 0
  let cd : ℤ := if q < p then 2 * (d : ℤ) else 0
  let cr : ℤ := if q + 1 ≤ p then 2 * (r : ℤ) else 0
  let cl : ℤ := if 0 < q then 2 * (l : ℤ) else 0
  [((p, q), [cu + cd + cr + cl, if p = q then (b : ℤ) else 2 * (b : ℤ)]),
   ((p + 1, q), [-cu]), ((p - 1, q), [-cd]), ((p, q + 1), [-cr]), ((p, q - 1), [-cl])]

theorem rowVal_pencilRow_eq_zero (n p q b u d r l : ℕ) (lam : ℂ) (x : ℕ → ℕ → ℂ)
    (e : (if p = q then ratHomComplex.toFun (1 / 2 : ℚ) else 1) *
        ratHomComplex.toFun ((b : ℕ) : ℚ) * lam * x p q =
      (if p + 1 < n then ratHomComplex.toFun ((u : ℕ) : ℚ) * (x (p + 1) q - x p q) else 0) +
      (if q < p then ratHomComplex.toFun ((d : ℕ) : ℚ) * (x (p - 1) q - x p q) else 0) +
      (if q + 1 ≤ p then ratHomComplex.toFun ((r : ℕ) : ℚ) * (x p (q + 1) - x p q) else 0) +
      (if 0 < q then ratHomComplex.toFun ((l : ℕ) : ℚ) * (x p (q - 1) - x p q) else 0)) :
    rowVal (pencilRow n p q b u d r l) lam x = 0 := by
  simp only [ratHomComplex] at e
  simp only [pencilRow, rowVal, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ev_cons,
    ev_nil]
  split_ifs at e ⊢ <;> push_cast at e ⊢ <;> linear_combination 2 * e

/-- The rows of the exterior sheet. -/
def rowsE (n : ℕ) : List Row :=
  (cells n).map fun c =>
    pencilRow n c.1 c.2 (2 * c.1 + 1) (2 * (c.1 + 1)) (2 * c.1) (2 * c.1 + 1) (2 * c.1 + 1)

/-- The rows of the interior sheet (transposed). -/
def rowsI (n : ℕ) : List Row :=
  (cells n).map fun c =>
    pencilRow n c.1 c.2 (2 * c.2 + 1) (2 * c.2 + 1) (2 * c.2 + 1) (2 * (c.2 + 1)) (2 * c.2)

/-! ## From a certificate to the two-sheet condition -/

/-- A certificate for the exterior sheet makes every nonzero eigenvalue a root of `f`. -/
theorem sheetLE_eig_of_cert (n : ℕ) (hn : 1 ≤ n) (A : List (List IPoly)) (f : IPoly)
    (hc : checkSheet (cells n) (rowsE n) (0 :: f) (cells n) A = true) (lam : ℂ) (hlam : lam ≠ 0)
    (h : HasSheetEig ratHomComplex n lam (sheetLEKernel n)) : ev f lam = 0 := by
  obtain ⟨u, heig, p, q, hpq, hne⟩ := h
  let x : ℕ → ℕ → ℂ := fun a b => u a b * ratHomComplex.toFun (1 / volE n a b)
  have hR : ∀ r ∈ rowsE n, rowVal r lam x = 0 := by
    intro r hr
    simp only [rowsE, List.mem_map] at hr
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := hr
    exact rowVal_pencilRow_eq_zero n a b _ _ _ _ _ lam x
      (sheetLE_eigen_density_eq ratHomComplex n hn lam u heig a b ((mem_cells n a b).mp hab))
  have hcell := checkSheet_sound _ _ _ _ A hc lam x hR (p, q) ((mem_cells n p q).mpr hpq)
  simp only [ev_cons, Int.cast_zero, zero_add] at hcell
  have hx : x p q ≠ 0 := by
    simp only [x, ratHomComplex]
    refine mul_ne_zero hne ?_
    have := volE_pos n p q hn
    exact_mod_cast (one_div_pos.mpr this).ne'
  rcases mul_eq_zero.mp hcell with h1 | h1
  · rcases mul_eq_zero.mp h1 with h2 | h2
    · exact absurd h2 hlam
    · exact h2
  · exact absurd h1 hx

/-- A certificate for the interior sheet makes every nonzero eigenvalue a root of `f`. -/
theorem sheetLIT_eig_of_cert (n : ℕ) (hn : 1 ≤ n) (A : List (List IPoly)) (f : IPoly)
    (hc : checkSheet (cells n) (rowsI n) (0 :: f) (cells n) A = true) (lam : ℂ) (hlam : lam ≠ 0)
    (h : HasSheetEig ratHomComplex n lam (sheetLITKernel n)) : ev f lam = 0 := by
  obtain ⟨u, heig, p, q, hpq, hne⟩ := h
  let x : ℕ → ℕ → ℂ := fun a b => u a b * ratHomComplex.toFun (1 / volIT n a b)
  have hR : ∀ r ∈ rowsI n, rowVal r lam x = 0 := by
    intro r hr
    simp only [rowsI, List.mem_map] at hr
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := hr
    exact rowVal_pencilRow_eq_zero n a b _ _ _ _ _ lam x
      (sheetLIT_eigen_density_eq ratHomComplex n hn lam u heig a b ((mem_cells n a b).mp hab))
  have hcell := checkSheet_sound _ _ _ _ A hc lam x hR (p, q) ((mem_cells n p q).mpr hpq)
  simp only [ev_cons, Int.cast_zero, zero_add] at hcell
  have hx : x p q ≠ 0 := by
    simp only [x, ratHomComplex]
    refine mul_ne_zero hne ?_
    have := volIT_pos n p q hn
    exact_mod_cast (one_div_pos.mpr this).ne'
  rcases mul_eq_zero.mp hcell with h1 | h1
  · rcases mul_eq_zero.mp h1 with h2 | h2
    · exact absurd h2 hlam
    · exact h2
  · exact absurd h1 hx

/-- **The two-sheet condition from certificates.** Certificates for both sheets with polynomials
`f_E`, `f_I`, and an integer Bézout identity `S f_E + T f_I = R` with `R ≠ 0`, give
`SheetsDisjoint n`. -/
theorem sheetsDisjoint_of_cert (n : ℕ) (hn : 1 ≤ n) (AE AI : List (List IPoly))
    (fE fI S T : IPoly) (R : ℤ)
    (hE : checkSheet (cells n) (rowsE n) (0 :: fE) (cells n) AE = true)
    (hI : checkSheet (cells n) (rowsI n) (0 :: fI) (cells n) AI = true)
    (hB : bezCheck S T fE fI R = true) (hR : R ≠ 0) : SheetsDisjoint n := by
  intro lam hlam hboth
  have h1 := sheetLE_eig_of_cert n hn AE fE hE lam hlam hboth.1
  have h2 := sheetLIT_eig_of_cert n hn AI fI hI lam hlam hboth.2
  have h3 := bezCheck_sound S T fE fI R hB lam
  rw [h1, h2] at h3
  simp only [mul_zero, add_zero] at h3
  exact hR (by exact_mod_cast h3.symm)

end ObeliskV6.Analysis.KrylovPBH.Cert
