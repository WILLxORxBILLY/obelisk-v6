import ObeliskV6.Fusion.Ising

/-!
# Fusion — one interface for fusion rings, and the small rings as shared test objects

Lean core only.

**What this file gives.** A fusion ring of finite rank (EGNO Def. 3.1.7, a unital based ring with
non-negative integer structure constants) as a table `N a b c` on labels `0, …, size − 1`, with
`0` the unit and a duality `a ↦ ā`, together with its axioms, each a Boolean check over the labels.
A table becomes a `FusionRing` once every check is `true`; each check is closed by `decide`, so a
new ring is admitted by computation, and every general theorem below holds for all of them.

The axioms (labels below `size`):
* `unit`: `1 ⊗ a = a = a ⊗ 1`;
* `dual`: `ā` is a label and `ā̄ = a`;
* `based`: `1` occurs in `a ⊗ b` once if `b = ā` and not otherwise (EGNO (3.2));
* `assoc`: `Σ_e N_{ab}^e N_{ec}^d = Σ_e N_{bc}^e N_{ae}^d`;
* `frob`: `N_{ab}^c = N_{ā c}^b` (rigidity: Frobenius reciprocity).

**The shared rings** (each proved a fusion ring by `decide`):
* `vec n`: `Vec` over `ℤ/n`, `a ⊗ b = a + b`. Every label invertible.
* `ising`: labels `1, η, N` (as in `Fusion.Ising`): `η ⊗ η = 1`, `η ⊗ N = N`, `N ⊗ N = 1 + η`.
  It is `ty 2` relabelled; `ising_eq_ty` and `ising_agrees` tie it to `Fusion.Ising.fus`.
* `fib`: `τ ⊗ τ = 1 + τ`.
* `repS3`: `Rep(S₃)`, labels `1, sgn, std`: `std ⊗ std = 1 + sgn + std`.
* `ty n`: Tambara–Yamagami over `ℤ/n`: labels `0, …, n − 1` the group, `n` the line `m`;
  `a ⊗ m = m ⊗ a = m`, `m ⊗ m = Σ_a a`. Proved for `n = 1, …, 5` (`ty 1` is `Vec` over `ℤ/2`).
* `tyKlein`: Tambara–Yamagami over `ℤ/2 × ℤ/2` (group law `xor` on `0, 1, 2, 3`, line `4`):
  `m ⊗ m = 1 + a + b + ab`. This is the fusion ring of `Rep(D₄)`, `D₄` the symmetry group of the
  square, of order 8 (also written `Rep(D₈)`). `Bridges.MirrorFusion` realises it on the mirror.

**General statements** (every fusion ring): `invertible_iff` (a label is invertible exactly when
`a ⊗ ā` has one outcome), `unit_invertible`, and the count `outcomes`. Per ring: which labels
are invertible (`ty_line_not_invertible`, `fib_tau_not_invertible`, `repS3_std_not_invertible`,
`vec_all_invertible`), and the squared dimension of the line, `dsq`: the outcome count of
`m ⊗ m`, which is `n` for `ty n` (`ty_line_square_count`) and `4` for `tyKlein`.

The interface sits beside `Obelisk.Sandwich.FusionRules` (`Obelisk/Readings/NonInvertibility.lean`),
which assumes only the unit axiom; `Bridges.FusionRings` sends every `FusionRing` to it.
-/
namespace ObeliskV6.Fusion

/-- `sumTo f m = f 0 + … + f (m − 1)`. -/
def sumTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => sumTo f m + f m

/-- `allTo m p`: `p i` for every `i < m`. -/
def allTo (m : Nat) (p : Nat → Bool) : Bool := (List.range m).all p

theorem allTo_spec {m : Nat} {p : Nat → Bool} (h : allTo m p = true) {i : Nat} (hi : i < m) :
    p i = true := by
  unfold allTo at h
  rw [List.all_eq_true] at h
  exact h i (List.mem_range.mpr hi)

theorem allTo_intro {m : Nat} {p : Nat → Bool} (h : ∀ i, i < m → p i = true) :
    allTo m p = true := by
  unfold allTo
  rw [List.all_eq_true]
  intro i hi
  exact h i (List.mem_range.mp hi)

theorem sumTo_congr (f g : Nat → Nat) : ∀ m, (∀ i, i < m → f i = g i) → sumTo f m = sumTo g m
  | 0, _ => rfl
  | m + 1, h => by
      show sumTo f m + f m = sumTo g m + g m
      rw [sumTo_congr f g m (fun i hi => h i (by omega)), h m (by omega)]

/-- A sum of naturals is one exactly when one term is one and the rest are zero. -/
theorem sumTo_eq_one_of_single (f : Nat → Nat) (j : Nat) (hf : f j = 1)
    (h0 : ∀ i, i ≠ j → f i = 0) : ∀ m, j < m → sumTo f m = 1
  | 0, hj => absurd hj (by omega)
  | m + 1, hj => by
      show sumTo f m + f m = 1
      by_cases hjm : j = m
      · subst hjm
        have : sumTo f j = 0 := by
          have hz : ∀ k, k ≤ j → sumTo f k = 0 := by
            intro k hk
            induction k with
            | zero => rfl
            | succ k ih =>
              show sumTo f k + f k = 0
              rw [ih (by omega), h0 k (by omega)]
          exact hz j (Nat.le_refl j)
        rw [this, hf]
      · rw [sumTo_eq_one_of_single f j hf h0 m (by omega), h0 m (Ne.symm hjm)]

/-- A fusion table: labels `0, …, size − 1`, structure constants `N a b c` (the multiplicity of
`c` in `a ⊗ b`), duality `dual`. -/
structure Table where
  size : Nat
  N : Nat → Nat → Nat → Nat
  dual : Nat → Nat

namespace Table

variable (T : Table)

def unitCheck : Bool :=
  allTo T.size fun a => allTo T.size fun b =>
    T.N 0 a b == (if a = b then 1 else 0) && T.N a 0 b == (if a = b then 1 else 0)

def dualCheck : Bool :=
  allTo T.size fun a => decide (T.dual a < T.size) && T.dual (T.dual a) == a

def basedCheck : Bool :=
  allTo T.size fun a => allTo T.size fun b => T.N a b 0 == (if b = T.dual a then 1 else 0)

def assocCheck : Bool :=
  allTo T.size fun a => allTo T.size fun b => allTo T.size fun c => allTo T.size fun d =>
    sumTo (fun e => T.N a b e * T.N e c d) T.size == sumTo (fun e => T.N b c e * T.N a e d) T.size

def frobCheck : Bool :=
  allTo T.size fun a => allTo T.size fun b => allTo T.size fun c =>
    T.N a b c == T.N (T.dual a) c b

end Table

/-- A fusion ring of finite rank: a table whose five checks hold. -/
structure FusionRing extends Table where
  size_pos : 0 < size
  unit_ok : toTable.unitCheck = true
  dual_ok : toTable.dualCheck = true
  based_ok : toTable.basedCheck = true
  assoc_ok : toTable.assocCheck = true
  frob_ok : toTable.frobCheck = true

namespace FusionRing

variable (F : FusionRing)

theorem unit_left {a b : Nat} (ha : a < F.size) (hb : b < F.size) :
    F.N 0 a b = if a = b then 1 else 0 := by
  have h := allTo_spec (allTo_spec F.unit_ok ha) hb
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1

theorem unit_right {a b : Nat} (ha : a < F.size) (hb : b < F.size) :
    F.N a 0 b = if a = b then 1 else 0 := by
  have h := allTo_spec (allTo_spec F.unit_ok ha) hb
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.2

theorem dual_lt {a : Nat} (ha : a < F.size) : F.dual a < F.size := by
  have h := allTo_spec F.dual_ok ha
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact h.1

theorem dual_dual {a : Nat} (ha : a < F.size) : F.dual (F.dual a) = a := by
  have h := allTo_spec F.dual_ok ha
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact h.2

theorem based {a b : Nat} (ha : a < F.size) (hb : b < F.size) :
    F.N a b 0 = if b = F.dual a then 1 else 0 := by
  have h := allTo_spec (allTo_spec F.based_ok ha) hb
  simpa using h

theorem assoc {a b c d : Nat} (ha : a < F.size) (hb : b < F.size) (hc : c < F.size)
    (hd : d < F.size) :
    sumTo (fun e => F.N a b e * F.N e c d) F.size = sumTo (fun e => F.N b c e * F.N a e d) F.size := by
  have h := allTo_spec (allTo_spec (allTo_spec (allTo_spec F.assoc_ok ha) hb) hc) hd
  simpa using h

theorem frob {a b c : Nat} (ha : a < F.size) (hb : b < F.size) (hc : c < F.size) :
    F.N a b c = F.N (F.dual a) c b := by
  have h := allTo_spec (allTo_spec (allTo_spec F.frob_ok ha) hb) hc
  simpa using h

/-- The number of outcomes of `a ⊗ b`, counted with multiplicity. -/
def outcomes (a b : Nat) : Nat := sumTo (F.N a b) F.size

/-- `a` is invertible: `a ⊗ ā` has exactly one outcome (which `based` makes the unit). -/
def Invertible (a : Nat) : Prop := F.outcomes a (F.dual a) = 1

instance (a : Nat) : Decidable (F.Invertible a) := inferInstanceAs (Decidable (_ = _))

/-- `a ⊗ ā` contains the unit once; `a` is invertible exactly when nothing else occurs. -/
theorem unit_once {a : Nat} (ha : a < F.size) : F.N a (F.dual a) 0 = 1 := by
  rw [F.based ha (F.dual_lt ha)]
  simp

theorem invertible_iff {a : Nat} (ha : a < F.size) :
    F.Invertible a ↔ ∀ c, 0 < c → c < F.size → F.N a (F.dual a) c = 0 := by
  have h0 := F.unit_once ha
  unfold Invertible outcomes
  have key : ∀ m, 0 < m → (sumTo (F.N a (F.dual a)) m = 1 ↔
      ∀ c, 0 < c → c < m → F.N a (F.dual a) c = 0) := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      show sumTo _ m + _ = 1 ↔ _
      by_cases hm0 : m = 0
      · subst hm0
        show 0 + F.N a (F.dual a) 0 = 1 ↔ _
        rw [h0]
        exact ⟨fun _ c hc hc1 => by omega, fun _ => rfl⟩
      · have ih := ih (by omega)
        have hge : 1 ≤ sumTo (F.N a (F.dual a)) m := by
          have : ∀ k, 0 < k → 1 ≤ sumTo (F.N a (F.dual a)) k := by
            intro k hk
            induction k with
            | zero => omega
            | succ k ihk =>
              show 1 ≤ sumTo _ k + _
              by_cases hk0 : k = 0
              · subst hk0; show 1 ≤ 0 + _; rw [h0]; omega
              · have := ihk (by omega); omega
          exact this m (by omega)
        constructor
        · intro h c hc hcm
          have hlast : F.N a (F.dual a) m = 0 := by omega
          by_cases hcm' : c = m
          · subst hcm'; exact hlast
          · exact ih.mp (by omega) c hc (by omega)
        · intro h
          have h1 := ih.mpr (fun c hc hcm => h c hc (by omega))
          have h2 := h m (by omega) (by omega)
          omega
  exact key F.size F.size_pos

theorem unit_invertible : F.Invertible 0 := by
  rw [F.invertible_iff F.size_pos]
  intro c hc hcs
  have hd : F.dual 0 = 0 := by
    have h := F.based F.size_pos F.size_pos
    rw [F.unit_left F.size_pos F.size_pos] at h
    have hdl := F.dual_lt F.size_pos
    by_cases h0 : (0 : Nat) = F.dual 0
    · exact h0.symm
    · simp [h0] at h
  rw [hd, F.unit_left F.size_pos hcs]
  simp; omega

end FusionRing

/-! ## The shared rings -/

/-- `Vec` over `ℤ/n`: `a ⊗ b = a + b mod n`. -/
def vecTable (n : Nat) : Table where
  size := n
  N a b c := if (a + b) % n = c then 1 else 0
  dual a := (n - a) % n

/-- Tambara–Yamagami over `ℤ/n`: labels `0, …, n − 1` the group, `n` the line `m`. -/
def tyTable (n : Nat) : Table where
  size := n + 1
  N a b c :=
    if a < n ∧ b < n then (if c = (a + b) % n then 1 else 0)
    else if a < n ∨ b < n then (if c = n then 1 else 0)
    else (if c < n then 1 else 0)
  dual a := if a < n then (n - a) % n else n

/-- Tambara–Yamagami over `ℤ/2 × ℤ/2`, the fusion ring of `Rep(D₄)`: group `0, 1, 2, 3` under
`xor` (`0 = 1`, `1 = a`, `2 = b`, `3 = ab`), line `4 = m`. -/
def tyKleinTable : Table where
  size := 5
  N a b c :=
    if a < 4 ∧ b < 4 then (if c = a ^^^ b then 1 else 0)
    else if a < 4 ∨ b < 4 then (if c = 4 then 1 else 0)
    else (if c < 4 then 1 else 0)
  dual a := a

/-- Ising, labels `0 = 1`, `1 = η`, `2 = N`, as in `Fusion.Ising`. -/
def isingTable : Table where
  size := 3
  N a b c :=
    if a = 0 then (if b = c then 1 else 0)
    else if b = 0 then (if a = c then 1 else 0)
    else if a = 1 ∧ b = 1 then (if c = 0 then 1 else 0)
    else if a = 2 ∧ b = 2 then (if c = 2 then 0 else 1)
    else (if c = 2 then 1 else 0)
  dual a := a

/-- Fibonacci, labels `0 = 1`, `1 = τ`: `τ ⊗ τ = 1 + τ`. -/
def fibTable : Table where
  size := 2
  N a b c :=
    if a = 0 then (if b = c then 1 else 0)
    else if b = 0 then (if a = c then 1 else 0)
    else 1
  dual a := a

/-- `Rep(S₃)`, labels `0 = 1`, `1 = sgn`, `2 = std`. -/
def repS3Table : Table where
  size := 3
  N a b c :=
    if a = 0 then (if b = c then 1 else 0)
    else if b = 0 then (if a = c then 1 else 0)
    else if a = 1 ∧ b = 1 then (if c = 0 then 1 else 0)
    else if a = 2 ∧ b = 2 then 1
    else (if c = 2 then 1 else 0)
  dual a := a

/-- Build a ring from a table whose checks hold. -/
def FusionRing.ofChecks (T : Table) (h0 : 0 < T.size) (h1 : T.unitCheck = true)
    (h2 : T.dualCheck = true) (h3 : T.basedCheck = true) (h4 : T.assocCheck = true)
    (h5 : T.frobCheck = true) : FusionRing :=
  ⟨T, h0, h1, h2, h3, h4, h5⟩

def vec1 : FusionRing := .ofChecks (vecTable 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
def vec2 : FusionRing := .ofChecks (vecTable 2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
def vec3 : FusionRing := .ofChecks (vecTable 3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
def vec4 : FusionRing := .ofChecks (vecTable 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
def vec5 : FusionRing := .ofChecks (vecTable 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

def ty1 : FusionRing := .ofChecks (tyTable 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
def ty2 : FusionRing := .ofChecks (tyTable 2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
def ty3 : FusionRing := .ofChecks (tyTable 3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
def ty4 : FusionRing := .ofChecks (tyTable 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
def ty5 : FusionRing := .ofChecks (tyTable 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

def tyKlein : FusionRing := .ofChecks tyKleinTable (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
def ising : FusionRing := .ofChecks isingTable (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
def fib : FusionRing := .ofChecks fibTable (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
def repS3 : FusionRing := .ofChecks repS3Table (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-! ## Which labels are invertible -/

/-- Every label of `Vec` over `ℤ/n` is invertible (`n = 1, …, 5`). -/
theorem vec_all_invertible :
    (∀ a, a < 1 → vec1.Invertible a) ∧ (∀ a, a < 2 → vec2.Invertible a) ∧
    (∀ a, a < 3 → vec3.Invertible a) ∧ (∀ a, a < 4 → vec4.Invertible a) ∧
    (∀ a, a < 5 → vec5.Invertible a) := by
  decide

/-- In `ty n` every group label is invertible and, for `n ≥ 2`, the line `m = n` is not
(`n = 2, …, 5`). For `n = 1` the line is invertible: `ty 1` is `Vec` over `ℤ/2`. -/
theorem ty_line_not_invertible :
    ty1.Invertible 0 ∧ ty1.Invertible 1 ∧
    (∀ a, a < 2 → ty2.Invertible a) ∧ ¬ ty2.Invertible 2 ∧
    (∀ a, a < 3 → ty3.Invertible a) ∧ ¬ ty3.Invertible 3 ∧
    (∀ a, a < 4 → ty4.Invertible a) ∧ ¬ ty4.Invertible 4 ∧
    (∀ a, a < 5 → ty5.Invertible a) ∧ ¬ ty5.Invertible 5 := by
  decide

/-- `m ⊗ m` has `n` outcomes in `ty n`: the squared quantum dimension of the line is `|ℤ/n|`. -/
theorem ty_line_square_count :
    ty1.outcomes 1 1 = 1 ∧ ty2.outcomes 2 2 = 2 ∧ ty3.outcomes 3 3 = 3 ∧
    ty4.outcomes 4 4 = 4 ∧ ty5.outcomes 5 5 = 5 := by
  decide

/-- In `Rep(D₄)` (`tyKlein`) the four group labels are invertible, the line is not, and
`m ⊗ m = 1 + a + b + ab` has four outcomes, each once. -/
theorem tyKlein_line :
    (∀ a, a < 4 → tyKlein.Invertible a) ∧ ¬ tyKlein.Invertible 4 ∧
    tyKlein.N 4 4 0 = 1 ∧ tyKlein.N 4 4 1 = 1 ∧ tyKlein.N 4 4 2 = 1 ∧ tyKlein.N 4 4 3 = 1 ∧
    tyKlein.N 4 4 4 = 0 ∧ tyKlein.outcomes 4 4 = 4 := by
  decide

theorem fib_tau_not_invertible : fib.Invertible 0 ∧ ¬ fib.Invertible 1 := by decide

theorem repS3_std_not_invertible :
    repS3.Invertible 0 ∧ repS3.Invertible 1 ∧ ¬ repS3.Invertible 2 := by decide

theorem ising_N_not_invertible :
    ising.Invertible 0 ∧ ising.Invertible 1 ∧ ¬ ising.Invertible 2 := by decide

/-! ## Ising: one ring under two encodings -/

/-- `ising` is `ty 2`: Ising is Tambara–Yamagami over `ℤ/2`. -/
theorem ising_eq_ty :
    ∀ a, a < 3 → ∀ b, b < 3 → ∀ c, c < 3 → ising.N a b c = ty2.N a b c := by
  decide

/-- The labels of `Fusion.Ising` as numbers. -/
def isingLabel : Ising.L → Nat
  | .one => 0
  | .eta => 1
  | .N => 2

/-- `Fusion.Ising.fus` is `ising` under `isingLabel`. -/
theorem ising_agrees (x y z : Ising.L) :
    Ising.fus x y z = ising.N (isingLabel x) (isingLabel y) (isingLabel z) := by
  cases x <;> cases y <;> cases z <;> decide

/-- Fibonacci is not a Tambara–Yamagami ring: `τ ⊗ τ` contains `τ`. -/
theorem fib_tau_in_square : fib.N 1 1 1 = 1 := by decide

end ObeliskV6.Fusion
