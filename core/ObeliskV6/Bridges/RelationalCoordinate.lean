import ObeliskV6.Bridges.ManyCells
import ObeliskV6.Sums

/-!
# Join: the one relation between two cells that no local probe sees is `J ⊗ J`

Lean core only. Integer matrices and bit-coded words (`Bridges.ManyCells`); the finite statements
are closed by `decide`.

**Setting** (the real slice). Each cell has the real observables `I, X, Z`; `J = XZ` is the
interior element of `Forms.Traceless` (`J_interior`: `sq J = −1`). On two cells the products of
local real observables are the 9 strings over `I, X, Z`; the real symmetric `4 × 4` matrices are
spanned by the 10 real symmetric strings.

**1. Nine against ten.** `strings_9_10`: in the letter code (`I, X, Z, Y`), the strings with no
`Y` are 9, those with an even number of `Y` (the real symmetric ones) are 10, and the one extra is
`Y ⊗ Y`. `Q = J ⊗ J = −(Y ⊗ Y)` (`Y = iJ`). `trace_orthogonal`: the 10 real symmetric strings
`I, X, Z ⊗ I, X, Z` and `Q` are orthogonal for `tr(AB)`, each of norm 4, so they are a basis and
the missing direction is `Q`, orthogonal to every local product. `Q_twice_interior`: `Q` is the
interior element `J` on each cell. `congruence_det`: for every `2 × 2` matrix `g`,
`g J gᵀ = (det g) J`, so a local change `g ⊗ k` multiplies `Q` by `det g · det k`: under local
changes the missing direction stays the missing direction.

**2. The completion theorem.** In coordinates of an orthonormal basis whose last vector is `Q`, an
allowed coupling acts by an orthogonal matrix `M` (`MᵀM = MMᵀ = I`). `completion_iff`: `M` keeps the
local description (the coordinates other than the last) closed exactly when its last row is
`(0, …, 0, ±1)`, exactly when it sends `Q` to `±Q`. `one_extra_suffices`: the local coordinates and
`Q` together are every coordinate. `one_extra_needed`: when `M` sends `Q` out of its line, the
image of `Q` has a nonzero local coordinate: two states that agree on every local coordinate and
differ only in `Q` are told apart after `M`.

**3. The coupling that reads it, and the ones that do not.** For a real two-cell word `K` with
`Kᵀ = −K` and `K² = −I`, the flow `cI + sK` is orthogonal (`c² + s² = 1`). `reach_iff`: at
`(c, s) = (3/5, 4/5)` it keeps `Q` on its line exactly when `K` commutes with `Q`, and
`reachers`: the words that anticommute with `Q` are exactly `J ⊗ X`, `J ⊗ Z`, `X ⊗ J`, `Z ⊗ J`
(an interior element on one cell, an exterior one on the other). `read_out`: the flow of `J ⊗ X`
sends `25 Q` to `−7 Q + 24 (I ⊗ Z)`: the relation becomes a local port observable.
**Which operations of the repository reach `Q`.** `words_keep_Q`: conjugation by every signed
word (`ManyCells`) sends `Q` to `±Q`; local changes, including every single-cell flow of
`Forms.Traceless`, multiply it by `det g det k` (`congruence_det`); `swap_keeps_Q`: the swap of
the two cells fixes it, and the exchange of the two dualities on a cell (`X ↔ Z`, the swap of the
two fields) has determinant `−1` and only flips its sign. So none of them reaches `Q`: the
relational coordinate is **allowed** by the derivation, not forced by it. What reaches it is
the flow of a two-cell word that pairs an interior element with an exterior one; the repository
has those words (`ManyCells`) but no law that makes their flows happen.

**4. Graphs** (three cells). Strings are bit vectors; a quarter-turn of a generator `G`
sends an anticommuting string `P` to `GP` (up to sign). `closure_path`: on the path `1 − 2 − 3`
with local `Y` and both edge couplings `Y_iX_j`, `X_iY_j`, the strings reached from the local
products are 36 = `(4³ + 2³)/2`, exactly those with an even number of `Y`. `closure_directed`:
with only `Y₁X₂`, `Y₃X₂` (and local `Y`) they are 35, and `Y₁ I₂ Y₃` is never reached
(`Y1Y3_hidden`): it commutes with every generator. Connectivity alone does not decide. The count
for every graph on at most 4 vertices, `Π (4^m + 2^m)/2` over components, is checked in
`engine/emergence/check.py`; for all `n`, the written argument: `Y`s move along edges and pair up,
and real operations keep the parity of `Y` in each component.

**5. The real Bell states.** `bell_split`: the two equal mixtures `{Φ⁺, Ψ⁻}` and `{Φ⁻, Ψ⁺}` of the
real Bell states are `(I ± Q)/4`; every local product has the same value on both, and `Q` is `±1`.
`Q` is `XX · ZZ` (`Q_in_bell_lagrangian`): the third element of the entangled Lagrangian subgroup
`⟨XX, ZZ⟩` of `ManyCells`, whose joint fixed directions are the Bell states.

**Prior work.** That local real products on two rebits span 9 of the 10 real symmetric
directions and miss `Y ⊗ Y` is the failure of local tomography in real quantum theory (Hardy–Wootters,
"Limited Holism and Real-Vector-Space Quantum Theory", arXiv:1005.4870; the two-rebit concurrence
`|tr ρ (σ_y ⊗ σ_y)|` is in Caves–Fuchs–Rungta, arXiv:quant-ph/0009063), and `(4^m + 2^m)/2` is the
dimension of the real symmetric `2^m × 2^m` matrices. So the hidden direction is classical; this
module adds which couplings keep the local description closed and which read `Q`
(`completion_iff`, `reachers`), and the count over graphs with its directed counterexample.
-/
namespace ObeliskV6.Bridges.RelationalCoordinate

open ObeliskV6.Bridges.ManyCells

/-! ## 1. Nine against ten -/

/-- Letters `0 = I, 1 = X, 2 = Z, 3 = Y`. -/
def strings2 : List (Nat × Nat) := (List.range 4).flatMap fun p => (List.range 4).map fun q => (p, q)

def yCount (s : Nat × Nat) : Nat := (if s.1 = 3 then 1 else 0) + (if s.2 = 3 then 1 else 0)

theorem strings_9_10 :
    (strings2.filter fun s => yCount s = 0).length = 9 ∧
      (strings2.filter fun s => yCount s % 2 = 0).length = 10 ∧
      (strings2.filter fun s => yCount s % 2 = 0 ∧ yCount s ≠ 0) = [(3, 3)] := by decide

def Jm : Mat := [[0, -1], [1, 0]]
def Xm : Mat := [[0, 1], [1, 0]]
def Zm : Mat := [[1, 0], [0, -1]]
def Im : Mat := [[1, 0], [0, 1]]

def Q : Mat := kron Jm Jm

def locals : List Mat := [Im, Xm, Zm]

/-- The 10 real symmetric strings: the 9 local products and `Q`. -/
def realStrings : List Mat := (locals.flatMap fun A => locals.map fun B => kron A B) ++ [Q]

def tr4 (A : Mat) : Int := (List.range A.length).foldl (fun acc i => acc + (A.getD i []).getD i 0) 0

theorem trace_orthogonal :
    (List.range 10).all (fun i => (List.range 10).all fun j =>
      tr4 (mmul (realStrings.getD i []) (realStrings.getD j [])) == (if i = j then 4 else 0)) = true := by
  decide +kernel

theorem Q_twice_interior :
    Q = kron Jm Jm ∧ (ObeliskV6.Forms.Traceless.Traceless.mk 0 (-1) 1).sq = -1 := by
  refine ⟨rfl, ?_⟩; simp only [ObeliskV6.Forms.Traceless.Traceless.sq]; grind

/-- `g J gᵀ = (det g) J`. -/
theorem congruence_det (a b c d : Rat) :
    let gJ := (a * 0 + b * 1, a * (-1) + b * 0, c * 0 + d * 1, c * (-1) + d * 0)
    (gJ.1 * a + gJ.2.1 * b, gJ.1 * c + gJ.2.1 * d, gJ.2.2.1 * a + gJ.2.2.2 * b,
        gJ.2.2.1 * c + gJ.2.2.2 * d) =
      ((a * d - b * c) * 0, (a * d - b * c) * (-1), (a * d - b * c) * 1, (a * d - b * c) * 0) := by
  intro gJ; simp only [gJ, Prod.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-! ## 2. The completion theorem, in coordinates -/

open ObeliskV6.Sums

/-- A sum of squares of rationals is zero only when every term is. -/
theorem sum_sq_zero (n : Nat) (f : Nat → Rat) (h : S n (fun i => f i * f i) = 0) :
    ∀ i, i < n → f i = 0 := by
  induction n with
  | zero => intro i hi; omega
  | succ m ih =>
    rw [S_succ] at h
    have nn : ∀ k, 0 ≤ S k (fun i => f i * f i) := by
      intro k; induction k with
      | zero => show (0 : Rat) ≤ 0; decide
      | succ k ihk => rw [S_succ]; have := ObeliskV6.Forms.BinaryForm.sq_nn (f k); grind
    have a := nn m; have b := ObeliskV6.Forms.BinaryForm.sq_nn (f m)
    have hm : f m * f m = 0 := by grind
    have hs : S m (fun i => f i * f i) = 0 := by grind
    intro i hi
    by_cases e : i = m
    · subst e; rcases Rat.mul_eq_zero.mp hm with e | e <;> exact e
    · exact ih hs i (by omega)

theorem S_zero (n : Nat) : S n (fun _ => (0 : Rat)) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => rw [S_succ, ih]; grind

/-- A unit vector whose first `n` coordinates vanish has last coordinate `±1`. -/
theorem corner (n : Nat) (f : Nat → Rat) (hf : S (n + 1) (fun j => f j * f j) = 1)
    (h0 : ∀ j, j < n → f j = 0) : f n = 1 ∨ f n = -1 := by
  rw [S_succ, S_ext (g := fun _ => (0 : Rat)) (fun j hj => by rw [h0 j hj]; grind), S_zero] at hf
  have : (f n - 1) * (f n + 1) = 0 := by grind
  rcases Rat.mul_eq_zero.mp this with e | e
  · left; grind
  · right; grind

/-- A unit vector whose last coordinate is `±1` has its first `n` coordinates zero. -/
theorem rest (n : Nat) (f : Nat → Rat) (hf : S (n + 1) (fun j => f j * f j) = 1)
    (hn : f n * f n = 1) : ∀ j, j < n → f j = 0 := by
  rw [S_succ, hn] at hf
  exact sum_sq_zero n f (by grind)

/-- **The completion theorem.** For `M` whose last row and last column are unit vectors (as for
an orthogonal coupling): the last row vanishes off the corner exactly when the last column does
and the corner is `±1`: the coupling keeps the local coordinates closed exactly when it sends `Q`
to `±Q`. -/
theorem completion_iff (n : Nat) (M : Nat → Nat → Rat)
    (hrow : S (n + 1) (fun j => M n j * M n j) = 1)
    (hcol : S (n + 1) (fun i => M i n * M i n) = 1) :
    (∀ j, j < n → M n j = 0) ↔ ((∀ i, i < n → M i n = 0) ∧ (M n n = 1 ∨ M n n = -1)) := by
  constructor
  · intro h
    have c := corner n (fun j => M n j) hrow h
    have c2 : M n n * M n n = 1 := by rcases c with e | e <;> rw [e] <;> grind
    exact ⟨rest n (fun i => M i n) hcol c2, c⟩
  · rintro ⟨_, c⟩
    have c2 : M n n * M n n = 1 := by rcases c with e | e <;> rw [e] <;> grind
    exact rest n (fun j => M n j) hrow c2

/-- **One extra coordinate is needed when `Q` leaves its line**: then the image of `Q` has a
nonzero local coordinate. -/
theorem one_extra_needed (n : Nat) (M : Nat → Nat → Rat)
    (hrow : S (n + 1) (fun j => M n j * M n j) = 1)
    (hcol : S (n + 1) (fun i => M i n * M i n) = 1) (hmix : ¬ ∀ j, j < n → M n j = 0) :
    ∃ i, i < n ∧ M i n ≠ 0 := by
  refine Classical.byContradiction fun h => hmix ((completion_iff n M hrow hcol).mpr ⟨?_, ?_⟩)
  · intro i hi; exact Classical.byContradiction fun e => h ⟨i, hi, e⟩
  · exact corner n (fun i => M i n) hcol fun i hi =>
      Classical.byContradiction fun e => h ⟨i, hi, e⟩

/-- The local coordinates and `Q` are all the coordinates. -/
theorem one_extra_suffices (n : Nat) :
    ∀ i, i < n + 1 → (i < n ∨ i = n) := by intro i hi; omega

/-! ## 3. The coupling that reads `Q`, and the ones that do not -/

def mT (A : Mat) : Mat := (List.range A.length).map fun j => A.map fun r => r.getD j 0
def madd (A B : Mat) : Mat := (A.zip B).map fun (r, t) => (r.zip t).map fun (x, y) => x + y
def flow (c s : Int) (K : Mat) : Mat := madd (smulM c (W 0)) (smulM s K)

/-- **The flows that reach `Q`.** For each real two-cell word `K` with `Kᵀ = −K` and `K² = −I`,
the flow `3I + 4K` keeps `Q` on its line (`±25 Q`) exactly when `K` commutes with `Q`. -/
theorem reach_iff :
    (List.range 16).all (fun v =>
      !(mT (W v) == smulM (-1) (W v) && mmul (W v) (W v) == smulM (-1) (W 0)) ||
      ((mmul (mmul (flow 3 4 (W v)) Q) (mT (flow 3 4 (W v))) == smulM 25 Q ||
        mmul (mmul (flow 3 4 (W v)) Q) (mT (flow 3 4 (W v))) == smulM (-25) Q) ==
        (mmul (W v) Q == mmul Q (W v)))) = true := by decide +kernel

/-- **The words that reach `Q`**: `J ⊗ X` (7), `X ⊗ J` (11), `J ⊗ Z` (13), `Z ⊗ J` (14). -/
theorem reachers :
    (List.range 16).filter (fun v => mT (W v) == smulM (-1) (W v) &&
      mmul (W v) (W v) == smulM (-1) (W 0) && !(mmul (W v) Q == mmul Q (W v))) = [7, 11, 13, 14] ∧
      W 7 = kron Jm Xm ∧ W 11 = kron Xm Jm ∧ W 13 = kron Jm Zm ∧ W 14 = kron Zm Jm := by
  decide +kernel

/-- **The relation becomes a local port observable**: `25 Q ↦ −7 Q − 24 (I ⊗ Z)`. -/
theorem read_out :
    mmul (mmul (flow 3 4 (kron Jm Xm)) Q) (mT (flow 3 4 (kron Jm Xm))) =
      madd (smulM (-7) Q) (smulM (-24) (kron Im Zm)) := by decide +kernel

/-- Conjugation by every signed word keeps `Q` up to sign. -/
theorem words_keep_Q :
    (List.range 16).all (fun v => mmul (mmul (W v) Q) (mT (W v)) == Q ||
      mmul (mmul (W v) Q) (mT (W v)) == smulM (-1) Q) = true := by decide +kernel

def swapM : Mat := [[1, 0, 0, 0], [0, 0, 1, 0], [0, 1, 0, 0], [0, 0, 0, 1]]

/-- The swap of the two cells fixes `Q`; the exchange of the dualities `X ↔ Z` on one cell
(by `X + Z`, determinant `−2`) sends it to `−2 Q`. -/
theorem swap_keeps_Q :
    mmul (mmul swapM Q) (mT swapM) = Q ∧
      mmul (mmul (kron (madd Xm Zm) Im) Q) (mT (kron (madd Xm Zm) Im)) = smulM (-2) Q := by
  decide +kernel

/-! ## 4. Graphs on three cells -/

def sympV (n v w : Nat) : Bool :=
  (List.range n).foldl (fun acc i =>
    xor acc (xor (bt v i && bt w (n + i)) (bt v (n + i) && bt w i))) false

def noY (n v : Nat) : Bool := (List.range n).all fun i => !(bt v i && bt v (n + i))

def stepC (n : Nat) (gens : List Nat) (S : List Bool) : List Bool :=
  (List.range (4 ^ n)).map fun u =>
    S.getD u false || gens.any fun g => sympV n u g && S.getD (u ^^^ g) false

def iterC (n : Nat) (gens : List Nat) : Nat → List Bool → List Bool
  | 0, S => S
  | k + 1, S => iterC n gens k (stepC n gens S)

def closureC (n : Nat) (gens : List Nat) : List Bool :=
  iterC n gens 6 ((List.range (4 ^ n)).map (noY n))

def Yb (i : Nat) : Nat := 2 ^ i + 2 ^ (3 + i)
def Xb (i : Nat) : Nat := 2 ^ i

def pathGens : List Nat :=
  [Yb 0, Yb 1, Yb 2, Yb 0 + Xb 1, Xb 0 + Yb 1, Yb 1 + Xb 2, Xb 1 + Yb 2]
def directedGens : List Nat := [Yb 0, Yb 1, Yb 2, Yb 0 + Xb 1, Yb 2 + Xb 1]

def yParityEven (n v : Nat) : Bool :=
  ((List.range n).filter fun i => bt v i && bt v (n + i)).length % 2 == 0

/-- **The path: 36 = (4³ + 2³)/2 strings, exactly the even-`Y` ones.** -/
theorem closure_path :
    ((closureC 3 pathGens).filter id).length = 36 ∧
      (List.range 64).all (fun v => (closureC 3 pathGens).getD v false == yParityEven 3 v) = true := by
  decide +kernel

/-- **The directed control: 35, and `Y₁ I₂ Y₃` is not reached.** -/
theorem closure_directed :
    ((closureC 3 directedGens).filter id).length = 35 ∧
      (closureC 3 directedGens).getD (Yb 0 + Yb 2) false = false := by decide +kernel

theorem Y1Y3_hidden : directedGens.all (fun g => !(sympV 3 (Yb 0 + Yb 2) g)) = true := by decide

/-! ## 5. The real Bell states -/

def outerI (u : List Int) : Mat := u.map fun x => u.map fun y => x * y

/-- **`Q` splits the real Bell states into two mixtures with the same local statistics.** -/
theorem bell_split :
    madd (outerI [1, 0, 0, 1]) (outerI [0, 1, -1, 0]) = madd (W 0) Q ∧
      madd (outerI [1, 0, 0, -1]) (outerI [0, 1, 1, 0]) = madd (W 0) (smulM (-1) Q) ∧
      (List.range 9).all (fun i => tr4 (mmul (madd (W 0) Q) (realStrings.getD i [])) ==
        tr4 (mmul (madd (W 0) (smulM (-1) Q)) (realStrings.getD i []))) = true ∧
      tr4 (mmul (madd (W 0) Q) Q) = 4 ∧ tr4 (mmul (madd (W 0) (smulM (-1) Q)) Q) = -4 := by
  decide +kernel

/-- `Q = XX · ZZ`, the third element of the entangled Lagrangian subgroup `⟨XX, ZZ⟩`. -/
theorem Q_in_bell_lagrangian : mmul (W 3) (W 12) = Q ∧ lagrangians.contains [0, 3, 12, 15] = true := by
  decide +kernel

end ObeliskV6.Bridges.RelationalCoordinate
