import ObeliskV6.Fusion.Rings
import Obelisk.Readings.Dynamics.Divisible

/-!
# Join: the character transform of a fusion ring casts an indivisible shadow

Lean core only. Joins `ObeliskV6.Fusion.Rings` (fusion rings as tables) to
`Obelisk.Readings.Dynamics.Divisible` (stochastic tables, divisibility). The stated choice, as in
`Bridges.DefectShadow`: the *stochastic shadow* of an operator is its entrywise squared modulus.

**The transform.** A commutative fusion ring whose labels are self-dual has characters: maps
`χ_k` from labels to numbers with `χ_k(a) χ_k(b) = Σ_c N_{ab}^c χ_k(c)`, one for each common
eigenvector of the fusion matrices. Orthogonal characters, normalised, make the unitary `U` that
carries the label basis to the eigenbasis of the fusion rules: `U_{a k} = χ_k(a) / ‖χ_k‖`. This is
the map the duality (gauging) defect acts by: for `ℤ/2` it is the Hadamard of the Kramers–Wannier
defect (`Bridges.DefectShadow`), for `Rep(S₃)` the character table of `S₃`. Its shadow is the
stochastic table `Γ(a | k) = χ_k(a)² / ‖χ_k‖²`, and `U` then `U†` returns: the shadow process
is `1, Γ, 1`.

**Proved, for `Rep(S₃)` and for `Rep(D₄)` (`Fusion.tyKlein`, the ring of `Bridges.MirrorFusion`):**
* the integer characters are characters of the ring (`repS3_chars`, `tyKlein_chars`) and are
  orthogonal (`repS3_orth`, `tyKlein_orth`), so `U` is unitary and the return is the identity;
* `Γ` is stochastic (`repS3_shadow_stochastic`, `tyKlein_shadow_stochastic`);
* **no table at all joins `Γ` back to the identity**, so the shadow process is indivisible
  (`repS3_shadow_indivisible`, `tyKlein_shadow_indivisible`). For `Rep(S₃)`, `Γ` sends
  `(1, 1, −2)` to zero (`repS3_shadow_kernel`); for `Rep(D₄)`, the two characters that differ only
  on the line `m` (`±2`) have the same shadow column.

The general step (`no_return_of_kernel`): a table that sends a nonzero vector to zero cannot be
joined back to the identity by any table. Fibonacci's characters (`1, φ`) and (`1, 1 − φ`) are
irrational; its shadow is certified exactly over `ℚ(√5)` in `engine/dynamics/fusion_shadow.py`,
where the only candidate divider back to the identity is `[[1 − φ, φ], [φ, 1 − φ]]`, with the
negative entry `1 − φ = −1/φ`.
-/

namespace ObeliskV6.Bridges.FusionShadow

open Obelisk Obelisk.Readings.CellPermanent Obelisk.Readings.ProductChannel Obelisk.Readings.Dynamics

/-! ## The general step -/

/-- **A table with a kernel cannot be joined back to the identity.** If `A v = 0` with `v k ≠ 0`,
no table `K` has `K A = 1` on `n` readings. -/
theorem no_return_of_kernel (n : Nat) (A : ChanceTable) (v : Nat → Rat) (k : Nat) (hk : k < n)
    (hv : v k ≠ 0) (hA : ∀ i, i < n → sumTo n (fun j => A i j * v j) = 0) :
    ¬ ∃ K, Joins n K A idT := by
  rintro ⟨K, hK⟩
  apply hv
  have h1 : sumTo n (fun j => idT k j * v j) = v k := by
    rw [sumTo_single n k _ hk (fun j _ hne => by simp [idT, Ne.symm hne])]
    simp [idT]
  rw [← h1]
  have h2 : sumTo n (fun j => idT k j * v j) =
      sumTo n (fun j => sumTo n (fun m => K k m * A m j * v j)) := by
    apply sumTo_congr; intro j hj
    rw [hK k j hk hj]
    unfold tmul
    rw [Rat.mul_comm, ← sumTo_mul]
    apply sumTo_congr; intro m _
    grind
  rw [h2, sumTo_comm]
  apply sumTo_zero; intro m hm
  have h3 : sumTo n (fun j => K k m * A m j * v j) = K k m * sumTo n (fun j => A m j * v j) := by
    rw [← sumTo_mul]
    apply sumTo_congr; intro j _
    grind
  rw [h3, hA m hm]
  grind

/-! ## Characters and their shadow -/

/-- `χ` is a family of characters of the ring `F`: `χ_k(a) χ_k(b) = Σ_c N_{ab}^c χ_k(c)`. -/
def charCheck (F : Fusion.FusionRing) (chi : Nat → Nat → Int) : Bool :=
  (List.range F.size).all fun k => (List.range F.size).all fun a => (List.range F.size).all fun b =>
    chi k a * chi k b ==
      (List.range F.size).foldl (fun acc c => acc + (F.N a b c : Int) * chi k c) 0

/-- Distinct characters are orthogonal: `Σ_a χ_k(a) χ_l(a) = 0` for `k ≠ l`. -/
def orthCheck (n : Nat) (chi : Nat → Nat → Int) : Bool :=
  (List.range n).all fun k => (List.range n).all fun l =>
    k == l || (List.range n).foldl (fun acc a => acc + chi k a * chi l a) 0 == 0

/-- The squared norm `‖χ_k‖² = Σ_a χ_k(a)²`. -/
def normSq (n : Nat) (chi : Nat → Nat → Int) (k : Nat) : Int :=
  (List.range n).foldl (fun acc a => acc + chi k a * chi k a) 0

/-- **The shadow of the character transform**: `Γ(a | k) = χ_k(a)² / ‖χ_k‖²`. -/
def shadow (n : Nat) (chi : Nat → Nat → Int) : ChanceTable :=
  fun a k => ((chi k a * chi k a : Int) : Rat) / ((normSq n chi k : Int) : Rat)

/-- The shadow process: identity, the shadow of `U`, the identity (the shadow of `U† U = 1`). -/
def shadowProcess (n : Nat) (chi : Nat → Nat → Int) : Nat → ChanceTable
  | 1 => shadow n chi
  | _ => idT

/-! ## `Rep(S₃)` -/

/-- The characters of `Rep(S₃)` on labels `1, sgn, std`: the classes of the identity, a
transposition, a 3-cycle. -/
def repS3Chi : Nat → Nat → Int
  | 0, a => if a = 2 then 2 else 1
  | 1, a => if a = 0 then 1 else if a = 1 then -1 else 0
  | _, a => if a = 2 then -1 else 1

theorem repS3_chars : charCheck Fusion.repS3 repS3Chi = true := by decide +kernel
theorem repS3_orth : orthCheck 3 repS3Chi = true := by decide +kernel

theorem repS3_shadow_stochastic : Stochastic 3 (shadow 3 repS3Chi) := by
  refine ⟨?_, ?_⟩
  · have h : ∀ i, i < 3 → ∀ j, j < 3 → 0 ≤ shadow 3 repS3Chi i j := by decide +kernel
    exact fun i j hi hj => h i hi j hj
  · have h : ∀ j, j < 3 → sumTo 3 (fun i => shadow 3 repS3Chi i j) = 1 := by decide +kernel
    exact h

/-- `Γ` sends `(1, 1, −2)` to zero. -/
theorem repS3_shadow_kernel :
    ∀ i, i < 3 → sumTo 3 (fun j => shadow 3 repS3Chi i j * (if j = 2 then -2 else 1)) = 0 := by
  decide +kernel

/-- **The character transform of `Rep(S₃)` casts an indivisible shadow.** -/
theorem repS3_shadow_indivisible : Indivisible 3 (shadowProcess 3 repS3Chi) := by
  intro h
  obtain ⟨K, _, hK⟩ := h 1 2 (by decide)
  exact no_return_of_kernel 3 _ (fun j => if j = 2 then -2 else 1) 0 (by decide)
    (by decide +kernel) repS3_shadow_kernel ⟨K, hK⟩

/-! ## `Rep(D₄)`: Tambara–Yamagami over `ℤ/2 × ℤ/2` -/

/-- The characters of `tyKlein`: the line `m` (label `4`) has value `±2` on the two characters
trivial on the group, and `0` on the three that are not. -/
def tyKleinChi : Nat → Nat → Int
  | 0, a => if a = 4 then 2 else 1
  | 1, a => if a = 4 then -2 else 1
  | 2, a => if a = 4 then 0 else if a = 1 ∨ a = 3 then -1 else 1
  | 3, a => if a = 4 then 0 else if a = 2 ∨ a = 3 then -1 else 1
  | _, a => if a = 4 then 0 else if a = 1 ∨ a = 2 then -1 else 1

theorem tyKlein_chars : charCheck Fusion.tyKlein tyKleinChi = true := by decide +kernel
theorem tyKlein_orth : orthCheck 5 tyKleinChi = true := by decide +kernel

theorem tyKlein_shadow_stochastic : Stochastic 5 (shadow 5 tyKleinChi) := by
  refine ⟨?_, ?_⟩
  · have h : ∀ i, i < 5 → ∀ j, j < 5 → 0 ≤ shadow 5 tyKleinChi i j := by decide +kernel
    exact fun i j hi hj => h i hi j hj
  · have h : ∀ j, j < 5 → sumTo 5 (fun i => shadow 5 tyKleinChi i j) = 1 := by decide +kernel
    exact h

/-- **The character transform of `Rep(D₄)` casts an indivisible shadow**: its first two shadow
columns are equal and the identity's are not. -/
theorem tyKlein_shadow_indivisible : Indivisible 5 (shadowProcess 5 tyKleinChi) := by
  intro h
  obtain ⟨K, _, hK⟩ := h 1 2 (by decide)
  exact no_join_of_columns 5 _ _ 0 1 0 (by decide) (by decide) (by decide)
    (by
      have h : ∀ j, j < 5 → shadow 5 tyKleinChi j 0 = shadow 5 tyKleinChi j 1 := by decide +kernel
      exact h)
    (by decide +kernel) ⟨K, hK⟩

end ObeliskV6.Bridges.FusionShadow
