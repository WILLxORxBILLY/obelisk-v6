import ObeliskV6.Forms.ResponseSufficiency

/-!
# One bit forces the Clifford relations and the round cone: the algebra from the compressions

Lean core only, in any ring (not necessarily commutative). Builds on `Forms.ResponseSufficiency`.
A sharp binary port is an involution `U = P − Q` with complementary idempotents `P`, `Q` (its
`+` and `−` sectors). For a state faithful on a sector, "measuring the next port `V` gains exactly
one bit" is the requirement that the record is fair and private, `ΔS = H(B) − I(R; B) = 1`; for a
faithful state this is the compression equality `P V P = 0` on that sector (the `+` sector; `Q V Q = 0`
on the `−` sector). Here the equalities are the hypotheses, and everything after them is proved. The step from
entropy to these equalities is `Analysis.Information.OneBitClifford.one_bit_iff`: on the maximally
mixed state of a sector, exactly one bit of collision entropy is `PVP = 0`. The von Neumann form
for general faithful states is still open. (Written in the quadratic-form lane; moved here with
item 70.)

**1. The seed and balance.** `seed`: one bit on both sectors (`P V P = 0`, `Q V Q = 0`) makes `U` and
`V` anticommute (`ResponseSufficiency.anticomm_blocks`). `balance`: then `V P V = Q`, so `V` carries
each sector onto the other: the port is balanced.

**2. Spreading.** `spread`: if `U` is balanced (`V P V = Q` for an involution `V`) and its `−` corner
is finite (`yx = Q ⇒ xy = Q` there, as in every finite-dimensional algebra), then a port `W` with one
bit on the `+` sector alone (`P W P = 0`) also has `Q W Q = 0`. Proof: `W² = 1` gives `BC = P` and
`BD = 0` for the blocks `B = PWQ`, `C = QWP`, `D = QWQ`; balance and finiteness give `CB = Q`; so
`D = (CB) D = C (BD) = 0`. No positivity is used.

**3. The theorem.** `one_bit_clifford`: for ports `U 0, …, U (n − 1)`, `n ≥ 2`, with finite `−`
corners, the `n(n − 1)/2 + 1` equalities `P i · U j · P i = 0` (`i < j`) and `Q 0 · U 1 · Q 0 = 0`
force `U i U j + U j U i = 0` for every `i < j`; `all_balanced`: every port is balanced
(`U 1 · P 0 · U 1 = Q 0` at index `0`, and `U 0 · P i · U 0 = Q i` for `i > 0`). No angle,
orthogonal pair or cone equation is among the premises.

**4. The round cone.** `square_law`: for pairwise anticommuting involutions with central
coefficients, `(Σ cᵢ Uᵢ)² = Σ cᵢ²`. So the span of `1` and the ports is the spin factor, whose
positive cone is `t ≥ ‖c‖` (`Bridges.SpinFactor`).

**5. The seed's second sector is needed.** `untested_sector_witness`: `U = diag(1, −1, −1)`,
`V = X ⊕ (−1)`: `V² = I` and `P V P = 0`, but `Q V Q ≠ 0`, `UV + VU = diag(0, 0, 2)` is not a scalar, and
the sectors have ranks `1` and `2`. (The conversation's witness is `(Z ⊗ I_s) ⊕ (−1)`,
`(X ⊗ I_s) ⊕ (−1)` with `s ≥ 2`, so that a faithful state of the `+` sector exists for every `s`;
`s = 1` already shows the algebra.)

**Not proved here.** That `2^{⌊n/2⌋}` divides `dim H` (the representation theory of the Clifford
algebra); the entropy-to-compression step for faithful states (Information lane).

**Prior work.** Anticommuting involutions and the Clifford algebra are classical (Clifford;
Jordan–von Neumann–Wigner for the spin factor); isoclinic subspaces and the generalised
Knill–Laflamme conditions are the source conversation's citations for the spreading step. This
module adds the derivation from the one-bit equalities in any ring, with finiteness of one corner
as the only structural hypothesis.
-/
namespace ObeliskV6.Bridges.Information.SeedClifford

open Lean.Grind
open ObeliskV6.Forms.ResponseSufficiency (anticomm_blocks ext_left ext_right)

variable {R : Type} [Ring R]

theorem ma (a b c : R) : a * b * c = a * (b * c) := Semiring.mul_assoc a b c

/-- **The seed.** One bit on both sectors of `U` (the compressions `PVP` and `QVQ` vanish) makes
`U` and `V` anticommute. -/
theorem seed (P Q V : R) (h : P + Q = 1) (hP : P * V * P = 0) (hQ : Q * V * Q = 0) :
    (P - Q) * V + V * (P - Q) = 0 := by
  rw [anticomm_blocks P Q V h, hP, hQ]; grind

/-- **Balance.** If `V² = 1` and `V` anticommutes with `U = P − Q`, then `V` carries the `+` sector
onto the `−` sector: `V P V = Q`. -/
theorem balance (P Q V : R) (h : P + Q = 1) (hV : V * V = 1)
    (two : ∀ x y : R, x + x = y + y → x = y)
    (hac : (P - Q) * V + V * (P - Q) = 0) : V * P * V = Q := by
  -- `V(P+Q)V = 1` and `V(P−Q)V = −(P−Q)`
  have e1 : V * P * V + V * Q * V = 1 := by
    have : V * (P + Q) * V = 1 := by rw [h, Semiring.mul_one, hV]
    rw [Semiring.left_distrib, Semiring.right_distrib] at this; exact this
  have e2 : V * ((P - Q) * V + V * (P - Q)) = 0 := by rw [hac, Semiring.mul_zero]
  have e3 : V * ((P - Q) * V) = V * P * V - V * Q * V := by
    rw [Ring.sub_eq_add_neg, Semiring.right_distrib, Semiring.left_distrib, Ring.neg_mul,
      Ring.mul_neg, ← ma, ← ma, ← Ring.sub_eq_add_neg]
  have e4 : V * (V * (P - Q)) = P - Q := by rw [← ma, hV, Semiring.one_mul]
  rw [Semiring.left_distrib, e3, e4] at e2
  apply two
  grind

/-- **The spreading lemma.** Let `U = P − Q` be balanced (`V P V = Q` for an involution `V`) and let
the `−` corner be finite (`yx = Q ⇒ xy = Q` there, as in every finite-dimensional algebra). If a port
`W` has `P W P = 0` (one bit on the `+` sector only), then also `Q W Q = 0`. -/
theorem spread (P Q V W : R) (h : P + Q = 1) (hPP : P * P = P) (hQQ : Q * Q = Q)
    (hPQ : P * Q = 0) (hQP : Q * P = 0) (hV : V * V = 1) (hbal : V * P * V = Q)
    (fin : ∀ x y : R, Q * x * Q = x → Q * y * Q = y → y * x = Q → x * y = Q)
    (hW : W * W = 1) (hPW : P * W * P = 0) : Q * W * Q = 0 := by
  -- `W² = W (P + Q) W`
  have split : ∀ a b : R, a * (W * W) * b = a * W * P * W * b + a * W * Q * W * b := by
    intro a b
    have : W * W = W * (P + Q) * W := by rw [h, Semiring.mul_one]
    rw [this, Semiring.left_distrib, Semiring.right_distrib, Semiring.left_distrib,
      Semiring.right_distrib]
    simp only [ma]
  -- `B C = P`, with `B = PWQ`, `C = QWP`
  have BC : (P * W * Q) * (Q * W * P) = P := by
    have e := split P P
    rw [hW, Semiring.mul_one, hPP] at e
    have z : P * W * P * W * P = 0 := by rw [hPW, Semiring.zero_mul, Semiring.zero_mul]
    rw [z] at e
    have : (P * W * Q) * (Q * W * P) = P * W * Q * W * P := by
      simp only [ma]; rw [← ma Q Q, hQQ]
    rw [this]; grind
  -- `B D = 0`, with `D = QWQ`
  have BD : (P * W * Q) * (Q * W * Q) = 0 := by
    have e := split P Q
    rw [hW, Semiring.mul_one, hPQ] at e
    have z : P * W * P * W * Q = 0 := by rw [hPW, Semiring.zero_mul, Semiring.zero_mul]
    rw [z] at e
    have : (P * W * Q) * (Q * W * Q) = P * W * Q * W * Q := by
      simp only [ma]; rw [← ma Q Q, hQQ]
    rw [this]; grind
  have qq : ∀ x : R, Q * (Q * x) = Q * x := fun x => by rw [← ma, hQQ]
  have pp : ∀ x : R, P * (P * x) = P * x := fun x => by rw [← ma, hPP]
  have vv : ∀ x : R, V * (V * x) = x := fun x => by rw [← ma, hV, Semiring.one_mul]
  -- `V Q V = P`
  have hbal' : V * Q * V = P := by
    rw [← hbal]; simp only [ma, vv, hV, Semiring.mul_one]
  have hbalx : ∀ x : R, V * (P * (V * x)) = Q * x := fun x => by
    calc V * (P * (V * x)) = (V * P * V) * x := by simp only [ma]
      _ = Q * x := by rw [hbal]
  have hbalx' : ∀ x : R, V * (Q * (V * x)) = P * x := fun x => by
    calc V * (Q * (V * x)) = (V * Q * V) * x := by simp only [ma]
      _ = P * x := by rw [hbal']
  -- `C B = Q`, by finiteness of the `−` corner
  have CB : (Q * W * P) * (P * W * Q) = Q := by
    have hx : Q * (Q * W * P * V * Q) * Q = Q * W * P * V * Q := by
      simp only [ma, qq, hQQ]
    have hy : Q * (Q * V * P * W * Q) * Q = Q * V * P * W * Q := by
      simp only [ma, qq, hQQ]
    have BC' : P * (W * (Q * (W * P))) = P := by
      have := BC; simp only [ma, qq] at this; exact this
    have BCx : ∀ x : R, P * (W * (Q * (W * (P * x)))) = P * x := fun x => by
      calc P * (W * (Q * (W * (P * x)))) = (P * (W * (Q * (W * P)))) * x := by simp only [ma]
        _ = P * x := by rw [BC']
    have yx : (Q * V * P * W * Q) * (Q * W * P * V * Q) = Q := by
      simp only [ma, qq, hQQ]
      rw [BCx, hbalx]; simp only [qq, hQQ]
    have xy := fin _ _ hx hy yx
    simp only [ma, qq, hQQ] at xy
    rw [hbalx'] at xy
    simp only [ma, pp] at xy ⊢; exact xy
  -- `D = Q D = (C B) D = C (B D) = 0`
  have QD : Q * (Q * W * Q) = Q * W * Q := by simp only [ma, qq]
  calc Q * W * Q = Q * (Q * W * Q) := QD.symm
    _ = (Q * W * P) * (P * W * Q) * (Q * W * Q) := by rw [CB]
    _ = (Q * W * P) * ((P * W * Q) * (Q * W * Q)) := ma _ _ _
    _ = 0 := by rw [BD, Semiring.mul_zero]

/-- **One bit forces the Clifford relations.** Ports `U i = P i − Q i` (`i < n`, `n ≥ 2`), each an
involution with both sectors, whose `−` corners are finite. If the `+` sector of each `U i` gains
one bit under every later port (`P i · U j · P i = 0`, `i < j`) and the seed's `−` sector does too
(`Q 0 · U 1 · Q 0 = 0`), then every two ports anticommute. These are `n(n − 1)/2 + 1` equalities. -/
theorem one_bit_clifford (n : Nat) (U P Q : Nat → R)
    (hsum : ∀ i, P i + Q i = 1) (hPP : ∀ i, P i * P i = P i) (hQQ : ∀ i, Q i * Q i = Q i)
    (hPQ : ∀ i, P i * Q i = 0) (hQP : ∀ i, Q i * P i = 0) (hU : ∀ i, U i = P i - Q i)
    (hinv : ∀ i, U i * U i = 1)
    (fin : ∀ i, ∀ x y : R, Q i * x * Q i = x → Q i * y * Q i = y → y * x = Q i → x * y = Q i)
    (two : ∀ x y : R, x + x = y + y → x = y)
    (plus : ∀ i j, i < j → j < n → P i * U j * P i = 0) (seedQ : Q 0 * U 1 * Q 0 = 0)
    (hn : 2 ≤ n) :
    ∀ i j, i < j → j < n → U i * U j + U j * U i = 0 := by
  have ac0 : ∀ j, 0 < j → j < n → U 0 * U j + U j * U 0 = 0 := by
    have s01 := seed (P 0) (Q 0) (U 1) (hsum 0) (plus 0 1 (by omega) (by omega)) seedQ
    have b0 : U 1 * P 0 * U 1 = Q 0 := balance (P 0) (Q 0) (U 1) (hsum 0) (hinv 1) two s01
    intro j hj hjn
    have qj := spread (P 0) (Q 0) (U 1) (U j) (hsum 0) (hPP 0) (hQQ 0) (hPQ 0) (hQP 0) (hinv 1) b0
      (fin 0) (hinv j) (plus 0 j hj hjn)
    have := seed (P 0) (Q 0) (U j) (hsum 0) (plus 0 j hj hjn) qj
    rw [← hU 0] at this; exact this
  intro i j hij hjn
  rcases Nat.eq_zero_or_pos i with h0 | hi
  · subst h0; exact ac0 j hij hjn
  · -- `U i` is balanced by `U 0`
    have aci : (P i - Q i) * U 0 + U 0 * (P i - Q i) = 0 := by
      rw [← hU i]; have := ac0 i hi (by omega); grind
    have bi : U 0 * P i * U 0 = Q i := balance (P i) (Q i) (U 0) (hsum i) (hinv 0) two aci
    have qj := spread (P i) (Q i) (U 0) (U j) (hsum i) (hPP i) (hQQ i) (hPQ i) (hQP i) (hinv 0) bi
      (fin i) (hinv j) (plus i j hij hjn)
    have := seed (P i) (Q i) (U j) (hsum i) (plus i j hij hjn) qj
    rw [← hU i] at this; exact this

/-- Every port is balanced: `U 1` carries the `+` sector of `U 0` onto its `−` sector, and `U 0`
does the same for every other port. -/
theorem all_balanced (n : Nat) (U P Q : Nat → R)
    (hsum : ∀ i, P i + Q i = 1) (hU : ∀ i, U i = P i - Q i) (hinv : ∀ i, U i * U i = 1)
    (two : ∀ x y : R, x + x = y + y → x = y)
    (ac : ∀ i j, i < j → j < n → U i * U j + U j * U i = 0) (hn : 2 ≤ n) :
    U 1 * P 0 * U 1 = Q 0 ∧ ∀ i, 0 < i → i < n → U 0 * P i * U 0 = Q i := by
  refine ⟨balance (P 0) (Q 0) (U 1) (hsum 0) (hinv 1) two (by rw [← hU 0]; exact ac 0 1 (by omega) (by omega)), ?_⟩
  intro i hi hin
  apply balance (P i) (Q i) (U 0) (hsum i) (hinv 0) two
  rw [← hU i]; have := ac 0 i hi hin; grind

/-! ## The square law: the round cone -/

def lsum : List (R × R) → R
  | [] => 0
  | (c, u) :: t => c * u + lsum t

def csq : List (R × R) → R
  | [] => 0
  | (c, _) :: t => c * c + csq t

theorem anticomm_sum (u : R) (l : List (R × R))
    (hc : ∀ p ∈ l, ∀ x : R, p.1 * x = x * p.1)
    (ha : ∀ p ∈ l, u * p.2 + p.2 * u = 0) : u * lsum l + lsum l * u = 0 := by
  induction l with
  | nil => simp only [lsum, Semiring.mul_zero, Semiring.zero_mul, Semiring.add_zero]
  | cons p t ih =>
    obtain ⟨c, w⟩ := p
    have ih' := ih (fun q hq => hc q (List.mem_cons_of_mem _ hq)) (fun q hq => ha q (List.mem_cons_of_mem _ hq))
    have hcc := hc (c, w) List.mem_cons_self
    have haa := ha (c, w) List.mem_cons_self
    simp only at hcc haa
    simp only [lsum, Semiring.left_distrib, Semiring.right_distrib]
    have e : u * (c * w) + c * w * u = c * (u * w + w * u) := by
      rw [Semiring.left_distrib, ← ma, ← hcc u, ma, ma]
    grind

/-- **The square law.** For pairwise anticommuting involutions with central coefficients,
`(Σ cᵢ Uᵢ)² = Σ cᵢ²`: every element `tI + Σ cᵢUᵢ` has `(Σ cᵢUᵢ)²` scalar, so the span is the spin
factor and its positive cone is `t ≥ ‖c‖` (`Bridges.SpinFactor`). -/
theorem square_law (l : List (R × R))
    (hc : ∀ p ∈ l, ∀ x : R, p.1 * x = x * p.1) (hu : ∀ p ∈ l, p.2 * p.2 = 1)
    (hpair : l.Pairwise (fun p q => p.2 * q.2 + q.2 * p.2 = 0)) :
    lsum l * lsum l = csq l := by
  induction l with
  | nil => simp only [lsum, csq, Semiring.mul_zero]
  | cons p t ih =>
    obtain ⟨c, u⟩ := p
    rw [List.pairwise_cons] at hpair
    have ih' := ih (fun q hq => hc q (List.mem_cons_of_mem _ hq)) (fun q hq => hu q (List.mem_cons_of_mem _ hq)) hpair.2
    have hcc := hc (c, u) List.mem_cons_self
    have huu := hu (c, u) List.mem_cons_self
    simp only at hcc huu
    have hat := anticomm_sum u t (fun q hq => hc q (List.mem_cons_of_mem _ hq)) (fun q hq => hpair.1 q hq)
    simp only [lsum, csq, Semiring.left_distrib, Semiring.right_distrib]
    have e1 : c * u * (c * u) = c * c := by
      rw [ma, ← ma u c u, ← hcc u, ma, huu, Semiring.mul_one]
    have e2 : c * u * lsum t + lsum t * (c * u) = c * (u * lsum t + lsum t * u) := by
      rw [Semiring.left_distrib, ma, ← ma (lsum t) c u, ← hcc (lsum t), ma]
    rw [e1, ih']
    have : c * (u * lsum t + lsum t * u) = 0 := by rw [hat, Semiring.mul_zero]
    grind

/-! ## The seed's second sector is needed -/

/-- `3 × 3` integer matrices as entry functions. -/
def mul3 (A B : Nat → Nat → Int) (r c : Nat) : Int := A r 0 * B 0 c + A r 1 * B 1 c + A r 2 * B 2 c
def eq3 (A B : Nat → Nat → Int) : Bool :=
  [0, 1, 2].all fun r => [0, 1, 2].all fun c => A r c == B r c

def U3 (r c : Nat) : Int := if r = c then (if r = 0 then 1 else -1) else 0
def V3 (r c : Nat) : Int :=
  if (r = 0 ∧ c = 1) ∨ (r = 1 ∧ c = 0) then 1 else if r = 2 ∧ c = 2 then -1 else 0
def P3 (r c : Nat) : Int := if r = c ∧ r = 0 then 1 else 0
def Q3 (r c : Nat) : Int := if r = c ∧ r ≠ 0 then 1 else 0
def I3 (r c : Nat) : Int := if r = c then 1 else 0
def Z3 (_ _ : Nat) : Int := 0
def anti (A B : Nat → Nat → Int) (r c : Nat) : Int := mul3 A B r c + mul3 B A r c

/-- **Witness.** `U = diag(1, −1, −1)`, `V = X ⊕ (−1)`: `V² = I`, the `+` sector of `U` gains one bit
(`P V P = 0`), but the `−` sector does not (`Q V Q ≠ 0`) and `UV + VU = diag(0, 0, 2)` is not a
scalar; the sectors have ranks `1` and `2` (not balanced). -/
theorem untested_sector_witness :
    eq3 (mul3 V3 V3) I3 = true ∧ eq3 (mul3 (mul3 P3 V3) P3) Z3 = true ∧
      eq3 (mul3 (mul3 Q3 V3) Q3) Z3 = false ∧
      anti U3 V3 0 0 = 0 ∧ anti U3 V3 2 2 = 2 ∧
      ([0, 1, 2].map fun i => P3 i i).sum = 1 ∧ ([0, 1, 2].map fun i => Q3 i i).sum = 2 := by
  decide

end ObeliskV6.Bridges.Information.SeedClifford
