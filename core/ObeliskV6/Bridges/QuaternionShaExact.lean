import ObeliskV6.Bridges.ComparisonTheorem
import ObeliskV6.Bridges.QuaternionShaThree

/-!
# Join: the exact `Ш³` of `Q₈ × ℤ/2` is `(ℤ/2)³`

Lean core only. Joins `Bridges.QuaternionShaThree` (the three abelian-blind classes `[x x y]/2`,
`[x a a]/2`, `[y a a]/2`, a lower bound) to `Bridges.QuaternionResolution` (the free resolution `P`
of `ℤ` over `ℤ[Q₈ × ℤ/2]` and the chain map `φ : P → B`) and `Bridges.ComparisonTheorem` (`ψ : B → P`
and the homotopy `h : id ≃ φψ`, Brown I.7). The comparison theorem in degree `3` for this `P`
(`comparison_three`) is proved here from them as `comparisonH4` is in degree `4`:
`f = δβ` mod `ℤ` with `β[u] = η(ψ[u]) + f(h[u])`.

**The stated choice** of this join: the resolution `P` of `QuaternionResolution` (ranks
`1, 3, 5, 6, 7` in degrees `0` to `4`) and its chain map `φ`. On `P`, `δ : C² → C³` reads
`ξ ↦ (0, −2ξ₁, −2ξ₂, 2ξ₁, 2ξ₂, 0)` and `δ : C³ → C⁴` reads
`η ↦ (2η₀, 0, 0, 2η₁ + 2η₃, 2η₂ + 2η₄, 0, 8η₅)`, so
`H³(P; ℚ/ℤ) = ℤ/2 ⊕ ℤ/2 ⊕ ℤ/2 ⊕ ℤ/8` on the coordinates `η₀`, `η₁ + η₃`, `η₂ + η₄`, `η₅`.

**Five explicit cocycles** and their pullbacks to `P₃` (`pullbacks`):
* `W = [a a a]/2` pulls back to `½e₀`;
* `[x a a]/2`, `[y a a]/2` to `½e₁`, `½e₂`;
* `U`, the Euler class of `Q₈` pulled back along `Q₈ × ℤ/2 → Q₈`, to `⅛e₅`. `U` is a table of
  eighths on `Q₈³` (`utab`), computed as `ψ*(⅛e₅)` for a chain map `ψ : B → P` built with the
  contraction of `P` (`research/abelian-blind-twist/comparison/sha_exact.py`); here it is only
  checked to be a cocycle mod `ℤ` (`U_cocycle`);
* `[x x y]/2` to `½e₅`, so `[x x y]/2` and `4U` have the same pullback.

**Detection on `⟨i⟩ × ℤ/2`.** Two closed integral 3-chains inside `⟨i⟩ × ℤ/2`:
`zi = Σₚ [i | iᵖ | i]` (`p = 0, 1, 2, 3`) and `za = [a | a | a] + [a | 1 | a]`. `U` pairs to `3/4`
with `zi`, `W` to `1/2` with `za`; the three blind classes pair to `0` with both, `U` to `0` with
`za` and `W` to `0` with `zi` (`pairings`).

**The theorem** (`trivial_on_i`): a `ℚ/ℤ` 3-cocycle of `Q₈ × ℤ/2` that is a coboundary on
`⟨i⟩ × ℤ/2` alone is, up to a coboundary, `e₁[x x y]/2 + e₂[x a a]/2 + e₃[y a a]/2` for bits
`e₁, e₂, e₃`. The pullback of `f` fixes bits `m, e₂, e₃` and `p ∈ ℤ/8` with
`f ≡ mW + e₂[xaa]/2 + e₃[yaa]/2 + (p mod 4)U + ⌊p/4⌋[xxy]/2` on `P`, so on `G` by the comparison
theorem; pairing with `zi` and `za` gives `p mod 4 = 0` and `m = 0`.

So (`sha_three_exact`) a cocycle is a coboundary on every abelian subgroup iff it is one on
`⟨i⟩ × ℤ/2` iff it is one of the eight classes of `QuaternionShaThree`, which `independent`
shows are distinct: `Ш³(Q₈ × ℤ/2) = (ℤ/2)³`, with no hypothesis.
-/
namespace ObeliskV6.Bridges.QuaternionShaExact

open ObeliskV6.Cited.PointedMorita (cob3)
open ObeliskV6.Cited.Comparison
open ObeliskV6.Bridges.QuaternionClass (δ2 pair3 pair2 bd half posPart negc pair_delta pair2_perm
  pair2_cancel)
open ObeliskV6.Bridges.QuaternionShaThree (gm cxxy cxaa cyaa comb si)
open ObeliskV6.Bridges.QuaternionResolution (r D Dtab S Φ D_index S_index aug_zero dd_zero
  contract_zero contract_succ Φ_chain gmul_one gmul_inv evalB_nil evalB_cons evalB_append
  evalB_phiP)
open ObeliskV6.Bridges.ComparisonTheorem (Psi Hom Hprev evalB_Zof Psi_chain Psi_index Hom_chain
  Hom_length evalP_int evalP_sub evalB_hB evalP_psiB evalB_add)
open ObeliskV6.Bridges.QuaternionFourClass (gmul gmul_assoc pq pq_hom)

abbrev G := Fin 16

/-- A 3-cochain read on a symbol `[g₁|g₂|g₃]`, `0` on symbols of other lengths. -/
def f3 (f : G → G → G → Rat) : List G → Rat
  | [a, b, c] => f a b c
  | _ => 0

/-- A 3-cochain with trivial coefficients, evaluated on a bar chain. -/
def ev3 (f : G → G → G → Rat) (x : BChain 16) : Rat :=
  evalB (fun _ t => f3 f t) x

/-- The coboundary of a 2-cochain with trivial coefficients. -/
def cob2 (mul : G → G → G) (η : G → G → Rat) (g h k : G) : Rat :=
  η h k - η (mul g h) k + η g (mul h k) - η g h

theorem gm_eq : gm = gmul := by
  have h : ∀ g h : G, gm g h = gmul g h := by decide
  funext g k; exact h g k

/-! ## The cocycles -/

/-- The Euler class of `Q₈` in eighths: `utab[64a + 8b + c]` is `8 U(a, b, c)`. -/
def utab : List Nat :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 6, 0, 0, 0, 1, 1, 2, 2, 1, 1, 0, 0, 1, 1, 0, 2, 1, 7,
   0, 0, 0, 6, 6, 6, 6, 0, 0, 6, 6, 6, 6, 6, 6, 0, 0, 0, 3, 5, 0, 0, 5, 3, 0, 2, 1, 1, 2, 2, 3, 1,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 6, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2,
   0, 0, 4, 2, 2, 2, 2, 4, 0, 2, 2, 2, 2, 2, 2, 4, 0, 0, 2, 0, 0, 0, 0, 2, 0, 2, 0, 0, 2, 2, 6, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 7, 7, 0, 0, 7, 7, 0, 0, 7, 7, 0, 0, 7, 3,
   0, 0, 0, 0, 4, 4, 0, 0, 0, 4, 4, 4, 4, 4, 4, 4, 0, 0, 3, 7, 0, 0, 7, 3, 0, 0, 7, 7, 0, 0, 3, 7,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 4, 0, 0, 0, 2, 2, 4, 4, 2, 2, 0, 0, 6, 6, 0, 4, 6, 2,
   0, 0, 0, 4, 4, 4, 4, 0, 0, 4, 4, 4, 4, 4, 4, 0, 0, 0, 2, 6, 0, 0, 6, 2, 0, 4, 2, 2, 4, 4, 6, 2,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 7, 7, 6, 6, 7, 7, 0, 0, 7, 7, 0, 6, 7, 1,
   0, 0, 0, 2, 2, 2, 2, 0, 0, 2, 2, 2, 2, 2, 2, 0, 0, 0, 1, 7, 0, 0, 7, 1, 0, 6, 3, 3, 6, 6, 1, 3,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 2, 0, 0, 0, 6, 6, 6, 6, 6, 6, 0, 0, 6, 6, 0, 6, 6, 4,
   0, 0, 0, 2, 6, 6, 2, 0, 0, 6, 2, 2, 6, 6, 2, 0, 0, 0, 4, 6, 0, 0, 6, 4, 0, 6, 6, 6, 6, 6, 0, 6,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 4, 0, 0, 0, 4, 0, 0, 1, 1, 4, 4, 1, 1, 0, 0, 1, 1, 0, 4, 1, 1,
   0, 0, 4, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 1, 1, 0, 0, 1, 1, 0, 4, 1, 1, 4, 4, 1, 1]

def uQ (a b c : QuaternionClass.Q) : Nat := utab.getD (64 * a.val + 8 * b.val + c.val) 0

theorem uQ_cocycle : ∀ a b c d : QuaternionClass.Q,
    ((uQ b c d : Int) - uQ (QuaternionClass.mul a b) c d + uQ a (QuaternionClass.mul b c) d
      - uQ a b (QuaternionClass.mul c d) + uQ a b c) % 8 = 0 := by
  decide +kernel

/-- `U`: the Euler class of `Q₈`, pulled back to `Q₈ × ℤ/2`. -/
def U (g h k : G) : Rat := (uQ (pq g) (pq h) (pq k) : Rat) / 8

/-- `W = [a a a]/2`. -/
def caaa : G → G → G → Nat := QuaternionShaThree.cup3 QuaternionShaThree.A QuaternionShaThree.A
  QuaternionShaThree.A

/-- A cocycle mod `ℤ`. -/
def Coc (mul : G → G → G) (f : G → G → G → Rat) : Prop :=
  ∀ g h k l, ∃ z : Int, cob3 mul f g h k l = z

theorem U_cocycle : Coc gm U := by
  rw [gm_eq]
  intro g h k l
  have e := uQ_cocycle (pq g) (pq h) (pq k) (pq l)
  obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero e
  refine ⟨q, ?_⟩
  have hq' := congrArg (fun z : Int => (z : Rat)) hq
  push_cast at hq'
  simp only [cob3, U, pq_hom]
  grind

theorem half_cocycle (c : G → G → G → Nat)
    (hc : ∀ g h k l : G, (c h k l + c (gm g h) k l + c g (gm h k) l + c g h (gm k l) + c g h k)
      % 2 = 0) : Coc gm (half c) := by
  intro g h k l
  have e := hc g h k l
  simp only [cob3, half]
  generalize c h k l = c1 at e ⊢
  generalize c (gm g h) k l = c2 at e ⊢
  generalize c g (gm h k) l = c3 at e ⊢
  generalize c g h (gm k l) = c4 at e ⊢
  generalize c g h k = c5 at e ⊢
  obtain ⟨q, hq⟩ : ∃ q : Int, (c1 : Int) - c2 + c3 - c4 + c5 = 2 * q :=
    ⟨((c1 + c2 + c3 + c4 + c5) / 2 : Nat) - c2 - c4, by omega⟩
  refine ⟨q, ?_⟩
  have hq' := congrArg (fun z : Int => (z : Rat)) hq
  push_cast at hq'
  grind

theorem xxy_cocycle : Coc gm (half cxxy) :=
  half_cocycle _ fun g h k l => (QuaternionShaThree.cocycles g h k l).1
theorem xaa_cocycle : Coc gm (half cxaa) :=
  half_cocycle _ fun g h k l => (QuaternionShaThree.cocycles g h k l).2.1
theorem yaa_cocycle : Coc gm (half cyaa) :=
  half_cocycle _ fun g h k l => (QuaternionShaThree.cocycles g h k l).2.2
theorem aaa_cocycle : Coc gm (half caaa) :=
  half_cocycle _ fun g h k l =>
    QuaternionShaThree.cup3_cocycle _ _ _ (fun g h => (QuaternionShaThree.homs g h).2.2)
      (fun g h => (QuaternionShaThree.homs g h).2.2) (fun g h => (QuaternionShaThree.homs g h).2.2)
      (fun g => (QuaternionShaThree.bits g).2.2) (fun g => (QuaternionShaThree.bits g).2.2)
      (fun g => (QuaternionShaThree.bits g).2.2) g h k l

/-- A combination with rational coefficients of five cochains. -/
def lin (a b c d e : Rat) (X₁ X₂ X₃ X₄ X₅ : G → G → G → Rat) (g h k : G) : Rat :=
  a * X₁ g h k + b * X₂ g h k + c * X₃ g h k + d * X₄ g h k + e * X₅ g h k

/-- The combination `e₁[xxy]/2 + e₂[xaa]/2 + e₃[yaa]/2 + nU + mW`. -/
def C (e₁ e₂ e₃ n m : Nat) : G → G → G → Rat :=
  lin e₁ e₂ e₃ n m (half cxxy) (half cxaa) (half cyaa) U (half caaa)

theorem C_cocycle (e₁ e₂ e₃ n m : Nat) : Coc gm (C e₁ e₂ e₃ n m) := by
  intro g h k l
  obtain ⟨z1, h1⟩ := xxy_cocycle g h k l
  obtain ⟨z2, h2⟩ := xaa_cocycle g h k l
  obtain ⟨z3, h3⟩ := yaa_cocycle g h k l
  obtain ⟨z4, h4⟩ := U_cocycle g h k l
  obtain ⟨z5, h5⟩ := aaa_cocycle g h k l
  refine ⟨e₁ * z1 + e₂ * z2 + e₃ * z3 + n * z4 + m * z5, ?_⟩
  simp only [cob3, C, lin] at h1 h2 h3 h4 h5 ⊢
  push_cast
  grind

theorem sub_cocycle (f F : G → G → G → Rat) (hf : Coc gm f) (hF : Coc gm F) :
    Coc gm (fun g h k => f g h k - F g h k) := by
  intro g h k l
  obtain ⟨z1, h1⟩ := hf g h k l
  obtain ⟨z2, h2⟩ := hF g h k l
  refine ⟨z1 - z2, ?_⟩
  simp only [cob3] at h1 h2 ⊢
  push_cast
  grind

/-! ## Pullbacks to `P₃` -/

theorem f3_lin (a b c d e : Rat) (X₁ X₂ X₃ X₄ X₅ : G → G → G → Rat) (t : List G) :
    f3 (lin a b c d e X₁ X₂ X₃ X₄ X₅) t =
      a * f3 X₁ t + b * f3 X₂ t + c * f3 X₃ t + d * f3 X₄ t + e * f3 X₅ t := by
  rcases t with _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, t⟩⟩⟩⟩ <;> simp only [f3, lin] <;> grind

theorem ev3_lin (a b c d e : Rat) (X₁ X₂ X₃ X₄ X₅ : G → G → G → Rat) (x : BChain 16) :
    ev3 (lin a b c d e X₁ X₂ X₃ X₄ X₅) x =
      a * ev3 X₁ x + b * ev3 X₂ x + c * ev3 X₃ x + d * ev3 X₄ x + e * ev3 X₅ x := by
  induction x with
  | nil => simp only [ev3, evalB_nil]; grind
  | cons t x ih =>
    simp only [ev3] at ih ⊢
    rw [evalB_cons, evalB_cons, evalB_cons, evalB_cons, evalB_cons, evalB_cons, ih, f3_lin]
    grind

theorem f3_sub (f F : G → G → G → Rat) (t : List G) :
    f3 (fun g h k => f g h k - F g h k) t = f3 f t - f3 F t := by
  rcases t with _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, t⟩⟩⟩⟩ <;> simp only [f3] <;> grind

theorem ev3_sub (f F : G → G → G → Rat) (x : BChain 16) :
    ev3 (fun g h k => f g h k - F g h k) x = ev3 f x - ev3 F x := by
  induction x with
  | nil => simp only [ev3, evalB_nil]; grind
  | cons t x ih =>
    simp only [ev3] at ih ⊢
    rw [evalB_cons, evalB_cons, evalB_cons, ih, f3_sub]
    grind

/-- The pullbacks of `[xxy]/2, [xaa]/2, [yaa]/2, U, W` to `P₃`:
`½e₅, ½e₁, ½e₂, ⅛e₅, ½e₀`. -/
theorem pullbacks : ∀ j, j < 6 →
    ev3 (half cxxy) (Φ 3 j) = [0, 0, 0, 0, 0, 1 / 2].getD j 0 ∧
    ev3 (half cxaa) (Φ 3 j) = [0, 1 / 2, 0, 0, 0, 0].getD j 0 ∧
    ev3 (half cyaa) (Φ 3 j) = [0, 0, 1 / 2, 0, 0, 0].getD j 0 ∧
    ev3 U (Φ 3 j) = [0, 0, 0, 0, 0, 1 / 8].getD j 0 ∧
    ev3 (half caaa) (Φ 3 j) = [1 / 2, 0, 0, 0, 0, 0].getD j 0 := by
  decide +kernel

/-- On a chain of `4`-symbols, the evaluation of `∂` is the cocycle condition. -/
theorem ev3_dB_int (f : G → G → G → Rat) (hf : Coc gmul f) (x : BChain 16)
    (hx : ∀ t ∈ x, t.2.2.length = 4) : ∃ m : Int, ev3 f (dB gmul x) = m := by
  induction x with
  | nil => exact ⟨0, by simp [ev3, dB, evalB_nil]⟩
  | cons t x ih =>
    obtain ⟨M, hM⟩ := ih fun s hs => hx s (List.mem_cons_of_mem _ hs)
    have ht := hx t (List.mem_cons_self ..)
    obtain ⟨c, g, u⟩ := t
    match u, ht with
    | [a, b, c', d], _ =>
      obtain ⟨z, hz⟩ := hf a b c' d
      refine ⟨c * z + M, ?_⟩
      have hsplit : dB gmul ((c, g, [a, b, c', d]) :: x) =
          dB gmul [(c, g, [a, b, c', d])] ++ dB gmul x := by simp [dB, List.flatMap_cons]
      simp only [ev3] at hM ⊢
      rw [hsplit, evalB_append, hM]
      simp only [dB, bdTail, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
        List.append_nil, evalB_cons, evalB_nil, f3]
      simp only [cob3] at hz
      push_cast
      rw [← hz]
      grind

/-- The pullback of a `ℚ/ℤ` 3-cocycle is a cocycle of `P`. -/
theorem pull_int (f : G → G → G → Rat) (hf : Coc gmul f) (j : Nat) (hj : j < r 4) :
    ∃ m : Int, evalP (fun _ i => ev3 f (Φ 3 i)) (D 3 j) = m := by
  obtain ⟨m, hm⟩ := ev3_dB_int f hf (Φ 4 j)
    (fun t ht => QuaternionResolution.phiOf_length gmul 0 D 4 j t ht)
  exact ⟨m, ((Φ_chain 3 j hj _).trans (evalB_phiP _ _ _ _)).symm.trans hm⟩

/-- **The comparison theorem in degree `3` for `P`** (Brown I.7, as `ComparisonTheorem.comparisonH4`
one degree lower): a bar 3-cocycle mod `ℤ` whose pullback to `P` is a coboundary mod `ℤ` is a
coboundary mod `ℤ`, with `β[u] = η(ψ[u]) + f(h[u])`. -/
theorem comparison_three (f : G → G → G → Rat) (hf : Coc gmul f) (η : Nat → Rat)
    (hη : ∀ j, j < r 3 → ∃ m : Int, ev3 f (Φ 3 j) - evalP (fun _ i => η i) (D 2 j) = m) :
    ∃ β : G → G → Rat, ∀ a b c : G, ∃ m : Int, f a b c - cob2 gmul β a b c = m := by
  have hl : ∀ a : G, gmul 0 a = a := fun a => (gmul_one a).1
  have hr : ∀ a : G, gmul a 0 = a := fun a => (gmul_one a).2
  have hcs : ∀ k (g : G) j, k < 3 → j < r (k + 1) →
      EqP (dP gmul D (k + 1) (S (k + 1) g j) ++ sigP S k (dP gmul D k [(1, g, j)])) [(1, g, j)] :=
    fun k g j hk hj => contract_succ k g j hk hj
  have hΦlen : ∀ k j, j < r k → ∀ t ∈ Φ k j, t.2.2.length = k :=
    fun k j _ t ht => QuaternionResolution.phiOf_length gmul 0 D k j t ht
  have hΦ : ∀ k j, k < 4 → j < r (k + 1) → EqB (dB gmul (Φ (k + 1) j)) (phiP gmul (Φ k) (D k j)) :=
    fun k j _ hj => Φ_chain k j hj
  refine ⟨fun a b => evalP (fun _ i => η i) (Psi gmul 0 S 2 [a, b]) +
    ev3 f (Hom gmul 0 Φ S 2 [a, b]), ?_⟩
  intro a b c
  have hC := Hom_chain gmul 0 gmul_assoc hl hr r D S Φ QuaternionResolution.r_zero S_index
    contract_zero hcs (fun _ => rfl) hΦlen hΦ 3 (by omega) [a, b, c] rfl (fun _ w => f3 f w)
  rw [evalB_Zof] at hC
  simp only [Hprev] at hC
  obtain ⟨m1, hm1⟩ := ev3_dB_int f hf (Hom gmul 0 Φ S 3 [a, b, c])
    (Hom_length gmul 0 r S Φ QuaternionResolution.r_zero S_index hΦlen 3 _ rfl)
  have hphi : evalB (fun _ w => f3 f w) (phiP gmul (Φ 3) (Psi gmul 0 S 3 [a, b, c])) =
      evalP (fun _ i => ev3 f (Φ 3 i)) (Psi gmul 0 S 3 [a, b, c]) := by
    rw [evalB_phiP]; rfl
  obtain ⟨m2, hm2⟩ := evalP_int (fun _ i => ev3 f (Φ 3 i) - evalP (fun _ i' => η i') (D 2 i))
    (Psi gmul 0 S 3 [a, b, c])
    (fun t ht => hη t.2.2 (Psi_index gmul 0 r S QuaternionResolution.r_zero S_index 3 _ t ht))
  rw [evalP_sub] at hm2
  have hdη : evalP (fun _ i => evalP (fun _ i' => η i') (D 2 i)) (Psi gmul 0 S 3 [a, b, c]) =
      evalB (fun _ v => evalP (fun _ i => η i) (Psi gmul 0 S 2 v)) (dB gmul [(1, 0, [a, b, c])]) := by
    have h := QuaternionResolution.evalP_dP gmul D 2 (fun _ i => η i) (Psi gmul 0 S 3 [a, b, c])
    rw [← h, Psi_chain gmul 0 gmul_assoc hl hr r D S QuaternionResolution.r_zero S_index
      contract_zero hcs 2 (by omega) _ rfl, evalP_psiB]
  have hh : evalB (fun _ w => f3 f w) (ComparisonTheorem.hB gmul (Hom gmul 0 Φ S 2)
      (dB gmul [(1, 0, [a, b, c])])) =
      evalB (fun _ v => ev3 f (Hom gmul 0 Φ S 2 v)) (dB gmul [(1, 0, [a, b, c])]) := by
    rw [evalB_hB]; rfl
  have hβ := evalB_add (fun _ v => evalP (fun _ i => η i) (Psi gmul 0 S 2 v))
    (fun _ v => ev3 f (Hom gmul 0 Φ S 2 v)) (dB gmul [(1, 0, [a, b, c])])
  have hcob : ∀ β : List G → Rat, evalB (fun _ v => β v) (dB gmul [(1, 0, [a, b, c])]) =
      cob2 gmul (fun a b => β [a, b]) a b c := by
    intro β
    simp only [dB, bdTail, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
      List.append_nil, evalB_cons, evalB_nil, cob2, hl]
    push_cast; grind
  rw [← hcob (fun v => evalP (fun _ i => η i) (Psi gmul 0 S 2 v) + ev3 f (Hom gmul 0 Φ S 2 v))]
  refine ⟨m1 + m2, ?_⟩
  rw [hphi, hh] at hC
  rw [hdη] at hm2
  rw [hβ]
  simp only [ev3, f3] at hC hm1 hm2 ⊢
  push_cast
  grind

theorem residue2 (N : Int) (A : Rat) (hA : 2 * A = N) :
    ∃ m : Int, A - ((N % 2).toNat : Rat) / 2 = m := by
  have h2 : N = 2 * (N / 2) + ((N % 2).toNat : Int) := by omega
  refine ⟨N / 2, ?_⟩
  have h2' := congrArg (fun z : Int => (z : Rat)) h2
  push_cast at h2'
  grind

theorem residue8 (N : Int) (A : Rat) (hA : 8 * A = N) :
    ∃ m : Int, A - ((N % 8).toNat : Rat) / 8 = m := by
  have h2 : N = 8 * (N / 8) + ((N % 8).toNat : Int) := by omega
  refine ⟨N / 8, ?_⟩
  have h2' := congrArg (fun z : Int => (z : Rat)) h2
  push_cast at h2'
  grind

/-! ## Pairing with closed chains inside `⟨i⟩ × ℤ/2` -/

/-- `Σₚ [i | iᵖ | i]`, `p = 0, 1, 2, 3`. -/
def zi : List (Int × G × G × G) := [(1, 1, 0, 1), (1, 1, 1, 1), (1, 1, 4, 1), (1, 1, 5, 1)]

/-- `[a | a | a] + [a | 1 | a]`. -/
def za : List (Int × G × G × G) := [(1, 8, 8, 8), (1, 8, 0, 8)]

theorem zi_closed : (bd gm QuaternionShaThree.one zi).Perm
    (posPart (bd gm QuaternionShaThree.one zi) ++
      (posPart (bd gm QuaternionShaThree.one zi)).map negc) := by
  decide +kernel

theorem za_closed : (bd gm QuaternionShaThree.one za).Perm
    (posPart (bd gm QuaternionShaThree.one za) ++
      (posPart (bd gm QuaternionShaThree.one za)).map negc) := by
  decide +kernel

theorem zi_in : ∀ t ∈ zi, si t.2.1 = true ∧ si t.2.2.1 = true ∧ si t.2.2.2 = true := by decide
theorem za_in : ∀ t ∈ za, si t.2.1 = true ∧ si t.2.2.1 = true ∧ si t.2.2.2 = true := by decide

theorem pairings :
    pair3 (half cxxy) zi = 0 ∧ pair3 (half cxaa) zi = 0 ∧ pair3 (half cyaa) zi = 0 ∧
    pair3 U zi = 3 / 4 ∧ pair3 (half caaa) zi = 0 ∧
    pair3 (half cxxy) za = 0 ∧ pair3 (half cxaa) za = 0 ∧ pair3 (half cyaa) za = 0 ∧
    pair3 U za = 0 ∧ pair3 (half caaa) za = 1 / 2 := by
  decide +kernel

theorem pair3_lin (a b c d e : Rat) (X₁ X₂ X₃ X₄ X₅ : G → G → G → Rat)
    (z : List (Int × G × G × G)) :
    pair3 (lin a b c d e X₁ X₂ X₃ X₄ X₅) z = a * pair3 X₁ z + b * pair3 X₂ z + c * pair3 X₃ z +
      d * pair3 X₄ z + e * pair3 X₅ z := by
  induction z with
  | nil => simp only [pair3, List.map_nil, List.sum_nil]; grind
  | cons t z ih =>
    simp only [pair3, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]; simp only [lin]; grind

theorem pair3_sub (f F : G → G → G → Rat) (z : List (Int × G × G × G)) :
    pair3 (fun g h k => f g h k - F g h k) z = pair3 f z - pair3 F z := by
  induction z with
  | nil => simp only [pair3, List.map_nil, List.sum_nil]; grind
  | cons t z ih =>
    simp only [pair3, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]; grind

/-- A cochain that is a coboundary mod `ℤ` on the triples of a closed chain pairs to an integer
with it. -/
theorem pair_int (F : G → G → G → Rat) (η : G → G → Rat) (z : List (Int × G × G × G))
    (hcl : (bd gm QuaternionShaThree.one z).Perm (posPart (bd gm QuaternionShaThree.one z) ++
      (posPart (bd gm QuaternionShaThree.one z)).map negc))
    (h : ∀ t ∈ z, ∃ m : Int,
      F t.2.1 t.2.2.1 t.2.2.2 - δ2 gm QuaternionShaThree.one η t.2.1 t.2.2.1 t.2.2.2 = m) :
    ∃ M : Int, pair3 F z = M := by
  have key : ∀ z' : List (Int × G × G × G), (∀ t ∈ z', ∃ m : Int,
      F t.2.1 t.2.2.1 t.2.2.2 - δ2 gm QuaternionShaThree.one η t.2.1 t.2.2.1 t.2.2.2 = m) →
      ∃ M : Int, pair3 F z' - pair3 (δ2 gm QuaternionShaThree.one η) z' = M := by
    intro z' hz'
    induction z' with
    | nil => exact ⟨0, by simp only [pair3, List.map_nil, List.sum_nil]; grind⟩
    | cons t z' ih =>
      obtain ⟨M, hM⟩ := ih fun s hs => hz' s (List.mem_cons_of_mem _ hs)
      obtain ⟨m, hm⟩ := hz' t (List.mem_cons_self ..)
      refine ⟨t.1 * m + M, ?_⟩
      simp only [pair3, List.map_cons, List.sum_cons] at hM ⊢
      push_cast
      rw [← hm, ← hM]
      grind
  obtain ⟨M, hM⟩ := key z h
  rw [pair_delta, pair2_perm η hcl, pair2_cancel] at hM
  exact ⟨M, by grind⟩

theorem δ2_one (η : G → G → Rat) (g h k : G) :
    δ2 gm QuaternionShaThree.one η g h k = cob2 gmul η g h k := by
  simp [δ2, cob2, QuaternionShaThree.one, gm_eq]

/-! ## The theorem -/

theorem nat_quarter (n : Nat) (hn : n < 4) (M : Int) (h : (n : Rat) * (3 / 4) = M) : n = 0 := by
  have h' : ((3 * n : Int) : Rat) = ((4 * M : Int) : Rat) := by push_cast; grind
  have := Rat.intCast_inj.mp h'
  omega

theorem nat_half (n : Nat) (hn : n < 2) (M : Int) (h : (n : Rat) * (1 / 2) = M) : n = 0 := by
  have h' : ((n : Int) : Rat) = ((2 * M : Int) : Rat) := by push_cast; grind
  have := Rat.intCast_inj.mp h'
  omega

/-- **A `ℚ/ℤ` 3-cocycle of `Q₈ × ℤ/2` that is a coboundary on `⟨i⟩ × ℤ/2` is one of the eight
classes `e₁[xxy]/2 + e₂[xaa]/2 + e₃[yaa]/2`**, up to a coboundary. -/
theorem trivial_on_i (f : G → G → G → Rat) (hf : Coc gm f)
    (hi : ∃ η : G → G → Rat, ∀ g h k : G, si g = true → si h = true → si k = true →
      ∃ m : Int, f g h k - δ2 gm QuaternionShaThree.one η g h k = m) :
    ∃ e₁ e₂ e₃ : Fin 2, ∃ η : G → G → Rat, ∀ g h k : G, ∃ m : Int,
      f g h k - half (comb e₁ e₂ e₃) g h k - δ2 gm QuaternionShaThree.one η g h k = m := by
  have hf' : Coc gmul f := gm_eq ▸ hf
  obtain ⟨n0, h0⟩ := pull_int f hf' 0 (by decide)
  obtain ⟨n3, h3⟩ := pull_int f hf' 3 (by decide)
  obtain ⟨n4, h4⟩ := pull_int f hf' 4 (by decide)
  obtain ⟨n6, h6⟩ := pull_int f hf' 6 (by decide)
  simp only [D, Dtab, List.getD_cons_succ, List.getD_cons_zero, evalP, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil] at h0 h3 h4 h6
  -- the bits
  generalize hm : (n0 % 2).toNat = m
  generalize he₂ : (n3 % 2).toNat = e₂
  generalize he₃ : (n4 % 2).toNat = e₃
  generalize hp : (n6 % 8).toNat = p
  have hm2 : m < 2 := by omega
  have he₂2 : e₂ < 2 := by omega
  have he₃2 : e₃ < 2 := by omega
  have hp8 : p < 8 := by omega
  -- the comparison step
  have hcoc := sub_cocycle f (C (p / 4) e₂ e₃ (p % 4) m) hf (C_cocycle _ _ _ _ _)
  rw [gm_eq] at hcoc
  generalize hF : (fun g h k => f g h k - C (p / 4) e₂ e₃ (p % 4) m g h k) = F at hcoc
  have hα : ∀ j, ev3 F (Φ 3 j) = ev3 f (Φ 3 j) - ((p / 4 : Nat) : Rat) * ev3 (half cxxy) (Φ 3 j)
      - (e₂ : Rat) * ev3 (half cxaa) (Φ 3 j) - (e₃ : Rat) * ev3 (half cyaa) (Φ 3 j)
      - ((p % 4 : Nat) : Rat) * ev3 U (Φ 3 j) - (m : Rat) * ev3 (half caaa) (Φ 3 j) := fun j => by
    rw [← hF, ev3_sub, C, ev3_lin]; grind
  obtain ⟨η', hη'⟩ := comparison_three F hcoc (fun i => if i = 1 then ev3 F (Φ 3 3) / 2
      else if i = 2 then ev3 F (Φ 3 4) / 2 else 0) (by
    intro j hj
    have hr : r 3 = 6 := rfl
    rw [hr] at hj
    match j, hj with
    | 0, _ =>
      obtain ⟨q1, q2, q3, q4, q5⟩ := pullbacks 0 (by decide)
      obtain ⟨k, hk⟩ := residue2 n0 (ev3 f (Φ 3 0)) (by grind)
      refine ⟨k, ?_⟩
      rw [hm] at hk
      simp [D, Dtab, evalP, hα, q1, q2, q3, q4, q5]
      grind
    | 1, _ =>
      obtain ⟨q1, q2, q3, q4, q5⟩ := pullbacks 1 (by decide)
      obtain ⟨r1, r2, r3, r4, r5⟩ := pullbacks 3 (by decide)
      obtain ⟨k, hk⟩ := residue2 n3 (ev3 f (Φ 3 1) + ev3 f (Φ 3 3))
        (by grind)
      refine ⟨k, ?_⟩
      rw [he₂] at hk
      simp [D, Dtab, evalP, hα, q1, q2, q3, q4, q5, r1, r2, r3, r4, r5]
      grind
    | 2, _ =>
      obtain ⟨q1, q2, q3, q4, q5⟩ := pullbacks 2 (by decide)
      obtain ⟨r1, r2, r3, r4, r5⟩ := pullbacks 4 (by decide)
      obtain ⟨k, hk⟩ := residue2 n4 (ev3 f (Φ 3 2) + ev3 f (Φ 3 4))
        (by grind)
      refine ⟨k, ?_⟩
      rw [he₃] at hk
      simp [D, Dtab, evalP, hα, q1, q2, q3, q4, q5, r1, r2, r3, r4, r5]
      grind
    | 3, _ => exact ⟨0, by simp [D, Dtab, evalP]; grind⟩
    | 4, _ => exact ⟨0, by simp [D, Dtab, evalP]; grind⟩
    | 5, _ =>
      obtain ⟨q1, q2, q3, q4, q5⟩ := pullbacks 5 (by decide)
      obtain ⟨k, hk⟩ := residue8 n6 (ev3 f (Φ 3 5)) (by grind)
      refine ⟨k, ?_⟩
      rw [hp] at hk
      have hsplit : ((p / 4 : Nat) : Rat) * (1 / 2) + ((p % 4 : Nat) : Rat) * (1 / 8) =
          (p : Rat) / 8 := by
        have : p = 4 * (p / 4) + p % 4 := by omega
        rw [show (p : Rat) = ((4 * (p / 4) + p % 4 : Nat) : Rat) by rw [← this]]
        push_cast; grind
      simp [D, Dtab, evalP, hα, q1, q2, q3, q4, q5]
      grind)
  -- the pairing step: `C` is a coboundary on `⟨i⟩ × ℤ/2`
  obtain ⟨ηf, hηf⟩ := hi
  have hF' : ∀ g h k : G, ∃ m : Int,
      F g h k - δ2 gm QuaternionShaThree.one η' g h k = m := fun g h k => by
    rw [δ2_one]; exact hη' g h k
  have hz : ∀ z : List (Int × G × G × G),
      (bd gm QuaternionShaThree.one z).Perm (posPart (bd gm QuaternionShaThree.one z) ++
        (posPart (bd gm QuaternionShaThree.one z)).map negc) →
      (∀ t ∈ z, si t.2.1 = true ∧ si t.2.2.1 = true ∧ si t.2.2.2 = true) →
      ∃ M : Int, pair3 (C (p / 4) e₂ e₃ (p % 4) m) z = M := by
    intro z hcl hin
    obtain ⟨M1, hM1⟩ := pair_int f ηf z hcl fun t ht =>
      hηf _ _ _ (hin t ht).1 (hin t ht).2.1 (hin t ht).2.2
    obtain ⟨M2, hM2⟩ := pair_int F η' z hcl fun t _ => hF' _ _ _
    refine ⟨M1 - M2, ?_⟩
    rw [← hF, pair3_sub] at hM2
    push_cast; grind
  obtain ⟨Mi, hMi⟩ := hz zi zi_closed zi_in
  obtain ⟨Ma, hMa⟩ := hz za za_closed za_in
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := pairings
  rw [C, pair3_lin, p1, p2, p3, p4, p5] at hMi
  rw [C, pair3_lin, p6, p7, p8, p9, p10] at hMa
  have hn0 : p % 4 = 0 := nat_quarter (p % 4) (by omega) Mi (by grind)
  have hm0 : m = 0 := nat_half m hm2 Ma (by grind)
  refine ⟨⟨p / 4, by omega⟩, ⟨e₂, he₂2⟩, ⟨e₃, he₃2⟩, η', fun g h k => ?_⟩
  obtain ⟨z, hz'⟩ := hF' g h k
  refine ⟨z, ?_⟩
  rw [← hF] at hz'
  simp only [C, lin, hn0, hm0, half, comb] at hz' ⊢
  push_cast at hz' ⊢
  grind

/-- `⟨i⟩ × ℤ/2` is abelian. -/
theorem si_abelian : ∀ a b : G, si a = true → si b = true → gm a b = gm b a := by decide

theorem δ2_add (η₁ η₂ : G → G → Rat) (a b c : Rat) (η₃ η₄ : G → G → Rat) (g h k : G) :
    δ2 gm QuaternionShaThree.one (fun u v => η₁ u v + a * η₂ u v + b * η₃ u v + c * η₄ u v) g h k
      = δ2 gm QuaternionShaThree.one η₁ g h k + a * δ2 gm QuaternionShaThree.one η₂ g h k
        + b * δ2 gm QuaternionShaThree.one η₃ g h k
        + c * δ2 gm QuaternionShaThree.one η₄ g h k := by
  simp only [δ2, QuaternionShaThree.one]; grind

/-- **`Ш³(Q₈ × ℤ/2) = (ℤ/2)³`**: for a `ℚ/ℤ` 3-cocycle `f`, these
are equivalent: `f` is a coboundary on every abelian subset; `f` is a coboundary on `⟨i⟩ × ℤ/2`;
`f` is, up to a coboundary, `e₁[xxy]/2 + e₂[xaa]/2 + e₃[yaa]/2` for bits `e₁, e₂, e₃`. The eight
classes are distinct by `QuaternionShaThree.independent`. -/
theorem sha_three_exact (f : G → G → G → Rat) (hf : Coc gm f) :
    ((∀ S : G → Bool, (∀ a b, S a = true → S b = true → gm a b = gm b a) →
      ∃ η : G → G → Rat, ∀ g h k : G, S g = true → S h = true → S k = true →
        ∃ m : Int, f g h k - δ2 gm QuaternionShaThree.one η g h k = m) →
      (∃ η : G → G → Rat, ∀ g h k : G, si g = true → si h = true → si k = true →
        ∃ m : Int, f g h k - δ2 gm QuaternionShaThree.one η g h k = m)) ∧
    ((∃ η : G → G → Rat, ∀ g h k : G, si g = true → si h = true → si k = true →
        ∃ m : Int, f g h k - δ2 gm QuaternionShaThree.one η g h k = m) →
      ∃ e₁ e₂ e₃ : Fin 2, ∃ η : G → G → Rat, ∀ g h k : G, ∃ m : Int,
        f g h k - half (comb e₁ e₂ e₃) g h k - δ2 gm QuaternionShaThree.one η g h k = m) ∧
    ((∃ e₁ e₂ e₃ : Fin 2, ∃ η : G → G → Rat, ∀ g h k : G, ∃ m : Int,
        f g h k - half (comb e₁ e₂ e₃) g h k - δ2 gm QuaternionShaThree.one η g h k = m) →
      ∀ S : G → Bool, (∀ a b, S a = true → S b = true → gm a b = gm b a) →
      ∃ η : G → G → Rat, ∀ g h k : G, S g = true → S h = true → S k = true →
        ∃ m : Int, f g h k - δ2 gm QuaternionShaThree.one η g h k = m) := by
  refine ⟨fun h => h si si_abelian, trivial_on_i f hf, ?_⟩
  rintro ⟨e₁, e₂, e₃, η, hη⟩ S hS
  obtain ⟨η₁, h₁⟩ := QuaternionShaThree.blind_xxy S hS
  obtain ⟨η₂, h₂⟩ := QuaternionShaThree.blind_xaa S hS
  obtain ⟨η₃, h₃⟩ := QuaternionShaThree.blind_yaa S hS
  refine ⟨fun u v => η u v + (e₁.val : Rat) * η₁ u v + (e₂.val : Rat) * η₂ u v
    + (e₃.val : Rat) * η₃ u v, fun g h k hg hh hk => ?_⟩
  obtain ⟨m0, hm0⟩ := hη g h k
  obtain ⟨m1, hm1⟩ := h₁ g h k hg hh hk
  obtain ⟨m2, hm2⟩ := h₂ g h k hg hh hk
  obtain ⟨m3, hm3⟩ := h₃ g h k hg hh hk
  refine ⟨m0 + e₁.val * m1 + e₂.val * m2 + e₃.val * m3, ?_⟩
  rw [δ2_add]
  simp only [half, comb] at hm0 hm1 hm2 hm3 ⊢
  push_cast at hm0 hm1 hm2 hm3 ⊢
  grind

end ObeliskV6.Bridges.QuaternionShaExact
