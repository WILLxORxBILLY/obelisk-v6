/-!
# Lemma 6 — quadratic forms on ℤ/2 ⊕ ℤ/2 (values μ₄): 32, of which 16 have Bil₁₂ nondegenerate, of which 4 are symmetric

Lean 4 core only (toolchain 4.34.0), no Mathlib, no `sorry`. Check with `lean lemmas/Lemma6.lean`.

Vocabulary: technical terms are used in the sense of `DEFINITIONS.md` in this repository
(each with a quoted source and location). Terms it marks UNSOURCED appear only in passages
marked *reading*: physical interpretations, not defined or proved in this file.

"Symmetric" is used rather than "order two": BDSY's order-two criterion also needs the Witt
condition on `B`, which is not counted here. That `H⁴(B²E; ℂ×)` is the group of quadratic forms on
`E` (Eilenberg–MacLane) is cited via BDSY eq. 4.18, not checked separately.

Source: Bhardwaj–Décoppet–Schafer-Nameki–Yu, *Fusion 3-Categories for Duality Defects*,
arXiv:2408.13302v3 (Commun. Math. Phys. 406, 208 (2025)), §4.2.1, Lemmas 4.2.4, 4.2.5,
Example 4.2.6. *Reading* (BDSY §4.2.1, Ex. 4.2.6): a (3+1)d theory with ℤ/2 one-form symmetry `3Vect(ℤ/2[1])` gets a ℤ/2 duality
symmetry (a "TY 3-category") from an invertible bimodule of order two. Those bimodules carry a
quadratic form `q` on `ℤ/2 ⊕ ℤ/2` with values in ℤ/4 (eq. 4.18: `ℤ/4 ⊕ ℤ/4 ⊕ ℤ/2`, "a total of
4×4×2 = 32"); invertible iff `Bil(q)₁₂` is non-degenerate (Lemma 4.2.4; "only 16 quadratic forms
are viable"); order two iff `q` is symmetric, the dual having form `(a,b) ↦ q(b,a)` (Lemma 4.2.5;
"only 4 of the 16 remain").

Proved here, by counting only (CORE). `q` is stored by its values `(q(1,0), q(0,1), q(1,1))` in ℤ/4,
`q(0,0) = 0`, and `Bil(q)(x,y) = q(x+y) − q(x) − q(y)` must be bilinear:
1. exactly **32** such `q` (`count_quadratic`);
2. exactly **16** with `Bil(q)((1,0),(0,1)) = 2` (i.e. `−1`, the non-degenerate pairing on ℤ/2)
   (`count_invertible`);
3. exactly **4** of these are symmetric, `q(a,b) = q(b,a)` (`count_order_two`), and they are
   `(0,0,2), (1,1,0), (2,2,2), (3,3,0)` (`survivors`);
4. the exchange `q ↦ q ∘ swap` (Lemma 4.2.5's dual; the ℤ/2 "acts by permuting the two fields",
   Ex. 4.2.6) maps the 16 to themselves, squares to the identity, and its fixed points are exactly
   the 4 survivors (`swap_closed`, `swap_involutive`, `fixed_iff_survivor`). This last point
   restates Lemma 4.2.5's symmetry condition (symmetric ⇔ swap-fixed holds for every triple by
   definition); it adds no content. The resemblance to Lemma 3 is an analogy only: there `N`'s
   component is the exchange itself; here the survivors are the bimodules fixed by taking the dual.

Cited, not proved:
* the identification of bimodule structures with these `q` (Lemma 4.2.4, eq. 4.14–4.18), the
  invertibility and order-two criteria (Lemmas 4.2.4, 4.2.5), and the extra condition that the
  underlying `B` has order at most two in the Witt group (Lemma 4.2.5), which is not counted here;
* the further labels: `τ ∈ H⁵(ℤ/2[0]; ℂ×) = ℤ/2`, "analogous to the Frobenius–Schur indicator"
  (Ex. 4.2.6);
* the four are not four physically different choices: "Applying the twists allows us to relate
  the four bimodules", with twist group `Aut(3Vec(ℤ/2[1])) ≃ H⁴(ℤ/2[2]; ℂ×) = ℤ/4` (Ex. 4.2.6). They
  become a label `σ` in a ℤ/4-torsor in `3TY^w_{τ,σ}(ℤ/2[1])` (eq. 4.19);
* **non-invertibility**: the duality defect `N` of the resulting theory fuses as
  `N × N̄ = (1/|H⁰(M₃, ℤ_N)|) Σ_{σ ∈ H₂(M₃, ℤ_N)} η(σ)` — a condensation defect, not one invertible
  defect — which Kaidi–Ohmori–Zheng (arXiv:2209.11062, eq. 5.13–5.14) call "the
  higher-dimensional analogues of the fusion rules for the Tambara-Yamagami category".

Invertible or not: the 16 and the 4 counted here are **invertible bimodules**. *Reading* (BDSY
Ex. 4.2.6, KOZ 5.14): they enter the TY 3-category of BDSY Ex. 4.2.6, whose duality defect is
non-invertible (cited, not proved). This lemma does not prove that `N` has no inverse.
-/
namespace Obelisk.Lemma6

abbrev V := Nat × Nat

def V4 : List V := [(0, 0), (1, 0), (0, 1), (1, 1)]

def addV (x y : V) : V := ((x.1 + y.1) % 2, (x.2 + y.2) % 2)

/-- `q` from its three values `(q(1,0), q(0,1), q(1,1))`. -/
def ev (t : Nat × Nat × Nat) : V → Nat
  | (1, 0) => t.1
  | (0, 1) => t.2.1
  | (1, 1) => t.2.2
  | _ => 0

def bil (t : Nat × Nat × Nat) (x y : V) : Nat := (ev t (addV x y) + 8 - ev t x - ev t y) % 4

def isQuadratic (t : Nat × Nat × Nat) : Bool :=
  V4.all fun x => V4.all fun x' => V4.all fun y =>
    bil t (addV x x') y == (bil t x y + bil t x' y) % 4

def allT : List (Nat × Nat × Nat) :=
  (List.range 4).flatMap fun a => (List.range 4).flatMap fun b => (List.range 4).map fun c => (a, b, c)

def Q : List (Nat × Nat × Nat) := allT.filter isQuadratic

def invertible (t : Nat × Nat × Nat) : Bool := bil t (1, 0) (0, 1) == 2

def Qinv : List (Nat × Nat × Nat) := Q.filter invertible

/-- `q(a,b) = q(b,a)` for all `(a,b)`; on ℤ/2 ⊕ ℤ/2 this is `q(1,0) = q(0,1)`. -/
def symmetric (t : Nat × Nat × Nat) : Bool := V4.all fun x => ev t x == ev t (x.2, x.1)

def Qtwo : List (Nat × Nat × Nat) := Qinv.filter symmetric

theorem count_quadratic : Q.length = 32 := by decide +kernel
theorem count_invertible : Qinv.length = 16 := by decide +kernel
theorem count_order_two : Qtwo.length = 4 := by decide +kernel

theorem survivors : Qtwo = [(0, 0, 2), (1, 1, 0), (2, 2, 2), (3, 3, 0)] := by decide +kernel

/-- The exchange of the two factors: `q ↦ q ∘ swap`. -/
def swap (t : Nat × Nat × Nat) : Nat × Nat × Nat := (t.2.1, t.1, t.2.2)

theorem swap_closed : Qinv.all (fun t => Qinv.contains (swap t)) = true := by decide +kernel

theorem swap_involutive : Qinv.all (fun t => swap (swap t) == t) = true := by decide +kernel

theorem fixed_iff_survivor : Qinv.filter (fun t => swap t == t) = Qtwo := by decide +kernel

end Obelisk.Lemma6

#print axioms Obelisk.Lemma6.count_quadratic
#print axioms Obelisk.Lemma6.count_invertible
#print axioms Obelisk.Lemma6.count_order_two
#print axioms Obelisk.Lemma6.survivors
#print axioms Obelisk.Lemma6.swap_closed
#print axioms Obelisk.Lemma6.swap_involutive
#print axioms Obelisk.Lemma6.fixed_iff_survivor
