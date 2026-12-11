import ObeliskV6.Bridges.OmegaExtension
import ObeliskV6.Bridges.SwapFusion

/-!
# Join: the swap sector is twisted, and has three simple objects

Lean core only. `Bridges.SwapFusion` identifies the odd sector of the swap extension as
`Mod(Vect^ξ_N)`, with `N = ⟨−1, nappe⟩ ≅ (ℤ/2)²`. It counts at least five simples when `ξ = 0`.
This module computes the twist.

**The candidate for `ξ`.** `s` commutes with `N`, since `σ` fixes `−1` and the nappe. Take the
slant of the extension `Ω` (`Bridges.OmegaExtension`) along `s`, restricted to `N`:
`i_s Ω(a, b, c) = Ω(s, a, b, c) + Ω(a, s, b, c) + Ω(a, b, s, c) + Ω(a, b, c, s)` mod 2. Add the
correction `ψ + s*ψ` from the trivialization `ψ = η ∪ a` of `Ω` on `H`. Call the result `ξ`. The
identification of this cochain with Décoppet–Yu's `ξ_g` (§5, `g = s`) is the reading of this
module. Its definition was not read verbatim here.

**It is a nonzero class** (`xi_cocycle`, `xi_nonzero`). `ξ` is a cocycle mod 2. With the integral
cycle `[1|1|−n] + [−1|n|1] + [n|1|1] + [−n|−n|−n]` (`n` the nappe), `ξ/2` pairs to `1/2`, so it is
not a coboundary in `H³(N; ℚ/ℤ)`. The odd sector is twisted.

**Where it vanishes** (`xi_vanishes`, `xi_nonzero_on`). `ξ` is zero on the subgroups `1`, `⟨−1⟩`
and `⟨n⟩`. It is nonzero on `⟨−n⟩`, by the cycle `[1|1|−n] + [−n|1|1] + [−n|−n|−n]`, and on `N`.

**Three simple objects** (`odd_sector_three`, under Ostrik, `Cited.DijkgraafWitten`). The
indecomposable module categories of `Vect^ξ_N` come from exactly the subgroups `1`, `⟨−1⟩` and
`⟨n⟩`. Each has a single `ψ`, since `H²` of a cyclic group vanishes; that step is a derivation.
So the odd sector has three simple objects, not the six of the untwisted count, and not the one
of a TY defect.

**Independent of the extension** (`other_extension`). Changing `Ω` by `σ ∪ a ∪ a ∪ a` is the only
direction, in the span the fusion lane tested, that moves `ξ`. Under that change `⟨n⟩` and
`⟨−n⟩` exchange roles, and the count is again three.
-/
namespace ObeliskV6.Bridges.SwapTwist

open ObeliskV6.Bridges.QuaternionClass (δ2 half pair3 bd posPart negc not_coboundary_of)
open ObeliskV6.Bridges.SwapExtension (Gt tmul s)
open ObeliskV6.Bridges.OmegaExtension (Omega eta ta)

/-- `η ∪ a` on `Gt`: the trivialization of `Ω` on `H`. -/
def psi (u v w : Gt) : Nat :=
  eta ⟨u.val % 8, by omega⟩ ⟨v.val % 8, by omega⟩ * ta w

/-- The extension changed by `σ ∪ a ∪ a ∪ a` (`k = 1`), or not (`k = 0`). -/
def Om (k : Nat) (u v w z : Gt) : Nat := Omega u v w z + k * (u.val / 16) * ta v * ta w * ta z

/-- The candidate `ξ`: the slant of `Ω` along `s` plus `ψ + s*ψ`. -/
def cand (k : Nat) (a b c : Gt) : Nat :=
  Om k s a b c + Om k a s b c + Om k a b s c + Om k a b c s + psi a b c
    + psi (tmul (tmul s a) s) (tmul (tmul s b) s) (tmul (tmul s c) s)

/-- `N = ⟨−1, nappe⟩` as `Fin 4`: `1, −1, n, −n`. -/
abbrev NG := Fin 4

def nmul (a b : NG) : NG := ⟨(a.val ^^^ b.val) % 4, Nat.mod_lt _ (by decide)⟩

def ιt (a : NG) : Gt := ⟨[0, 4, 8, 12].getD a.val 0 % 32, Nat.mod_lt _ (by decide)⟩

theorem ιt_hom : (∀ a b : NG, ιt (nmul a b) = tmul (ιt a) (ιt b)) ∧
    ∀ a : NG, tmul s (ιt a) = tmul (ιt a) s := by
  decide

/-- `ξ` on `N`, mod 2. -/
def xi (k : Nat) (a b c : NG) : Nat := cand k (ιt a) (ιt b) (ιt c) % 2

theorem xi_cocycle : ∀ k : Fin 2, ∀ a b c d : NG,
    (xi k b c d + xi k (nmul a b) c d + xi k a (nmul b c) d + xi k a b (nmul c d) + xi k a b c) % 2
      = 0 := by
  decide +kernel

def one4 : NG → Int := fun _ => 1

def cycN : List (Int × NG × NG × NG) := [(1, 0, 0, 3), (1, 1, 2, 0), (1, 2, 0, 0), (1, 3, 3, 3)]

theorem cycN_closed :
    (bd nmul one4 cycN).Perm (posPart (bd nmul one4 cycN) ++ (posPart (bd nmul one4 cycN)).map negc) := by
  decide +kernel

theorem cycN_pairing : pair3 (half (xi 0)) cycN = 1 / 2 := by decide +kernel

theorem half_ne (M : Int) : (1 : Rat) / 2 ≠ M := by
  intro h
  have h2 : ((1 : Int) : Rat) = ((2 * M : Int) : Rat) := by push_cast; grind
  have := Rat.intCast_inj.mp h2
  omega

/-- **The odd sector is twisted:** `ξ/2` is not a coboundary in `H³(N; ℚ/ℤ)`. -/
theorem xi_nonzero :
    ¬ ∃ η : NG → NG → Rat, ∀ a b c : NG, ∃ m : Int, half (xi 0) a b c - δ2 nmul one4 η a b c = m :=
  not_coboundary_of nmul one4 (xi 0) cycN cycN_closed fun M hM => by
    rw [cycN_pairing] at hM; exact half_ne M hM

/-! ## Where `ξ` vanishes -/

/-- `⟨−1⟩ = {0, 1}`, `⟨n⟩ = {0, 2}`, `⟨−n⟩ = {0, 3}`. -/
def sub2 (e : NG) (a : NG) : Bool := a = 0 || a = e

theorem xi_vanishes : ∀ a b c : NG,
    (sub2 1 a && sub2 1 b && sub2 1 c) = true ∨ (sub2 2 a && sub2 2 b && sub2 2 c) = true →
      xi 0 a b c = 0 := by
  decide +kernel

/-- `⟨e⟩ ≅ ℤ/2`, as `Fin 2`. -/
def ιL (e : NG) (b : Fin 2) : NG := if b.val = 0 then 0 else e

def mul2 (a b : Fin 2) : Fin 2 := ⟨(a.val + b.val) % 2, Nat.mod_lt _ (by decide)⟩

def one2 : Fin 2 → Int := fun _ => 1

def cyc2 : List (Int × Fin 2 × Fin 2 × Fin 2) := [(1, 0, 0, 1), (1, 1, 0, 0), (1, 1, 1, 1)]

theorem cyc2_closed :
    (bd mul2 one2 cyc2).Perm (posPart (bd mul2 one2 cyc2) ++ (posPart (bd mul2 one2 cyc2)).map negc) := by
  decide

theorem cyc2_pairing_mn : pair3 (half fun a b c => xi 0 (ιL 3 a) (ιL 3 b) (ιL 3 c)) cyc2 = 1 / 2 := by
  decide +kernel

/-- `ξ` is nonzero on `⟨−n⟩`. -/
theorem xi_nonzero_on :
    ¬ ∃ η : Fin 2 → Fin 2 → Rat, ∀ a b c : Fin 2, ∃ m : Int,
      half (fun a b c => xi 0 (ιL 3 a) (ιL 3 b) (ιL 3 c)) a b c - δ2 mul2 one2 η a b c = m :=
  not_coboundary_of mul2 one2 _ cyc2 cyc2_closed fun M hM => by
    rw [cyc2_pairing_mn] at hM; exact half_ne M hM

/-! ## Three simple objects, under Ostrik -/

open ObeliskV6.Cited.DijkgraafWitten in
theorem ιL_hom (e : NG) (he : e ≠ 0) : ∀ a b : Fin 2, ιL e (mul2 a b) = nmul (ιL e a) (ιL e b) := by
  revert e; decide

open ObeliskV6.Cited.DijkgraafWitten in
/-- A trivialization of `ξ` on `⟨e⟩ ⊂ N` gives one on `ℤ/2`. -/
theorem restrict_triv (e : NG) (he : e ≠ 0) (k : Nat)
    (h : TrivialOn nmul (fun a b c => ((xi k a b c : Nat) : Rat) / 2) (sub2 e)) :
    ∃ η : Fin 2 → Fin 2 → Rat, ∀ a b c : Fin 2, ∃ m : Int,
      half (fun a b c => xi k (ιL e a) (ιL e b) (ιL e c)) a b c - δ2 mul2 one2 η a b c = m := by
  obtain ⟨ψ, hψ⟩ := h
  have hin : ∀ b : Fin 2, sub2 e (ιL e b) = true := by
    intro b; unfold ιL sub2; split <;> simp
  refine ⟨fun a b => ψ (ιL e a) (ιL e b), fun a b c => ?_⟩
  obtain ⟨m, hm⟩ := hψ _ _ _ (hin a) (hin b) (hin c)
  refine ⟨m, ?_⟩
  simp only [half, δ2, one2, ιL_hom e he] at hm ⊢
  push_cast
  grind

open ObeliskV6.Cited.DijkgraafWitten in
/-- **Under Ostrik, the odd sector `Mod(Vect^ξ_N)` has its module categories exactly over `1`,
`⟨−1⟩` and `⟨n⟩`**: `ξ` is trivial there and not on `⟨−n⟩`. -/
theorem odd_sector_three (hasModule : (NG → Bool) → Prop)
    (hO : ModuleCategories (by decide) nmul (fun a b c => ((xi 0 a b c : Nat) : Rat) / 2) hasModule)
    (hsub : ∀ e : NG, IsSubgroup (by decide) nmul (sub2 e)) :
    hasModule (sub2 0) ∧ hasModule (sub2 1) ∧ hasModule (sub2 2) ∧ ¬ hasModule (sub2 3) := by
  have triv : ∀ e : NG, (e = 0 ∨ e = 1 ∨ e = 2) →
      TrivialOn nmul (fun a b c => ((xi 0 a b c : Nat) : Rat) / 2) (sub2 e) := by
    intro e he
    refine ⟨fun _ _ => 0, fun a b c ha hb hc => ⟨0, ?_⟩⟩
    have hz : xi 0 a b c = 0 := by
      rcases he with rfl | rfl | rfl
      · have : a = 0 ∧ b = 0 ∧ c = 0 := by revert a b c; decide
        obtain ⟨rfl, rfl, rfl⟩ := this; decide
      · exact xi_vanishes a b c (Or.inl (by simp [ha, hb, hc]))
      · exact xi_vanishes a b c (Or.inr (by simp [ha, hb, hc]))
    simp only [hz]; push_cast; grind
  refine ⟨(hO _ (hsub 0)).mpr (triv 0 (by decide)), (hO _ (hsub 1)).mpr (triv 1 (by decide)),
    (hO _ (hsub 2)).mpr (triv 2 (by decide)), fun h => ?_⟩
  exact xi_nonzero_on (restrict_triv 3 (by decide) 0 ((hO _ (hsub 3)).mp h))

/-! ## The other extension -/

theorem cyc2_pairing_n : pair3 (half fun a b c => xi 1 (ιL 2 a) (ιL 2 b) (ιL 2 c)) cyc2 = 1 / 2 := by
  decide +kernel

/-- With `Ω + σ ∪ a ∪ a ∪ a`, `⟨n⟩` and `⟨−n⟩` exchange roles: `ξ` vanishes on `1, ⟨−1⟩, ⟨−n⟩` and
is nonzero on `⟨n⟩`. The count is again three. -/
theorem other_extension :
    (∀ a b c : NG, (sub2 1 a && sub2 1 b && sub2 1 c) = true ∨
        (sub2 3 a && sub2 3 b && sub2 3 c) = true → xi 1 a b c = 0) ∧
    ¬ ∃ η : Fin 2 → Fin 2 → Rat, ∀ a b c : Fin 2, ∃ m : Int,
      half (fun a b c => xi 1 (ιL 2 a) (ιL 2 b) (ιL 2 c)) a b c - δ2 mul2 one2 η a b c = m :=
  ⟨by decide +kernel,
   not_coboundary_of mul2 one2 _ cyc2 cyc2_closed fun M hM => by
     rw [cyc2_pairing_n] at hM; exact half_ne M hM⟩

end ObeliskV6.Bridges.SwapTwist
