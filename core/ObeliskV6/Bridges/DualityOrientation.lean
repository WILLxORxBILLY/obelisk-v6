import ObeliskV6.Bridges.SpinorTwoForms
import ObeliskV6.Bridges.ModularCover

/-!
# Join: neither the duality's handedness nor the toric braiding fixes the orientation

Lean core only. `Bridges.SpinorTwoForms` derived the identification of 4-vectors with Hermitian
forms from the wedge pairing and the response `J₋` (with the classical stabiliser of the Hodge star), up to a Lorentz transformation, the sign of
`v`, a positive scale and the orientation (which half of the response goes with `g`). Two data of
the sandwich carry a handedness: the duality `S` against `S⁻¹` (`DualityResponse.words_in_SL2`,
`ModularCover.S_is_dual`), and the braiding on the unit (`ToricDatum`, `SpinBoundary`). This module
proves that neither fixes the orientation, and says exactly what does.

**1. The orientation is the root of the response.** The interior generator `A = [[a, b], [c, −a]]`
admits the responses `κ` with `bκ² + 2aκ − c = 0` (`DualityResponse.invariance_iff`). This
equation has two roots, and they give opposite complex structures:
* `other_root`: if `κ` is a root and `b κ' = −2a − bκ`, then `κ'` is a root and
  `bκ' + a = −(bκ + a)`, so `J' = −J`. Both are wedge-self-adjoint when `κ` is (they differ by a
  scalar and a sign).
* `both_roots`: for the duality `XZ`, `J₋` and `−J₋` both square to `−1` and are both
  wedge-self-adjoint: both are Lagrangian responses.
* `parity_flips_star`: the map induced on 2-forms by space inversion `diag(1, −1, −1, −1)`
  conjugates `J₋` to `−J₋`. So the two roots are the two orientations of the 4-space, and choosing
  the orientation is choosing the root.

**2. The duality's handedness does not choose the root.**
* `generator_even`: the equation for `(a, b, c)` and for `(−a, −b, −c)` is the same equation.
  `S⁻¹ = −S` (`S_sq`), so `S` and `S⁻¹` admit exactly the same responses, both roots included.
* `S_on_halves`: on the graph `H = κF` the generator acts on `F` by `bκ + a`; for `S = XZ` and
  `κ = J₋` this is `−J₋`, which is `+i` on the half that goes with `g` (`Φ₋`) and `−i` on the
  other. Changing `S` to `S⁻¹`, or `κ` to `−κ`, exchanges the halves; changing both leaves them.
  So `S` translates the root into a statement about where the duality acts as `+i`, and does not
  select the root.
* The handedness of `S` is a real one: `handedness` (for traceless `A` with `A² = −I` and
  `g ∈ SL(2, ℤ)`, `c · (g A g⁻¹).c > 0`) gives `S_not_conj_Sinv`: `S` and `S⁻¹` are not conjugate
  in `SL(2, ℤ)`; `Z` (determinant `−1`, an exterior word) conjugates `S` to `S⁻¹` and `T` to `T⁻¹`
  (`reversal`). And it is the braiding's handedness: `modular_pairs`: `(ST)³ = S²` and
  `(S⁻¹T⁻¹)³ = S⁻²`, while `(S⁻¹T)³ = I ≠ S⁻²` and `(ST⁻¹)³ = I ≠ S²`. So `S` against `S⁻¹` is
  locked to `T` against `T⁻¹`: one handedness, not two.

**3. The toric braiding on the unit has no handedness.**
* `q_mirror`, `chi_mirror`: the spins `q ∈ {0, 1/2}` and the linking `χ ∈ {0, 1/2}` of
  `OneFormSandwich` equal their negatives mod `1`: the braiding equals its reverse.
* `gauss_sum`: three spins `0` and one spin `1/2`, so `Σ e^{2πi q} = 2`, real and equal to
  `√|A|`: the central charge is `0 mod 8`.
* `mod2_collapses`: reduced mod 2, `S ≡ S⁻¹` and `T ≡ T⁻¹`; the toric code's action of `SL(2, ℤ)`
  on the surfaces factors through `SL(2, ℤ/2)` (`DualityResponse.S_mod2_is_swap`,
  `ST_mod2_is_cycle`), where the handedness is gone.
So the braiding on the unit cannot fix `T`'s handedness, hence not `S`'s; and even a chiral
braiding (a non-real spin) would fix only `S`'s handedness, which by §2 does not select the root.

**Result.** Neither datum fixes the orientation; the orientation is the choice of root of
`κ² = −1`. What would fix it is a sign that distinguishes `κ` from `−κ`: the sign of the energy
of the electric–magnetic pair, which uses order and no metric (premetric positivity, Hehl–Obukhov,
not quoted here), is the candidate. **The scale** stays the stated gap of `SpinorTwoForms` §5; it is
the same gap as the Information lane's vacuum condition for Unruh's `2π` (`OPEN.md` target (i)).

**Prior work.** That a duality-invariant linear response is a complex structure on 2-forms,
`κ = α + λ #` with `#² = −1`, and that the root is a sign to be fixed, is in premetric electrodynamics
(Obukhov–Hehl, arXiv:gr-qc/9904067 (Phys. Lett. B 458 (1999) 466); Rubilar–Obukhov–Hehl, arXiv:gr-qc/0109012; Hehl–Obukhov, arXiv:physics/0404101 (Found. Phys. 35 (2005) 2007–2025)). So the two roots are classical; this module adds that the duality's handedness and the
toric braiding on the unit do not fix the root, with the handedness of `S` tied to that of `T`.
-/
namespace ObeliskV6.Bridges.DualityOrientation

open ObeliskV6.Forms.Gauss
open ObeliskV6.Forms.Gauss.GQ (I conj)
open ObeliskV6.Forms.HarmonicQuadruple (M2)
open ObeliskV6.Forms.Hermitian
open ObeliskV6.Bridges.DualityResponse (six jMinus squaresToB selfAdjoint mS mT)
open ObeliskV6.Bridges.SpinorTwoForms (phiMinus phiPlus sigmaM applyJ_vals)
open ObeliskV6.Bridges.LorentzCone (applyJ F2)

/-! ## 1. The two roots -/

section Ring
variable {R : Type} [Lean.Grind.CommRing R]

theorem other_root (a b c κ κ' binv : R) (hb : b * binv = 1)
    (h : b * κ * κ + 2 * a * κ - c = 0) (h' : b * κ' = -2 * a - b * κ) :
    b * κ' * κ' + 2 * a * κ' - c = 0 ∧ b * κ' + a = -(b * κ + a) := by
  refine ⟨?_, by grind⟩
  have e : b * (b * κ' * κ' + 2 * a * κ' - c) = 0 := by
    have : b * (b * κ' * κ' + 2 * a * κ' - c) =
        (b * κ') * (b * κ') + 2 * a * (b * κ') - b * c := by grind
    rw [this, h']; grind
  have : binv * (b * (b * κ' * κ' + 2 * a * κ' - c)) = b * κ' * κ' + 2 * a * κ' - c := by
    have k := hb; grind
  rw [← this, e]; grind

theorem generator_even (a b c κ : R) :
    b * κ * κ + 2 * a * κ - c = 0 ↔ (-b) * κ * κ + 2 * (-a) * κ - (-c) = 0 := by
  constructor <;> intro h <;> grind

end Ring

def negJ (r c : Nat) : Int := -jMinus r c

theorem both_roots :
    squaresToB jMinus (-1) = true ∧ selfAdjoint jMinus = true ∧
      squaresToB negJ (-1) = true ∧ selfAdjoint negJ = true := by
  decide

/-- The map on 2-forms induced by `diag(1, −1, −1, −1)`: `e₀ᵢ ↦ −e₀ᵢ`, `e_{jk} ↦ e_{jk}`. -/
def par (r c : Nat) : Int := if r = c then (if r < 3 then -1 else 1) else 0

def mul6 (M N : Nat → Nat → Int) (r c : Nat) : Int := six.foldl (fun s k => s + M r k * N k c) 0

theorem parity_flips_star :
    six.all (fun r => six.all fun c => mul6 (mul6 par jMinus) par r c == negJ r c) = true := by
  decide

/-! ## 2. The duality's handedness -/

def Sinv : M2 Int := ⟨0, 1, -1, 0⟩

theorem S_sq : mS.mul mS = (M2.one : M2 Int).neg ∧ mS.mul Sinv = M2.one ∧ Sinv = mS.neg := by
  decide

/-- On the graph `H = J₋F`, `S` acts on `F` by `−J₋`: `+i` on the `g`-half, `−i` on the other. -/
theorem S_on_halves (F : F2) :
    phiMinus (fun k => -(applyJ F k)) = smulM I (phiMinus F) ∧
      phiPlus (fun k => -(applyJ F k)) = smulM (-I) (phiPlus F) := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := applyJ_vals F
  have hI : I * I = -1 := GQ.I_sq
  constructor <;>
  · simp only [phiMinus, phiPlus, sigmaM, smulM, h0, h1, h2, h3, h4, h5, M2.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem sq_pos (x : Int) (h : x ≠ 0) : 0 < x * x := by
  rcases Int.lt_or_gt_of_ne h with h | h
  · exact Int.mul_pos_of_neg_of_neg h h
  · exact Int.mul_pos h h

theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  rcases Int.lt_trichotomy x 0 with h | h | h
  · exact Int.le_of_lt (Int.mul_pos_of_neg_of_neg h h)
  · subst h; decide
  · exact Int.le_of_lt (Int.mul_pos h h)

def adjI (g : M2 Int) : M2 Int := ⟨g.d, -g.b, -g.c, g.a⟩

/-- **The handedness of an interior element is a conjugacy invariant.** -/
theorem handedness (a b c p q r s : Int) (hA : a * a + b * c = -1) (hg : p * s - q * r = 1) :
    0 < c * (((⟨p, q, r, s⟩ : M2 Int).mul ⟨a, b, c, -a⟩).mul (adjI ⟨p, q, r, s⟩)).c := by
  simp only [M2.mul, adjI]
  have e : c * ((r * a + s * c) * s + (r * b + s * -a) * -r) =
      (c * s + a * r) * (c * s + a * r) + r * r := by grind
  rw [e]
  by_cases hr : r = 0
  · subst hr
    have hs : s ≠ 0 := by intro h; subst h; simp at hg
    have hc : c ≠ 0 := by
      intro h; subst h
      have := sq_nonneg a; omega
    have := sq_pos (c * s + a * 0) (by simp; exact ⟨hc, hs⟩)
    omega
  · have := sq_pos r hr
    have := sq_nonneg (c * s + a * r)
    omega

theorem S_not_conj_Sinv (g : M2 Int) (hg : g.a * g.d - g.b * g.c = 1) :
    (g.mul mS).mul (adjI g) ≠ Sinv := by
  intro h
  obtain ⟨p, q, r, s⟩ := g
  have := handedness 0 (-1) 1 p q r s (by decide) hg
  have e : (((⟨p, q, r, s⟩ : M2 Int).mul ⟨0, -1, 1, -0⟩).mul (adjI ⟨p, q, r, s⟩)).c = -1 := by
    have := congrArg M2.c h; simpa [mS, ObeliskV6.Bridges.DualityResponse.mXZ, Sinv] using this
  rw [e] at this; omega

def mZ' : M2 Int := ⟨1, 0, 0, -1⟩

theorem reversal :
    (mZ'.mul mS).mul mZ' = Sinv ∧ (mZ'.mul mT).mul mZ' = ModularCover.Ti ∧
      mZ'.a * mZ'.d - mZ'.b * mZ'.c = -1 := by
  decide

def cube (M : M2 Int) : M2 Int := (M.mul M).mul M

theorem modular_pairs :
    cube (mS.mul mT) = mS.mul mS ∧ cube (Sinv.mul ModularCover.Ti) = Sinv.mul Sinv ∧
      cube (Sinv.mul mT) = M2.one ∧ Sinv.mul Sinv ≠ M2.one ∧
      cube (mS.mul ModularCover.Ti) = M2.one ∧ mS.mul mS ≠ M2.one := by
  decide

/-! ## 3. The toric braiding has no handedness -/

open ObeliskV6.Cocycles.Z2xZ2 (allG)

theorem q_mirror :
    allG.all (fun a => (-(ObeliskV6.Bridges.OneFormSandwich.qf a)) % 2 ==
      ObeliskV6.Bridges.OneFormSandwich.qf a) = true := by
  decide

theorem chi_mirror :
    allG.all (fun a => allG.all fun b => (-(ObeliskV6.Bridges.LadderSurface.chi a b)) % 2 ==
      ObeliskV6.Bridges.LadderSurface.chi a b) = true := by
  decide

theorem gauss_sum :
    ((allG.filter fun a => ObeliskV6.Bridges.OneFormSandwich.qf a == 0).length : Int) -
      (allG.filter fun a => ObeliskV6.Bridges.OneFormSandwich.qf a == 1).length = 2 := by
  decide

def mod2 (M : M2 Int) : M2 Int := ⟨M.a % 2, M.b % 2, M.c % 2, M.d % 2⟩

theorem mod2_collapses : mod2 mS = mod2 Sinv ∧ mod2 mT = mod2 ModularCover.Ti := by
  decide

end ObeliskV6.Bridges.DualityOrientation
