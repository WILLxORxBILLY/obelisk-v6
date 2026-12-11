import ObeliskV6.Forms.AdaptiveProtocol
import ObeliskV6.Bridges.AdaptiveMajorana
import ObeliskV6.Bridges.PairingIsingBraid
import ObeliskV6.Bridges.PairingIsingRank
import ObeliskV6.Bridges.PairingIntervalReduction

/-!
# Join: all-size Ising pairing states, Kauffman braids, and finite adaptive protocols

Lean core only. Instantiates `Forms.AdaptiveProtocol.Representation` and
`Forms.AdaptiveProtocol.eval_intertwines` across all endpoint counts `2 * (n + 1)` (`n + 1` cells)
using the core Ising pairing tower (`Bridges.PairingOperationalJoin`, `Bridges.PairingDiagramState`,
`Bridges.PairingIsingLinear`, `Bridges.PairingIsingRank`, `Bridges.PairingIntervalReduction`,
`Bridges.PairingIsingBraid`) and joins the `n = 1` (`4`-endpoint) case to
`Bridges.AdaptiveMajorana`.

**Forced operational extension of the stated choices in** `Bridges.PairingOperationalJoin`
(`δ² = 2` coordinate realization on `Cube n`) and `Bridges.PairingIsingBraid` (Kauffman crossing
`σ_i = a I + a⁻¹ e_i` at `a² = ζ₈³` over `Coeff`): no new parameter or convention is introduced.

**Proved.**
1. **All-size `AdaptiveProtocol.Representation` (`isingRep`, `boundaryObserveC_separates`,
   `loopObserveC_separates`, `ising_sector_samePredictions_iff`).** At every size `n`
   (`2 * (n + 1)` endpoints), Temperley–Lieb cup-cap steps (`tl i`), positive and negative Kauffman
   braid crossings (`braidPos i`, `braidNeg i`), and history-controlled conditional Temperley–Lieb
   and braid steps (`condTL i`, `condBraid i`) for `i : Fin (2 * n + 1)` form an exact
   `AdaptiveProtocol.Representation` intertwining the full nine-pair `A₃` charge-path carrier
   `SectorCarrierC n` (`6 · 2^n` coordinates over `Coeff`) onto the `2^n`-dimensional Ising
   coordinate realization `BoundaryC n = Cube n → Coeff`, with both Boolean-cube coordinate readouts
   (`IsingEffect.coord w`) and noncrossing loop-form readouts (`IsingEffect.loop q`). Moreover, the
   loop readouts `IsingEffect.loop q` (`q : Matching n`) alone already separate `BoundaryC n`.
2. **All-tree predictive equivalence on unquotiented diagram combinations, formal matching sums, and
   planar terms (`diagramEval_intertwines`, `diagramComb_samePredictions_iff_realize_eq`,
   `diagramComb_samePredictions_iff_loops_eq`, `formalSum_samePredictions_iff_realize_eq`,
   `planarTerm_samePredictions_iff_eqMod`).** Applying `AdaptiveProtocol.eval_intertwines` and
   `Representation.same_predictions_iff_retract_eq`, two unquotiented `2 * (n + 1)`-endpoint diagram
   combinations `c₁, c₂ : DiagramCombC n` produce identical outcomes across **all** finite adaptive
   protocol trees if and only if their `2^n`-dimensional Ising realizations coincide
   (`realizeCombC n c₁ = realizeCombC n c₂`), equivalently if and only if their loop readouts
   against all noncrossing matchings agree. On `PairingIsingLinear.FormalSum n` this is equivalent
   to `PairingIsingLinear.realize n s₁ = PairingIsingLinear.realize n s₂` and to
   `PairingIsingRank.GramEquivalent n s₁ s₂`; on single planar `Scalar` diagram terms `t₁, t₂` it is
   equivalent to `PairingPlanarIdeal.EqMod t₁ t₂` (equality modulo the three-strand Jones–Wenzl
   `f₃` ideal).
3. **Two-cell (`n = 1`, `4` endpoints) Kauffman braid transfer and `AdaptiveMajorana` join
   (`pairing_adaptive_two_cell_witness`).** At `n = 1`, the depth-`2` Kauffman braid protocol
   `R 0 ∘ R 1` maps the within-cell pairing `p₁` (`local₁ = (2, 0)`, Majorana `A4`) on the nose to
   the across-cell pairing `p₂` (`local₂ = (δ, δ)`, Majorana `C4`) with exact unit coefficient,
   while `R 1 ∘ R 0` maps `p₂` back to `p₁`, matching the `1 / 2` loop-overlap ratio and
   `braidSwap` transport of `AdaptiveMajorana`.
-/

namespace ObeliskV6.Bridges.PairingAdaptiveProtocol

open Obelisk.Readings.Pairing.PairingIsing
open Obelisk.Readings.Pairing.PairingIsing.Scalar
open Obelisk.Readings.Pairing.PairingIsing.Cyclotomic
open Obelisk.Readings.Pairing.PairingIsing.Charges
open Obelisk.Readings.Pairing.PairingIsing.Basis
open Obelisk.Readings.Pairing.PairingIsing.PathMaps
open Obelisk.Readings.Pairing.PairingIsing.PathCoordinates
open Obelisk.Readings.Pairing.PairingIsing.Diagrams (Term)
open ObeliskV6.Forms.AdaptiveProtocol (Protocol Representation)
open ObeliskV6.Bridges.PairingTemperleyLieb (eTerm)
open ObeliskV6.Bridges.PairingCyclotomicAction
  (VecC addC scaleC zeroC embedVec evalC evalC_add evalC_scale evalC_zero evalC_comp evalC_embed)
open ObeliskV6.Bridges.PairingIsingBraid (eC eC_add eC_scale R Rinv crossing)
open ObeliskV6.Bridges.PairingIsingLinear (Matching FormalSum)
open ObeliskV6.Bridges.PairingDiagramState (initialState eval_encode_pairingState)

/-! ## 1. All-size actions, effects, and the `AdaptiveProtocol.Representation` -/

/-- Single-step actions on `2 * (n + 1)` endpoints (`2 * n + 1` adjacent strand pairs):
Temperley–Lieb cup-cap `e_i`, positive and negative Kauffman crossings `R_i` and `R_i⁻¹`, and
outcome-conditioned adaptive Temperley–Lieb and Kauffman steps. -/
inductive IsingAction (n : Nat) where
  | tl (i : Fin (2 * n + 1)) : IsingAction n
  | braidPos (i : Fin (2 * n + 1)) : IsingAction n
  | braidNeg (i : Fin (2 * n + 1)) : IsingAction n
  | condTL (i : Fin (2 * n + 1)) : IsingAction n
  | condBraid (i : Fin (2 * n + 1)) : IsingAction n
  deriving DecidableEq, Repr

/-- Terminal linear effects on `2 * (n + 1)` endpoints:
`.coord w` reads Boolean-cube coordinate `toCube n w`, and `.loop q` reads the weighted Ising loop
pairing against noncrossing matching `q : Matching n`. -/
inductive IsingEffect (n : Nat) where
  | coord (w : BitWord n) : IsingEffect n
  | loop (q : Matching n) : IsingEffect n

/-- The `2^n`-dimensional Ising vacuum coordinate state space on `2 * (n + 1)` endpoints. -/
abbrev BoundaryC (n : Nat) : Type := Cube n → Coeff

/-- The full nine-pair `A₃` charge-path carrier on `2 * (n + 1)` endpoints. -/
abbrev SectorCarrierC (n : Nat) : Type := (s t : Charge) → VecC (2 * (n + 1)) s t

/-- Action of `IsingAction n` on any `A₃` charge-path space `VecC (2 * (n + 1)) s t`. -/
def vecStepC (n : Nat) (act : IsingAction n) (o : Bool) {s t : Charge}
    (f : VecC (2 * (n + 1)) s t) : VecC (2 * (n + 1)) s t :=
  match act with
  | .tl i => eC i f
  | .braidPos i => R i f
  | .braidNeg i => Rinv i f
  | .condTL i => if o then eC i f else f
  | .condBraid i => if o then R i f else Rinv i f

theorem vecStepC_zero (n : Nat) (act : IsingAction n) (o : Bool) {s t : Charge} :
    vecStepC n act o (zeroC : VecC (2 * (n + 1)) s t) = zeroC := by
  have he : ∀ i : Fin (2 * n + 1), eC i (zeroC : VecC (2 * (n + 1)) s t) = zeroC :=
    fun i => evalC_zero (eTerm (2 * n) i)
  have hcr : ∀ (u v : Coeff) (i : Fin (2 * n + 1)),
      crossing u v i (zeroC : VecC (2 * (n + 1)) s t) = zeroC := by
    intro u v i
    dsimp only [crossing]
    rw [he i]
    funext p
    dsimp only [addC, scaleC, zeroC]
    grind
  cases act with
  | tl i => exact he i
  | braidPos i => exact hcr Cyclotomic.a Cyclotomic.aInv i
  | braidNeg i => exact hcr Cyclotomic.aInv Cyclotomic.a i
  | condTL i =>
    cases o
    · rfl
    · exact he i
  | condBraid i =>
    cases o
    · exact hcr Cyclotomic.aInv Cyclotomic.a i
    · exact hcr Cyclotomic.a Cyclotomic.aInv i

theorem vecStepC_add (n : Nat) (act : IsingAction n) (o : Bool) {s t : Charge}
    (f g : VecC (2 * (n + 1)) s t) :
    vecStepC n act o (addC f g) = addC (vecStepC n act o f) (vecStepC n act o g) := by
  have hcr : ∀ (u v : Coeff) (i : Fin (2 * n + 1)),
      crossing u v i (addC f g) = addC (crossing u v i f) (crossing u v i g) := by
    intro u v i
    dsimp only [crossing]
    rw [eC_add]
    funext p
    dsimp only [addC, scaleC]
    grind
  cases act with
  | tl i => exact eC_add i f g
  | braidPos i => exact hcr Cyclotomic.a Cyclotomic.aInv i
  | braidNeg i => exact hcr Cyclotomic.aInv Cyclotomic.a i
  | condTL i =>
    cases o
    · rfl
    · exact eC_add i f g
  | condBraid i =>
    cases o
    · exact hcr Cyclotomic.aInv Cyclotomic.a i
    · exact hcr Cyclotomic.a Cyclotomic.aInv i

theorem vecStepC_scale (n : Nat) (act : IsingAction n) (o : Bool) {s t : Charge}
    (z : Coeff) (f : VecC (2 * (n + 1)) s t) :
    vecStepC n act o (scaleC z f) = scaleC z (vecStepC n act o f) := by
  have hcr : ∀ (u v : Coeff) (i : Fin (2 * n + 1)),
      crossing u v i (scaleC z f) = scaleC z (crossing u v i f) := by
    intro u v i
    dsimp only [crossing]
    rw [eC_scale]
    funext p
    dsimp only [addC, scaleC]
    grind
  cases act with
  | tl i => exact eC_scale i z f
  | braidPos i => exact hcr Cyclotomic.a Cyclotomic.aInv i
  | braidNeg i => exact hcr Cyclotomic.aInv Cyclotomic.a i
  | condTL i =>
    cases o
    · rfl
    · exact eC_scale i z f
  | condBraid i =>
    cases o
    · exact hcr Cyclotomic.aInv Cyclotomic.a i
    · exact hcr Cyclotomic.a Cyclotomic.aInv i

/-- Transport a `Cube n → Coeff` state onto `VecC (2 * (n + 1)) .one .one`. -/
def toVacuumVecC (n : Nat) (b : BoundaryC n) : VecC (2 * (n + 1)) .one .one :=
  fun q => b (vacuumCube n q)

/-- Read `VecC (2 * (n + 1)) .one .one` on `Cube n`. -/
def ofVacuumVecC (n : Nat) (f : VecC (2 * (n + 1)) .one .one) : BoundaryC n :=
  fun x => f (vacuumPath n x)

theorem ofVacuumVecC_toVacuumVecC (n : Nat) (b : BoundaryC n) :
    ofVacuumVecC n (toVacuumVecC n b) = b := by
  funext x
  dsimp only [ofVacuumVecC, toVacuumVecC]
  rw [vacuumCube_vacuumPath]

theorem toVacuumVecC_ofVacuumVecC (n : Nat) (f : VecC (2 * (n + 1)) .one .one) :
    toVacuumVecC n (ofVacuumVecC n f) = f := by
  funext q
  dsimp only [ofVacuumVecC, toVacuumVecC]
  rw [vacuumPath_vacuumCube]

/-- Embed `BoundaryC n` into the `(.one, .one)` component of `SectorCarrierC n`. -/
def embedSectorC (n : Nat) (b : BoundaryC n) : SectorCarrierC n :=
  fun s t =>
    match s, t with
    | .one, .one => toVacuumVecC n b
    | _, _ => zeroC

/-- Retract `SectorCarrierC n` onto `BoundaryC n`. -/
def retractSectorC (n : Nat) (Ψ : SectorCarrierC n) : BoundaryC n :=
  ofVacuumVecC n (Ψ .one .one)

/-- Single-step update on `BoundaryC n`. -/
def boundaryStepC (n : Nat) (act : IsingAction n) (o : Bool) (b : BoundaryC n) : BoundaryC n :=
  ofVacuumVecC n (vecStepC n act o (toVacuumVecC n b))

/-- Single-step update on `SectorCarrierC n`. -/
def sectorStepC (n : Nat) (act : IsingAction n) (o : Bool) (Ψ : SectorCarrierC n) :
    SectorCarrierC n :=
  fun s t => vecStepC n act o (Ψ s t)

/-- Sum a `Coeff`-valued function over `Cube n`. -/
def cubeSumC : (n : Nat) → (Cube n → Coeff) → Coeff
  | 0, f => f (fun i => Fin.elim0 i)
  | n + 1, f =>
    cubeSumC n (fun x => f (Endpoint.prepend false x)) +
      cubeSumC n (fun x => f (Endpoint.prepend true x))

/-- Weighted Ising coordinate bilinear form extended to `Coeff`. -/
def formC (n : Nat) (u v : BoundaryC n) : Coeff :=
  ofScalar (metricWeight (n + 1)) * cubeSumC n (fun x => u x * v x)

/-- Embed a single valid noncrossing matching `q : Matching n` into `BoundaryC n`. -/
def matchingBoundaryC (n : Nat) (q : Matching n) : BoundaryC n :=
  fun x => ofScalar (PairingIsingLinear.state n q x)

/-- Boundary effect evaluation (`coord` or `loop`). -/
def boundaryObserveC (n : Nat) (eff : IsingEffect n) (b : BoundaryC n) : Coeff :=
  match eff with
  | .coord w => b (toCube n w)
  | .loop q => formC n b (matchingBoundaryC n q)

/-- All-sector carrier effect evaluation. -/
def sectorObserveC (n : Nat) (eff : IsingEffect n) (Ψ : SectorCarrierC n) : Coeff :=
  boundaryObserveC n eff (retractSectorC n Ψ)

theorem retractSectorC_embedSectorC (n : Nat) (b : BoundaryC n) :
    retractSectorC n (embedSectorC n b) = b :=
  ofVacuumVecC_toVacuumVecC n b

theorem embedSectorC_step (n : Nat) (act : IsingAction n) (o : Bool) (b : BoundaryC n) :
    sectorStepC n act o (embedSectorC n b) = embedSectorC n (boundaryStepC n act o b) := by
  funext s t
  cases s <;> cases t
  · dsimp only [sectorStepC, embedSectorC, boundaryStepC]
    rw [toVacuumVecC_ofVacuumVecC]
  all_goals
    dsimp only [sectorStepC, embedSectorC]
    exact vecStepC_zero n act o

theorem retractSectorC_step (n : Nat) (act : IsingAction n) (o : Bool) (Ψ : SectorCarrierC n) :
    retractSectorC n (sectorStepC n act o Ψ) = boundaryStepC n act o (retractSectorC n Ψ) := by
  dsimp only [retractSectorC, sectorStepC, boundaryStepC]
  rw [toVacuumVecC_ofVacuumVecC]

/-- **All-size operational `AdaptiveProtocol.Representation` for the `2 * (n + 1)`-endpoint Ising
pairing and Kauffman braid tower.** -/
def isingRep (n : Nat) :
    Representation (BoundaryC n) (SectorCarrierC n) (IsingAction n) Bool (IsingEffect n) Coeff where
  boundaryStep := boundaryStepC n
  carrierStep := sectorStepC n
  boundaryObserve := boundaryObserveC n
  carrierObserve := sectorObserveC n
  embed := embedSectorC n
  retract := retractSectorC n
  retract_embed := retractSectorC_embedSectorC n
  embed_step := embedSectorC_step n
  retract_step := retractSectorC_step n
  observe_retract := fun _ _ => rfl

/-- Coordinate effects separate `BoundaryC n` at every size `n`. -/
theorem boundaryObserveC_separates (n : Nat) (left right : BoundaryC n)
    (h : ∀ eff : IsingEffect n, boundaryObserveC n eff left = boundaryObserveC n eff right) :
    left = right := by
  funext x
  have hx := h (.coord (ofCube n x))
  simpa only [boundaryObserveC, toCube_ofCube] using hx

private def comp00 (z : Coeff) : Scalar := z.re.re
private def comp01 (z : Coeff) : Scalar := z.re.im
private def comp10 (z : Coeff) : Scalar := z.im.re
private def comp11 (z : Coeff) : Scalar := z.im.im

private theorem coeff_ext_components {z w : Coeff}
    (h00 : comp00 z = comp00 w) (h01 : comp01 z = comp01 w)
    (h10 : comp10 z = comp10 w) (h11 : comp11 z = comp11 w) : z = w := by
  apply Quadratic.ext
  · exact Quadratic.ext h00 h01
  · exact Quadratic.ext h10 h11

private theorem cubeSumC_components (n : Nat) (f : Cube n → Coeff) :
    comp00 (cubeSumC n f) = Endpoint.cubeSum n (fun x => comp00 (f x)) ∧
    comp01 (cubeSumC n f) = Endpoint.cubeSum n (fun x => comp01 (f x)) ∧
    comp10 (cubeSumC n f) = Endpoint.cubeSum n (fun x => comp10 (f x)) ∧
    comp11 (cubeSumC n f) = Endpoint.cubeSum n (fun x => comp11 (f x)) := by
  induction n with
  | zero => exact ⟨rfl, rfl, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨h00L, h01L, h10L, h11L⟩ := ih (fun x => f (Endpoint.prepend false x))
    obtain ⟨h00R, h01R, h10R, h11R⟩ := ih (fun x => f (Endpoint.prepend true x))
    dsimp only [cubeSumC, Endpoint.cubeSum, comp00, comp01, comp10, comp11,
      Quadratic.add_re, Quadratic.add_im] at *
    exact ⟨by rw [h00L, h00R], by rw [h01L, h01R], by rw [h10L, h10R], by rw [h11L, h11R]⟩

private theorem comp_mul_ofScalar (z : Coeff) (s : Scalar) :
    comp00 (z * ofScalar s) = comp00 z * s ∧
    comp01 (z * ofScalar s) = comp01 z * s ∧
    comp10 (z * ofScalar s) = comp10 z * s ∧
    comp11 (z * ofScalar s) = comp11 z * s := by
  rcases z with ⟨⟨z00, z01⟩, ⟨z10, z11⟩⟩
  simp only [comp00, comp01, comp10, comp11, ofScalar, ofComplex, Quadratic.embed,
    Quadratic.mul_re, Quadratic.mul_im, Quadratic.add_re, Quadratic.add_im,
    Quadratic.zero_re, Quadratic.zero_im]
  refine ⟨by grind, by grind, by grind, by grind⟩

private theorem comp_ofScalar_mul (s : Scalar) (z : Coeff) :
    comp00 (ofScalar s * z) = s * comp00 z ∧
    comp01 (ofScalar s * z) = s * comp01 z ∧
    comp10 (ofScalar s * z) = s * comp10 z ∧
    comp11 (ofScalar s * z) = s * comp11 z := by
  rcases z with ⟨⟨z00, z01⟩, ⟨z10, z11⟩⟩
  simp only [comp00, comp01, comp10, comp11, ofScalar, ofComplex, Quadratic.embed,
    Quadratic.mul_re, Quadratic.mul_im, Quadratic.add_re, Quadratic.add_im,
    Quadratic.zero_re, Quadratic.zero_im]
  refine ⟨by grind, by grind, by grind, by grind⟩

private theorem formC_ofScalar_right_components (n : Nat) (u : BoundaryC n) (v : Cube n → Scalar) :
    comp00 (formC n u (fun x => ofScalar (v x))) = Duality.form n (fun x => comp00 (u x)) v ∧
    comp01 (formC n u (fun x => ofScalar (v x))) = Duality.form n (fun x => comp01 (u x)) v ∧
    comp10 (formC n u (fun x => ofScalar (v x))) = Duality.form n (fun x => comp10 (u x)) v ∧
    comp11 (formC n u (fun x => ofScalar (v x))) = Duality.form n (fun x => comp11 (u x)) v := by
  obtain ⟨c00, c01, c10, c11⟩ := cubeSumC_components n (fun x => u x * ofScalar (v x))
  have hm00 : (fun x : Cube n => comp00 (u x * ofScalar (v x))) =
      (fun x => comp00 (u x) * v x) := funext fun x => (comp_mul_ofScalar (u x) (v x)).1
  have hm01 : (fun x : Cube n => comp01 (u x * ofScalar (v x))) =
      (fun x => comp01 (u x) * v x) := funext fun x => (comp_mul_ofScalar (u x) (v x)).2.1
  have hm10 : (fun x : Cube n => comp10 (u x * ofScalar (v x))) =
      (fun x => comp10 (u x) * v x) := funext fun x => (comp_mul_ofScalar (u x) (v x)).2.2.1
  have hm11 : (fun x : Cube n => comp11 (u x * ofScalar (v x))) =
      (fun x => comp11 (u x) * v x) := funext fun x => (comp_mul_ofScalar (u x) (v x)).2.2.2
  have hl := comp_ofScalar_mul (metricWeight (n + 1))
    (cubeSumC n (fun x => u x * ofScalar (v x)))
  dsimp only [formC, Duality.form]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hl.1, c00, hm00]
  · rw [hl.2.1, c01, hm01]
  · rw [hl.2.2.1, c10, hm10]
  · rw [hl.2.2.2, c11, hm11]

private theorem scalar_vec_eq_of_form_matchings (n : Nat) (f g : Cube n → Scalar)
    (h : ∀ q : Matching n,
      Duality.form n f (PairingIsingLinear.state n q) =
        Duality.form n g (PairingIsingLinear.state n q)) :
    f = g := by
  have hz : (fun x => f x - g x) = (fun _ => 0) := by
    apply (Duality.form_basis_zero_iff n _).mp
    intro s
    rw [← PairingIsingRank.intervalMatching_state n s, Duality.form_sub_left]
    have hs := h (PairingIsingRank.intervalMatching n s)
    grind
  funext x
  have hx := congrFun hz x
  grind

/-- **Loop readouts alone separate `BoundaryC n`:** two `2^n`-dimensional `Coeff` boundary states
agree on `.loop q` for all noncrossing matchings `q : Matching n` iff they are equal. -/
theorem loopObserveC_separates (n : Nat) (left right : BoundaryC n)
    (h : ∀ q : Matching n, boundaryObserveC n (.loop q) left = boundaryObserveC n (.loop q) right) :
    left = right := by
  have hcomp :
      (fun x => comp00 (left x)) = (fun x => comp00 (right x)) ∧
      (fun x => comp01 (left x)) = (fun x => comp01 (right x)) ∧
      (fun x => comp10 (left x)) = (fun x => comp10 (right x)) ∧
      (fun x => comp11 (left x)) = (fun x => comp11 (right x)) := by
    refine ⟨scalar_vec_eq_of_form_matchings n _ _ (fun q => ?_),
      scalar_vec_eq_of_form_matchings n _ _ (fun q => ?_),
      scalar_vec_eq_of_form_matchings n _ _ (fun q => ?_),
      scalar_vec_eq_of_form_matchings n _ _ (fun q => ?_)⟩
    · have hq := congrArg comp00 (h q)
      dsimp only [boundaryObserveC, matchingBoundaryC] at hq
      rw [← (formC_ofScalar_right_components n left (PairingIsingLinear.state n q)).1,
        ← (formC_ofScalar_right_components n right (PairingIsingLinear.state n q)).1]
      exact hq
    · have hq := congrArg comp01 (h q)
      dsimp only [boundaryObserveC, matchingBoundaryC] at hq
      rw [← (formC_ofScalar_right_components n left (PairingIsingLinear.state n q)).2.1,
        ← (formC_ofScalar_right_components n right (PairingIsingLinear.state n q)).2.1]
      exact hq
    · have hq := congrArg comp10 (h q)
      dsimp only [boundaryObserveC, matchingBoundaryC] at hq
      rw [← (formC_ofScalar_right_components n left (PairingIsingLinear.state n q)).2.2.1,
        ← (formC_ofScalar_right_components n right (PairingIsingLinear.state n q)).2.2.1]
      exact hq
    · have hq := congrArg comp11 (h q)
      dsimp only [boundaryObserveC, matchingBoundaryC] at hq
      rw [← (formC_ofScalar_right_components n left (PairingIsingLinear.state n q)).2.2.2,
        ← (formC_ofScalar_right_components n right (PairingIsingLinear.state n q)).2.2.2]
      exact hq
  funext x
  exact coeff_ext_components
    (congrFun hcomp.1 x) (congrFun hcomp.2.1 x) (congrFun hcomp.2.2.1 x) (congrFun hcomp.2.2.2 x)

/-- **All-size sector predictive quotient:** two all-sector `A₃` path states agree on every finite
adaptive protocol tree iff their `2^n`-dimensional Ising vacuum retractions coincide. -/
theorem ising_sector_samePredictions_iff (n : Nat) (Ψ Φ : SectorCarrierC n) :
    (isingRep n).SamePredictions Ψ Φ ↔ retractSectorC n Ψ = retractSectorC n Φ :=
  (isingRep n).same_predictions_iff_retract_eq (boundaryObserveC_separates n) Ψ Φ

/-! ## 2. Unquotiented formal diagram combinations, `FormalSum n`, and `eval_intertwines` -/

/-- Formal `Coeff`-linear combination of syntactic vacuum diagram terms on `2 * (n + 1)` endpoints. -/
abbrev DiagramCombC (n : Nat) : Type := List (Coeff × Term 0 (2 * (n + 1)))

private def stepTLComb (n : Nat) (i : Fin (2 * n + 1)) (c : DiagramCombC n) : DiagramCombC n :=
  c.map (fun (z, t) => (z, .comp (eTerm (2 * n) i) t))

private def stepCrossingComb (n : Nat) (u v : Coeff) (i : Fin (2 * n + 1)) (c : DiagramCombC n) :
    DiagramCombC n :=
  c.flatMap (fun (z, t) => [(u * z, t), (v * z, .comp (eTerm (2 * n) i) t)])

/-- Syntactic single-step update on formal diagram combinations `DiagramCombC n`. -/
def diagramStepC (n : Nat) (act : IsingAction n) (o : Bool) (c : DiagramCombC n) : DiagramCombC n :=
  match act with
  | .tl i => stepTLComb n i c
  | .braidPos i => stepCrossingComb n Cyclotomic.a Cyclotomic.aInv i c
  | .braidNeg i => stepCrossingComb n Cyclotomic.aInv Cyclotomic.a i c
  | .condTL i => if o then stepTLComb n i c else c
  | .condBraid i =>
    if o then stepCrossingComb n Cyclotomic.a Cyclotomic.aInv i c
    else stepCrossingComb n Cyclotomic.aInv Cyclotomic.a i c

/-- Realize a formal diagram combination in `VecC (2 * (n + 1)) .one .one`. -/
def realizeCombVecC (n : Nat) : DiagramCombC n → VecC (2 * (n + 1)) .one .one
  | [] => zeroC
  | (z, t) :: rest =>
    addC (scaleC z (evalC t (embedVec initialState))) (realizeCombVecC n rest)

/-- Realize a formal diagram combination in the `2^n`-dimensional Ising coordinate space
`BoundaryC n = Cube n → Coeff`. -/
def realizeCombC (n : Nat) (c : DiagramCombC n) : BoundaryC n :=
  ofVacuumVecC n (realizeCombVecC n c)

/-- Lift a formal diagram combination into `SectorCarrierC n`. -/
def combToSectorC (n : Nat) (c : DiagramCombC n) : SectorCarrierC n :=
  embedSectorC n (realizeCombC n c)

/-- Observe a formal diagram combination (`coord` or `loop`). -/
def diagramObserveC (n : Nat) (eff : IsingEffect n) (c : DiagramCombC n) : Coeff :=
  boundaryObserveC n eff (realizeCombC n c)

private theorem realizeCombVecC_stepTL (n : Nat) (i : Fin (2 * n + 1)) (c : DiagramCombC n) :
    realizeCombVecC n (stepTLComb n i c) = eC i (realizeCombVecC n c) := by
  induction c with
  | nil => exact (evalC_zero (eTerm (2 * n) i)).symm
  | cons zt rest ih =>
    rcases zt with ⟨z, t⟩
    dsimp only [stepTLComb, List.map_cons, realizeCombVecC]
    rw [eC_add, eC_scale, ← ih]
    rfl

private theorem realizeCombVecC_stepCrossing (n : Nat) (u v : Coeff) (i : Fin (2 * n + 1))
    (c : DiagramCombC n) :
    realizeCombVecC n (stepCrossingComb n u v i c) = crossing u v i (realizeCombVecC n c) := by
  induction c with
  | nil =>
    change (zeroC : VecC (2 * (n + 1)) .one .one) =
      addC (scaleC u zeroC) (scaleC v (eC i zeroC))
    have he : eC i (zeroC : VecC (2 * (n + 1)) .one .one) = zeroC :=
      evalC_zero (eTerm (2 * n) i)
    rw [he]
    funext p
    dsimp only [addC, scaleC, zeroC]
    grind
  | cons zt rest ih =>
    rcases zt with ⟨z, t⟩
    change addC (scaleC (u * z) (evalC t (embedVec initialState)))
        (addC (scaleC (v * z) (eC i (evalC t (embedVec initialState))))
          (realizeCombVecC n (stepCrossingComb n u v i rest))) =
      crossing u v i (addC (scaleC z (evalC t (embedVec initialState))) (realizeCombVecC n rest))
    rw [ih]
    dsimp only [crossing]
    rw [eC_add, eC_scale]
    funext p
    dsimp only [addC, scaleC]
    grind

/-- Syntactic diagram updates intertwine `boundaryStepC n` on `BoundaryC n`. -/
theorem realizeCombC_step (n : Nat) (act : IsingAction n) (o : Bool) (c : DiagramCombC n) :
    realizeCombC n (diagramStepC n act o c) = boundaryStepC n act o (realizeCombC n c) := by
  dsimp only [realizeCombC, boundaryStepC]
  rw [toVacuumVecC_ofVacuumVecC]
  apply congrArg (ofVacuumVecC n)
  cases act with
  | tl i => exact realizeCombVecC_stepTL n i c
  | braidPos i => exact realizeCombVecC_stepCrossing n Cyclotomic.a Cyclotomic.aInv i c
  | braidNeg i => exact realizeCombVecC_stepCrossing n Cyclotomic.aInv Cyclotomic.a i c
  | condTL i =>
    cases o
    · rfl
    · exact realizeCombVecC_stepTL n i c
  | condBraid i =>
    cases o
    · exact realizeCombVecC_stepCrossing n Cyclotomic.aInv Cyclotomic.a i c
    · exact realizeCombVecC_stepCrossing n Cyclotomic.a Cyclotomic.aInv i c

/-- Syntactic diagram updates also intertwine `sectorStepC n` on `SectorCarrierC n`. -/
theorem combToSectorC_step (n : Nat) (act : IsingAction n) (o : Bool) (c : DiagramCombC n) :
    combToSectorC n (diagramStepC n act o c) = sectorStepC n act o (combToSectorC n c) := by
  dsimp only [combToSectorC]
  rw [realizeCombC_step, ← embedSectorC_step]

/-- **All-tree adaptive protocol intertwining (`AdaptiveProtocol.eval_intertwines`):**
Evaluating any finite history-controlled adaptive protocol tree of depth `d` on an unquotiented
`2 * (n + 1)`-endpoint formal diagram combination `c : DiagramCombC n` agrees on the nose with both
`(isingRep n).carrierLaw` and `(isingRep n).boundaryLaw` on its `2^n`-dimensional Ising realization
`realizeCombC n c`. -/
theorem diagramEval_intertwines {n d : Nat}
    (protocol : Protocol (IsingAction n) Bool (IsingEffect n) d)
    (record : List Bool) (c : DiagramCombC n) :
    ObeliskV6.Forms.AdaptiveProtocol.eval (diagramStepC n) (diagramObserveC n) protocol record c =
      (isingRep n).carrierLaw protocol record (combToSectorC n c) ∧
    ObeliskV6.Forms.AdaptiveProtocol.eval (diagramStepC n) (diagramObserveC n) protocol record c =
      (isingRep n).boundaryLaw protocol record (realizeCombC n c) := by
  have hb :
      (isingRep n).boundaryLaw protocol record (realizeCombC n c) =
        ObeliskV6.Forms.AdaptiveProtocol.eval
          (diagramStepC n) (diagramObserveC n) protocol record c := by
    exact ObeliskV6.Forms.AdaptiveProtocol.eval_intertwines
      (diagramStepC n) (boundaryStepC n) (diagramObserveC n) (boundaryObserveC n) (realizeCombC n)
      (fun act out st => (realizeCombC_step n act out st).symm)
      (fun _ _ => rfl) protocol record c
  have hc := (isingRep n).embed_law protocol record (realizeCombC n c)
  exact ⟨(hb.symm.trans hc.symm), hb.symm⟩

/-- All-tree predictive equivalence between two unquotiented `2 * (n + 1)`-endpoint formal diagram
combinations. -/
def DiagramSamePredictions (n : Nat) (c₁ c₂ : DiagramCombC n) : Prop :=
  ∀ (d : Nat) (protocol : Protocol (IsingAction n) Bool (IsingEffect n) d) (record : List Bool),
    ObeliskV6.Forms.AdaptiveProtocol.eval (diagramStepC n) (diagramObserveC n) protocol record c₁ =
      ObeliskV6.Forms.AdaptiveProtocol.eval (diagramStepC n) (diagramObserveC n) protocol record c₂

/-- **All-size diagram predictive quotient (`same_predictions_iff_retract_eq`):**
Two unquotiented `2 * (n + 1)`-endpoint diagram combinations yield identical outcomes across **all**
finite adaptive protocol trees iff their `2^n`-dimensional Ising coordinate realizations coincide. -/
theorem diagramComb_samePredictions_iff_realize_eq (n : Nat) (c₁ c₂ : DiagramCombC n) :
    DiagramSamePredictions n c₁ c₂ ↔ realizeCombC n c₁ = realizeCombC n c₂ := by
  have hbridge : DiagramSamePredictions n c₁ c₂ ↔
      (isingRep n).SamePredictions (combToSectorC n c₁) (combToSectorC n c₂) := by
    constructor
    · intro h d protocol record
      rw [← (diagramEval_intertwines protocol record c₁).1,
        ← (diagramEval_intertwines protocol record c₂).1]
      exact h d protocol record
    · intro h d protocol record
      rw [(diagramEval_intertwines protocol record c₁).1,
        (diagramEval_intertwines protocol record c₂).1]
      exact h d protocol record
  rw [hbridge, ising_sector_samePredictions_iff]
  dsimp only [combToSectorC]
  rw [retractSectorC_embedSectorC, retractSectorC_embedSectorC]

/-- Loop readouts alone characterize all-tree adaptive predictive equivalence on `DiagramCombC n`. -/
theorem diagramComb_samePredictions_iff_loops_eq (n : Nat) (c₁ c₂ : DiagramCombC n) :
    DiagramSamePredictions n c₁ c₂ ↔
      ∀ q : Matching n, diagramObserveC n (.loop q) c₁ = diagramObserveC n (.loop q) c₂ := by
  rw [diagramComb_samePredictions_iff_realize_eq]
  constructor
  · intro h q
    dsimp only [diagramObserveC]
    rw [h]
  · intro h
    exact loopObserveC_separates n (realizeCombC n c₁) (realizeCombC n c₂) h

/-- Cup-word diagram term encoding a valid noncrossing matching `p : Matching n`. -/
noncomputable def matchingTerm (n : Nat) (p : Matching n) : Term 0 (2 * (n + 1)) :=
  ObeliskV6.Bridges.PairingDiagramNormalForm.term
    (ObeliskV6.Bridges.PairingDiagramNormalForm.encode (n + 1) p.raw p.valid p.nc p.size)

/-- Embed a `Scalar`-linear formal matching combination `FormalSum n` (`PairingIsingLinear`) into
`DiagramCombC n`. -/
noncomputable def ofFormalSum (n : Nat) (s : FormalSum n) : DiagramCombC n :=
  s.map (fun (a, p) => (ofScalar a, matchingTerm n p))

/-- `realizeCombC n (ofFormalSum n s)` agrees coordinatewise with `PairingIsingLinear.realize n s`
and `PairingOperationalJoin.pairingState`. -/
theorem realizeCombC_ofFormalSum (n : Nat) (s : FormalSum n) (x : Cube n) :
    realizeCombC n (ofFormalSum n s) x = ofScalar (PairingIsingLinear.realize n s x) := by
  induction s with
  | nil => rfl
  | cons ap rest ih =>
    rcases ap with ⟨a, p⟩
    change ofScalar a * evalC (matchingTerm n p) (embedVec initialState) (vacuumPath n x) +
        realizeCombC n (ofFormalSum n rest) x =
      ofScalar (a * PairingIsingLinear.state n p x + PairingIsingLinear.realize n rest x)
    rw [ih]
    have hev := congrFun (evalC_embed (matchingTerm n p) initialState) (vacuumPath n x)
    rw [hev]
    dsimp only [embedVec, matchingTerm]
    rw [eval_encode_pairingState n p.raw p.valid p.nc p.size x, ← ofScalar_mul, ← ofScalar_add]
    rfl

private theorem cubeSumC_ofScalar (n : Nat) (f : Cube n → Scalar) :
    cubeSumC n (fun x => ofScalar (f x)) = ofScalar (Endpoint.cubeSum n f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [cubeSumC, Endpoint.cubeSum]
    rw [ih (fun x => f (Endpoint.prepend false x)),
      ih (fun x => f (Endpoint.prepend true x)), ← ofScalar_add]

/-- Loop-effect observation on `ofFormalSum n s` agrees with `PairingIsingLinear.loopEval n s q`
(`∑ a_k δ^{loops p_k q}`). -/
theorem diagramObserveC_loop_ofFormalSum (n : Nat) (s : FormalSum n) (q : Matching n) :
    diagramObserveC n (.loop q) (ofFormalSum n s) =
      ofScalar (PairingIsingLinear.loopEval n s q) := by
  dsimp only [diagramObserveC, boundaryObserveC, formC, matchingBoundaryC]
  have hprod :
      (fun x : Cube n => realizeCombC n (ofFormalSum n s) x *
          ofScalar (PairingIsingLinear.state n q x)) =
        (fun x => ofScalar (PairingIsingLinear.realize n s x *
          PairingIsingLinear.state n q x)) := by
    funext x
    rw [realizeCombC_ofFormalSum, ← ofScalar_mul]
  rw [hprod, cubeSumC_ofScalar, ← ofScalar_mul, PairingIsingLinear.loopEval_eq_form]
  rfl

/-- **All-size predictive equivalence on `PairingIsingLinear.FormalSum n`:**
Two formal noncrossing matching combinations `s₁, s₂ : FormalSum n` agree across all finite adaptive
protocol trees iff their `2^n`-dimensional Ising realizations coincide, equivalently iff they are
`GramEquivalent` under loop counting. -/
theorem formalSum_samePredictions_iff_realize_eq (n : Nat) (s₁ s₂ : FormalSum n) :
    (DiagramSamePredictions n (ofFormalSum n s₁) (ofFormalSum n s₂) ↔
      PairingIsingLinear.realize n s₁ = PairingIsingLinear.realize n s₂) ∧
    (DiagramSamePredictions n (ofFormalSum n s₁) (ofFormalSum n s₂) ↔
      PairingIsingRank.GramEquivalent n s₁ s₂) := by
  have h1 : DiagramSamePredictions n (ofFormalSum n s₁) (ofFormalSum n s₂) ↔
      PairingIsingLinear.realize n s₁ = PairingIsingLinear.realize n s₂ := by
    rw [diagramComb_samePredictions_iff_realize_eq]
    constructor
    · intro h
      funext x
      have hx := congrFun h x
      rw [realizeCombC_ofFormalSum, realizeCombC_ofFormalSum] at hx
      exact ofScalar_injective hx
    · intro h
      funext x
      rw [realizeCombC_ofFormalSum, realizeCombC_ofFormalSum, h]
  exact ⟨h1, h1.trans (PairingIsingRank.gramEquivalent_iff_realize_eq n s₁ s₂).symm⟩

/-- **All-size predictive equivalence on planar `Scalar` diagram terms equals the `f₃` ideal:**
Two `2 * (n + 1)`-endpoint planar diagram terms `t₁, t₂ : Term 0 (2 * (n + 1))` agree across all
finite adaptive protocol trees iff `EqMod t₁ t₂` in `PairingPlanarIdeal` (they differ by an element
of the three-strand Jones–Wenzl `f₃` ideal). -/
theorem planarTerm_samePredictions_iff_eqMod (n : Nat) (t₁ t₂ : Term 0 (2 * (n + 1))) :
    DiagramSamePredictions n [(1, t₁)] [(1, t₂)] ↔
      ObeliskV6.Bridges.PairingPlanarIdeal.EqMod t₁ t₂ := by
  rw [diagramComb_samePredictions_iff_realize_eq,
    ObeliskV6.Bridges.PairingPlanarIdeal.eqMod_iff_difference_ideal,
    ObeliskV6.Bridges.PairingIntervalReduction.vacuum_kernel_coordinates]
  have heval : ∀ (t : Term 0 (2 * (n + 1))) (x : Cube n),
      realizeCombC n [(1, t)] x =
        ofScalar (Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval t initialState
          (vacuumPath n x)) := by
    intro t x
    dsimp only [realizeCombC, ofVacuumVecC, realizeCombVecC, addC, scaleC, zeroC]
    have he := congrFun (evalC_embed t initialState) (vacuumPath n x)
    rw [he]
    dsimp only [embedVec]
    grind
  constructor
  · intro h x
    have hx := congrFun h x
    rw [heval t₁ x, heval t₂ x] at hx
    have hsc := ofScalar_injective hx
    change Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval t₁ initialState (vacuumPath n x) +
        (-1 : Scalar) *
          Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval t₂ initialState (vacuumPath n x) = 0
    rw [hsc]
    grind
  · intro h
    funext x
    rw [heval t₁ x, heval t₂ x]
    apply congrArg ofScalar
    have hx := h x
    change Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval t₁ initialState (vacuumPath n x) +
        (-1 : Scalar) *
          Obelisk.Readings.Pairing.PairingIsing.Diagrams.eval t₂ initialState (vacuumPath n x) = 0
      at hx
    grind

/-! ## 3. Two-cell (`n = 1`, `4` endpoints) Kauffman braid transfer and `AdaptiveMajorana` witness -/

/-- Within-cell two-cell matching `p₁ = [1, 0, 3, 2]` (`Matching 1`). -/
def mP1 : Matching 1 where
  raw := ObeliskV6.Bridges.PairingGram.p₁
  valid := by decide
  nc := by decide
  size := by decide

/-- Nested across-cell two-cell matching `p₂ = [3, 2, 1, 0]` (`Matching 1`). -/
def mP2 : Matching 1 where
  raw := ObeliskV6.Bridges.PairingGram.p₂
  valid := by decide
  nc := by decide
  size := by decide

/-- Depth-`2` Kauffman braid protocol `R 0 ∘ R 1` on `4` endpoints (`n = 1`), transferring `p₁`
onto `p₂` with exact unit coefficient. -/
def braidP1ToP2 (eff : IsingEffect 1) : Protocol (IsingAction 1) Bool (IsingEffect 1) 2 :=
  .branch (.braidPos ⟨1, by decide⟩) fun _ =>
    .branch (.braidPos ⟨0, by decide⟩) fun _ =>
      .finish eff

/-- Depth-`2` Kauffman braid protocol `R 1 ∘ R 0` on `4` endpoints (`n = 1`), transferring `p₂`
back onto `p₁` with exact unit coefficient. -/
def braidP2ToP1 (eff : IsingEffect 1) : Protocol (IsingAction 1) Bool (IsingEffect 1) 2 :=
  .branch (.braidPos ⟨0, by decide⟩) fun _ =>
    .branch (.braidPos ⟨1, by decide⟩) fun _ =>
      .finish eff

/-- Unconditional two-cell (`n = 1`, `4` endpoints) witness joining `PairingAdaptiveProtocol` directly
to `PairingOperationalJoin` and `AdaptiveMajorana`:
1. Running `braidP1ToP2` (`R 0 ∘ R 1`) on `ofFormalSum 1 [(1, mP1)]` (`p₁`, coordinates `(2, 0)`)
   evaluates at both Boolean-cube coordinates to `(δ, δ)` (`local₂ = p₂`) and at `.loop mP1`,
   `.loop mP2` to `(δ, 2)` — cancelling all eighth-root phases `a² = ζ₈³` via
   `a² + a⁻² + δ = 0`.
2. Running `braidP2ToP1` (`R 1 ∘ R 0`) on `ofFormalSum 1 [(1, mP2)]` (`p₂`) evaluates at both
   coordinates back to `(2, 0)` (`local₁ = p₁`).
3. Matches `AdaptiveMajorana`: `((ovl 4 A4 C4).1 : Rat) / ((ovl 4 A4 A4).1 : Rat) = 1 / 2` and
   `carrierStep4 .braidSwap false (ofMSt A4) = scaleC 2 (ofMSt C4)`. -/
theorem pairing_adaptive_two_cell_witness :
    (ObeliskV6.Forms.AdaptiveProtocol.eval (diagramStepC 1) (diagramObserveC 1)
        (braidP1ToP2 (.coord (false, ()))) [true, true] (ofFormalSum 1 [(1, mP1)]) =
      some (ofScalar delta) ∧
      ObeliskV6.Forms.AdaptiveProtocol.eval (diagramStepC 1) (diagramObserveC 1)
        (braidP1ToP2 (.coord (true, ()))) [true, true] (ofFormalSum 1 [(1, mP1)]) =
      some (ofScalar delta) ∧
      ObeliskV6.Forms.AdaptiveProtocol.eval (diagramStepC 1) (diagramObserveC 1)
        (braidP1ToP2 (.loop mP1)) [true, true] (ofFormalSum 1 [(1, mP1)]) =
      some (ofScalar delta) ∧
      ObeliskV6.Forms.AdaptiveProtocol.eval (diagramStepC 1) (diagramObserveC 1)
        (braidP1ToP2 (.loop mP2)) [true, true] (ofFormalSum 1 [(1, mP1)]) =
      some 2) ∧
    (ObeliskV6.Forms.AdaptiveProtocol.eval (diagramStepC 1) (diagramObserveC 1)
        (braidP2ToP1 (.coord (false, ()))) [true, true] (ofFormalSum 1 [(1, mP2)]) =
      some 2 ∧
      ObeliskV6.Forms.AdaptiveProtocol.eval (diagramStepC 1) (diagramObserveC 1)
        (braidP2ToP1 (.coord (true, ()))) [true, true] (ofFormalSum 1 [(1, mP2)]) =
      some 0) ∧
    (((ObeliskPairing.Majorana.Majorana.ovl 4
          ObeliskPairing.Majorana.Majorana.A4
          ObeliskPairing.Majorana.Majorana.C4).1 : Rat) /
        ((ObeliskPairing.Majorana.Majorana.ovl 4
          ObeliskPairing.Majorana.Majorana.A4
          ObeliskPairing.Majorana.Majorana.A4).1 : Rat) = 1 / 2 ∧
      ObeliskV6.Bridges.AdaptiveMajorana.carrierStep4 .braidSwap false
        (ObeliskV6.Bridges.AdaptiveMajorana.ofMSt ObeliskPairing.Majorana.Majorana.A4) =
      ObeliskV6.Bridges.AdaptiveMajorana.scaleC 2
        (ObeliskV6.Bridges.AdaptiveMajorana.ofMSt ObeliskPairing.Majorana.Majorana.C4)) := by
  have hP1 : realizeCombC 1 (ofFormalSum 1 [(1, mP1)]) =
      fun x => ofScalar (PairingIsingLinear.realize 1 [(1, mP1)] x) :=
    funext (realizeCombC_ofFormalSum 1 [(1, mP1)])
  have hP2 : realizeCombC 1 (ofFormalSum 1 [(1, mP2)]) =
      fun x => ofScalar (PairingIsingLinear.realize 1 [(1, mP2)] x) :=
    funext (realizeCombC_ofFormalSum 1 [(1, mP2)])
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩,
    ⟨ObeliskV6.Bridges.AdaptiveMajorana.ising_loops_eq_majorana_overlap.2.2.1,
      ObeliskV6.Bridges.AdaptiveMajorana.braidSwap_A4_eq_two_C4 false⟩⟩
  · rw [(diagramEval_intertwines (braidP1ToP2 (.coord (false, ()))) [true, true]
        (ofFormalSum 1 [(1, mP1)])).2, hP1]
    decide +kernel
  · rw [(diagramEval_intertwines (braidP1ToP2 (.coord (true, ()))) [true, true]
        (ofFormalSum 1 [(1, mP1)])).2, hP1]
    decide +kernel
  · rw [(diagramEval_intertwines (braidP1ToP2 (.loop mP1)) [true, true]
        (ofFormalSum 1 [(1, mP1)])).2, hP1]
    decide +kernel
  · rw [(diagramEval_intertwines (braidP1ToP2 (.loop mP2)) [true, true]
        (ofFormalSum 1 [(1, mP1)])).2, hP1]
    decide +kernel
  · rw [(diagramEval_intertwines (braidP2ToP1 (.coord (false, ()))) [true, true]
        (ofFormalSum 1 [(1, mP2)])).2, hP2]
    decide +kernel
  · rw [(diagramEval_intertwines (braidP2ToP1 (.coord (true, ()))) [true, true]
        (ofFormalSum 1 [(1, mP2)])).2, hP2]
    decide +kernel

end ObeliskV6.Bridges.PairingAdaptiveProtocol
