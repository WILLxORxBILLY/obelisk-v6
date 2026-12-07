import Obelisk.Research

/-!
# Deep pass, wave 3, finalist C13 (file F4): the residual's lean, its forced forms, the four-pole
profile, and circulation

PROPOSED research only. NOT Obelisk theory. Nothing here is in the approved project, and no
existing file is changed. Every object below that no ruling supplies is ADDED (see
`deep-pass/W3/C13.md`):

* `leanW w S`: the residual's lean with a free weight `w(height, axis distance)` (ADDED object).
* `circ`: the circulation of a window, half the signed area between the two records' leans, with
  its sign fixed by the S49 order global (0°) → output (90°) (ADDED).
* the four-pole profile and its forced forms (ADDED measures; the forms are then forced).

Coordinates: the horizontal plane is `EuclideanSpace ℝ (Fin 2)`; coordinate 0 points to the
global pole (0°) and coordinate 1 to the output pole (90°) (G29/S49: a placement, not a claim of
independence).
-/

namespace Obelisk.Deep.F4

open MeasureTheory Real Obelisk

noncomputable section

/-- The horizontal plane (local/global and input/output). -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-! ## 1. Turning about the axis, and the two special turns -/

/-- Turning the horizontal plane by a linear isometry `L` (a rotation about the central axis, or
a reflection through a vertical plane containing it); height fixed. -/
def turn (L : Plane ≃ₗᵢ[ℝ] Plane) : Point → Point := Prod.map L id

/-- The same map as a measurable equivalence. -/
def turnEquiv (L : Plane ≃ₗᵢ[ℝ] Plane) : Point ≃ᵐ Point :=
  MeasurableEquiv.prodCongr L.toHomeomorph.toMeasurableEquiv (MeasurableEquiv.refl ℝ)

theorem turnEquiv_apply (L : Plane ≃ₗᵢ[ℝ] Plane) (p : Point) : turnEquiv L p = turn L p := rfl

theorem turn_mp (L : Plane ≃ₗᵢ[ℝ] Plane) : MeasurePreserving (turnEquiv L) volume volume := by
  rw [Measure.volume_eq_prod]
  exact L.measurePreserving.prod (MeasurePreserving.id volume)

theorem turn_mem_cone (L : Plane ≃ₗᵢ[ℝ] Plane) (p : Point) : turn L p ∈ cone ↔ p ∈ cone := by
  simp [turn, cone]

theorem turn_mp' (L : Plane ≃ₗᵢ[ℝ] Plane) : MeasurePreserving (turn L) volume volume := by
  rw [Measure.volume_eq_prod]
  exact L.measurePreserving.prod (MeasurePreserving.id volume)

/-- The state space turned by `L` (the image of `S` under `turn L`). -/
def turnSS (S : StateSpace) (L : Plane ≃ₗᵢ[ℝ] Plane) : StateSpace where
  carrier := turn L.symm ⁻¹' S.carrier
  measurable := (turn_mp' L.symm).measurable S.measurable
  cone_subset := fun p hp => S.cone_subset ((turn_mem_cone L.symm p).2 hp)
  slab := fun p hp => by simpa [turn] using S.slab _ hp
  finite := by
    rw [(turn_mp' L.symm).measure_preimage S.measurable.nullMeasurableSet]
    exact S.finite

/-- Turning keeps the gap (the gap is the residual's mode 0). -/
theorem residualVolume_turn (S : StateSpace) (L : Plane ≃ₗᵢ[ℝ] Plane) :
    (turnSS S L).residualVolume = S.residualVolume := by
  unfold StateSpace.residualVolume turnSS
  rw [(turn_mp' L.symm).measure_preimage S.measurable.nullMeasurableSet]

/-- The input/output mirror: reflection through the vertical plane of the global–local line.
Global and local stay; output and input swap. -/
def mirrorIO : Plane ≃ₗᵢ[ℝ] Plane :=
  LinearIsometryEquiv.piLpCongrRight 2 (fun i : Fin 2 =>
    if i = 1 then (LinearIsometryEquiv.neg ℝ : ℝ ≃ₗᵢ[ℝ] ℝ) else LinearIsometryEquiv.refl ℝ ℝ)

theorem mirrorIO_apply0 (x : Plane) : mirrorIO x 0 = x 0 := by simp [mirrorIO]
theorem mirrorIO_apply1 (x : Plane) : mirrorIO x 1 = - x 1 := by simp [mirrorIO]

/-- The diagonal swap of the two coordinates (global ↔ output, local ↔ input). -/
def diagSwap : Plane ≃ₗᵢ[ℝ] Plane :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin 2) 1)

theorem diagSwap_apply0 (x : Plane) : diagSwap x 0 = x 1 := by
  simp [diagSwap, Equiv.piCongrLeft'_apply]
theorem diagSwap_apply1 (x : Plane) : diagSwap x 1 = x 0 := by
  simp [diagSwap, Equiv.piCongrLeft'_apply]

/-- The quarter-turn in the ruled order global → output → local → input: one step of
relabelling which pole sits at 0° (G29/S49). -/
def quarter : Plane ≃ₗᵢ[ℝ] Plane := mirrorIO.trans diagSwap

theorem quarter_apply0 (x : Plane) : quarter x 0 = - x 1 := by
  simp [quarter, diagSwap_apply0, mirrorIO_apply1]
theorem quarter_apply1 (x : Plane) : quarter x 1 = x 0 := by
  simp [quarter, diagSwap_apply1, mirrorIO_apply0]

/-! ## 2. The weighted lean (ADDED object) -/

/-- Unit horizontal arrow from the axis toward a place (zero on the axis). -/
def unitDir (p : Point) : Plane := ‖p.1‖⁻¹ • p.1

/-- The lean's density with weight `w(height, axis distance)`. -/
def leanDensity (w : ℝ → ℝ → ℝ) (p : Point) : Plane := w p.2 ‖p.1‖ • unitDir p

/-- The first directional moment of any region (no cone removed). -/
def moment (w : ℝ → ℝ → ℝ) (S : Set Point) : Plane := ∫ p in S, leanDensity w p

/-- **The residual's lean (ADDED):** `Λ_w(S) := ∫_{S \ cone} w(h, r) · u(p) dV`.
`w = 1` is L10-a's lean; `w = r` gives L02-b's first moment (`r · u(p) = p.1`). -/
def leanW (w : ℝ → ℝ → ℝ) (S : Set Point) : Plane := moment w (S \ cone)

theorem unitDir_turn (L : Plane ≃ₗᵢ[ℝ] Plane) (p : Point) :
    unitDir (turn L p) = L (unitDir p) := by
  simp [unitDir, turn, map_smul]

theorem leanDensity_turn (w : ℝ → ℝ → ℝ) (L : Plane ≃ₗᵢ[ℝ] Plane) (p : Point) :
    leanDensity w (turn L p) = L (leanDensity w p) := by
  unfold leanDensity
  rw [unitDir_turn, map_smul]
  simp [turn]

/-- **Turning turns the moment** (equivariance), for every weight and every region. -/
theorem moment_turn (w : ℝ → ℝ → ℝ) (L : Plane ≃ₗᵢ[ℝ] Plane) (S : Set Point) :
    moment w (turn L.symm ⁻¹' S) = L (moment w S) := by
  have key := (turn_mp L.symm).setIntegral_preimage_emb (turnEquiv L.symm).measurableEmbedding
    (fun q => L (leanDensity w q)) S
  have hpt : ∀ x : Point, L (leanDensity w (turnEquiv L.symm x)) = leanDensity w x := by
    intro x
    rw [turnEquiv_apply, leanDensity_turn]
    exact L.apply_symm_apply _
  simp only [hpt] at key
  unfold moment
  rw [show turn L.symm ⁻¹' S = turnEquiv L.symm ⁻¹' S from rfl, key]
  exact L.toLinearIsometry.integral_comp_comm _

/-- **Turning turns the lean.** -/
theorem leanW_turn (w : ℝ → ℝ → ℝ) (L : Plane ≃ₗᵢ[ℝ] Plane) (S : Set Point) :
    leanW w (turn L.symm ⁻¹' S) = L (leanW w S) := by
  unfold leanW
  have hset : turn L.symm ⁻¹' S \ cone = turn L.symm ⁻¹' (S \ cone) := by
    ext p
    simp only [Set.mem_sdiff, Set.mem_preimage, turn_mem_cone]
  rw [hset, moment_turn]

theorem leanW_turnSS (w : ℝ → ℝ → ℝ) (L : Plane ≃ₗᵢ[ℝ] Plane) (S : StateSpace) :
    leanW w (turnSS S L).carrier = L (leanW w S.carrier) :=
  leanW_turn w L S.carrier

/-- The size of the lean is unchanged by turning. -/
theorem norm_leanW_turnSS (w : ℝ → ℝ → ℝ) (L : Plane ≃ₗᵢ[ℝ] Plane) (S : StateSpace) :
    ‖leanW w (turnSS S L).carrier‖ = ‖leanW w S.carrier‖ := by
  rw [leanW_turnSS, LinearIsometryEquiv.norm_map]

/-- A region fixed by the half-turn has zero moment, for every weight. -/
theorem moment_eq_zero_of_halfTurn (w : ℝ → ℝ → ℝ) (S : Set Point)
    (hS : turn (LinearIsometryEquiv.neg ℝ (E := Plane)).symm ⁻¹' S = S) : moment w S = 0 := by
  have h := moment_turn w (LinearIsometryEquiv.neg ℝ (E := Plane)) S
  rw [hS] at h
  have h' : moment w S = - moment w S := by simpa using h
  have h2 : (2 : ℝ) • moment w S = 0 := by
    rw [two_smul]; nth_rewrite 1 [h']; exact neg_add_cancel _
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- **The cone has no lean**, whatever the weight. -/
theorem moment_cone (w : ℝ → ℝ → ℝ) : moment w cone = 0 := by
  apply moment_eq_zero_of_halfTurn
  ext p; simp only [Set.mem_preimage, turn_mem_cone]

/-- **The lean is cone-free:** removing the cone does not change it (given integrability on the
state space; ADDED finite first moment for unbounded weights). -/
theorem leanW_eq_moment (w : ℝ → ℝ → ℝ) (S : StateSpace)
    (hint : IntegrableOn (leanDensity w) S.carrier) : leanW w S.carrier = moment w S.carrier := by
  unfold leanW moment
  rw [setIntegral_sdiff cone_isClosed.measurableSet hint S.cone_subset]
  have := moment_cone w
  unfold moment at this
  rw [this, sub_zero]

/-! ## 3. Circulation (ADDED) and its symmetries -/

/-- The signed area form, with the S49 orientation: `cross e_global e_output = 1`. -/
def cross (a b : Plane) : ℝ := a 0 * b 1 - a 1 * b 0

/-- **Circulation of a window (ADDED):** half the signed area swept by the lean between the record
at `t′` (`S₀`) and the record at `t` (`S₁`). -/
def circ (w : ℝ → ℝ → ℝ) (S₀ S₁ : Set Point) : ℝ := (1 / 2) * cross (leanW w S₀) (leanW w S₁)

theorem cross_quarter (a b : Plane) : cross (quarter a) (quarter b) = cross a b := by
  simp only [cross, quarter_apply0, quarter_apply1]; ring

theorem cross_mirror (a b : Plane) : cross (mirrorIO a) (mirrorIO b) = - cross a b := by
  simp only [cross, mirrorIO_apply0, mirrorIO_apply1]; ring

theorem cross_self_quarter (a : Plane) : cross a (quarter a) = a 0 ^ 2 + a 1 ^ 2 := by
  simp only [cross, quarter_apply0, quarter_apply1]; ring

theorem plane_ne_zero (a : Plane) (ha : a ≠ 0) : 0 < a 0 ^ 2 + a 1 ^ 2 := by
  by_contra h
  push Not at h
  have h0 : a 0 = 0 := by nlinarith [sq_nonneg (a 0), sq_nonneg (a 1)]
  have h1 : a 1 = 0 := by nlinarith [sq_nonneg (a 0), sq_nonneg (a 1)]
  apply ha
  ext i
  fin_cases i
  · simpa using h0
  · simpa using h1

/-- **Relabelling 0° leaves circulation unchanged.** -/
theorem circ_relabel (w : ℝ → ℝ → ℝ) (S₀ S₁ : StateSpace) :
    circ w (turnSS S₀ quarter).carrier (turnSS S₁ quarter).carrier = circ w S₀.carrier S₁.carrier := by
  unfold circ; rw [leanW_turnSS, leanW_turnSS, cross_quarter]

/-- **The input/output mirror reverses circulation** and keeps the gap. -/
theorem circ_mirror (w : ℝ → ℝ → ℝ) (S₀ S₁ : StateSpace) :
    circ w (turnSS S₀ mirrorIO).carrier (turnSS S₁ mirrorIO).carrier =
      - circ w S₀.carrier S₁.carrier ∧
    (turnSS S₀ mirrorIO).residualVolume = S₀.residualVolume ∧
    (turnSS S₁ mirrorIO).residualVolume = S₁.residualVolume := by
  refine ⟨?_, residualVolume_turn _ _, residualVolume_turn _ _⟩
  unfold circ; rw [leanW_turnSS, leanW_turnSS, cross_mirror]; ring

/-- **Correction (judge's note):** the lean's output−input component is also mirror-odd, and its
global−local component is mirror-even; but the output−input component is not unchanged by
relabelling 0° (a quarter-turn sends it to the global−local component). -/
theorem lean_components_mirror_relabel (w : ℝ → ℝ → ℝ) (S : StateSpace) :
    leanW w (turnSS S mirrorIO).carrier 1 = - leanW w S.carrier 1 ∧
    leanW w (turnSS S mirrorIO).carrier 0 = leanW w S.carrier 0 ∧
    leanW w (turnSS S quarter).carrier 1 = leanW w S.carrier 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [leanW_turnSS, mirrorIO_apply1]
  · rw [leanW_turnSS, mirrorIO_apply0]
  · rw [leanW_turnSS, quarter_apply1]

/-! ## 4. The blind-spot theorem: L3 = 0 on every window, circulation > 0 on every window -/

/-- The history that relabels by one pole per moment (a rigid quarter-turn per window). -/
def quarterHistory (S : StateSpace) : ℕ → StateSpace
  | 0 => S
  | k + 1 => turnSS (quarterHistory S k) quarter

theorem leanW_quarterHistory_ne (w : ℝ → ℝ → ℝ) (S : StateSpace) (hl : leanW w S.carrier ≠ 0) :
    ∀ k, leanW w (quarterHistory S k).carrier ≠ 0
  | 0 => hl
  | k + 1 => by
    change leanW w (turnSS (quarterHistory S k) quarter).carrier ≠ 0
    rw [leanW_turnSS]
    intro h
    exact leanW_quarterHistory_ne w S hl k ((LinearIsometryEquiv.map_eq_zero_iff quarter).mp h)

/-- **Blind spot.** If the residual has any lean, the quarter-turn history keeps the gap on every
window while its circulation is positive on every window: `circ = ½ |Λ|²`. -/
theorem blind_spot (w : ℝ → ℝ → ℝ) (S : StateSpace) (hl : leanW w S.carrier ≠ 0) (k : ℕ) :
    (quarterHistory S (k + 1)).residualVolume = (quarterHistory S k).residualVolume ∧
    circ w (quarterHistory S k).carrier (quarterHistory S (k + 1)).carrier =
      (1 / 2) * (leanW w S.carrier 0 ^ 2 + leanW w S.carrier 1 ^ 2) ∧
    0 < circ w (quarterHistory S k).carrier (quarterHistory S (k + 1)).carrier := by
  have hnorm : ∀ j, leanW w (quarterHistory S j).carrier 0 ^ 2 +
      leanW w (quarterHistory S j).carrier 1 ^ 2 =
      leanW w S.carrier 0 ^ 2 + leanW w S.carrier 1 ^ 2 := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      change leanW w (turnSS (quarterHistory S j) quarter).carrier 0 ^ 2 +
        leanW w (turnSS (quarterHistory S j) quarter).carrier 1 ^ 2 = _
      rw [leanW_turnSS, quarter_apply0, quarter_apply1, ← ih]; ring
  have hc : circ w (quarterHistory S k).carrier (quarterHistory S (k + 1)).carrier =
      (1 / 2) * (leanW w S.carrier 0 ^ 2 + leanW w S.carrier 1 ^ 2) := by
    unfold circ
    change (1 / 2) * cross (leanW w (quarterHistory S k).carrier)
      (leanW w (turnSS (quarterHistory S k) quarter).carrier) = _
    rw [leanW_turnSS, cross_self_quarter, hnorm]
  refine ⟨residualVolume_turn _ _, hc, ?_⟩
  rw [hc]
  have := plane_ne_zero _ hl
  positivity

/-- With records showing the gaps of the quarter-turn history, every window reads L3 = 0
(for every admissible normalization), although circulation is positive. -/
theorem blind_spot_L3 {Mo Ax : Type*} [LinearOrder Mo] (D : WindowData Mo Ax) (n : Normalization)
    (S : StateSpace) (k : ℕ)
    (h0 : D.gapStart = some (quarterHistory S k).residualVolume)
    (h1 : D.gapStop = some (quarterHistory S (k + 1)).residualVolume) : D.L3 n = some 0 := by
  have e : (quarterHistory S (k + 1)).residualVolume = (quarterHistory S k).residualVolume :=
    residualVolume_turn _ _
  simp [WindowData.L3, WindowData.rawChange, h0, h1, e, n.map_zero]

/-! ## 5. Forced form of circulation, and why it needs two records -/

/-- A general bilinear pairing of two leans, by its coefficients. -/
def bil (m : Fin 2 → Fin 2 → ℝ) (a b : Plane) : ℝ :=
  m 0 0 * a 0 * b 0 + m 0 1 * a 0 * b 1 + m 1 0 * a 1 * b 0 + m 1 1 * a 1 * b 1

/-- The two unit arrows: global (0°) and output (90°). -/
def eG : Plane := EuclideanSpace.single 0 1
def eO : Plane := EuclideanSpace.single 1 1

/-- **Circulation is forced.** A bilinear pairing of the two records' leans is unchanged by
relabelling 0° (a quarter-turn) and reversed by the input/output mirror if and only if it is a
fixed multiple of the circulation. -/
theorem circ_forced (m : Fin 2 → Fin 2 → ℝ) :
    ((∀ a b, bil m (quarter a) (quarter b) = bil m a b) ∧
      (∀ a b, bil m (mirrorIO a) (mirrorIO b) = - bil m a b)) ↔
    ∃ q : ℝ, ∀ a b, bil m a b = q * cross a b := by
  constructor
  · rintro ⟨hJ, hM⟩
    have h1 := hJ eG eG
    have h2 := hJ eG eO
    have h3 := hM eG eG
    simp [bil, eG, eO, quarter_apply0, quarter_apply1, mirrorIO_apply0, mirrorIO_apply1] at h1 h2 h3
    refine ⟨m 0 1, fun a b => ?_⟩
    simp only [bil, cross]
    have e00 : m 0 0 = 0 := by linarith
    have e11 : m 1 1 = 0 := by linarith
    have e10 : m 1 0 = - m 0 1 := by linarith
    rw [e00, e11, e10]; ring
  · rintro ⟨q, hq⟩
    refine ⟨fun a b => ?_, fun a b => ?_⟩
    · rw [hq, hq, cross_quarter]
    · rw [hq, hq, cross_mirror]; ring

/-- **No linear single-record quantity is unchanged by relabelling 0°**, except zero. -/
theorem no_single_record_linear (c₀ c₁ : ℝ)
    (h : ∀ a : Plane, c₀ * quarter a 0 + c₁ * quarter a 1 = c₀ * a 0 + c₁ * a 1) :
    c₀ = 0 ∧ c₁ = 0 := by
  have h1 := h eG
  have h2 := h eO
  simp [eG, eO, quarter_apply0, quarter_apply1] at h1 h2
  constructor <;> linarith

/-- **No quadratic single-record quantity is unchanged by relabelling 0° and reversed by the
mirror**, except zero. So the lowest-degree such quantity of the lean needs two records, and by
`circ_forced` it is circulation. -/
theorem no_single_record_quadratic (m : Fin 2 → Fin 2 → ℝ)
    (hJ : ∀ a, bil m (quarter a) (quarter a) = bil m a a)
    (hM : ∀ a, bil m (mirrorIO a) (mirrorIO a) = - bil m a a) :
    ∀ a, bil m a a = 0 := by
  have h1 := hM eG
  have h2 := hM eO
  have h3 := hJ (eG + eO)
  simp [bil, eG, eO, quarter_apply0, quarter_apply1, mirrorIO_apply0, mirrorIO_apply1] at h1 h2 h3
  intro a
  simp only [bil]
  have e00 : m 0 0 = 0 := by linarith
  have e11 : m 1 1 = 0 := by linarith
  have e01 : m 1 0 = - m 0 1 := by linarith
  rw [e00, e11, e01]; ring

/-- **Exactness of the restriction to degree ≤ 2:** a quartic single-record quantity can be
unchanged by every relabelling of 0° and reversed by the mirror. It is not unchanged by turns
other than quarter-turns (it reads where the lean points relative to the poles: `|Λ|⁴ sin 4β / 4`). -/
def quartic (a : Plane) : ℝ := a 0 * a 1 * (a 0 ^ 2 - a 1 ^ 2)

theorem quartic_relabel_mirror (a : Plane) :
    quartic (quarter a) = quartic a ∧ quartic (mirrorIO a) = - quartic a := by
  constructor
  · simp only [quartic, quarter_apply0, quarter_apply1]; ring
  · simp only [quartic, mirrorIO_apply0, mirrorIO_apply1]; ring

theorem quartic_ne_zero : quartic (2 • eG + eO) = 6 := by
  simp [quartic, eG, eO]; norm_num

/-! ## 6. The four-pole profile: forced forms (sampled version) -/

/-- A four-pole profile: amounts in the sectors centred on global (0), output (1), local (2),
input (3). -/
abbrev Profile := Fin 4 → ℝ

/-- Turning the state by a quarter-turn moves each sector's amount to the next pole. -/
def shift4 (a : Profile) : Profile := fun k => a (k - 1)

/-- The input/output mirror on profiles: output (1) and input (3) swap. -/
def swapIO4 (a : Profile) : Profile := fun k => a (-k)

/-- Quarter-turn and mirror on arrow coordinates `(global−local, output−input)`. -/
def J2 (v : ℝ × ℝ) : ℝ × ℝ := (-v.2, v.1)
def conj2 (v : ℝ × ℝ) : ℝ × ℝ := (v.1, -v.2)

theorem shift4_apply (a : Profile) :
    shift4 a 0 = a 3 ∧ shift4 a 1 = a 0 ∧ shift4 a 2 = a 1 ∧ shift4 a 3 = a 2 :=
  ⟨congrArg a (by decide), congrArg a (by decide), congrArg a (by decide), congrArg a (by decide)⟩

theorem swapIO4_apply (a : Profile) :
    swapIO4 a 0 = a 0 ∧ swapIO4 a 1 = a 3 ∧ swapIO4 a 2 = a 2 ∧ swapIO4 a 3 = a 1 :=
  ⟨congrArg a (by decide), congrArg a (by decide), congrArg a (by decide), congrArg a (by decide)⟩

/-- The pole basis. -/
def e4 (k : Fin 4) : Profile := fun j => if k = j then 1 else 0

theorem shift4_e0 : shift4 (e4 0) = e4 1 := by
  funext j; fin_cases j <;> simp [shift4, e4] <;> decide
theorem shift4_e1 : shift4 (e4 1) = e4 2 := by
  funext j; fin_cases j <;> simp [shift4, e4] <;> decide
theorem shift4_e2 : shift4 (e4 2) = e4 3 := by
  funext j; fin_cases j <;> simp [shift4, e4] <;> decide
theorem swapIO4_e0 : swapIO4 (e4 0) = e4 0 := by
  funext j; fin_cases j <;> simp [swapIO4, e4] <;> decide

theorem expand4 {N : Type*} [AddCommGroup N] [Module ℝ N] (Ψ : Profile →ₗ[ℝ] N) (a : Profile) :
    Ψ a = a 0 • Ψ (e4 0) + a 1 • Ψ (e4 1) + a 2 • Ψ (e4 2) + a 3 • Ψ (e4 3) := by
  rw [LinearMap.pi_apply_eq_sum_univ Ψ a, Fin.sum_univ_four]
  rfl

/-- **Forced scalar form (discrete Haar).** A linear number unchanged by a quarter-turn of the
state reads only the total: it is a multiple of the raw change. -/
theorem forced_scalar (Φ : Profile →ₗ[ℝ] ℝ) (h : ∀ a, Φ (shift4 a) = Φ a) :
    ∀ a, Φ a = Φ (e4 0) * (a 0 + a 1 + a 2 + a 3) := by
  have h1 : Φ (e4 1) = Φ (e4 0) := by rw [← shift4_e0, h]
  have h2 : Φ (e4 2) = Φ (e4 0) := by rw [← shift4_e1, h, h1]
  have h3 : Φ (e4 3) = Φ (e4 0) := by rw [← shift4_e2, h, h2]
  intro a
  rw [expand4 Φ a, h1, h2, h3]
  simp only [smul_eq_mul]; ring

/-- **Forced arrow form (discrete Schur).** A linear arrow that turns with the state is
`p·(G−L, O−I) + q·J(G−L, O−I)`: two constants. -/
theorem forced_arrow (Ψ : Profile →ₗ[ℝ] ℝ × ℝ) (h : ∀ a, Ψ (shift4 a) = J2 (Ψ a)) :
    ∀ a, Ψ a = ((Ψ (e4 0)).1 * (a 0 - a 2) - (Ψ (e4 0)).2 * (a 1 - a 3),
                (Ψ (e4 0)).1 * (a 1 - a 3) + (Ψ (e4 0)).2 * (a 0 - a 2)) := by
  have h1 : Ψ (e4 1) = J2 (Ψ (e4 0)) := by rw [← shift4_e0, h]
  have h2 : Ψ (e4 2) = J2 (J2 (Ψ (e4 0))) := by rw [← shift4_e1, h, h1]
  have h3 : Ψ (e4 3) = J2 (J2 (J2 (Ψ (e4 0)))) := by rw [← shift4_e2, h, h2]
  intro a
  rw [expand4 Ψ a, h1, h2, h3]
  ext <;> simp [J2] <;> ring

/-- **Treating input and output alike removes the twist:** with the mirror as well, one real
constant α remains, and the arrow is `α · (Δ_global − Δ_local, Δ_output − Δ_input)`. -/
theorem forced_arrow_mirror (Ψ : Profile →ₗ[ℝ] ℝ × ℝ) (h : ∀ a, Ψ (shift4 a) = J2 (Ψ a))
    (hm : ∀ a, Ψ (swapIO4 a) = conj2 (Ψ a)) :
    ∃ α : ℝ, ∀ a, Ψ a = (α * (a 0 - a 2), α * (a 1 - a 3)) := by
  have hq : (Ψ (e4 0)).2 = 0 := by
    have := congrArg Prod.snd (hm (e4 0))
    rw [swapIO4_e0] at this
    simp [conj2] at this
    linarith
  refine ⟨(Ψ (e4 0)).1, fun a => ?_⟩
  rw [forced_arrow Ψ h a, hq]
  ext <;> simp

/-- The forced arrow does turn with the state and respects the mirror (the converse). -/
theorem poleArrow_covariant (a : Profile) :
    ((shift4 a) 0 - (shift4 a) 2, (shift4 a) 1 - (shift4 a) 3) = J2 (a 0 - a 2, a 1 - a 3) ∧
    ((swapIO4 a) 0 - (swapIO4 a) 2, (swapIO4 a) 1 - (swapIO4 a) 3) =
      conj2 (a 0 - a 2, a 1 - a 3) := by
  obtain ⟨s0, s1, s2, s3⟩ := shift4_apply a
  obtain ⟨m0, m1, m2, m3⟩ := swapIO4_apply a
  constructor
  · rw [s0, s1, s2, s3]; refine Prod.ext ?_ ?_ <;> simp [J2] <;> ring
  · rw [m0, m1, m2, m3]; refine Prod.ext ?_ ?_ <;> simp [conj2] <;> ring

/-- **Mode 2 at the poles is one number:** a linear arrow that reverses under a quarter-turn is a
multiple of the axis contrast `(G + L) − (O + I)`. -/
theorem forced_mode2 (Ψ : Profile →ₗ[ℝ] ℝ × ℝ) (h : ∀ a, Ψ (shift4 a) = - Ψ a) :
    ∀ a, Ψ a = (a 0 - a 1 + a 2 - a 3) • Ψ (e4 0) := by
  have h1 : Ψ (e4 1) = - Ψ (e4 0) := by rw [← shift4_e0, h]
  have h2 : Ψ (e4 2) = Ψ (e4 0) := by rw [← shift4_e1, h, h1, neg_neg]
  have h3 : Ψ (e4 3) = - Ψ (e4 0) := by rw [← shift4_e2, h, h2]
  intro a
  rw [expand4 Ψ a, h1, h2, h3]
  ext <;> simp <;> ring

/-- **Reconstruction.** A four-pole profile is exactly its total (what L3 reads), its arrow
`(G−L, O−I)` and its axis contrast `G−O+L−I`; L3 is blind to the last three numbers. -/
theorem profile_reconstruct (a : Profile) :
    let T := a 0 + a 1 + a 2 + a 3
    let X := a 0 - a 2
    let Y := a 1 - a 3
    let C := a 0 - a 1 + a 2 - a 3
    a 0 = (T + 2 * X + C) / 4 ∧ a 1 = (T + 2 * Y - C) / 4 ∧
    a 2 = (T - 2 * X + C) / 4 ∧ a 3 = (T - 2 * Y - C) / 4 := by
  intro T X Y C
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [T, X, Y, C] <;> ring

/-! ## 7. The profile over regions and sub-windows; the witness -/

/-- Region raw changes along a chain of records sum to the whole window's raw change. -/
theorem profile_total {ι : Type*} (P : Finset ι) (g : ℕ → ι → ℝ) (k : ℕ) :
    ∑ i ∈ Finset.range k, ∑ C ∈ P, (g i C - g (i + 1) C) =
      (∑ C ∈ P, g 0 C) - ∑ C ∈ P, g k C := by
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun C _ => ?_)
  exact Finset.sum_range_sub' (fun i => g i C) k

/-- **Witness.** If L3 is positive on the whole window, then for any partition into regions and
any chain of sub-windows, some region shrank on some sub-window. -/
theorem witness {ι : Type*} (n : Normalization) (P : Finset ι) (g : ℕ → ι → ℝ) (k : ℕ)
    (h : 0 < n.toFun ((∑ C ∈ P, g 0 C) - ∑ C ∈ P, g k C)) :
    ∃ i < k, ∃ C ∈ P, g (i + 1) C < g i C := by
  rw [n.pos_iff, ← profile_total] at h
  by_contra hne
  push Not at hne
  have : ∑ i ∈ Finset.range k, ∑ C ∈ P, (g i C - g (i + 1) C) ≤ 0 :=
    Finset.sum_nonpos (fun i hi => Finset.sum_nonpos (fun C hC => by
      linarith [hne i (Finset.mem_range.mp hi) C hC]))
  linarith

/-- Region gaps under any measurable partition of the slab sum to the gap. -/
def gapIn (S : StateSpace) {ι : Type*} (region : Point → ι) (C : ι) : ℝ :=
  (volume (S.residual ∩ region ⁻¹' {C})).toReal

theorem gapIn_sum (S : StateSpace) {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (region : Point → ι) (hr : Measurable region) :
    ∑ C, gapIn S region C = S.residualVolume := by
  have hfin : volume S.residual ≠ ⊤ :=
    ne_top_of_le_ne_top S.finite (measure_mono Set.sdiff_subset)
  have hsum := sum_measure_preimage_singleton (μ := volume.restrict S.residual)
    (Finset.univ : Finset ι) (f := region) (fun C _ => hr (measurableSet_singleton C))
  simp only [Finset.coe_univ, Set.preimage_univ, Measure.restrict_apply_univ] at hsum
  rw [S.residualVolume_eq.1, ← hsum, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl (fun C _ => ?_)
    unfold gapIn
    rw [Measure.restrict_apply (hr (measurableSet_singleton C)), Set.inter_comm]
  · intro C _
    rw [Measure.restrict_apply (hr (measurableSet_singleton C))]
    exact ne_top_of_le_ne_top hfin (measure_mono Set.inter_subset_right)

/-! ## 8. Models: the definitions are satisfiable -/

/-- A profile with zero raw change (L3 = 0) and a non-zero forced arrow: residual moved from the
input sector to the output sector. -/
theorem model_profile :
    let a : Profile := ![0, 1, 0, -1]
    a 0 + a 1 + a 2 + a 3 = 0 ∧ (a 0 - a 2, a 1 - a 3) = ((0 : ℝ), (2 : ℝ)) := by
  intro a
  refine ⟨?_, ?_⟩
  · simp [a]
  · simp [a]; norm_num

/-- Two leans, global then output: positive circulation ½. -/
theorem model_cross : (1 / 2 : ℝ) * cross eG eO = 1 / 2 := by
  simp [cross, eG, eO]


/-! ## 9. A state space with a non-zero lean (the blind-spot theorem is not vacuous) -/

/-- The point at distance 3/2 from the axis toward global. -/
def cG : Plane := EuclideanSpace.single 0 (3 / 2)

/-- A small drum on the global side, off the axis: heights in (0,1), within 1/2 of `cG`. -/
def drum : Set Point := {p | 0 < p.2 ∧ p.2 < 1 ∧ dist p.1 cG < 1 / 2}

theorem drum_isOpen : IsOpen drum := by
  apply IsOpen.inter (isOpen_lt continuous_const continuous_snd)
  apply IsOpen.inter (isOpen_lt continuous_snd continuous_const)
  exact isOpen_lt (continuous_fst.dist continuous_const) continuous_const

theorem drum_bounds (p : Point) (hp : p ∈ drum) : 1 < p.1 0 ∧ ‖p.1‖ < 2 := by
  obtain ⟨-, -, hd⟩ := hp
  rw [dist_eq_norm] at hd
  have h1 : ‖(p.1 - cG) 0‖ ≤ ‖p.1 - cG‖ := PiLp.norm_apply_le _ _
  have hc0 : cG 0 = 3 / 2 := by simp [cG]
  have hcn : ‖cG‖ = 3 / 2 := by
    simp [cG, PiLp.norm_single]
  rw [PiLp.sub_apply, hc0, Real.norm_eq_abs] at h1
  have h2 := norm_sub_norm_le p.1 cG
  constructor
  · have := neg_abs_le (p.1 0 - 3 / 2); linarith
  · linarith

theorem drum_disjoint_cone (p : Point) (hp : p ∈ drum) : p ∉ cone := by
  rintro ⟨-, -, hc⟩
  have h0 := hp.1
  obtain ⟨hx, -⟩ := drum_bounds p hp
  have : |p.1 0| ≤ ‖p.1‖ := by
    have := PiLp.norm_apply_le p.1 0; rwa [Real.norm_eq_abs] at this
  have := le_abs_self (p.1 0)
  linarith

theorem drum_finite : volume drum ≠ ⊤ := by
  have hsub : drum ⊆ Metric.closedBall (0 : Point) 2 := by
    intro p hp
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    have h0 := hp.1
    have := (drum_bounds p hp).2
    refine max_le this.le ?_
    rw [Real.norm_eq_abs, abs_of_pos h0]; linarith [hp.2.1]
  exact ne_top_of_le_ne_top (measure_closedBall_lt_top (x := (0 : Point)) (r := 2)).ne
    (measure_mono hsub)

/-- The state space: the cone plus the drum. -/
def drumSS : StateSpace where
  carrier := cone ∪ drum
  measurable := cone_isClosed.measurableSet.union drum_isOpen.measurableSet
  cone_subset := Set.subset_union_left
  slab := by
    rintro p (⟨h0, h1, -⟩ | ⟨h0, h1, -⟩)
    · exact ⟨h0, h1⟩
    · exact ⟨h0.le, h1.le⟩
  finite := by
    refine ne_top_of_le_ne_top ?_ (measure_union_le cone drum)
    exact ENNReal.add_ne_top.mpr ⟨by rw [volume_cone]; exact ENNReal.ofReal_ne_top, drum_finite⟩

theorem drumSS_residual : drumSS.carrier \ cone = drum := by
  ext p
  simp only [drumSS, Set.mem_sdiff, Set.mem_union]
  constructor
  · rintro ⟨h | h, hc⟩
    · exact absurd h hc
    · exact h
  · intro h; exact ⟨Or.inr h, drum_disjoint_cone p h⟩

theorem unitDir_measurable : Measurable unitDir := by
  unfold unitDir
  exact (measurable_fst.norm.inv).smul measurable_fst

theorem norm_leanDensity_one_le (p : Point) : ‖leanDensity (fun _ _ => 1) p‖ ≤ 1 := by
  unfold leanDensity unitDir
  rw [one_smul, norm_smul, norm_inv, norm_norm]
  by_cases h : ‖p.1‖ = 0
  · simp [h]
  · rw [inv_mul_cancel₀ h]

/-- **Non-vacuity:** the unit-weight lean of the drum state space points toward global. -/
theorem drumSS_lean_pos : 0 < leanW (fun _ _ => 1) drumSS.carrier 0 := by
  have hm : Measurable (leanDensity (fun _ _ => (1 : ℝ))) := by
    unfold leanDensity; simp only [one_smul]; exact unitDir_measurable
  have hint : IntegrableOn (leanDensity (fun _ _ => 1)) drum :=
    Measure.integrableOn_of_bounded drum_finite hm.aestronglyMeasurable
      (Filter.Eventually.of_forall norm_leanDensity_one_le)
  have hcomm := (EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ).integral_comp_comm hint
  unfold leanW moment
  rw [drumSS_residual]
  change 0 < (EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ)
    (∫ p in drum, leanDensity (fun _ _ => 1) p)
  rw [← hcomm]
  have hconst : IntegrableOn (fun _ : Point => (1 / 2 : ℝ)) drum :=
    Measure.integrableOn_of_bounded drum_finite aestronglyMeasurable_const
      (Filter.Eventually.of_forall (fun _ => le_refl ‖(1 / 2 : ℝ)‖))
  have hf : IntegrableOn (fun p => (EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ)
      (leanDensity (fun _ _ => 1) p)) drum :=
    (EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ).integrable_comp hint
  have hmono := setIntegral_mono_on hconst hf drum_isOpen.measurableSet (fun p hp => by
    obtain ⟨hx, hn⟩ := drum_bounds p hp
    have hpos : 0 < ‖p.1‖ := by
      have := PiLp.norm_apply_le p.1 0
      rw [Real.norm_eq_abs] at this
      linarith [le_abs_self (p.1 0)]
    change (1 / 2 : ℝ) ≤ (leanDensity (fun _ _ => 1) p) 0
    simp only [leanDensity, unitDir, one_smul, PiLp.smul_apply, smul_eq_mul]
    rw [← div_eq_inv_mul, le_div_iff₀ hpos]
    linarith)
  have hvol : 0 < volume drum :=
    drum_isOpen.measure_pos volume ⟨(cG, 1 / 2), by norm_num, by norm_num, by simp⟩
  have hc : ∫ _ in drum, (1 / 2 : ℝ) = (volume drum).toReal * (1 / 2) := by
    rw [setIntegral_const, smul_eq_mul, Measure.real]
  have hpos : 0 < (volume drum).toReal := ENNReal.toReal_pos hvol.ne' drum_finite
  linarith

theorem drumSS_lean_ne : leanW (fun _ _ => 1) drumSS.carrier ≠ 0 := by
  intro h
  have := drumSS_lean_pos
  rw [h] at this
  simp at this

/-- **The blind spot is inhabited:** a concrete history with the same gap on every window and
positive circulation on every window. -/
theorem blind_spot_exists : ∃ S : StateSpace, ∀ k,
    (quarterHistory S (k + 1)).residualVolume = (quarterHistory S k).residualVolume ∧
    0 < circ (fun _ _ => 1) (quarterHistory S k).carrier (quarterHistory S (k + 1)).carrier :=
  ⟨drumSS, fun k => ⟨(blind_spot _ drumSS drumSS_lean_ne k).1, (blind_spot _ drumSS drumSS_lean_ne k).2.2⟩⟩

/-! ## 10. Size bound and the mirror on places -/

/-- **The unit-weight lean never exceeds the gap** (so `κ = |Λ₁| / gap ∈ [0, 1]`). -/
theorem norm_leanW_one_le (S : StateSpace) :
    ‖leanW (fun _ _ => 1) S.carrier‖ ≤ S.residualVolume := by
  have hfin : volume (S.carrier \ cone) < ⊤ :=
    lt_of_le_of_lt (measure_mono Set.sdiff_subset) S.finite.lt_top
  have := norm_setIntegral_le_of_norm_le_const hfin (fun p _ => norm_leanDensity_one_le p)
  unfold leanW moment
  rw [S.residualVolume_eq.1]
  simpa [Measure.real, StateSpace.residual] using this

/-- The input/output mirror on places: direction θ ↦ −θ; height and axis distance kept. -/
def mirrorPlace (p : Place) : Place := { p with direction := - p.direction }

/-- The mirror keeps departure and where expressions may sit, so it keeps compatibility. -/
theorem mirrorPlace_departure (p : Place) :
    (mirrorPlace p).departure = p.departure ∧ ((mirrorPlace p).Outside ↔ p.Outside) ∧
    (mirrorPlace p).height = p.height :=
  ⟨rfl, Iff.rfl, rfl⟩

/-- The mirror swaps the input and output poles and fixes global and local. -/
theorem mirror_poles : - inputDir = outputDir ∧ - outputDir = inputDir ∧
    - globalDir = globalDir ∧ - localDir = localDir := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [inputDir, outputDir]
  · simp [inputDir, outputDir]
  · simp [globalDir]
  · simp [localDir, Real.Angle.neg_coe_pi]

end

end Obelisk.Deep.F4

#print axioms Obelisk.Deep.F4.moment_turn
#print axioms Obelisk.Deep.F4.leanW_turn
#print axioms Obelisk.Deep.F4.moment_cone
#print axioms Obelisk.Deep.F4.leanW_eq_moment
#print axioms Obelisk.Deep.F4.circ_relabel
#print axioms Obelisk.Deep.F4.circ_mirror
#print axioms Obelisk.Deep.F4.lean_components_mirror_relabel
#print axioms Obelisk.Deep.F4.blind_spot
#print axioms Obelisk.Deep.F4.blind_spot_L3
#print axioms Obelisk.Deep.F4.circ_forced
#print axioms Obelisk.Deep.F4.no_single_record_linear
#print axioms Obelisk.Deep.F4.no_single_record_quadratic
#print axioms Obelisk.Deep.F4.quartic_relabel_mirror
#print axioms Obelisk.Deep.F4.forced_scalar
#print axioms Obelisk.Deep.F4.forced_arrow
#print axioms Obelisk.Deep.F4.forced_arrow_mirror
#print axioms Obelisk.Deep.F4.forced_mode2
#print axioms Obelisk.Deep.F4.profile_reconstruct
#print axioms Obelisk.Deep.F4.witness
#print axioms Obelisk.Deep.F4.gapIn_sum
#print axioms Obelisk.Deep.F4.model_profile
#print axioms Obelisk.Deep.F4.model_cross
#print axioms Obelisk.Deep.F4.drumSS_lean_pos
#print axioms Obelisk.Deep.F4.blind_spot_exists
#print axioms Obelisk.Deep.F4.norm_leanW_one_le
#print axioms Obelisk.Deep.F4.mirror_poles
