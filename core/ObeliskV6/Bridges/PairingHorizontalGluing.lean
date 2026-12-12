import ObeliskV6.Bridges.PairingPlanarCompleteness
import ObeliskV6.Bridges.PairingDiagramState

/-!
# Horizontal charge-sector gluing for the planar A₃ Ising model

Lean core only. **Forced/choice-free horizontal gluing (no new choice beyond
`PairingIsingPathMaps`, `PairingDiagramShift`, and `PairingPlanarIdeal`):**
constructs side-by-side concatenation of `A₃` charge paths and linear path
vectors, proves the direct-sum decomposition
`⨁_{b ∈ {1, σ, ψ}} H_{2m}(a, b) ⊗ H_{2n}(b, c) ≅ H_{2(m+n)}(a, c)`,
establishes compatibility of horizontal diagram gluing with `cup`/`cap` actions
and raw non-crossing partner-list concatenation, and proves stability of the
3-strand Jones–Wenzl `f₃` kernel ideal under horizontal gluing.
-/

namespace ObeliskV6.Bridges.PairingHorizontalGluing

open Obelisk.Readings.Pairing.PairingIsing
open Obelisk.Readings.Pairing.PairingIsing.Scalar
open Obelisk.Readings.Pairing.PairingIsing.Charges
open Obelisk.Readings.Pairing.PairingIsing.PathMaps
open Obelisk.Readings.Pairing.PairingIsing.Diagrams
open ObeliskV6.Bridges.PairingDiagramShift
open ObeliskV6.Bridges.PairingPlanarIdeal
open ObeliskV6.Bridges.PairingPlanarCompleteness
open ObeliskV6.Bridges.PairingGram
open ObeliskV6.Bridges.PairingLoopSemantics
open ObeliskV6.Bridges.PairingCapSurgery

/-! ## 1. Path concatenation and splitting -/

def castPath {m n : Nat} (h : m = n) {a b : Charge} (p : Path m a b) : Path n a b :=
  h ▸ p

@[simp] theorem castPath_same {m : Nat} (h : m = m) {a b : Charge} (p : Path m a b) :
    castPath h p = p := rfl

@[simp] theorem castPath_trans {m n k : Nat} (h₁ : m = n) (h₂ : n = k) {a b : Charge}
    (p : Path m a b) :
    castPath h₂ (castPath h₁ p) = castPath (h₁.trans h₂) p := by
  subst h₁ h₂; rfl

theorem castPath_cons {m n : Nat} (h : m = n) {a b c : Charge}
    (e : Edge a b) (p : Path m b c) :
    castPath (congrArg Nat.succ h) (Path.cons e p) = Path.cons e (castPath h p) := by
  subst h; rfl

def appendPath {m n : Nat} {a b c : Charge} :
    Path m a b → Path n b c → Path (m + n) a c
  | .nil _, q => castPath (Nat.zero_add n).symm q
  | .cons e p, q => castPath (Nat.succ_add _ n).symm (.cons e (appendPath p q))

@[simp] theorem appendPath_nil {n : Nat} {a c : Charge} (q : Path n a c) :
    appendPath (.nil a) q = castPath (Nat.zero_add n).symm q := rfl

@[simp] theorem appendPath_cons {m n : Nat} {a d b c : Charge}
    (e : Edge a d) (p : Path m d b) (q : Path n b c) :
    appendPath (.cons e p) q = castPath (Nat.succ_add m n).symm (.cons e (appendPath p q)) := rfl

def splitPath : (m : Nat) → {n : Nat} → {a c : Charge} →
    Path (m + n) a c → (b : Charge) × Path m a b × Path n b c
  | 0, n, a, _, p => ⟨a, .nil a, castPath (Nat.zero_add n) p⟩
  | m + 1, n, _, _, p =>
    match castPath (Nat.succ_add m n) p with
    | .cons e p' =>
      ⟨(splitPath m p').1, .cons e (splitPath m p').2.1, (splitPath m p').2.2⟩

@[simp] theorem splitPath_zero {n : Nat} {a c : Charge} (p : Path (0 + n) a c) :
    splitPath 0 p = ⟨a, .nil a, castPath (Nat.zero_add n) p⟩ := rfl

theorem splitPath_cons {m n : Nat} {a d c : Charge}
    (e : Edge a d) (p : Path (m + n) d c) :
    splitPath (m + 1) (castPath (Nat.succ_add m n).symm (.cons e p)) =
      let s := splitPath m p
      ⟨s.1, .cons e s.2.1, s.2.2⟩ := by
  simp only [splitPath.eq_2, castPath_trans, castPath_same]

@[simp] theorem splitPath_appendPath {m n : Nat} {a b c : Charge}
    (p : Path m a b) (q : Path n b c) :
    splitPath m (appendPath p q) = ⟨b, p, q⟩ := by
  induction p with
  | nil _ =>
    simp
  | cons e p ih =>
    rw [appendPath_cons, splitPath_cons, ih]

theorem appendPath_splitPath (m : Nat) {n : Nat} {a c : Charge}
    (p : Path (m + n) a c) :
    let s := splitPath m p
    appendPath s.2.1 s.2.2 = p := by
  induction m generalizing a with
  | zero =>
    simp
  | succ m ih =>
    cases h : castPath (Nat.succ_add m n) p with
    | cons e p' =>
      have hp : p = castPath (Nat.succ_add m n).symm (.cons e p') := by
        rw [← h, castPath_trans, castPath_same]
      rw [hp, splitPath_cons]
      have hs := ih p'
      dsimp only at hs ⊢
      rw [appendPath_cons, hs]

theorem splitPath_cons2 (m : Nat) {n : Nat} {a a₁ d c : Charge}
    (h₁ : Edge a a₁) (h₂ : Edge a₁ d) (p : Path (m + n) d c) :
    splitPath (m + 2) (castPath (Nat.add_right_comm m 2 n).symm (.cons h₁ (.cons h₂ p))) =
      let s := splitPath m p
      ⟨s.1, .cons h₁ (.cons h₂ s.2.1), s.2.2⟩ := by
  have h1 : castPath (Nat.add_right_comm m 2 n).symm (.cons h₁ (.cons h₂ p)) =
      castPath (Nat.succ_add (m + 1) n).symm
        (.cons h₁ (castPath (Nat.succ_add m n).symm (.cons h₂ p))) := by
    rw [← castPath_cons (Nat.succ_add m n).symm h₁ (.cons h₂ p), castPath_trans]
  rw [h1, splitPath_cons, splitPath_cons]

/-! ## 2. Direct-sum charge-sector isomorphism -/

/-- The direct sum `⨁_{b ∈ {1, σ, ψ}} Vec m a b ⊗ Vec n b c`. -/
abbrev GluedVec (m n : Nat) (a c : Charge) :=
  (b : Charge) → Path m a b → Path n b c → Scalar

def glueVec {m n : Nat} {a c : Charge} (g : GluedVec m n a c) : Vec (m + n) a c :=
  fun p => let s := splitPath m p; g s.1 s.2.1 s.2.2

def splitVec {m n : Nat} {a c : Charge} (f : Vec (m + n) a c) : GluedVec m n a c :=
  fun _ p q => f (appendPath p q)

theorem glueVec_splitVec {m n : Nat} {a c : Charge} (f : Vec (m + n) a c) :
    glueVec (splitVec f) = f := by
  funext p
  simp only [glueVec, splitVec]
  rw [appendPath_splitPath m p]

theorem splitVec_glueVec {m n : Nat} {a c : Charge} (g : GluedVec m n a c) :
    splitVec (glueVec g) = g := by
  funext b p q
  simp only [splitVec, glueVec]
  rw [splitPath_appendPath]

theorem glueVec_add {m n : Nat} {a c : Charge} (g₁ g₂ : GluedVec m n a c) :
    glueVec (fun b p q => g₁ b p q + g₂ b p q) = addVec (glueVec g₁) (glueVec g₂) := rfl

theorem glueVec_scale {m n : Nat} {a c : Charge} (z : Scalar) (g : GluedVec m n a c) :
    glueVec (fun b p q => z * g b p q) = scaleVec z (glueVec g) := rfl

theorem splitVec_add {m n : Nat} {a c : Charge} (f₁ f₂ : Vec (m + n) a c) :
    splitVec (addVec f₁ f₂) = fun b p q => splitVec f₁ b p q + splitVec f₂ b p q := rfl

theorem splitVec_scale {m n : Nat} {a c : Charge} (z : Scalar) (f : Vec (m + n) a c) :
    splitVec (scaleVec z f) = fun b p q => z * splitVec f b p q := rfl

private def tensorApply {m n : Nat} {a b c : Charge}
    (u : Vec m a b) (v : Vec n b c) (b' : Charge) (p : Path m a b') (q : Path n b' c) : Scalar :=
  if h : b' = b then u (h ▸ p) * v (h ▸ q) else 0

@[simp] private theorem tensorApply_self {m n : Nat} {a b c : Charge}
    (u : Vec m a b) (v : Vec n b c) (p : Path m a b) (q : Path n b c) :
    tensorApply u v b p q = u p * v q := by
  simp [tensorApply]

@[simp] private theorem tensorApply_ne {m n : Nat} {a b b' c : Charge}
    (h : b' ≠ b) (u : Vec m a b) (v : Vec n b c) (p : Path m a b') (q : Path n b' c) :
    tensorApply u v b' p q = 0 := by
  simp [tensorApply, h]

/-- Pure tensor product of a left path vector in sector `(a, b)` and a right one in `(b, c)`. -/
def tensorVec {m n : Nat} {a b c : Charge} (u : Vec m a b) (v : Vec n b c) :
    Vec (m + n) a c :=
  fun p =>
    let s := splitPath m p
    tensorApply u v s.1 s.2.1 s.2.2

theorem tensorVec_appendPath {m n : Nat} {a b c : Charge}
    (u : Vec m a b) (v : Vec n b c) (p : Path m a b) (q : Path n b c) :
    tensorVec u v (appendPath p q) = u p * v q := by
  simp only [tensorVec]
  rw [splitPath_appendPath]
  simp

theorem tensorVec_appendPath_ne {m n : Nat} {a b b' c : Charge}
    (h : b' ≠ b) (u : Vec m a b) (v : Vec n b c) (p : Path m a b') (q : Path n b' c) :
    tensorVec u v (appendPath p q) = 0 := by
  simp only [tensorVec]
  rw [splitPath_appendPath]
  simp [h]

theorem tensorVec_add_left {m n : Nat} {a b c : Charge}
    (u₁ u₂ : Vec m a b) (v : Vec n b c) :
    tensorVec (addVec u₁ u₂) v = addVec (tensorVec u₁ v) (tensorVec u₂ v) := by
  funext p
  simp only [tensorVec, tensorApply, addVec]
  split <;> grind

theorem tensorVec_add_right {m n : Nat} {a b c : Charge}
    (u : Vec m a b) (v₁ v₂ : Vec n b c) :
    tensorVec u (addVec v₁ v₂) = addVec (tensorVec u v₁) (tensorVec u v₂) := by
  funext p
  simp only [tensorVec, tensorApply, addVec]
  split <;> grind

theorem tensorVec_scale_left {m n : Nat} {a b c : Charge}
    (z : Scalar) (u : Vec m a b) (v : Vec n b c) :
    tensorVec (scaleVec z u) v = scaleVec z (tensorVec u v) := by
  funext p
  simp only [tensorVec, tensorApply, scaleVec]
  split <;> grind

theorem tensorVec_scale_right {m n : Nat} {a b c : Charge}
    (z : Scalar) (u : Vec m a b) (v : Vec n b c) :
    tensorVec u (scaleVec z v) = scaleVec z (tensorVec u v) := by
  funext p
  simp only [tensorVec, tensorApply, scaleVec]
  split <;> grind

/-- Even-length specialization: `⨁_{b ∈ {1, σ, ψ}} H_{2m}(a, b) ⊗ H_{2n}(b, c) ≅ H_{2(m+n)}(a, c)`. -/
def glueEvenVec {m n : Nat} {a c : Charge} (g : GluedVec (2 * m) (2 * n) a c) :
    Vec (2 * (m + n)) a c :=
  fun p => glueVec g (castPath (by omega : 2 * (m + n) = 2 * m + 2 * n) p)

def splitEvenVec {m n : Nat} {a c : Charge} (f : Vec (2 * (m + n)) a c) :
    GluedVec (2 * m) (2 * n) a c :=
  splitVec (fun p => f (castPath (by omega : 2 * m + 2 * n = 2 * (m + n)) p))

theorem glueEvenVec_splitEvenVec {m n : Nat} {a c : Charge}
    (f : Vec (2 * (m + n)) a c) :
    glueEvenVec (splitEvenVec f) = f := by
  funext p
  simp only [glueEvenVec, splitEvenVec, glueVec_splitVec, castPath_trans, castPath_same]

theorem splitEvenVec_glueEvenVec {m n : Nat} {a c : Charge}
    (g : GluedVec (2 * m) (2 * n) a c) :
    splitEvenVec (glueEvenVec g) = g := by
  funext b p q
  simp only [splitEvenVec, glueEvenVec, splitVec, glueVec]
  rw [castPath_trans, castPath_same, splitPath_appendPath]

/-! ## 3. Horizontal diagram gluing and cup/cap compatibility -/

def castTerm {n₁ n₂ m₁ m₂ : Nat} (hn : n₁ = n₂) (hm : m₁ = m₂)
    (d : Term n₁ m₁) : Term n₂ m₂ :=
  hn ▸ hm ▸ d

@[simp] theorem castTerm_same {n m : Nat} (hn : n = n) (hm : m = m) (d : Term n m) :
    castTerm hn hm d = d := rfl

theorem eval_castTerm {n₁ n₂ m₁ m₂ : Nat} (hn : n₁ = n₂) (hm : m₁ = m₂)
    (d : Term n₁ m₁) {a b : Charge} (f : Vec n₂ a b) :
    eval (castTerm hn hm d) f =
      fun p => eval d (fun q => f (castPath hn q)) (castPath hm.symm p) := by
  subst hn hm; rfl

/-- Shift a diagram `k` strands to the right (adding `k` identity strands on the left). -/
def shiftN : (k : Nat) → {n m : Nat} → Term n m → Term (k + n) (k + m)
  | 0, n, m, d => castTerm (Nat.zero_add n).symm (Nat.zero_add m).symm d
  | k + 1, n, m, d => castTerm (Nat.succ_add k n).symm (Nat.succ_add k m).symm (shift (shiftN k d))

/-- Pad a diagram with `k` identity strands on the right. -/
def rightShiftN : (k : Nat) → {n m : Nat} → Term n m → Term (n + k) (m + k)
  | 0, _, _, d => d
  | k + 1, _, _, d => rightShift (rightShiftN k d)

/-- Horizontal tensor product of two planar diagrams `d : Term m₁ m₂` and `e : Term n₁ n₂`. -/
def horizTerm {m₁ m₂ n₁ n₂ : Nat} (d : Term m₁ m₂) (e : Term n₁ n₂) :
    Term (m₁ + n₁) (m₂ + n₂) :=
  .comp (shiftN m₂ e) (rightShiftN n₁ d)

private theorem tensorVec_cons {m n : Nat} {a d b c : Charge}
    (u : Vec (m + 1) a b) (v : Vec n b c) (h : Edge a d) (q : Path (m + n) d c) :
    tensorVec u v (castPath (Nat.succ_add m n).symm (.cons h q)) =
      tensorVec (fun r => u (.cons h r)) v q := by
  simp only [tensorVec]
  rw [splitPath_cons]
  dsimp only
  cases splitPath m q with
  | mk s₁ s₂ =>
    by_cases hs : s₁ = b
    · subst hs; simp
    · simp [hs]

private theorem cup_succ_cast {N M : Nat} (hN : N + 1 = M) {a d c : Charge}
    (j : Fin (N + 1)) (f : Vec M a c) (h : Edge a d) (p : Path (N + 2) d c) :
    cup ⟨j.succ.val, by omega⟩ f (castPath (congrArg (· + 2) hN) (.cons h p)) =
      cup j (fun q => f (castPath hN (.cons h q))) p := by
  subst hN
  exact cup_succ j f h p

private theorem cap_succ_cast {N M : Nat} (hN : N + 1 = M) {a d c : Charge}
    (j : Fin (N + 1)) (f : Vec (M + 2) a c) (h : Edge a d) (p : Path N d c) :
    cap ⟨j.succ.val, by omega⟩ f (castPath hN (.cons h p)) =
      cap j (fun q => f (castPath (congrArg (· + 2) hN) (.cons h q))) p := by
  subst hN
  exact cap_succ j f h p

theorem cup_left_tensorVec {m n : Nat} {a b c : Charge}
    (i : Fin (m + 1)) (u : Vec m a b) (v : Vec n b c) :
    cup ⟨i.val, by omega⟩ (tensorVec u v) =
      fun p => tensorVec (cup i u) v (castPath (Nat.add_right_comm m 2 n).symm p) := by
  induction m generalizing a with
  | zero =>
    have hi : i = 0 := Fin.fin_one_eq_zero i
    subst hi
    funext p
    cases p with
    | cons h₁ p =>
      cases p with
      | cons h₂ p =>
        rename_i a₁ d
        rw [show (⟨(0 : Fin 1).val, by omega⟩ : Fin (0 + n + 1)) = 0 from rfl, cup_zero]
        simp only [cupHead_cons2, tensorVec]
        rw [splitPath_cons2 0 h₁ h₂ p, splitPath_zero]
        dsimp only
        by_cases hd : d = a
        · subst hd
          by_cases hab : d = b
          · subst hab
            simp [cupHead_return]
            grind
          · simp [hab]
            grind
        · by_cases hsb : d = b
          · subst hsb
            simp [cupHead_cons2, hd]
            grind
          · simp [hsb, hd]
  | succ m ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · funext p
      cases p with
      | cons h₁ p =>
        cases p with
        | cons h₂ p =>
          rename_i a₁ d
          rw [show (⟨(0 : Fin (m + 2)).val, by omega⟩ : Fin (m + 1 + n + 1)) = 0 from rfl, cup_zero]
          simp only [cupHead_cons2, tensorVec]
          rw [splitPath_cons2 (m + 1) h₁ h₂ p]
          dsimp only
          by_cases hd : d = a
          · subst hd
            simp only [dite_true]
            cases hsp : splitPath (m + 1) p with
            | mk s₁ s₂ =>
              by_cases hs : s₁ = b
              · subst hs
                simp [cupHead_return]
                grind
              · simp [hs]
                grind
          · simp only [hd, dite_false]
            cases hsp : splitPath (m + 1) p with
            | mk s₁ s₂ =>
              by_cases hs : s₁ = b
              · subst hs
                simp [cupHead_cons2, hd]
                grind
              · simp [hs]
    · funext p
      cases p with
      | cons h p =>
        rename_i d
        have hcup := cup_succ_cast (Nat.succ_add m n).symm ⟨j.val, by omega⟩
          (tensorVec u v) h (castPath (by omega : m + 1 + n + 1 = m + n + 2) p)
        have hcastp : castPath (congrArg (· + 2) (Nat.succ_add m n).symm)
            (.cons h (castPath (by omega : m + 1 + n + 1 = m + n + 2) p)) = .cons h p := by
          rw [← castPath_cons _ h _, castPath_trans, castPath_same]
        rw [hcastp] at hcup
        have hidx : (⟨(j.succ : Fin (m + 2)).val, by omega⟩ : Fin (m + 1 + n + 1)) =
            ⟨(⟨j.val, by omega⟩ : Fin (m + n + 1)).succ.val, by omega⟩ := rfl
        rw [hidx, hcup]
        have hfn : (fun q => tensorVec u v (castPath (Nat.succ_add m n).symm (.cons h q))) =
            tensorVec (fun (r : Path m d b) => u (.cons h r)) v := by
          funext q
          exact tensorVec_cons u v h q
        rw [hfn, ih j (fun (r : Path m d b) => u (.cons h r))]
        simp only [tensorVec]
        have hp' : castPath (Nat.add_right_comm (m + 1) 2 n).symm (.cons h p) =
            castPath (Nat.succ_add (m + 2) n).symm
              (.cons h (castPath (by omega : m + 1 + n + 1 = m + 2 + n) p)) := by
          rw [← castPath_cons _ h _, castPath_trans]
        rw [hp', splitPath_cons]
        dsimp only
        rw [castPath_trans]
        cases hsp : splitPath (m + 2) (castPath (by omega : m + 1 + n + 1 = m + 2 + n) p) with
        | mk s₁ s₂ =>
          by_cases hs : s₁ = b
          · subst hs; simp [cup_succ]
          · simp [hs]

theorem cap_left_tensorVec {m n : Nat} {a b c : Charge}
    (i : Fin (m + 1)) (u : Vec (m + 2) a b) (v : Vec n b c) :
    cap ⟨i.val, by omega⟩ (fun p => tensorVec u v (castPath (Nat.add_right_comm m 2 n).symm p)) =
      tensorVec (cap i u) v := by
  induction m generalizing a with
  | zero =>
    have hi : i = 0 := Fin.fin_one_eq_zero i
    subst hi
    funext p
    rw [show (⟨(0 : Fin 1).val, by omega⟩ : Fin (0 + n + 1)) = 0 from rfl, cap_zero]
    simp only [capHead_apply, tensorVec]
    have hsp : ∀ {d : Charge} (h : Edge a d),
        splitPath (0 + 2) (castPath (Nat.add_right_comm 0 2 n).symm (.cons h (.cons h.symm p))) =
          ⟨a, .cons h (.cons h.symm (.nil a)), castPath (Nat.zero_add n) p⟩ := by
      intro d h
      rw [splitPath_cons2 0 h h.symm p, splitPath_zero]
    have hfn : (fun _c (h : Edge a _c) =>
        let s := splitPath (0 + 2) (castPath (Nat.add_right_comm 0 2 n).symm (.cons h (.cons h.symm p)));
        tensorApply u v s.1 s.2.1 s.2.2) =
        (fun _c h => tensorApply u v a (.cons h (.cons h.symm (.nil a))) (castPath (Nat.zero_add n) p)) := by
      funext d h
      rw [hsp h]
    change capWeight a * neighborSum a (fun _c h =>
        let s := splitPath (0 + 2) (castPath (Nat.add_right_comm 0 2 n).symm (.cons h (.cons h.symm p)));
        tensorApply u v s.1 s.2.1 s.2.2) = _
    rw [hfn]
    simp only [splitPath_zero, tensorApply]
    by_cases hab : a = b
    · subst hab
      simp only [dite_true]
      have hns : neighborSum a (fun _ h => u (.cons h (.cons h.symm (.nil a))) *
          v (castPath (Nat.zero_add n) p)) =
          neighborSum a (fun _ h => u (.cons h (.cons h.symm (.nil a)))) *
            v (castPath (Nat.zero_add n) p) := by
        cases a <;> simp [neighborSum] <;> grind
      rw [hns, cap_zero, capHead_apply]
      grind
    · simp only [hab, dite_false]
      rw [neighborSum_zero]
      grind
  | succ m ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · funext p
      rw [show (⟨(0 : Fin (m + 2)).val, by omega⟩ : Fin (m + 1 + n + 1)) = 0 from rfl, cap_zero]
      simp only [capHead_apply, tensorVec]
      have hfn : (fun _c (h : Edge a _c) =>
          let s := splitPath (m + 3) (castPath (Nat.add_right_comm (m + 1) 2 n).symm (.cons h (.cons h.symm p)));
          tensorApply u v s.1 s.2.1 s.2.2) =
          (fun _c h =>
            let s := splitPath (m + 1) p;
            tensorApply u v s.1 (.cons h (.cons h.symm s.2.1)) s.2.2) := by
        funext d h
        rw [splitPath_cons2 (m + 1) h h.symm p]
      change capWeight a * neighborSum a (fun _c h =>
          let s := splitPath (m + 3) (castPath (Nat.add_right_comm (m + 1) 2 n).symm (.cons h (.cons h.symm p)));
          tensorApply u v s.1 s.2.1 s.2.2) = _
      rw [hfn]
      simp only [tensorApply]
      cases hsp : splitPath (m + 1) p with
      | mk s₁ s₂ =>
        by_cases hs : s₁ = b
        · subst hs
          simp only [dite_true]
          have hns : neighborSum a (fun _ h =>
              u (.cons h (.cons h.symm s₂.1)) * v s₂.2) =
              neighborSum a (fun _ h => u (.cons h (.cons h.symm s₂.1))) * v s₂.2 := by
            cases a <;> simp [neighborSum] <;> grind
          rw [hns, cap_zero, capHead_apply]
          grind
        · simp only [hs, dite_false]
          rw [neighborSum_zero]
          grind
    · funext p
      cases h : castPath (Nat.succ_add m n) p with
      | cons e p' =>
        rename_i d
        have hp : p = castPath (Nat.succ_add m n).symm (.cons e p') := by
          rw [← h, castPath_trans, castPath_same]
        rw [hp]
        have hcap := cap_succ_cast (Nat.succ_add m n).symm ⟨j.val, by omega⟩
          (fun q => tensorVec u v (castPath (Nat.add_right_comm (m + 1) 2 n).symm q)) e p'
        have hidx : (⟨(j.succ : Fin (m + 2)).val, by omega⟩ : Fin (m + 1 + n + 1)) =
            ⟨(⟨j.val, by omega⟩ : Fin (m + n + 1)).succ.val, by omega⟩ := rfl
        rw [hidx, hcap]
        have hfn : (fun (q : Path (m + n + 2) d c) => tensorVec u v
            (castPath (Nat.add_right_comm (m + 1) 2 n).symm
              (castPath (congrArg (· + 2) (Nat.succ_add m n).symm) (.cons e q)))) =
            fun q => tensorVec (fun (r : Path (m + 2) d b) => u (.cons e r)) v
              (castPath (Nat.add_right_comm m 2 n).symm q) := by
          funext q
          have hc : castPath (Nat.add_right_comm (m + 1) 2 n).symm
              (castPath (congrArg (· + 2) (Nat.succ_add m n).symm) (.cons e q)) =
              castPath (Nat.succ_add (m + 2) n).symm
                (.cons e (castPath (Nat.add_right_comm m 2 n).symm q)) := by
            rw [← castPath_cons _ e _, castPath_trans]
            rw [castPath_trans]
          rw [hc, tensorVec_cons]
        rw [hfn, ih j (fun (r : Path (m + 2) d b) => u (.cons e r))]
        simp only [tensorVec]
        rw [splitPath_cons]
        dsimp only
        cases splitPath m p' with
        | mk s₁ s₂ =>
          by_cases hs : s₁ = b
          · subst hs; simp [cap_succ]
          · simp [hs]

private theorem rightShift_castTerm {n₁ n₂ m₁ m₂ : Nat} (hn : n₁ = n₂) (hm : m₁ = m₂)
    (d : Term n₁ m₁) :
    rightShift (castTerm hn hm d) =
      castTerm (congrArg Nat.succ hn) (congrArg Nat.succ hm) (rightShift d) := by
  subst hn hm; rfl

private theorem rightShiftN_cup (k n : Nat) (i : Fin (n + 1)) :
    rightShiftN k (.cup n i) =
      castTerm rfl (Nat.add_right_comm n 2 k).symm (.cup (n + k) ⟨i.val, by omega⟩) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [rightShiftN, ih, rightShift_castTerm]
    rfl

private theorem rightShiftN_cap (k n : Nat) (i : Fin (n + 1)) :
    rightShiftN k (.cap n i) =
      castTerm (Nat.add_right_comm n 2 k).symm rfl (.cap (n + k) ⟨i.val, by omega⟩) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [rightShiftN, ih, rightShift_castTerm]
    rfl

@[simp] private theorem rightShiftN_identity (k n : Nat) :
    rightShiftN k (.identity n) = .identity (n + k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [rightShiftN, ih]; rfl

@[simp] private theorem rightShiftN_zero (k n m : Nat) :
    rightShiftN k (.zero n m) = .zero (n + k) (m + k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [rightShiftN, ih]; rfl

@[simp] private theorem rightShiftN_comp (k : Nat) {n m l : Nat} (d : Term m l) (e : Term n m) :
    rightShiftN k (.comp d e) = .comp (rightShiftN k d) (rightShiftN k e) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [rightShiftN, rightShift, ih]

@[simp] private theorem rightShiftN_add (k : Nat) {n m : Nat} (d e : Term n m) :
    rightShiftN k (.add d e) = .add (rightShiftN k d) (rightShiftN k e) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [rightShiftN, rightShift, ih]

@[simp] private theorem rightShiftN_scale (k : Nat) (z : Scalar) {n m : Nat} (d : Term n m) :
    rightShiftN k (.scale z d) = .scale z (rightShiftN k d) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [rightShiftN, rightShift, ih]

theorem eval_rightShiftN_tensorVec {m₁ m₂ : Nat} (d : Term m₁ m₂) :
    ∀ {n : Nat} {a b c : Charge} (u : Vec m₁ a b) (v : Vec n b c),
      eval (rightShiftN n d) (tensorVec u v) = tensorVec (eval d u) v := by
  induction d with
  | identity m =>
    intro n a b c u v
    rw [rightShiftN_identity]; rfl
  | cup m i =>
    intro n a b c u v
    rw [rightShiftN_cup, eval_castTerm]
    funext p
    simp only [eval, cup_left_tensorVec, castPath_same, castPath_trans]
  | cap m i =>
    intro n a b c u v
    rw [rightShiftN_cap, eval_castTerm]
    funext p
    simp only [eval, castPath_same]
    exact congrFun (cap_left_tensorVec i u v) p
  | comp d₁ d₂ ih₁ ih₂ =>
    intro n a b c u v
    simp only [rightShiftN_comp, eval]
    rw [ih₂ u v, ih₁ (eval d₂ u) v]
  | zero m₁ m₂ =>
    intro n a b c u v
    rw [rightShiftN_zero]
    funext p
    simp only [eval, zeroVec, tensorVec, tensorApply]
    split <;> grind
  | add d₁ d₂ ih₁ ih₂ =>
    intro n a b c u v
    simp only [rightShiftN_add, eval, ih₁, ih₂, tensorVec_add_left]
  | scale z d₁ ih =>
    intro n a b c u v
    simp only [rightShiftN_scale, eval, ih, tensorVec_scale_left]

theorem eval_shiftN_tensorVec :
    ∀ {m : Nat} {n₁ n₂ : Nat} (e : Term n₁ n₂) {a b c : Charge}
      (u : Vec m a b) (v : Vec n₁ b c),
      eval (shiftN m e) (tensorVec u v) = tensorVec u (eval e v)
  | 0, n₁, n₂, e, a, b, c, u, v => by
    unfold shiftN
    rw [eval_castTerm]
    funext p
    simp only [tensorVec, splitPath_zero, tensorApply]
    by_cases hab : a = b
    · subst hab
      have hfn : (fun q =>
          let s := splitPath 0 (castPath (Nat.zero_add n₁).symm q);
          tensorApply u v s.1 s.2.1 s.2.2) =
          scaleVec (u (.nil a)) v := by
        funext q
        simp [tensorApply, scaleVec]
      change eval e (fun q =>
          let s := splitPath 0 (castPath (Nat.zero_add n₁).symm q);
          tensorApply u v s.1 s.2.1 s.2.2)
          (castPath (Nat.zero_add n₂) p) = _
      rw [hfn, eval_scaleVec]
      simp [scaleVec]
    · have hfn : (fun q =>
          let s := splitPath 0 (castPath (Nat.zero_add n₁).symm q);
          tensorApply u v s.1 s.2.1 s.2.2) =
          zeroVec := by
        funext q
        simp [tensorApply, hab, zeroVec]
      change eval e (fun q =>
          let s := splitPath 0 (castPath (Nat.zero_add n₁).symm q);
          tensorApply u v s.1 s.2.1 s.2.2)
          (castPath (Nat.zero_add n₂) p) = _
      rw [hfn, eval_zeroVec]
      simp [hab, zeroVec]
  | m + 1, n₁, n₂, e, a, b, c, u, v => by
    unfold shiftN
    rw [eval_castTerm]
    funext p
    cases hp : castPath (Nat.succ_add m n₂) p with
    | cons h q =>
      rename_i d
      have hp' : p = castPath (Nat.succ_add m n₂).symm (.cons h q) := by
        rw [← hp, castPath_trans, castPath_same]
      rw [shift_eval_cons]
      have hfn : (fun r => tensorVec u v (castPath (Nat.succ_add m n₁).symm (.cons h r))) =
          tensorVec (fun (s : Path m d b) => u (.cons h s)) v := by
        funext r
        exact tensorVec_cons u v h r
      rw [hfn, eval_shiftN_tensorVec e (fun (s : Path m d b) => u (.cons h s)) v, hp', tensorVec_cons]

theorem eval_horizTerm_tensorVec {m₁ m₂ n₁ n₂ : Nat}
    (d : Term m₁ m₂) (e : Term n₁ n₂) {a b c : Charge}
    (u : Vec m₁ a b) (v : Vec n₁ b c) :
    eval (horizTerm d e) (tensorVec u v) = tensorVec (eval d u) (eval e v) := by
  simp only [horizTerm, eval, eval_rightShiftN_tensorVec, eval_shiftN_tensorVec]

/-- Interchange law on the path representation: left-then-right equals right-then-left. -/
theorem eval_horizTerm_interchange {m₁ m₂ n₁ n₂ : Nat}
    (d : Term m₁ m₂) (e : Term n₁ n₂) {a b c : Charge}
    (u : Vec m₁ a b) (v : Vec n₁ b c) :
    eval (.comp (rightShiftN n₂ d) (shiftN m₁ e)) (tensorVec u v) =
      eval (horizTerm d e) (tensorVec u v) := by
  simp only [eval, eval_shiftN_tensorVec, eval_rightShiftN_tensorVec, eval_horizTerm_tensorVec]

/-! ## 4. Compatibility with raw non-crossing partner-list concatenation -/

def concatPairing (p q : Pairing) : Pairing :=
  p ++ q.map (· + p.length)

@[simp] theorem concatPairing_length (p q : Pairing) :
    (concatPairing p q).length = p.length + q.length := by
  simp [concatPairing]

theorem partner_concatPairing_left (p q : Pairing) {i : Nat} (hi : i < p.length) :
    partner (concatPairing p q) i = partner p i := by
  simp only [partner, concatPairing, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem partner_concatPairing_right (p q : Pairing) {j : Nat} (hj : j < q.length) :
    partner (concatPairing p q) (p.length + j) = p.length + partner q j := by
  have hge : ¬ (p.length + j < p.length) := by omega
  simp only [partner, concatPairing, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
  simp only [List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some]
  omega

theorem concatPairing_isPairing (p q : Pairing)
    (hp : isPairing p = true) (hq : isPairing q = true) :
    isPairing (concatPairing p q) = true := by
  have hlen := concatPairing_length p q
  rw [isPairing_true_iff]
  intro i hi
  rw [hlen] at hi
  by_cases hil : i < p.length
  · have hp_i := (isPairing_true_iff p).mp hp i hil
    rw [partner_concatPairing_left p q hil]
    rw [partner_concatPairing_left p q hp_i.1]
    exact ⟨by omega, hp_i.2.1, hp_i.2.2⟩
  · have hj : i - p.length < q.length := by omega
    have hq_j := (isPairing_true_iff q).mp hq (i - p.length) hj
    have heq : p.length + (i - p.length) = i := by omega
    have h1 : partner (concatPairing p q) i = p.length + partner q (i - p.length) := by
      have h := partner_concatPairing_right p q hj
      rwa [heq] at h
    rw [h1, partner_concatPairing_right p q hq_j.1, hq_j.2.2]
    exact ⟨by omega, by omega, heq⟩

theorem concatPairing_nonCrossing (p q : Pairing)
    (hp : isPairing p = true) (_hq : isPairing q = true)
    (hncp : nonCrossing p = true) (hncq : nonCrossing q = true) :
    nonCrossing (concatPairing p q) = true := by
  rw [nonCrossing_true_iff]
  intro i hi j hj ⟨hij, hjp, hpp⟩
  rw [concatPairing_length] at hi hj
  by_cases hil : i < p.length
  · have hpi := partner_lt p hp i hil
    rw [partner_concatPairing_left p q hil] at hjp hpp
    have hjl : j < p.length := by omega
    rw [partner_concatPairing_left p q hjl] at hpp
    exact not_cross p hncp hil hjl hij hjp hpp
  · have hjl : ¬ j < p.length := by omega
    have hi' : i - p.length < q.length := by omega
    have hj' : j - p.length < q.length := by omega
    have heqi : p.length + (i - p.length) = i := by omega
    have heqj : p.length + (j - p.length) = j := by omega
    have h1 : partner (concatPairing p q) i = p.length + partner q (i - p.length) := by
      have h := partner_concatPairing_right p q hi'
      rwa [heqi] at h
    have h2 : partner (concatPairing p q) j = p.length + partner q (j - p.length) := by
      have h := partner_concatPairing_right p q hj'
      rwa [heqj] at h
    rw [h1] at hjp hpp
    rw [h2] at hpp
    exact not_cross q hncq hi' hj' (by omega) (by omega) (by omega)

/-! ## 5. Stability of the Jones–Wenzl `f₃` kernel ideal under horizontal gluing -/

private theorem castTerm_Related {n₁ n₂ m₁ m₂ : Nat} (hn : n₁ = n₂) (hm : m₁ = m₂)
    {d e : Term n₁ m₁} (h : Related d e) :
    Related (castTerm hn hm d) (castTerm hn hm e) := by
  subst hn hm; exact h

private theorem castTerm_EqMod {n₁ n₂ m₁ m₂ : Nat} (hn : n₁ = n₂) (hm : m₁ = m₂)
    {d e : Term n₁ m₁} (h : EqMod d e) :
    EqMod (castTerm hn hm d) (castTerm hn hm e) := by
  subst hn hm; exact h

theorem shiftN_Related (k : Nat) {n m : Nat} {d e : Term n m} (h : Related d e) :
    Related (shiftN k d) (shiftN k e) := by
  induction k with
  | zero => exact castTerm_Related _ _ h
  | succ k ih => exact castTerm_Related _ _ (shift_related ih)

theorem shiftN_EqMod (k : Nat) {n m : Nat} {d e : Term n m} (h : EqMod d e) :
    EqMod (shiftN k d) (shiftN k e) := by
  induction k with
  | zero => exact castTerm_EqMod _ _ h
  | succ k ih => exact castTerm_EqMod _ _ (shift_EqMod ih)

theorem rightShiftN_Related (k : Nat) {n m : Nat} {d e : Term n m} (h : Related d e) :
    Related (rightShiftN k d) (rightShiftN k e) := by
  induction k with
  | zero => exact h
  | succ k ih => exact rightShift_related ih

theorem rightShiftN_EqMod (k : Nat) {n m : Nat} {d e : Term n m} (h : EqMod d e) :
    EqMod (rightShiftN k d) (rightShiftN k e) := by
  induction k with
  | zero => exact h
  | succ k ih => exact rightShift_EqMod ih

theorem horizTerm_Related {m₁ m₂ n₁ n₂ : Nat} {d₁ d₂ : Term m₁ m₂} {e₁ e₂ : Term n₁ n₂}
    (hd : Related d₁ d₂) (he : Related e₁ e₂) :
    Related (horizTerm d₁ e₁) (horizTerm d₂ e₂) :=
  Related.comp_congr (shiftN_Related m₂ he) (rightShiftN_Related n₁ hd)

theorem horizTerm_EqMod {m₁ m₂ n₁ n₂ : Nat} {d₁ d₂ : Term m₁ m₂} {e₁ e₂ : Term n₁ n₂}
    (hd : EqMod d₁ d₂) (he : EqMod e₁ e₂) :
    EqMod (horizTerm d₁ e₁) (horizTerm d₂ e₂) :=
  EqMod.comp_congr (shiftN_EqMod m₂ he) (rightShiftN_EqMod n₁ hd)

private theorem castTerm_zero {n₁ n₂ m₁ m₂ : Nat} (hn : n₁ = n₂) (hm : m₁ = m₂) :
    castTerm hn hm (.zero n₁ m₁) = .zero n₂ m₂ := by
  subst hn hm; rfl

private theorem shiftN_zero_term (k n m : Nat) :
    EqMod (shiftN k (.zero n m)) (.zero (k + n) (k + m)) := by
  induction k with
  | zero =>
    rw [shiftN, castTerm_zero]
    exact EqMod.refl _
  | succ k ih =>
    have heq : EqMod (shift (shiftN k (.zero n m))) (.zero (k + n + 1) (k + m + 1)) :=
      shift_EqMod ih
    have hc := castTerm_EqMod (Nat.succ_add k n).symm (Nat.succ_add k m).symm heq
    rw [castTerm_zero] at hc
    exact hc

theorem horizTerm_InIdeal_left {m₁ m₂ n₁ n₂ : Nat} {d : Term m₁ m₂} (e : Term n₁ n₂)
    (hd : InIdeal d) : InIdeal (horizTerm d e) := by
  have hr : InIdeal (rightShiftN n₁ d) := by
    have h := rightShiftN_EqMod n₁ hd
    rw [rightShiftN_zero] at h
    exact h
  exact ideal_comp_left hr (shiftN m₂ e)

theorem horizTerm_InIdeal_right {m₁ m₂ n₁ n₂ : Nat} (d : Term m₁ m₂) {e : Term n₁ n₂}
    (he : InIdeal e) : InIdeal (horizTerm d e) := by
  have hs : InIdeal (shiftN m₂ e) :=
    EqMod.trans (shiftN_EqMod m₂ he) (shiftN_zero_term m₂ n₁ n₂)
  exact ideal_comp_right hs (rightShiftN n₁ d)

/-- Horizontal tensor product lifted to the planar diagram quotient. -/
def horizDiagram {m₁ m₂ n₁ n₂ : Nat} (d : Diagram m₁ m₂) (e : Diagram n₁ n₂) :
    Diagram (m₁ + n₁) (m₂ + n₂) :=
  Quotient.liftOn₂ d e (fun a b => ofTerm (horizTerm a b))
    (fun _ _ _ _ hd he => Quotient.sound (horizTerm_Related hd he))

theorem horizDiagram_ofTerm {m₁ m₂ n₁ n₂ : Nat} (d : Term m₁ m₂) (e : Term n₁ n₂) :
    horizDiagram (ofTerm d) (ofTerm e) = ofTerm (horizTerm d e) := rfl

theorem diagramInIdeal_horizDiagram_left {m₁ m₂ n₁ n₂ : Nat}
    (d : Diagram m₁ m₂) (e : Diagram n₁ n₂) (hd : DiagramInIdeal d) :
    DiagramInIdeal (horizDiagram d e) := by
  refine Quotient.inductionOn₂ d e (fun d e hd => ?_) hd
  exact horizTerm_InIdeal_left e hd

theorem diagramInIdeal_horizDiagram_right {m₁ m₂ n₁ n₂ : Nat}
    (d : Diagram m₁ m₂) (e : Diagram n₁ n₂) (he : DiagramInIdeal e) :
    DiagramInIdeal (horizDiagram d e) := by
  refine Quotient.inductionOn₂ d e (fun d e he => ?_) he
  exact horizTerm_InIdeal_right d he

/-- Concrete ground witness for horizontal diagram gluing. -/
theorem pairing_horizontal_gluing_witness :
    horizDiagram (ofTerm (Term.zero 0 0)) (ofTerm (Term.zero 0 0)) =
      ofTerm (horizTerm (Term.zero 0 0) (Term.zero 0 0)) :=
  horizDiagram_ofTerm (Term.zero 0 0) (Term.zero 0 0)

end ObeliskV6.Bridges.PairingHorizontalGluing
