import ObeliskV6.Bridges.BoundaryTwoCategory
import ObeliskV6.Cited.Comparison

/-!
# Join: `H⁴(Q₈ × ℤ/2; ℚ/ℤ)` from a small free resolution, so `ω, xa3/2, ya3/2` span it

Lean core only. Joins `Bridges.QuaternionFourClass` (the classes `ω = om/2`, `xa3/2`, `ya3/2` of
`G = Q₈ × ℤ/2`) to `Cited.Comparison` (Brown: group cohomology does not depend on the free
resolution). It proves `Cited.PointedMorita.SpannedBy3` for `G` from that comparison theorem, so the
theorems that took Künneth as a hypothesis (`QuaternionFourClass.only_blind`,
`QuaternionDomainWall.forced_twist`, `forced_zero`, `BoundaryTwoCategory.boundary_two_category`)
hold with the comparison theorem in its place.

**The stated choice** of this join: the free resolution `P = (periodic resolution of Q₈) ⊗
(resolution of ℤ/2)`, ranks `1, 3, 5, 6, 7, 9` over `ℤG` in degrees `0` to `5`. `Q₈ = ⟨i, j⟩`:
`d₁ = (i − 1, j − 1)`, `d₂` the Fox derivatives of `iji⁻¹j` and `jij⁻¹i`, `d₃ = (j − 1, i − 1)ᵀ`,
`d₄ = N` (the norm of `Q₈`), then periodic; `ℤ/2 = ⟨t⟩`: `t − 1, t + 1` alternating; the total
differential `d(a ⊗ b) = da ⊗ b + (−1)^{deg a} a ⊗ db`. Tables computed by
`research/abelian-blind-twist/comparison/certificate.py`.

**The certificates**, each a kernel computation on normal forms of chains (`normP`, sorted with
like terms merged; `evalP_normP`: it keeps every functional's value):
* `d ∘ d = 0` through `P₅` and `ε ∘ d₁ = 0` (`dd_zero`, `aug_zero`);
* a `ℤ`-linear contracting homotopy `σ` through `P₃`, given on the `ℤ`-basis `g · e_j`
  (`contract_zero`, `contract_succ`): `dσ + σ₋₁ε = id` on `P₀`, `dσ + σd = id` on `P₁, P₂, P₃`.

**The chain map** `φ : P → B` to the bar resolution is built with the bar contraction
`s(g[g₁| … ]) = [g|g₁| … ]`: `φ(e_0) = [ ]`, `φ(e_j) = s(φ(d e_j))` (`Φ`). It is a chain map in every
degree (`phi_chain`), by `ds + sd = id − ε` (`dB_sB`) and `d ∘ d = 0` in `P`, with no table.

**The count.** On `P`, `δ : C⁴ → C⁵` reads `α ↦ (0, −2α₁, −2α₂, 2α₁, 2α₂, −2α₅, 8α₅, 0, 0)` and
`δ : C³ → C⁴` reads `η ↦ (2η₀, 0, 0, 2η₁ + 2η₃, 2η₂ + 2η₄, 0, 8η₅)`: `H⁴(P; ℚ/ℤ) = (ℤ/2)³` on
the coordinates `1, 2, 5`. The pullbacks of `xa3/2`, `ya3/2`, `ω` are `½e₁`, `½e₂`, `½e₅`
(`pullbacks`). So for a `ℚ/ℤ` 4-cocycle `f`, `φ*f − (a ω + b xa3/2 + c ya3/2)` is a coboundary of
`P` for the parities `a, b, c` of `−2(φ*f)₅, −2(φ*f)₁, −2(φ*f)₂`, and by the comparison theorem
`f − (a ω + b xa3/2 + c ya3/2)` is a coboundary (`spanned_by_three`).
-/
namespace ObeliskV6.Bridges.QuaternionResolution

open ObeliskV6.Cited.PointedMorita
open ObeliskV6.Cited.Comparison
open ObeliskV6.Bridges.QuaternionFourClass (G gmul gmul_assoc pq aa aa_le pq_hom aa_hom om xa3 ya3
  half4 om_cocycle univ Mi Mj)

/-! ## Linear algebra of chains -/

section Generic

variable {n : Nat}

theorem evalP_nil (F : Fin n → Nat → Rat) : evalP F [] = 0 := by simp [evalP]

theorem evalP_cons (F : Fin n → Nat → Rat) (t : Int × Fin n × Nat) (x : PChain n) :
    evalP F (t :: x) = t.1 * F t.2.1 t.2.2 + evalP F x := by simp [evalP]

theorem evalP_append (F : Fin n → Nat → Rat) (x y : PChain n) :
    evalP F (x ++ y) = evalP F x + evalP F y := by simp [evalP, List.map_append, List.sum_append]

theorem evalB_nil (F : Fin n → List (Fin n) → Rat) : evalB F [] = 0 := by simp [evalB]

theorem evalB_cons (F : Fin n → List (Fin n) → Rat) (t : Int × Fin n × List (Fin n))
    (x : BChain n) : evalB F (t :: x) = t.1 * F t.2.1 t.2.2 + evalB F x := by simp [evalB]

theorem evalB_append (F : Fin n → List (Fin n) → Rat) (x y : BChain n) :
    evalB F (x ++ y) = evalB F x + evalB F y := by simp [evalB, List.map_append, List.sum_append]

theorem evalP_congr (F F' : Fin n → Nat → Rat) (x : PChain n)
    (h : ∀ t ∈ x, F t.2.1 t.2.2 = F' t.2.1 t.2.2) : evalP F x = evalP F' x := by
  induction x with
  | nil => rfl
  | cons t x ih =>
    rw [evalP_cons, evalP_cons, h t (List.mem_cons_self ..),
      ih fun s hs => h s (List.mem_cons_of_mem _ hs)]

theorem evalP_const (c : Rat) (x : PChain n) :
    evalP (fun _ _ => c) x = c * evalP (fun _ _ => 1) x := by
  induction x with
  | nil => simp [evalP_nil]
  | cons t x ih => rw [evalP_cons, evalP_cons, ih]; grind

theorem evalB_zero (x : BChain n) : evalB (fun _ _ => 0) x = 0 := by
  induction x with
  | nil => exact evalB_nil _
  | cons t x ih => rw [evalB_cons, ih]; grind

theorem evalP_actP (mul : Fin n → Fin n → Fin n) (F : Fin n → Nat → Rat) (c : Int) (g : Fin n)
    (y : PChain n) :
    evalP F (actP mul c g y) = c * evalP (fun g' i => F (mul g g') i) y := by
  induction y with
  | nil => simp [actP, evalP_nil]
  | cons s y ih =>
    simp only [actP, List.map_cons] at ih ⊢
    rw [evalP_cons, evalP_cons, ih]; push_cast; grind

theorem evalP_dP (mul : Fin n → Fin n → Fin n) (D : Nat → Nat → PChain n) (k : Nat)
    (F : Fin n → Nat → Rat) (x : PChain n) :
    evalP F (dP mul D k x) =
      evalP (fun g i => evalP (fun g' i' => F (mul g g') i') (D k i)) x := by
  induction x with
  | nil => simp [dP, evalP_nil]
  | cons t x ih =>
    simp only [dP, List.flatMap_cons] at ih ⊢
    rw [evalP_append, evalP_actP, ih, evalP_cons]

theorem evalP_scale (F : Fin n → Nat → Rat) (c : Int) (y : PChain n) :
    evalP F (y.map fun s => (c * s.1, s.2)) = c * evalP F y := by
  induction y with
  | nil => simp [evalP_nil]
  | cons s y ih => rw [List.map_cons, evalP_cons, evalP_cons, ih]; push_cast; grind

theorem evalP_sigP (S : Nat → Fin n → Nat → PChain n) (k : Nat) (F : Fin n → Nat → Rat)
    (x : PChain n) : evalP F (sigP S k x) = evalP (fun g j => evalP F (S k g j)) x := by
  induction x with
  | nil => simp [sigP, evalP_nil]
  | cons t x ih =>
    simp only [sigP, List.flatMap_cons] at ih ⊢
    rw [evalP_append, evalP_scale, ih, evalP_cons]

theorem evalB_actB (mul : Fin n → Fin n → Fin n) (F : Fin n → List (Fin n) → Rat) (c : Int)
    (g : Fin n) (y : BChain n) :
    evalB F (actB mul c g y) = c * evalB (fun g' u => F (mul g g') u) y := by
  induction y with
  | nil => simp [actB, evalB_nil]
  | cons s y ih =>
    simp only [actB, List.map_cons] at ih ⊢
    rw [evalB_cons, evalB_cons, ih]; push_cast; grind

theorem evalB_phiP (mul : Fin n → Fin n → Fin n) (Φk : Nat → BChain n)
    (F : Fin n → List (Fin n) → Rat) (x : PChain n) :
    evalB F (phiP mul Φk x) = evalP (fun g i => evalB (fun g' u => F (mul g g') u) (Φk i)) x := by
  induction x with
  | nil => simp [phiP, evalB_nil, evalP_nil]
  | cons t x ih =>
    simp only [phiP, List.flatMap_cons] at ih ⊢
    rw [evalB_append, evalB_actB, ih, evalP_cons]

/-- The bar contraction `g[g₁| … |gₖ] ↦ [g|g₁| … |gₖ]`. -/
def sB (e : Fin n) (x : BChain n) : BChain n := x.map fun t => (t.1, e, t.2.1 :: t.2.2)

theorem evalB_sB (e : Fin n) (F : Fin n → List (Fin n) → Rat) (x : BChain n) :
    evalB F (sB e x) = evalB (fun g u => F e (g :: u)) x := by
  induction x with
  | nil => simp [sB, evalB_nil]
  | cons t x ih => simp only [sB, List.map_cons] at ih ⊢; rw [evalB_cons, evalB_cons, ih]

/-- `Σ c · w(u)` over the terms `(c, u)` of a list of faces. -/
def tailSum (w : List (Fin n) → Rat) (L : List (Int × List (Fin n))) : Rat :=
  (L.map fun s => (s.1 : Rat) * w s.2).sum

theorem evalB_faces (F : Fin n → List (Fin n) → Rat) (c : Int) (h : Fin n)
    (L : List (Int × List (Fin n))) :
    evalB F (L.map fun s => (c * s.1, h, s.2)) = c * tailSum (F h) L := by
  induction L with
  | nil => simp [evalB_nil, tailSum]
  | cons s L ih =>
    simp only [List.map_cons, tailSum, List.sum_cons] at ih ⊢
    rw [evalB_cons, ih]; push_cast; grind

theorem tailSum_neg (w : List (Fin n) → Rat) (a : Fin n) (L : List (Int × List (Fin n))) :
    tailSum w (L.map fun s => (-s.1, a :: s.2)) = - tailSum (fun u => w (a :: u)) L := by
  induction L with
  | nil => simp [tailSum]
  | cons s L ih =>
    simp only [List.map_cons, tailSum, List.sum_cons] at ih ⊢
    rw [ih]; push_cast; grind

theorem sB_faces (e : Fin n) (c : Int) (g : Fin n) (L : List (Int × List (Fin n))) :
    sB e (L.map fun s => (c * s.1, g, s.2)) =
      (L.map fun s => (-s.1, g :: s.2)).map fun s => (-c * s.1, e, s.2) := by
  induction L with
  | nil => rfl
  | cons s L ih =>
    simp only [sB, List.map_cons, List.cons.injEq] at ih ⊢
    exact ⟨by simp [Int.neg_mul_neg], ih⟩

/-- A functional that sees only the empty symbol `[ ]`. -/
def atEmpty (v : Rat) : List (Fin n) → Rat
  | [] => v
  | _ :: _ => 0

theorem dB_append (mul : Fin n → Fin n → Fin n) (x y : BChain n) :
    dB mul (x ++ y) = dB mul x ++ dB mul y := by simp [dB, List.flatMap_append]

theorem sB_append (e : Fin n) (x y : BChain n) : sB e (x ++ y) = sB e x ++ sB e y := by
  simp [sB]

/-- `ds + sd = id − ε` on one term. -/
theorem dB_sB_one (mul : Fin n → Fin n → Fin n) (e : Fin n) (he : ∀ a, mul e a = a)
    (F : Fin n → List (Fin n) → Rat) (c : Int) (g : Fin n) (u : List (Fin n)) :
    evalB F (dB mul (sB e [(c, g, u)])) + evalB F (sB e (dB mul [(c, g, u)])) =
      c * F g u - c * atEmpty (F e []) u := by
  cases u with
  | nil =>
    simp only [sB, dB, List.flatMap_cons, List.flatMap_nil, List.append_nil, bdTail, List.map_cons,
      List.map_nil, evalB_cons, evalB_nil, he, atEmpty]
    push_cast; grind
  | cons a rest =>
    have hd : dB mul (sB e [(c, g, a :: rest)]) =
        (c, mul e g, a :: rest) :: ((-1, mul g a :: rest) ::
          (bdTail mul (a :: rest)).map fun s => (-s.1, g :: s.2)).map
            fun s => (c * s.1, e, s.2) := by simp [sB, dB, bdTail]
    have hd2 : dB mul [(c, g, a :: rest)] =
        (c, mul g a, rest) :: (bdTail mul (a :: rest)).map fun s => (c * s.1, g, s.2) := by
      simp [dB]
    rw [hd, hd2, he, List.map_cons, evalB_cons, evalB_cons, evalB_faces,
      show sB e ((c, mul g a, rest) :: (bdTail mul (a :: rest)).map fun s => (c * s.1, g, s.2)) =
        (c, e, mul g a :: rest) :: sB e ((bdTail mul (a :: rest)).map fun s => (c * s.1, g, s.2))
        from rfl, sB_faces, evalB_cons, evalB_faces, tailSum_neg]
    simp only [atEmpty]
    push_cast; grind

/-- **`ds + sd = id − ε`** on the bar resolution, `e` the unit. -/
theorem dB_sB (mul : Fin n → Fin n → Fin n) (e : Fin n) (he : ∀ a, mul e a = a)
    (F : Fin n → List (Fin n) → Rat) (x : BChain n) :
    evalB F (dB mul (sB e x)) + evalB F (sB e (dB mul x)) =
      evalB F x - evalB (fun _ u => atEmpty (F e []) u) x := by
  induction x with
  | nil =>
    rw [show dB mul (sB e []) = [] from rfl, show sB e (dB mul []) = [] from rfl, evalB_nil, evalB_nil]
    grind
  | cons t x ih =>
    obtain ⟨c, g, u⟩ := t
    have h1 := dB_sB_one mul e he F c g u
    rw [show (c, g, u) :: x = [(c, g, u)] ++ x from rfl, sB_append, dB_append, dB_append,
      sB_append, evalB_append, evalB_append, evalB_append, evalB_append]
    simp only [evalB_cons, evalB_nil] 
    grind

/-- `d` on `g · y` is `g · d y` (associativity). -/
theorem evalB_dB_actB (mul : Fin n → Fin n → Fin n)
    (hassoc : ∀ a b c, mul (mul a b) c = mul a (mul b c))
    (F : Fin n → List (Fin n) → Rat) (c : Int) (g : Fin n) (y : BChain n) :
    evalB F (dB mul (actB mul c g y)) = c * evalB (fun g' u => F (mul g g') u) (dB mul y) := by
  induction y with
  | nil => simp [actB, dB, evalB_nil]
  | cons s y ih =>
    obtain ⟨c', g', u⟩ := s
    have hsplit : ∀ (t : Int × Fin n × List (Fin n)) (z : BChain n),
        dB mul (t :: z) = dB mul [t] ++ dB mul z := fun t z => by simp [dB, List.flatMap_cons]
    have ha : actB mul c g ((c', g', u) :: y) = (c * c', mul g g', u) :: actB mul c g y := rfl
    rw [ha, hsplit, hsplit (c', g', u), evalB_append, evalB_append, ih]
    cases u with
    | nil =>
      rw [show dB mul [(c * c', mul g g', [])] = [] from rfl,
        show dB mul [(c', g', [])] = [] from rfl, evalB_nil, evalB_nil]; grind
    | cons a rest =>
      simp only [dB, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [evalB_cons, evalB_cons, evalB_faces, evalB_faces, hassoc]
      simp only [tailSum]
      push_cast; grind

theorem evalB_dB_phiP (mul : Fin n → Fin n → Fin n)
    (hassoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)) (Φk : Nat → BChain n)
    (F : Fin n → List (Fin n) → Rat) (x : PChain n) :
    evalB F (dB mul (phiP mul Φk x)) =
      evalP (fun g i => evalB (fun g' u => F (mul g g') u) (dB mul (Φk i))) x := by
  induction x with
  | nil => simp [phiP, dB, evalB_nil, evalP_nil]
  | cons t x ih =>
    have hsplit : ∀ y z : BChain n, dB mul (y ++ z) = dB mul y ++ dB mul z :=
      fun y z => by simp [dB, List.flatMap_append]
    simp only [phiP, List.flatMap_cons] at ih ⊢
    rw [hsplit, evalB_append, evalB_dB_actB mul hassoc, ih, evalP_cons]

/-- The chain map built with the bar contraction: `φ(e_0) = [ ]`, `φ(e_j) = s(φ(d e_j))`. -/
def phiOf (mul : Fin n → Fin n → Fin n) (e : Fin n) (D : Nat → Nat → PChain n) :
    Nat → Nat → BChain n
  | 0, _ => [(1, e, [])]
  | k + 1, j => sB e (phiP mul (fun i => phiOf mul e D k i) (D k j))

theorem phiOf_length (mul : Fin n → Fin n → Fin n) (e : Fin n) (D : Nat → Nat → PChain n) :
    ∀ k j, ∀ t ∈ phiOf mul e D k j, t.2.2.length = k := by
  intro k
  induction k with
  | zero => intro j t ht; simp [phiOf] at ht; subst ht; rfl
  | succ k ih =>
    intro j t ht
    simp only [phiOf, sB, phiP, actB, List.mem_map, List.mem_flatMap] at ht
    obtain ⟨s, ⟨p, -, q, hq, rfl⟩, rfl⟩ := ht
    simp [ih p.2.2 q hq]

/-- **`φ` is a chain map in every degree**: `∂φ(e_j) = φ(d e_j)`. -/
theorem phi_chain (mul : Fin n → Fin n → Fin n) (e : Fin n)
    (hassoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)) (he : ∀ a, mul e a = a)
    (r : Nat → Nat) (D : Nat → Nat → PChain n)
    (hidx : ∀ k j, j < r (k + 1) → ∀ t ∈ D k j, t.2.2 < r k)
    (haug : ∀ j, j < r 1 → evalP (fun _ _ => 1) (D 0 j) = 0)
    (hdd : ∀ k j, j < r (k + 2) → EqP (dP mul D k (D (k + 1) j)) []) :
    ∀ k j, j < r (k + 1) →
      EqB (dB mul (phiOf mul e D (k + 1) j)) (phiP mul (phiOf mul e D k) (D k j)) := by
  intro k
  induction k with
  | zero =>
    intro j hj F
    have h := dB_sB mul e he F (phiP mul (phiOf mul e D 0) (D 0 j))
    have h1 : evalB F (sB e (dB mul (phiP mul (phiOf mul e D 0) (D 0 j)))) = 0 := by
      rw [evalB_sB, evalB_dB_phiP mul hassoc]
      simp [phiOf, dB, evalB_nil]
      exact (evalP_const 0 _).trans (by grind)
    have h2 : evalB (fun _ u => atEmpty (F e []) u) (phiP mul (phiOf mul e D 0) (D 0 j)) = 0 := by
      rw [evalB_phiP]
      simp only [phiOf, evalB_cons, evalB_nil, atEmpty]
      rw [show (fun (_ : Fin n) (_ : Nat) => ((1 : Int) : Rat) * F e [] + 0) =
        fun _ _ => F e [] by funext _ _; push_cast; grind]
      rw [evalP_const, haug j hj]; grind
    rw [show phiOf mul e D (0 + 1) j = sB e (phiP mul (phiOf mul e D 0) (D 0 j)) from rfl]
    grind
  | succ k ih =>
    intro j hj F
    have h := dB_sB mul e he F (phiP mul (phiOf mul e D (k + 1)) (D (k + 1) j))
    have h1 : evalB F (sB e (dB mul (phiP mul (phiOf mul e D (k + 1)) (D (k + 1) j)))) = 0 := by
      rw [evalB_sB, evalB_dB_phiP mul hassoc]
      rw [evalP_congr _ (fun g i => evalP (fun g' i' =>
          evalB (fun g'' u => F e (mul (mul g g') g'' :: u)) (phiOf mul e D k i')) (D k i))]
      · exact (evalP_dP mul D k
          (fun h i' => evalB (fun g'' u => F e (mul h g'' :: u)) (phiOf mul e D k i'))
          (D (k + 1) j)).symm.trans (hdd k j hj _)
      · intro t ht
        rw [ih t.2.2 (hidx (k + 1) j hj t ht), evalB_phiP]
        apply evalP_congr
        intro s _
        congr 1
        funext g'' u
        rw [hassoc]
    have h2 : evalB (fun _ u => atEmpty (F e []) u)
        (phiP mul (phiOf mul e D (k + 1)) (D (k + 1) j)) = 0 := by
      rw [evalB_phiP]
      rw [evalP_congr _ (fun _ _ => 0)]
      · rw [evalP_const]; grind
      · intro t _
        simp only [phiOf]
        rw [evalB_sB]
        simp only [atEmpty]
        exact evalB_zero _
    rw [show phiOf mul e D (k + 1 + 1) j =
      sB e (phiP mul (phiOf mul e D (k + 1)) (D (k + 1) j)) from rfl]
    grind

/-- On a chain of `5`-symbols, the evaluation of `∂` is the cocycle condition. -/
theorem ev4_dB_int (mul : Fin n → Fin n → Fin n) (f : Fin n → Fin n → Fin n → Fin n → Rat)
    (hf : CocycleQZ mul f) (x : BChain n) (hx : ∀ t ∈ x, t.2.2.length = 5) :
    ∃ m : Int, ev4 f (dB mul x) = m := by
  induction x with
  | nil => exact ⟨0, by simp [ev4, dB, evalB_nil]⟩
  | cons t x ih =>
    obtain ⟨M, hM⟩ := ih fun s hs => hx s (List.mem_cons_of_mem _ hs)
    have ht := hx t (List.mem_cons_self ..)
    obtain ⟨c, g, u⟩ := t
    match u, ht with
    | [a, b, c', d, e'], _ =>
      obtain ⟨z, hz⟩ := hf a b c' d e'
      refine ⟨c * z + M, ?_⟩
      have hsplit : dB mul ((c, g, [a, b, c', d, e']) :: x) =
          dB mul [(c, g, [a, b, c', d, e'])] ++ dB mul x := by simp [dB, List.flatMap_cons]
      simp only [ev4] at hM ⊢
      rw [hsplit, evalB_append, hM]
      simp only [dB, bdTail, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
        List.append_nil, evalB_cons, evalB_nil, f4]
      simp only [cob4] at hz
      push_cast
      rw [← hz]
      grind

/-! ## Normal forms of chains of `P` -/

/-- A sort key for the `ℤ`-basis `g · e_i`. -/
def keyP (t : Int × Fin n × Nat) : Nat := t.2.2 * n + t.2.1.val

/-- Insert a term, merging like terms. -/
def insP (t : Int × Fin n × Nat) : PChain n → PChain n
  | [] => [t]
  | s :: l =>
    if t.2 = s.2 then (if t.1 + s.1 = 0 then l else (t.1 + s.1, s.2) :: l)
    else if keyP t < keyP s then t :: s :: l else s :: insP t l

/-- The normal form: sorted, like terms merged, zero terms dropped. -/
def normP (x : PChain n) : PChain n :=
  x.foldr (fun t acc => if t.1 = 0 then acc else insP t acc) []

theorem evalP_insP (F : Fin n → Nat → Rat) (t : Int × Fin n × Nat) (l : PChain n) :
    evalP F (insP t l) = evalP F (t :: l) := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    simp only [insP]
    by_cases h : t.2 = s.2
    · have hF : F t.2.1 t.2.2 = F s.2.1 s.2.2 := by rw [h]
      simp only [h, ite_true]
      by_cases h0 : t.1 + s.1 = 0
      · simp only [h0, ite_true]
        rw [evalP_cons, evalP_cons, hF]
        have : (t.1 : Rat) + s.1 = 0 := by exact_mod_cast h0
        grind
      · simp only [h0, ite_false]
        rw [evalP_cons, evalP_cons, evalP_cons, hF]; push_cast; grind
    · simp only [h, ite_false]
      split
      · rfl
      · rw [evalP_cons, ih, evalP_cons, evalP_cons, evalP_cons]; grind

theorem evalP_normP (F : Fin n → Nat → Rat) (x : PChain n) : evalP F (normP x) = evalP F x := by
  induction x with
  | nil => rfl
  | cons t x ih =>
    simp only [normP, List.foldr_cons] at ih ⊢
    split
    · rename_i h; rw [ih, evalP_cons, h]; push_cast; grind
    · rw [evalP_insP, evalP_cons, evalP_cons, ih]

theorem eqP_of_normP {x y : PChain n} (h : normP x = normP y) : EqP x y := fun F => by
  rw [← evalP_normP F x, ← evalP_normP F y, h]

end Generic

/-! ## The resolution of `ℤ` over `ℤ[Q₈ × ℤ/2]` -/

/-- The ranks of `P₀, …, P₅`. -/
def r (k : Nat) : Nat := [1, 3, 5, 6, 7, 9].getD k 0

/-- The differentials: `Dtab[k][j]` is `d(e_j)` for the `j`-th generator of `P_{k+1}`, as terms
`(c, g, i)` standing for `c · g · e_i` in `P_k`. -/
def Dtab : List (List (List (Int × G × Nat))) := [
  [[(-1, 0, 0), (1, 8, 0)],
   [(-1, 0, 0), (1, 1, 0)],
   [(-1, 0, 0), (1, 2, 0)]],
  [[(1, 0, 0), (1, 8, 0)],
   [(-1, 0, 0), (1, 1, 0), (1, 0, 1), (-1, 8, 1)],
   [(-1, 0, 0), (1, 2, 0), (1, 0, 2), (-1, 8, 2)],
   [(1, 0, 1), (1, 3, 1), (-1, 0, 2), (1, 1, 2)],
   [(-1, 0, 1), (1, 2, 1), (1, 0, 2), (1, 7, 2)]],
  [[(-1, 0, 0), (1, 8, 0)],
   [(-1, 0, 0), (1, 1, 0), (-1, 0, 1), (-1, 8, 1)],
   [(-1, 0, 0), (1, 2, 0), (-1, 0, 2), (-1, 8, 2)],
   [(1, 0, 1), (1, 3, 1), (-1, 0, 2), (1, 1, 2), (-1, 0, 3), (1, 8, 3)],
   [(-1, 0, 1), (1, 2, 1), (1, 0, 2), (1, 7, 2), (-1, 0, 4), (1, 8, 4)],
   [(-1, 0, 3), (1, 2, 3), (-1, 0, 4), (1, 1, 4)]],
  [[(1, 0, 0), (1, 8, 0)],
   [(-1, 0, 0), (1, 1, 0), (1, 0, 1), (-1, 8, 1)],
   [(-1, 0, 0), (1, 2, 0), (1, 0, 2), (-1, 8, 2)],
   [(1, 0, 1), (1, 3, 1), (-1, 0, 2), (1, 1, 2), (1, 0, 3), (1, 8, 3)],
   [(-1, 0, 1), (1, 2, 1), (1, 0, 2), (1, 7, 2), (1, 0, 4), (1, 8, 4)],
   [(-1, 0, 3), (1, 2, 3), (-1, 0, 4), (1, 1, 4), (1, 0, 5), (-1, 8, 5)],
   [(1, 0, 5), (1, 1, 5), (1, 2, 5), (1, 3, 5), (1, 4, 5), (1, 5, 5), (1, 6, 5), (1, 7, 5)]],
  [[(-1, 0, 0), (1, 8, 0)],
   [(-1, 0, 0), (1, 1, 0), (-1, 0, 1), (-1, 8, 1)],
   [(-1, 0, 0), (1, 2, 0), (-1, 0, 2), (-1, 8, 2)],
   [(1, 0, 1), (1, 3, 1), (-1, 0, 2), (1, 1, 2), (-1, 0, 3), (1, 8, 3)],
   [(-1, 0, 1), (1, 2, 1), (1, 0, 2), (1, 7, 2), (-1, 0, 4), (1, 8, 4)],
   [(-1, 0, 3), (1, 2, 3), (-1, 0, 4), (1, 1, 4), (-1, 0, 5), (-1, 8, 5)],
   [(1, 0, 5), (1, 1, 5), (1, 2, 5), (1, 3, 5), (1, 4, 5), (1, 5, 5), (1, 6, 5), (1, 7, 5), (-1, 0, 6), (1, 8, 6)],
   [(-1, 0, 6), (1, 1, 6)],
   [(-1, 0, 6), (1, 2, 6)]]]

/-- The contracting homotopy on `P_0`: `S0tab[j][g]` is `σ(g · e_j)` in `P_1`. -/
def S0tab : List (List (List (Int × G × Nat))) := [
  [[],
   [(1, 0, 1)],
   [(1, 0, 2)],
   [(-1, 3, 1), (1, 0, 2)],
   [(1, 0, 1), (1, 1, 1)],
   [(1, 0, 1), (1, 1, 1), (1, 4, 1)],
   [(-1, 3, 1), (-1, 6, 1), (1, 0, 2)],
   [(1, 2, 1), (1, 0, 2)],
   [(1, 0, 0)],
   [(1, 1, 0), (1, 0, 1)],
   [(1, 2, 0), (1, 0, 2)],
   [(1, 3, 0), (-1, 3, 1), (1, 0, 2)],
   [(1, 4, 0), (1, 0, 1), (1, 1, 1)],
   [(1, 5, 0), (1, 0, 1), (1, 1, 1), (1, 4, 1)],
   [(1, 6, 0), (-1, 3, 1), (-1, 6, 1), (1, 0, 2)],
   [(1, 7, 0), (1, 2, 1), (1, 0, 2)]]]

/-- The contracting homotopy on `P_1`: `S1tab[j][g]` is `σ(g · e_j)` in `P_2`. -/
def S1tab : List (List (List (Int × G × Nat))) := [
  [[],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [(1, 0, 0)],
   [(1, 1, 0)],
   [(1, 2, 0)],
   [(1, 3, 0)],
   [(1, 4, 0)],
   [(1, 5, 0)],
   [(1, 6, 0)],
   [(1, 7, 0)]],
  [[],
   [],
   [],
   [],
   [],
   [(1, 2, 3), (1, 5, 3), (-1, 0, 4), (1, 2, 4)],
   [],
   [(1, 0, 3), (1, 1, 3), (-1, 2, 3), (1, 4, 3), (1, 0, 4), (-1, 2, 4)],
   [(-1, 0, 1)],
   [(-1, 1, 1)],
   [(-1, 2, 1)],
   [(-1, 3, 1)],
   [(-1, 4, 1)],
   [(-1, 5, 1), (1, 2, 3), (1, 5, 3), (-1, 0, 4), (1, 2, 4)],
   [(-1, 6, 1)],
   [(-1, 7, 1), (1, 0, 3), (1, 1, 3), (-1, 2, 3), (1, 4, 3), (1, 0, 4), (-1, 2, 4)]],
  [[],
   [(1, 0, 3)],
   [(-1, 2, 3), (1, 0, 4)],
   [(-1, 2, 3), (-1, 3, 3), (1, 0, 4)],
   [(1, 0, 3), (1, 1, 3)],
   [(1, 2, 3), (-1, 0, 4), (1, 2, 4)],
   [(-1, 3, 3), (1, 5, 3), (-1, 6, 3), (1, 2, 4)],
   [(1, 0, 4)],
   [(-1, 0, 2)],
   [(-1, 1, 2), (1, 0, 3)],
   [(-1, 2, 2), (-1, 2, 3), (1, 0, 4)],
   [(-1, 3, 2), (-1, 2, 3), (-1, 3, 3), (1, 0, 4)],
   [(-1, 4, 2), (1, 0, 3), (1, 1, 3)],
   [(-1, 5, 2), (1, 2, 3), (-1, 0, 4), (1, 2, 4)],
   [(-1, 6, 2), (-1, 3, 3), (1, 5, 3), (-1, 6, 3), (1, 2, 4)],
   [(-1, 7, 2), (1, 0, 4)]]]

/-- The contracting homotopy on `P_2`: `S2tab[j][g]` is `σ(g · e_j)` in `P_3`. -/
def S2tab : List (List (List (Int × G × Nat))) := [
  [[],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [(1, 0, 0)],
   [(1, 1, 0)],
   [(1, 2, 0)],
   [(1, 3, 0)],
   [(1, 4, 0)],
   [(1, 5, 0)],
   [(1, 6, 0)],
   [(1, 7, 0)]],
  [[],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [(-1, 0, 1)],
   [(-1, 1, 1)],
   [(-1, 2, 1)],
   [(-1, 3, 1)],
   [(-1, 4, 1)],
   [(-1, 5, 1)],
   [(-1, 6, 1)],
   [(-1, 7, 1)]],
  [[],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [(-1, 0, 2)],
   [(-1, 1, 2)],
   [(-1, 2, 2)],
   [(-1, 3, 2)],
   [(-1, 4, 2)],
   [(-1, 5, 2)],
   [(-1, 6, 2)],
   [(-1, 7, 2)]],
  [[],
   [],
   [],
   [],
   [],
   [],
   [],
   [(1, 0, 5), (1, 1, 5), (1, 4, 5), (1, 5, 5)],
   [(1, 0, 3)],
   [(1, 1, 3)],
   [(1, 2, 3)],
   [(1, 3, 3)],
   [(1, 4, 3)],
   [(1, 5, 3)],
   [(1, 6, 3)],
   [(1, 7, 3), (1, 0, 5), (1, 1, 5), (1, 4, 5), (1, 5, 5)]],
  [[],
   [(1, 0, 5)],
   [],
   [(-1, 3, 5)],
   [(1, 0, 5), (1, 1, 5)],
   [(1, 0, 5), (1, 1, 5), (1, 4, 5)],
   [(-1, 3, 5), (-1, 6, 5)],
   [(1, 2, 5)],
   [(1, 0, 4)],
   [(1, 1, 4), (1, 0, 5)],
   [(1, 2, 4)],
   [(1, 3, 4), (-1, 3, 5)],
   [(1, 4, 4), (1, 0, 5), (1, 1, 5)],
   [(1, 5, 4), (1, 0, 5), (1, 1, 5), (1, 4, 5)],
   [(1, 6, 4), (-1, 3, 5), (-1, 6, 5)],
   [(1, 7, 4), (1, 2, 5)]]]

/-- The contracting homotopy on `P_3`: `S3tab[j][g]` is `σ(g · e_j)` in `P_4`. -/
def S3tab : List (List (List (Int × G × Nat))) := [
  [[],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [(1, 0, 0)],
   [(1, 1, 0)],
   [(1, 2, 0)],
   [(1, 3, 0)],
   [(1, 4, 0)],
   [(1, 5, 0)],
   [(1, 6, 0)],
   [(1, 7, 0)]],
  [[],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [(-1, 0, 1)],
   [(-1, 1, 1)],
   [(-1, 2, 1)],
   [(-1, 3, 1)],
   [(-1, 4, 1)],
   [(-1, 5, 1)],
   [(-1, 6, 1)],
   [(-1, 7, 1)]],
  [[],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [(-1, 0, 2)],
   [(-1, 1, 2)],
   [(-1, 2, 2)],
   [(-1, 3, 2)],
   [(-1, 4, 2)],
   [(-1, 5, 2)],
   [(-1, 6, 2)],
   [(-1, 7, 2)]],
  [[],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [(1, 0, 3)],
   [(1, 1, 3)],
   [(1, 2, 3)],
   [(1, 3, 3)],
   [(1, 4, 3)],
   [(1, 5, 3)],
   [(1, 6, 3)],
   [(1, 7, 3)]],
  [[],
   [],
   [],
   [],
   [],
   [],
   [],
   [],
   [(1, 0, 4)],
   [(1, 1, 4)],
   [(1, 2, 4)],
   [(1, 3, 4)],
   [(1, 4, 4)],
   [(1, 5, 4)],
   [(1, 6, 4)],
   [(1, 7, 4)]],
  [[],
   [],
   [],
   [],
   [],
   [],
   [],
   [(1, 0, 6)],
   [(-1, 0, 5)],
   [(-1, 1, 5)],
   [(-1, 2, 5)],
   [(-1, 3, 5)],
   [(-1, 4, 5)],
   [(-1, 5, 5)],
   [(-1, 6, 5)],
   [(-1, 7, 5), (1, 0, 6)]]]


/-- `d(e_j)` for the `j`-th generator of `P_{k+1}`. -/
def D (k j : Nat) : PChain 16 := (Dtab.getD k []).getD j []

/-- `σ(g · e_j)` for `g · e_j` in `P_k`, `k ≤ 3`. -/
def S (k : Nat) (g : G) (j : Nat) : PChain 16 :=
  (([S0tab, S1tab, S2tab, S3tab].getD k []).getD j []).getD g.val []

theorem r_zero : r 0 = 1 := rfl

theorem r_big (k : Nat) : r (k + 6) = 0 := by simp [r]

theorem D_index : ∀ k j, j < r (k + 1) → ∀ t ∈ D k j, t.2.2 < r k := by
  intro k
  match k with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | 4 => decide
  | k + 5 => intro j hj; rw [show k + 5 + 1 = k + 6 by omega, r_big] at hj; omega

theorem S_index : ∀ k (g : G) j, j < r k → ∀ t ∈ S k g j, t.2.2 < r (k + 1) := by
  intro k
  match k with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | k + 4 => intro g j _ t ht; simp [S] at ht

/-- `ε ∘ d₁ = 0`. -/
theorem aug_zero : ∀ j, j < r 1 → evalP (fun _ _ => 1) (D 0 j) = 0 := by
  decide +kernel

/-- `d ∘ d = 0` in normal form, `P₂ → P₀` through `P₅ → P₃`. -/
theorem dd_normal : ∀ k, k < 4 → ∀ j, j < r (k + 2) → normP (dP gmul D k (D (k + 1) j)) = [] := by
  decide +kernel

theorem dd_zero : ∀ k j, j < r (k + 2) → EqP (dP gmul D k (D (k + 1) j)) [] := by
  intro k j hj
  by_cases hk : k < 4
  · exact eqP_of_normP ((dd_normal k hk j hj).trans rfl)
  · rw [show k + 2 = (k - 4) + 6 by omega, r_big] at hj; omega

/-- `dσ + σ₋₁ε = id` on `P₀`, in normal form. -/
theorem contract_zero_normal : ∀ g : G,
    normP (dP gmul D 0 (S 0 g 0) ++ [(1, 0, 0)]) = normP [(1, g, 0)] := by
  decide +kernel

theorem contract_one_normal : ∀ (g : G) j, j < r 1 →
    normP (dP gmul D 1 (S 1 g j) ++ sigP S 0 (dP gmul D 0 [(1, g, j)])) = normP [(1, g, j)] := by
  decide +kernel

theorem contract_two_normal : ∀ (g : G) j, j < r 2 →
    normP (dP gmul D 2 (S 2 g j) ++ sigP S 1 (dP gmul D 1 [(1, g, j)])) = normP [(1, g, j)] := by
  decide +kernel

theorem contract_three_normal : ∀ (g : G) j, j < r 3 →
    normP (dP gmul D 3 (S 3 g j) ++ sigP S 2 (dP gmul D 2 [(1, g, j)])) = normP [(1, g, j)] := by
  decide +kernel

/-- **`σ` contracts `P` through `P₃`.** -/
theorem contract_succ : ∀ k (g : G) j, k < 3 → j < r (k + 1) →
    EqP (dP gmul D (k + 1) (S (k + 1) g j) ++ sigP S k (dP gmul D k [(1, g, j)])) [(1, g, j)] := by
  intro k g j hk hj
  match k, hk with
  | 0, _ => exact eqP_of_normP (contract_one_normal g j hj)
  | 1, _ => exact eqP_of_normP (contract_two_normal g j hj)
  | 2, _ => exact eqP_of_normP (contract_three_normal g j hj)

theorem contract_zero : ∀ g : G, EqP (dP gmul D 0 (S 0 g 0) ++ [(1, 0, 0)]) [(1, g, 0)] :=
  fun g => eqP_of_normP (contract_zero_normal g)

/-! ## The chain map to the bar resolution -/

/-- `φ : P → B`, built with the bar contraction. -/
def Φ : Nat → Nat → BChain 16 := phiOf gmul 0 D

theorem gmul_one : ∀ a : G, gmul 0 a = a ∧ gmul a 0 = a := by decide

theorem gmul_inv : ∀ a : G, ∃ b : G, gmul a b = 0 ∧ gmul b a = 0 := by decide

theorem Φ_chain : ∀ k j, j < r (k + 1) → EqB (dB gmul (Φ (k + 1) j)) (phiP gmul (Φ k) (D k j)) :=
  phi_chain gmul 0 gmul_assoc (fun a => (gmul_one a).1) r D D_index aug_zero dd_zero

/-- The pullbacks of `ω`, `xa3/2`, `ya3/2` to `P₄`: `½e₅`, `½e₁`, `½e₂`. -/
theorem pullbacks : ∀ j, j < 7 →
    ev4 (half4 om) (Φ 4 j) = [0, 0, 0, 0, 0, 1 / 2, 0].getD j 0 ∧
    ev4 (half4 xa3) (Φ 4 j) = [0, 1 / 2, 0, 0, 0, 0, 0].getD j 0 ∧
    ev4 (half4 ya3) (Φ 4 j) = [0, 0, 1 / 2, 0, 0, 0, 0].getD j 0 := by
  decide +kernel

/-! ## The count -/

theorem x_le : ∀ q : QuaternionClass.Q, QuaternionClass.x q ≤ 1 := by decide
theorem y_le : ∀ q : QuaternionClass.Q, QuaternionClass.y q ≤ 1 := by decide

theorem le_one (m : Nat) (h : m ≤ 1) : m = 0 ∨ m = 1 := by omega

/-- `x ∪ a ∪ a ∪ a` is a cocycle mod `2`. -/
theorem xa3_cocycle (g h k l m : G) :
    (xa3 h k l m + xa3 (gmul g h) k l m + xa3 g (gmul h k) l m + xa3 g h (gmul k l) m +
      xa3 g h k (gmul l m) + xa3 g h k l) % 2 = 0 := by
  simp only [xa3, pq_hom, aa_hom, QuaternionClass.x_hom]
  rcases le_one _ (x_le (pq g)) with h1 | h1 <;> rcases le_one _ (x_le (pq h)) with h2 | h2 <;>
  rcases le_one _ (aa_le h) with h3 | h3 <;> rcases le_one _ (aa_le k) with h4 | h4 <;>
  rcases le_one _ (aa_le l) with h5 | h5 <;> rcases le_one _ (aa_le m) with h6 | h6 <;>
  simp only [h1, h2, h3, h4, h5, h6]

/-- `y ∪ a ∪ a ∪ a` is a cocycle mod `2`. -/
theorem ya3_cocycle (g h k l m : G) :
    (ya3 h k l m + ya3 (gmul g h) k l m + ya3 g (gmul h k) l m + ya3 g h (gmul k l) m +
      ya3 g h k (gmul l m) + ya3 g h k l) % 2 = 0 := by
  simp only [ya3, pq_hom, aa_hom, QuaternionClass.y_hom]
  rcases le_one _ (y_le (pq g)) with h1 | h1 <;> rcases le_one _ (y_le (pq h)) with h2 | h2 <;>
  rcases le_one _ (aa_le h) with h3 | h3 <;> rcases le_one _ (aa_le k) with h4 | h4 <;>
  rcases le_one _ (aa_le l) with h5 | h5 <;> rcases le_one _ (aa_le m) with h6 | h6 <;>
  simp only [h1, h2, h3, h4, h5, h6]

/-- Half of a cocycle mod `2` is a cocycle mod `ℤ`. -/
theorem cocycleQZ_half (c : G → G → G → G → Nat)
    (hc : ∀ g h k l m : G, (c h k l m + c (gmul g h) k l m + c g (gmul h k) l m +
      c g h (gmul k l) m + c g h k (gmul l m) + c g h k l) % 2 = 0) :
    CocycleQZ gmul (half4 c) := by
  intro g h k l m
  have e := hc g h k l m
  simp only [cob4, half4]
  generalize c h k l m = c1 at e ⊢
  generalize c (gmul g h) k l m = c2 at e ⊢
  generalize c g (gmul h k) l m = c3 at e ⊢
  generalize c g h (gmul k l) m = c4 at e ⊢
  generalize c g h k (gmul l m) = c5 at e ⊢
  generalize c g h k l = c6 at e ⊢
  obtain ⟨q, hq⟩ : ∃ q : Int, (c1 : Int) - c2 + c3 - c4 + c5 - c6 = 2 * q :=
    ⟨((c1 + c2 + c3 + c4 + c5 + c6) / 2 : Nat) - c2 - c4 - c6, by omega⟩
  refine ⟨q, ?_⟩
  have hq' := congrArg (fun z : Int => (z : Rat)) hq
  push_cast at hq'
  grind

theorem cocycleQZ_comb (mul : G → G → G) (f u v w : G → G → G → G → Rat) (a b c : Nat)
    (hf : CocycleQZ mul f) (hu : CocycleQZ mul u) (hv : CocycleQZ mul v)
    (hw : CocycleQZ mul w) :
    CocycleQZ mul (fun g h k l => f g h k l - a * u g h k l - b * v g h k l - c * w g h k l) := by
  intro g h k l m
  obtain ⟨z1, h1⟩ := hf g h k l m
  obtain ⟨z2, h2⟩ := hu g h k l m
  obtain ⟨z3, h3⟩ := hv g h k l m
  obtain ⟨z4, h4⟩ := hw g h k l m
  refine ⟨z1 - a * z2 - b * z3 - c * z4, ?_⟩
  simp only [cob4] at h1 h2 h3 h4 ⊢
  push_cast
  grind

theorem f4_comb (f u v w : G → G → G → G → Rat) (a b c : Rat) (t : List G) :
    f4 (fun g h k l => f g h k l - a * u g h k l - b * v g h k l - c * w g h k l) t =
      f4 f t - a * f4 u t - b * f4 v t - c * f4 w t := by
  rcases t with _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, t⟩⟩⟩⟩⟩ <;> simp only [f4] <;> grind

theorem ev4_comb (f u v w : G → G → G → G → Rat) (a b c : Rat) (x : BChain 16) :
    ev4 (fun g h k l => f g h k l - a * u g h k l - b * v g h k l - c * w g h k l) x =
      ev4 f x - a * ev4 u x - b * ev4 v x - c * ev4 w x := by
  induction x with
  | nil => simp only [ev4, evalB_nil]; grind
  | cons t x ih =>
    simp only [ev4] at ih ⊢
    rw [evalB_cons, evalB_cons, evalB_cons, evalB_cons, evalB_cons, ih, f4_comb]
    grind

/-- The pullback of a `ℚ/ℤ` 4-cocycle is a cocycle of `P`. -/
theorem pull_int (f : G → G → G → G → Rat) (hf : CocycleQZ gmul f) (j : Nat) (hj : j < r 5) :
    ∃ m : Int, evalP (fun _ i => ev4 f (Φ 4 i)) (D 4 j) = m := by
  obtain ⟨m, hm⟩ := ev4_dB_int gmul f hf (Φ 5 j) (fun t ht => phiOf_length gmul 0 D 5 j t ht)
  exact ⟨m, ((Φ_chain 4 j hj _).trans (evalB_phiP _ _ _ _)).symm.trans hm⟩

theorem parity (n : Int) (A : Rat) (hA : 2 * A = -n) :
    ∃ m : Int, A - ((n % 2).toNat : Rat) * (1 / 2) = m := by
  have h2 : n = 2 * (n / 2) + n % 2 := by omega
  have h2' := congrArg (fun z : Int => (z : Rat)) h2
  push_cast at h2'
  rcases (by omega : n % 2 = 0 ∨ n % 2 = 1) with h | h
  · have hb : (n % 2).toNat = 0 := by omega
    refine ⟨-(n / 2), ?_⟩
    rw [hb]; rw [h] at h2'; push_cast at h2' ⊢; grind
  · have hb : (n % 2).toNat = 1 := by omega
    refine ⟨-(n / 2) - 1, ?_⟩
    rw [hb]; rw [h] at h2'; push_cast at h2' ⊢; grind

/-- **`H⁴(Q₈ × ℤ/2; ℚ/ℤ)` is spanned by `ω, xa3/2, ya3/2`**, from the comparison theorem and the
resolution `P`: the Künneth hypothesis `SpannedBy3` is proved. -/
theorem spanned_by_three (hC : ComparisonH4 gmul 0) :
    SpannedBy3 gmul (half4 om) (half4 xa3) (half4 ya3) := by
  intro f hf
  obtain ⟨n1, h1⟩ := pull_int f hf 1 (by decide)
  obtain ⟨n2, h2⟩ := pull_int f hf 2 (by decide)
  obtain ⟨n5, h5⟩ := pull_int f hf 5 (by decide)
  simp only [D, Dtab, List.getD_cons_succ, List.getD_cons_zero, evalP, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil] at h1 h2 h5
  refine ⟨(n5 % 2).toNat, (n1 % 2).toNat, (n2 % 2).toNat, by omega, by omega, by omega, ?_⟩
  have hcoc := cocycleQZ_comb gmul f (half4 om) (half4 xa3) (half4 ya3) (n5 % 2).toNat
    (n1 % 2).toNat (n2 % 2).toNat hf (cocycleQZ_half om om_cocycle)
    (cocycleQZ_half xa3 xa3_cocycle) (cocycleQZ_half ya3 ya3_cocycle)
  refine hC r D S Φ gmul_assoc gmul_one gmul_inv r_zero D_index aug_zero dd_zero S_index
    contract_zero contract_succ (fun _ => rfl) (fun k j _ t ht => phiOf_length gmul 0 D k j t ht)
    (fun k j _ hj => Φ_chain k j hj) _ hcoc ?_
  generalize hf' : (fun g h k l => f g h k l - ((n5 % 2).toNat : Rat) * half4 om g h k l -
    ((n1 % 2).toNat : Rat) * half4 xa3 g h k l - ((n2 % 2).toNat : Rat) * half4 ya3 g h k l) = f'
  have hα : ∀ j, ev4 f' (Φ 4 j) = ev4 f (Φ 4 j) - ((n5 % 2).toNat : Rat) * ev4 (half4 om) (Φ 4 j)
      - ((n1 % 2).toNat : Rat) * ev4 (half4 xa3) (Φ 4 j)
      - ((n2 % 2).toNat : Rat) * ev4 (half4 ya3) (Φ 4 j) := fun j => by
    rw [← hf', ev4_comb]
  refine ⟨fun i => if i = 0 then ev4 f' (Φ 4 0) / 2 else if i = 1 then ev4 f' (Φ 4 3) / 2
    else if i = 2 then ev4 f' (Φ 4 4) / 2 else if i = 5 then ev4 f' (Φ 4 6) / 8 else 0, ?_⟩
  intro j hj
  have hr : r 4 = 7 := rfl
  rw [hr] at hj
  match j, hj with
  | 0, _ => exact ⟨0, by simp [D, Dtab, evalP]; grind⟩
  | 1, _ =>
    obtain ⟨p1, p2, p3⟩ := pullbacks 1 (by decide)
    obtain ⟨m, hm⟩ := parity n1 (ev4 f (Φ 4 1)) (by grind)
    refine ⟨m, ?_⟩
    rw [hα, p1, p2, p3]
    simp [D, Dtab, evalP]
    grind
  | 2, _ =>
    obtain ⟨p1, p2, p3⟩ := pullbacks 2 (by decide)
    obtain ⟨m, hm⟩ := parity n2 (ev4 f (Φ 4 2)) (by grind)
    refine ⟨m, ?_⟩
    rw [hα, p1, p2, p3]
    simp [D, Dtab, evalP]
    grind
  | 3, _ => exact ⟨0, by simp [D, Dtab, evalP]; grind⟩
  | 4, _ => exact ⟨0, by simp [D, Dtab, evalP]; grind⟩
  | 5, _ =>
    obtain ⟨p1, p2, p3⟩ := pullbacks 5 (by decide)
    obtain ⟨m, hm⟩ := parity n5 (ev4 f (Φ 4 5)) (by grind)
    refine ⟨m, ?_⟩
    rw [hα, p1, p2, p3]
    simp [D, Dtab, evalP]
    grind
  | 6, _ => exact ⟨0, by simp [D, Dtab, evalP]; grind⟩

/-! ## The theorems that took Künneth, with the comparison theorem in its place -/

/-- **A `ℚ/ℤ` 4-cocycle trivial on `⟨i⟩ × ℤ/2` and on `⟨j⟩ × ℤ/2` is `0` or `ω`** up to a
coboundary, under the comparison theorem (`QuaternionFourClass.only_blind` without Künneth). -/
theorem only_blind (hC : ComparisonH4 gmul 0) (f : G → G → G → G → Rat) (hf : CocycleQZ gmul f)
    (hi : TrivialOn gmul Mi f) (hj : TrivialOn gmul Mj f) :
    TrivialOn gmul univ f ∨ TrivialOn gmul univ (fun g h k l => f g h k l - half4 om g h k l) :=
  QuaternionFourClass.only_blind (spanned_by_three hC) f hf hi hj

/-- **An abelian-blind class whose wall reduction pairs to a non-integer is `ω`**, under the
comparison theorem (`QuaternionDomainWall.forced_twist` without Künneth). -/
theorem forced_twist (hC : ComparisonH4 gmul 0) (f : G → G → G → G → Rat)
    (hf : CocycleQZ gmul f) (hi : TrivialOn gmul Mi f) (hj : TrivialOn gmul Mj f)
    (hs : ∀ M : Int, QuaternionDomainWall.sp f ≠ M) :
    TrivialOn gmul univ (fun g h k l => f g h k l - half4 om g h k l) :=
  QuaternionDomainWall.forced_twist (spanned_by_three hC) f hf hi hj hs

/-- **An abelian-blind class whose wall reduction pairs to an integer is `0`**, under the
comparison theorem (`QuaternionDomainWall.forced_zero` without Künneth). -/
theorem forced_zero (hC : ComparisonH4 gmul 0) (f : G → G → G → G → Rat)
    (hf : CocycleQZ gmul f) (hi : TrivialOn gmul Mi f) (hj : TrivialOn gmul Mj f)
    (hs : ∃ M : Int, QuaternionDomainWall.sp f = M) : TrivialOn gmul univ f :=
  QuaternionDomainWall.forced_zero (spanned_by_three hC) f hf hi hj hs

/-- **The fusion 2-category of the boundary** (`BoundaryTwoCategory.boundary_two_category`), with
the comparison theorem in place of Künneth. -/
theorem boundary_two_category
    (isZero : List (Nat × Nat × Nat × Nat) → Prop) (hasQ8 : Prop)
    (hF : ObeliskV6.Cited.QuaternionEmbedding.FaddeevSymbols isZero)
    (hW : ObeliskV6.Cited.QuaternionEmbedding.WittQ8 isZero hasQ8)
    (hC : ComparisonH4 gmul 0)
    (morita : (G → Bool) → (G → G → G → G → Rat) → Prop)
    (hD : ∀ A, PointedMoritaCriterion gmul A (morita A))
    (centreEquiv : (G → G → G → G → Rat) → Prop)
    (hCe : CentreDetectsMorita centreEquiv (morita univ)) :
    hasQ8 ∧
    (¬ morita univ BoundaryTwoCategory.C.assoc ∧
      ∀ A : G → Bool, (∀ a b, A a = true → A b = true → gmul a b = gmul b a) →
        morita A BoundaryTwoCategory.C.assoc) ∧
    ¬ centreEquiv BoundaryTwoCategory.C.assoc ∧
    (∀ f : G → G → G → G → Rat, CocycleQZ gmul f → TrivialOn gmul Mi f → TrivialOn gmul Mj f →
      TrivialOn gmul univ f ∨
        TrivialOn gmul univ (fun g h k l => f g h k l - BoundaryTwoCategory.C.assoc g h k l)) ∧
    ∀ f : G → G → G → G → Rat, CocycleQZ gmul f → TrivialOn gmul Mi f → TrivialOn gmul Mj f →
      (∀ M : Int, QuaternionDomainWall.sp f ≠ M) →
      TrivialOn gmul univ (fun g h k l => f g h k l - BoundaryTwoCategory.C.assoc g h k l) :=
  BoundaryTwoCategory.boundary_two_category isZero hasQ8 hF hW (spanned_by_three hC) morita hD
    centreEquiv hCe

end ObeliskV6.Bridges.QuaternionResolution
