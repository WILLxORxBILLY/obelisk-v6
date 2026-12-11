import ObeliskV6.Bridges.QuaternionResolution

/-!
# Join: the comparison theorem in degree `4`, proved, so `H⁴(Q₈ × ℤ/2; ℚ/ℤ)` needs no citation

Lean core only. **Forced join (no new choice):** the canonical bar-to-resolution comparison chain
map and contracting homotopy force `Cited.Comparison.ComparisonH4 mul e` for every finite group
(`comparisonH4`),
so the cited statement is a theorem, and restates the theorems of `Bridges.QuaternionResolution`
(`spanned_by_three`, `only_blind`, `forced_twist`, `forced_zero`, `boundary_two_category`) with no
comparison hypothesis.

**The construction** (Brown I.7, written out on the list chains of `Cited.Comparison`):
* `∂∂ = 0` on the bar resolution (`bar_dd`), by induction on the symbol from the bar contraction
  `ds + sd = id − ε` (`QuaternionResolution.dB_sB`);
* `ψ : B → P` over the identity, `ψ[ ] = e₀`, `ψ[u] = σ(ψ(∂[u]))`, extended `ℤG`-linearly (`Psi`);
  it is a chain map through degree `4` (`Psi_chain`), from `dσ + σd = id` on `P₀, …, P₃` and
  `∂∂ = 0`;
* `h : B_k → B_{k+1}`, `h[u] = s([u] − φψ[u] − h∂[u])` with the bar contraction `s`, extended
  `ℤG`-linearly (`Hom`); `∂h + h∂ = id − φψ` through degree `4` (`Hom_chain`), from `∂φ = φd`,
  `Psi_chain` and `∂∂ = 0`.

**The count.** For a bar `4`-cocycle `f` mod `ℤ` with `φ*f = δη` mod `ℤ` on `P`, on a symbol `[u]`:
`f[u] = f(∂h[u]) + f(φψ[u]) + f(h∂[u])`. The first is an integer (`f` is a cocycle mod `ℤ` and
`h[u]` has integer coefficients), the second is `η(dψ[u]) = η(ψ∂[u])` up to an integer, and the
third is `(h*f)(∂[u])`: so `f = δβ` mod `ℤ` with `β[u] = η(ψ[u]) + f(h[u])`.
-/

namespace ObeliskV6.Bridges.ComparisonTheorem

open ObeliskV6.Cited.PointedMorita
open ObeliskV6.Cited.Comparison
open ObeliskV6.Bridges.QuaternionResolution (evalP_nil evalP_cons evalP_append evalB_nil evalB_cons
  evalB_append evalP_congr evalP_const evalB_zero evalP_actP evalP_dP evalP_scale evalP_sigP
  evalB_actB evalB_phiP sB evalB_sB tailSum evalB_faces tailSum_neg atEmpty dB_append sB_append
  dB_sB evalB_dB_actB evalB_dB_phiP ev4_dB_int)

variable {n : Nat}

/-! ## Linearity of the bar boundary -/

theorem evalB_congr (F F' : Fin n → List (Fin n) → Rat) (x : BChain n)
    (h : ∀ t ∈ x, F t.2.1 t.2.2 = F' t.2.1 t.2.2) : evalB F x = evalB F' x := by
  induction x with
  | nil => rfl
  | cons t x ih =>
    rw [evalB_cons, evalB_cons, h t (List.mem_cons_self ..),
      ih fun s hs => h s (List.mem_cons_of_mem _ hs)]

theorem evalB_single (F : Fin n → List (Fin n) → Rat) (c : Int) (g : Fin n) (u : List (Fin n)) :
    evalB F [(c, g, u)] = c * F g u := by
  rw [evalB_cons, evalB_nil]; grind

theorem tailSum_zero (L : List (Int × List (Fin n))) : tailSum (fun _ => 0) L = 0 := by
  induction L with
  | nil => rfl
  | cons s L ih => simp only [tailSum, List.map_cons, List.sum_cons] at ih ⊢; rw [ih]; grind

/-- One term of the bar boundary scales with its coefficient. -/
theorem evalB_dB_single (mul : Fin n → Fin n → Fin n) (F : Fin n → List (Fin n) → Rat) (c : Int)
    (g : Fin n) (u : List (Fin n)) :
    evalB F (dB mul [(c, g, u)]) = c * evalB F (dB mul [(1, g, u)]) := by
  cases u with
  | nil => simp [dB, evalB_nil]
  | cons a rest =>
    simp only [dB, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [evalB_cons, evalB_cons, evalB_faces, evalB_faces]; push_cast; grind

/-- **The bar boundary is linear**: it is read off its values on single symbols. -/
theorem evalB_dB_lin (mul : Fin n → Fin n → Fin n) (F : Fin n → List (Fin n) → Rat)
    (x : BChain n) :
    evalB F (dB mul x) = evalB (fun g u => evalB F (dB mul [(1, g, u)])) x := by
  induction x with
  | nil => simp [dB, evalB_nil]
  | cons t x ih =>
    rw [show t :: x = [t] ++ x from rfl, dB_append, evalB_append, evalB_append, ih]
    obtain ⟨c, g, u⟩ := t
    rw [evalB_dB_single, evalB_single]

/-- **The bar boundary is `G`-equivariant.** -/
theorem evalB_dB_e (mul : Fin n → Fin n → Fin n) (e : Fin n)
    (hassoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)) (hr : ∀ a, mul a e = a)
    (F : Fin n → List (Fin n) → Rat) (g : Fin n) (u : List (Fin n)) :
    evalB F (dB mul [(1, g, u)]) = evalB (fun g' v => F (mul g g') v) (dB mul [(1, e, u)]) := by
  have h := evalB_dB_actB mul hassoc F 1 g [(1, e, u)]
  simp only [actB, List.map_cons, List.map_nil, hr, Int.mul_one] at h
  rw [h]; push_cast; grind

theorem evalB_dB_G (mul : Fin n → Fin n → Fin n) (e : Fin n)
    (hassoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)) (hr : ∀ a, mul a e = a)
    (F : Fin n → List (Fin n) → Rat) (x : BChain n) :
    evalB F (dB mul x) =
      evalB (fun g u => evalB (fun g' v => F (mul g g') v) (dB mul [(1, e, u)])) x := by
  rw [evalB_dB_lin]
  exact evalB_congr _ _ _ fun t _ => evalB_dB_e mul e hassoc hr F _ _

/-- `∂∂` on `g[u]` is `g` acting on `∂∂[u]`. -/
theorem evalB_ddB_e (mul : Fin n → Fin n → Fin n) (e : Fin n)
    (hassoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)) (hr : ∀ a, mul a e = a)
    (F : Fin n → List (Fin n) → Rat) (g : Fin n) (u : List (Fin n)) :
    evalB F (dB mul (dB mul [(1, g, u)])) =
      evalB (fun g' v => F (mul g g') v) (dB mul (dB mul [(1, e, u)])) := by
  have h1 := evalB_dB_lin mul F (dB mul [(1, g, u)])
  have h2 := evalB_dB_e mul e hassoc hr (fun g u => evalB F (dB mul [(1, g, u)])) g u
  have h3 := evalB_dB_lin mul (fun g' v => F (mul g g') v) (dB mul [(1, e, u)])
  rw [h1, h2, h3]
  apply evalB_congr
  intro t _
  have h4 := evalB_dB_e mul e hassoc hr F (mul g t.2.1) t.2.2
  have h5 := evalB_dB_e mul e hassoc hr (fun g' v => F (mul g g') v) t.2.1 t.2.2
  rw [h4, h5]
  apply evalB_congr
  intro s _
  simp only [hassoc]

/-- The empty symbol does not occur in `∂[a|v]` with total coefficient other than `0`. -/
theorem atEmpty_dB (mul : Fin n → Fin n → Fin n) (k : Rat) (a : Fin n) (v : List (Fin n)) :
    evalB (fun _ u => atEmpty k u) (dB mul [(1, a, v)]) = 0 := by
  match v with
  | [] => simp [dB, evalB_nil]
  | [b] => simp [dB, bdTail, evalB_cons, evalB_nil, atEmpty] <;> grind
  | b :: c :: w =>
    simp only [dB, bdTail, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons]
    rw [evalB_cons, evalB_cons, evalB_faces, tailSum_neg]
    simp only [atEmpty]
    rw [tailSum_zero]; grind

/-- **`∂∂ = 0` on the bar resolution**, from the bar contraction (`dB_sB`), by induction on the
symbol. -/
theorem bar_dd (mul : Fin n → Fin n → Fin n) (e : Fin n)
    (hassoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)) (hl : ∀ a, mul e a = a)
    (hr : ∀ a, mul a e = a) :
    ∀ (u : List (Fin n)) (g : Fin n) (F : Fin n → List (Fin n) → Rat),
      evalB F (dB mul (dB mul [(1, g, u)])) = 0 := by
  intro u
  induction u with
  | nil => intro g F; simp [dB, evalB_nil]
  | cons a v ih =>
    intro g F
    rw [evalB_ddB_e mul e hassoc hr]
    generalize (fun g' v => F (mul g g') v) = F
    have hy : [((1 : Int), e, a :: v)] = sB e [(1, a, v)] := rfl
    rw [hy, evalB_dB_lin]
    have h1 := dB_sB mul e hl (fun g u => evalB F (dB mul [(1, g, u)])) [(1, a, v)]
    have h2 := dB_sB mul e hl F (dB mul [(1, a, v)])
    have h3 : evalB F (sB e (dB mul (dB mul [(1, a, v)]))) = 0 := by
      rw [evalB_sB]; exact ih a _
    have h4 : evalB (fun g u => evalB F (dB mul [(1, g, u)])) (sB e (dB mul [(1, a, v)])) =
        evalB F (dB mul (sB e (dB mul [(1, a, v)]))) := (evalB_dB_lin mul F _).symm
    have h5 : evalB (fun _ u => atEmpty (evalB F (dB mul [(1, e, [])])) u) [(1, a, v)] = 0 := by
      rw [evalB_single]
      cases v with
      | nil => simp [dB, evalB_nil, atEmpty]
      | cons _ _ => simp [atEmpty]
    have h6 := atEmpty_dB mul (F e []) a v
    rw [evalB_single] at h1
    rw [h5] at h1
    push_cast at h1
    grind

theorem bar_dd_eq (mul : Fin n → Fin n → Fin n) (e : Fin n)
    (hassoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)) (hl : ∀ a, mul e a = a)
    (hr : ∀ a, mul a e = a) (F : Fin n → List (Fin n) → Rat) (x : BChain n) :
    evalB F (dB mul (dB mul x)) = 0 := by
  rw [evalB_dB_lin, evalB_dB_lin]
  rw [evalB_congr _ (fun _ _ => 0)]
  · exact evalB_zero _
  · intro t _
    have h := bar_dd mul e hassoc hl hr t.2.2 t.2.1 F
    rw [evalB_dB_lin] at h
    exact h

/-! ## Symbol lengths -/

theorem bdTail_length (mul : Fin n → Fin n → Fin n) :
    ∀ (u : List (Fin n)) (s : Int × List (Fin n)), s ∈ bdTail mul u → s.2.length + 1 = u.length := by
  intro u
  induction u with
  | nil => intro s hs; simp [bdTail] at hs
  | cons a v ih =>
    intro s hs
    match v, ih with
    | [], _ => simp [bdTail] at hs; subst hs; rfl
    | b :: rest, ih =>
      simp only [bdTail, List.mem_cons, List.mem_map] at hs
      rcases hs with rfl | ⟨s', hs', rfl⟩
      · simp
      · have := ih s' (by simpa [bdTail] using hs'); simp at this ⊢; omega

theorem dB_length (mul : Fin n → Fin n → Fin n) (c : Int) (g : Fin n) (u : List (Fin n)) :
    ∀ t ∈ dB mul [(c, g, u)], t.2.2.length + 1 = u.length := by
  intro t ht
  match u with
  | [] => simp [dB] at ht
  | a :: rest =>
    simp only [dB, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons,
      List.mem_map] at ht
    rcases ht with rfl | ⟨s, hs, rfl⟩
    · simp
    · exact bdTail_length mul _ s hs

/-! ## Linear algebra of chains of `P` -/

theorem evalP_single (F : Fin n → Nat → Rat) (c : Int) (g : Fin n) (j : Nat) :
    evalP F [(c, g, j)] = c * F g j := by
  rw [evalP_cons, evalP_nil]; grind

theorem evalP_sub (F G : Fin n → Nat → Rat) (x : PChain n) :
    evalP (fun g j => F g j - G g j) x = evalP F x - evalP G x := by
  induction x with
  | nil => simp only [evalP_nil]; grind
  | cons t x ih => rw [evalP_cons, evalP_cons, evalP_cons, ih]; grind

theorem evalP_add (F G : Fin n → Nat → Rat) (x : PChain n) :
    evalP (fun g j => F g j + G g j) x = evalP F x + evalP G x := by
  induction x with
  | nil => simp only [evalP_nil]; grind
  | cons t x ih => rw [evalP_cons, evalP_cons, evalP_cons, ih]; grind

theorem evalP_zero (x : PChain n) : evalP (fun _ _ => 0) x = 0 := by
  induction x with
  | nil => exact evalP_nil _
  | cons t x ih => rw [evalP_cons, ih]; grind

theorem evalP_int (F : Fin n → Nat → Rat) (x : PChain n)
    (h : ∀ t ∈ x, ∃ m : Int, F t.2.1 t.2.2 = m) : ∃ m : Int, evalP F x = m := by
  induction x with
  | nil => exact ⟨0, by simp [evalP_nil]⟩
  | cons t x ih =>
    obtain ⟨M, hM⟩ := ih fun s hs => h s (List.mem_cons_of_mem _ hs)
    obtain ⟨m, hm⟩ := h t (List.mem_cons_self ..)
    exact ⟨t.1 * m + M, by rw [evalP_cons, hm, hM]; push_cast; rfl⟩

theorem evalP_dP_sigP (mul : Fin n → Fin n → Fin n) (D : Nat → Nat → PChain n)
    (S : Nat → Fin n → Nat → PChain n) (k : Nat) (F : Fin n → Nat → Rat) (y : PChain n) :
    evalP F (dP mul D k (sigP S k y)) = evalP (fun g j => evalP F (dP mul D k (S k g j))) y := by
  rw [evalP_dP, evalP_sigP]
  apply evalP_congr
  intro t _
  rw [evalP_dP]

theorem evalP_sigP_dP (mul : Fin n → Fin n → Fin n) (D : Nat → Nat → PChain n)
    (S : Nat → Fin n → Nat → PChain n) (k : Nat) (F : Fin n → Nat → Rat) (y : PChain n) :
    evalP F (sigP S k (dP mul D k y)) =
      evalP (fun g j => evalP F (sigP S k (dP mul D k [(1, g, j)]))) y := by
  rw [evalP_sigP, evalP_dP]
  apply evalP_congr
  intro t _
  rw [evalP_sigP, evalP_dP, evalP_single]; push_cast; grind

/-! ## The comparison map `ψ : B → P`, built with `σ` -/

/-- A `ℤG`-linear map `B → P` from its values on the symbols `[u]`. -/
def psiB (mul : Fin n → Fin n → Fin n) (Ψk : List (Fin n) → PChain n) (x : BChain n) :
    PChain n :=
  x.flatMap fun t => actP mul t.1 t.2.1 (Ψk t.2.2)

theorem evalP_psiB (mul : Fin n → Fin n → Fin n) (Ψk : List (Fin n) → PChain n)
    (F : Fin n → Nat → Rat) (x : BChain n) :
    evalP F (psiB mul Ψk x) = evalB (fun g u => evalP (fun g' i => F (mul g g') i) (Ψk u)) x := by
  induction x with
  | nil => simp [psiB, evalP_nil, evalB_nil]
  | cons t x ih =>
    simp only [psiB, List.flatMap_cons] at ih ⊢
    rw [evalP_append, evalP_actP, ih, evalB_cons]

/-- `ψ([ ]) = e₀`, `ψ([u]) = σ(ψ(∂[u]))`. -/
def Psi (mul : Fin n → Fin n → Fin n) (e : Fin n) (S : Nat → Fin n → Nat → PChain n) :
    Nat → List (Fin n) → PChain n
  | 0, _ => [(1, e, 0)]
  | k + 1, u => sigP S k (psiB mul (Psi mul e S k) (dB mul [(1, e, u)]))

theorem Psi_index (mul : Fin n → Fin n → Fin n) (e : Fin n) (r : Nat → Nat)
    (S : Nat → Fin n → Nat → PChain n) (hr0 : r 0 = 1)
    (hS : ∀ k g j, j < r k → ∀ t ∈ S k g j, t.2.2 < r (k + 1)) :
    ∀ k u, ∀ t ∈ Psi mul e S k u, t.2.2 < r k := by
  intro k
  induction k with
  | zero => intro u t ht; simp [Psi] at ht; subst ht; simp [hr0]
  | succ k ih =>
    intro u t ht
    simp only [Psi, sigP, psiB, actP, List.mem_flatMap, List.mem_map] at ht
    obtain ⟨a, ⟨p, -, q, hq, rfl⟩, s', hs', rfl⟩ := ht
    exact hS k _ _ (ih _ q hq) s' hs'

/-- `d ψ` on `g[u]`, read through the values of `dψ` on the symbols. -/
theorem evalP_dP_psiB (mul : Fin n → Fin n → Fin n)
    (hassoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)) (D : Nat → Nat → PChain n) (k : Nat)
    (Ψk : List (Fin n) → PChain n) (G : Fin n → Nat → Rat) (x : BChain n) :
    evalP G (dP mul D k (psiB mul Ψk x)) =
      evalB (fun g u => evalP (fun h i => G (mul g h) i) (dP mul D k (Ψk u))) x := by
  rw [evalP_dP, evalP_psiB]
  apply evalB_congr
  intro t _
  rw [evalP_dP]
  apply evalP_congr
  intro s _
  apply evalP_congr
  intro s' _
  rw [hassoc]

/-- `ψ ∂` on a chain, read through the values of `ψ ∂` on the symbols. -/
theorem evalP_psiB_dB (mul : Fin n → Fin n → Fin n) (e : Fin n)
    (hassoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)) (hr : ∀ a, mul a e = a)
    (Ψk : List (Fin n) → PChain n) (G : Fin n → Nat → Rat) (x : BChain n) :
    evalP G (psiB mul Ψk (dB mul x)) =
      evalB (fun g v => evalP (fun h i => G (mul g h) i) (psiB mul Ψk (dB mul [(1, e, v)]))) x := by
  rw [evalP_psiB, evalB_dB_G mul e hassoc hr]
  apply evalB_congr
  intro t _
  rw [evalP_psiB]
  apply evalB_congr
  intro s _
  apply evalP_congr
  intro s' _
  rw [hassoc]

section Psi

variable (mul : Fin n → Fin n → Fin n) (e : Fin n)
  (hassoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)) (hl : ∀ a, mul e a = a)
  (hr : ∀ a, mul a e = a) (r : Nat → Nat) (D : Nat → Nat → PChain n)
  (S : Nat → Fin n → Nat → PChain n) (hr0 : r 0 = 1)
  (hS : ∀ k g j, j < r k → ∀ t ∈ S k g j, t.2.2 < r (k + 1))
  (hc0 : ∀ g, EqP (dP mul D 0 (S 0 g 0) ++ [(1, e, 0)]) [(1, g, 0)])
  (hcs : ∀ k g j, k < 3 → j < r (k + 1) →
      EqP (dP mul D (k + 1) (S (k + 1) g j) ++ sigP S k (dP mul D k [(1, g, j)])) [(1, g, j)])
include hassoc hl hr hr0 hS hc0 hcs

/-- **`ψ` is a chain map through degree `4`**: `d ψ[u] = ψ ∂[u]` for `[u]` of length `k + 1 ≤ 4`. -/
theorem Psi_chain : ∀ k, k < 4 → ∀ u : List (Fin n), u.length = k + 1 → ∀ F,
    evalP F (dP mul D k (Psi mul e S (k + 1) u)) =
      evalP F (psiB mul (Psi mul e S k) (dB mul [(1, e, u)])) := by
  intro k
  induction k with
  | zero =>
    intro _ u hu F
    match u, hu with
    | [a], _ =>
      rw [show Psi mul e S (0 + 1) [a] =
        sigP S 0 (psiB mul (Psi mul e S 0) (dB mul [(1, e, [a])])) from rfl, evalP_dP_sigP]
      rw [evalP_congr _ (fun g j => F g j - F e 0 * 1)]
      · rw [evalP_sub, evalP_const]
        have h1 : evalP (fun _ _ => 1) (psiB mul (Psi mul e S 0) (dB mul [(1, e, [a])])) = 0 := by
          rw [evalP_psiB]
          simp [Psi, dB, bdTail, evalB_cons, evalB_nil, evalP_cons, evalP_nil]
          grind
        rw [h1]; grind
      · intro t ht
        have hj := Psi_index mul e r S hr0 hS
        simp only [psiB, actP, List.mem_flatMap, List.mem_map] at ht
        obtain ⟨p, -, q, hq, rfl⟩ := ht
        have hq0 : q.2.2 = 0 := by have := hj 0 _ q hq; omega
        have h := hc0 (mul p.2.1 q.2.1) F
        rw [evalP_append, evalP_single, evalP_single] at h
        simp only [hq0]
        push_cast at h ⊢
        grind
  | succ k ih =>
    intro hk u hu F
    rw [show Psi mul e S (k + 1 + 1) u =
      sigP S (k + 1) (psiB mul (Psi mul e S (k + 1)) (dB mul [(1, e, u)])) from rfl,
      evalP_dP_sigP]
    generalize hy : psiB mul (Psi mul e S (k + 1)) (dB mul [(1, e, u)]) = y
    rw [evalP_congr _ (fun g j => F g j - evalP F (sigP S k (dP mul D k [(1, g, j)])))]
    · rw [evalP_sub, ← evalP_sigP_dP]
      have h0 : evalP F (sigP S k (dP mul D k y)) = 0 := by
        rw [evalP_sigP, ← hy, evalP_dP_psiB mul hassoc]
        rw [evalB_congr _ (fun g v => evalP (fun h i => evalP F (S k (mul g h) i))
          (psiB mul (Psi mul e S k) (dB mul [(1, e, v)])))]
        · rw [← evalP_psiB_dB mul e hassoc hr (Psi mul e S k) (fun h i => evalP F (S k h i)),
            evalP_psiB]
          exact bar_dd_eq mul e hassoc hl hr _ _
        · intro t ht
          have hlen := dB_length mul 1 e u t ht
          exact ih (by omega) t.2.2 (by omega) _
      rw [h0]; grind
    · intro t ht
      have hj : t.2.2 < r (k + 1) := by
        rw [← hy] at ht
        simp only [psiB, actP, List.mem_flatMap, List.mem_map] at ht
        obtain ⟨p, -, q, hq, rfl⟩ := ht
        exact Psi_index mul e r S hr0 hS _ _ q hq
      have h := hcs k t.2.1 t.2.2 (by omega) hj F
      rw [evalP_append, evalP_single] at h
      push_cast at h
      grind

end Psi

/-! ## The homotopy `h : id ≃ φψ` on the bar resolution, built with the bar contraction -/

/-- `−x`. -/
def negB (x : BChain n) : BChain n := x.map fun t => (-t.1, t.2)

theorem evalB_negB (F : Fin n → List (Fin n) → Rat) (x : BChain n) :
    evalB F (negB x) = - evalB F x := by
  induction x with
  | nil => simp only [negB, List.map_nil, evalB_nil]; grind
  | cons t x ih =>
    simp only [negB, List.map_cons] at ih ⊢
    rw [evalB_cons, evalB_cons, ih]; push_cast; grind

theorem evalB_sub (F G : Fin n → List (Fin n) → Rat) (x : BChain n) :
    evalB (fun g u => F g u - G g u) x = evalB F x - evalB G x := by
  induction x with
  | nil => simp only [evalB_nil]; grind
  | cons t x ih => rw [evalB_cons, evalB_cons, evalB_cons, ih]; grind

theorem evalB_add (F G : Fin n → List (Fin n) → Rat) (x : BChain n) :
    evalB (fun g u => F g u + G g u) x = evalB F x + evalB G x := by
  induction x with
  | nil => simp only [evalB_nil]; grind
  | cons t x ih => rw [evalB_cons, evalB_cons, evalB_cons, ih]; grind

/-- A `ℤG`-linear map `B → B` from its values on the symbols `[u]`. -/
def hB (mul : Fin n → Fin n → Fin n) (Hk : List (Fin n) → BChain n) (x : BChain n) : BChain n :=
  x.flatMap fun t => actB mul t.1 t.2.1 (Hk t.2.2)

theorem evalB_hB (mul : Fin n → Fin n → Fin n) (Hk : List (Fin n) → BChain n)
    (F : Fin n → List (Fin n) → Rat) (x : BChain n) :
    evalB F (hB mul Hk x) = evalB (fun g u => evalB (fun g' v => F (mul g g') v) (Hk u)) x := by
  induction x with
  | nil => simp [hB, evalB_nil]
  | cons t x ih =>
    simp only [hB, List.flatMap_cons] at ih ⊢
    rw [evalB_append, evalB_actB, ih, evalB_cons]

theorem evalB_dB_hB (mul : Fin n → Fin n → Fin n)
    (hassoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)) (Hk : List (Fin n) → BChain n)
    (F : Fin n → List (Fin n) → Rat) (x : BChain n) :
    evalB F (dB mul (hB mul Hk x)) =
      evalB (fun g u => evalB (fun g' v => F (mul g g') v) (dB mul (Hk u))) x := by
  induction x with
  | nil => simp [hB, dB, evalB_nil]
  | cons t x ih =>
    simp only [hB, List.flatMap_cons] at ih ⊢
    rw [dB_append, evalB_append, evalB_dB_actB mul hassoc, ih, evalB_cons]

theorem evalB_dB_negB (mul : Fin n → Fin n → Fin n) (F : Fin n → List (Fin n) → Rat)
    (x : BChain n) : evalB F (dB mul (negB x)) = - evalB F (dB mul x) := by
  rw [evalB_dB_lin, evalB_dB_lin, evalB_negB]

/-- `z[u] = [u] − φψ[u] − h∂[u]`, the chain the bar contraction takes to `h[u]`. -/
def Zof (mul : Fin n → Fin n → Fin n) (e : Fin n) (Φk : Nat → BChain n)
    (Ψk : List (Fin n) → PChain n) (Hp : List (Fin n) → BChain n) (u : List (Fin n)) :
    BChain n :=
  [(1, e, u)] ++ negB (phiP mul Φk (Ψk u)) ++ negB (hB mul Hp (dB mul [(1, e, u)]))

theorem evalB_Zof (mul : Fin n → Fin n → Fin n) (e : Fin n) (Φk : Nat → BChain n)
    (Ψk : List (Fin n) → PChain n) (Hp : List (Fin n) → BChain n) (u : List (Fin n))
    (F : Fin n → List (Fin n) → Rat) :
    evalB F (Zof mul e Φk Ψk Hp u) =
      F e u - evalB F (phiP mul Φk (Ψk u)) - evalB F (hB mul Hp (dB mul [(1, e, u)])) := by
  rw [Zof, evalB_append, evalB_append, evalB_negB, evalB_negB, evalB_single]; push_cast; grind

theorem evalB_dB_Zof (mul : Fin n → Fin n → Fin n) (e : Fin n) (Φk : Nat → BChain n)
    (Ψk : List (Fin n) → PChain n) (Hp : List (Fin n) → BChain n) (u : List (Fin n))
    (F : Fin n → List (Fin n) → Rat) :
    evalB F (dB mul (Zof mul e Φk Ψk Hp u)) =
      evalB F (dB mul [(1, e, u)]) - evalB F (dB mul (phiP mul Φk (Ψk u))) -
        evalB F (dB mul (hB mul Hp (dB mul [(1, e, u)]))) := by
  rw [Zof, dB_append, dB_append, evalB_append, evalB_append, evalB_dB_negB, evalB_dB_negB]; grind

/-- `h_k`: `h[u] = s(z[u])`. -/
def Hom (mul : Fin n → Fin n → Fin n) (e : Fin n) (Φ : Nat → Nat → BChain n)
    (S : Nat → Fin n → Nat → PChain n) : Nat → List (Fin n) → BChain n
  | 0, u => sB e (Zof mul e (Φ 0) (Psi mul e S 0) (fun _ => []) u)
  | k + 1, u => sB e (Zof mul e (Φ (k + 1)) (Psi mul e S (k + 1)) (Hom mul e Φ S k) u)

/-- `h_{k−1}`, with `h_{−1} = 0`. -/
def Hprev (mul : Fin n → Fin n → Fin n) (e : Fin n) (Φ : Nat → Nat → BChain n)
    (S : Nat → Fin n → Nat → PChain n) : Nat → List (Fin n) → BChain n
  | 0 => fun _ => []
  | k + 1 => Hom mul e Φ S k

theorem Hom_eq (mul : Fin n → Fin n → Fin n) (e : Fin n) (Φ : Nat → Nat → BChain n)
    (S : Nat → Fin n → Nat → PChain n) (k : Nat) (u : List (Fin n)) :
    Hom mul e Φ S k u = sB e (Zof mul e (Φ k) (Psi mul e S k) (Hprev mul e Φ S k) u) := by
  cases k <;> rfl

theorem mem_Zof (mul : Fin n → Fin n → Fin n) (e : Fin n) (Φk : Nat → BChain n)
    (Ψk : List (Fin n) → PChain n) (Hp : List (Fin n) → BChain n) (u : List (Fin n))
    (t : Int × Fin n × List (Fin n)) (h : t ∈ Zof mul e Φk Ψk Hp u) :
    t.2.2 = u ∨ (∃ s ∈ Ψk u, ∃ w ∈ Φk s.2.2, t.2.2 = w.2.2) ∨
      (∃ v ∈ dB mul [(1, e, u)], ∃ w ∈ Hp v.2.2, t.2.2 = w.2.2) := by
  simp only [Zof, negB, phiP, hB, actB, List.mem_append, List.mem_cons, List.mem_map,
    List.mem_flatMap, List.not_mem_nil, or_false] at h
  rcases h with (rfl | ⟨a, ⟨s, hs, w, hw, rfl⟩, rfl⟩) | ⟨a, ⟨v, hv, w, hw, rfl⟩, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨s, hs, w, hw, rfl⟩)
  · exact Or.inr (Or.inr ⟨v, hv, w, hw, rfl⟩)

section Hom

variable (mul : Fin n → Fin n → Fin n) (e : Fin n) (r : Nat → Nat)
  (S : Nat → Fin n → Nat → PChain n) (Φ : Nat → Nat → BChain n) (hr0 : r 0 = 1)
  (hS : ∀ k g j, j < r k → ∀ t ∈ S k g j, t.2.2 < r (k + 1))
  (hΦlen : ∀ k j, j < r k → ∀ t ∈ Φ k j, t.2.2.length = k)
include hr0 hS hΦlen

theorem Zof_length (k : Nat) (Hp : List (Fin n) → BChain n)
    (hp : ∀ v : List (Fin n), v.length + 1 = k → ∀ w ∈ Hp v, w.2.2.length = k)
    (u : List (Fin n)) (hu : u.length = k) :
    ∀ t ∈ Zof mul e (Φ k) (Psi mul e S k) Hp u, t.2.2.length = k := by
  intro t ht
  rcases mem_Zof mul e _ _ _ u t ht with h | ⟨s, hs, w, hw, h⟩ | ⟨v, hv, w, hw, h⟩
  · rw [h, hu]
  · rw [h]; exact hΦlen k _ (Psi_index mul e r S hr0 hS k u s hs) w hw
  · rw [h]; exact hp v.2.2 (by have := dB_length mul 1 e u v hv; omega) w hw

theorem Hom_length : ∀ k (u : List (Fin n)), u.length = k →
    ∀ t ∈ Hom mul e Φ S k u, t.2.2.length = k + 1 := by
  intro k
  induction k with
  | zero =>
    intro u hu t ht
    rw [Hom_eq] at ht
    simp only [sB, List.mem_map] at ht
    obtain ⟨s, hs, rfl⟩ := ht
    have := Zof_length mul e r S Φ hr0 hS hΦlen 0 _ (fun v _ w hw => by simp [Hprev] at hw) u hu
      s hs
    simp [this]
  | succ k ih =>
    intro u hu t ht
    rw [Hom_eq] at ht
    simp only [sB, List.mem_map] at ht
    obtain ⟨s, hs, rfl⟩ := ht
    have := Zof_length mul e r S Φ hr0 hS hΦlen (k + 1) _
      (fun v hv w hw => ih v (by omega) w hw) u hu s hs
    simp [this]

end Hom

theorem lin_single (mul : Fin n → Fin n → Fin n) (e : Fin n) (hr : ∀ a, mul a e = a)
    (G : Fin n → List (Fin n) → Rat) (x : BChain n) :
    evalB (fun g v => evalB (fun g' w => G (mul g g') w) [(1, e, v)]) x = evalB G x := by
  apply evalB_congr
  intro t _
  rw [evalB_single, hr]; push_cast; grind

theorem lin_phipsi (mul : Fin n → Fin n → Fin n)
    (hassoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)) (Φk : Nat → BChain n)
    (Ψk : List (Fin n) → PChain n) (G : Fin n → List (Fin n) → Rat) (x : BChain n) :
    evalB (fun g v => evalB (fun g' w => G (mul g g') w) (phiP mul Φk (Ψk v))) x =
      evalB G (phiP mul Φk (psiB mul Ψk x)) := by
  rw [evalB_phiP, evalP_psiB]
  apply evalB_congr
  intro t _
  rw [evalB_phiP]
  apply evalP_congr
  intro s _
  apply evalB_congr
  intro s' _
  rw [hassoc]

theorem lin_hdB (mul : Fin n → Fin n → Fin n) (e : Fin n)
    (hassoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)) (hr : ∀ a, mul a e = a)
    (Hp : List (Fin n) → BChain n) (G : Fin n → List (Fin n) → Rat) (x : BChain n) :
    evalB (fun g v => evalB (fun g' w => G (mul g g') w) (hB mul Hp (dB mul [(1, e, v)]))) x =
      evalB G (hB mul Hp (dB mul x)) := by
  rw [evalB_hB, evalB_dB_G mul e hassoc hr]
  apply evalB_congr
  intro t _
  rw [evalB_hB]
  apply evalB_congr
  intro s _
  apply evalB_congr
  intro s' _
  rw [hassoc]

theorem evalB_atEmpty_zero (c : Rat) (z : BChain n) (h : ∀ t ∈ z, t.2.2 ≠ []) :
    evalB (fun _ u => atEmpty c u) z = 0 := by
  rw [evalB_congr _ (fun _ _ => 0)]
  · exact evalB_zero _
  · intro t ht
    have := h t ht
    revert this
    cases t.2.2 with
    | nil => intro h'; exact absurd rfl h'
    | cons _ _ => intro _; rfl

section Chain

variable (mul : Fin n → Fin n → Fin n) (e : Fin n)
  (hassoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)) (hl : ∀ a, mul e a = a)
  (hr : ∀ a, mul a e = a) (r : Nat → Nat) (D : Nat → Nat → PChain n)
  (S : Nat → Fin n → Nat → PChain n) (Φ : Nat → Nat → BChain n) (hr0 : r 0 = 1)
  (hS : ∀ k g j, j < r k → ∀ t ∈ S k g j, t.2.2 < r (k + 1))
  (hc0 : ∀ g, EqP (dP mul D 0 (S 0 g 0) ++ [(1, e, 0)]) [(1, g, 0)])
  (hcs : ∀ k g j, k < 3 → j < r (k + 1) →
      EqP (dP mul D (k + 1) (S (k + 1) g j) ++ sigP S k (dP mul D k [(1, g, j)])) [(1, g, j)])
  (hΦ0 : EqB (Φ 0 0) [(1, e, [])])
  (hΦlen : ∀ k j, j < r k → ∀ t ∈ Φ k j, t.2.2.length = k)
  (hΦ : ∀ k j, k < 4 → j < r (k + 1) → EqB (dB mul (Φ (k + 1) j)) (phiP mul (Φ k) (D k j)))

include hassoc hΦ in
/-- `∂φ = φd` on a chain of `P_{k+1}`. -/
theorem dB_phiP_chain (k : Nat) (hk : k < 4) (y : PChain n) (hy : ∀ t ∈ y, t.2.2 < r (k + 1))
    (G : Fin n → List (Fin n) → Rat) :
    evalB G (dB mul (phiP mul (Φ (k + 1)) y)) = evalB G (phiP mul (Φ k) (dP mul D k y)) := by
  rw [evalB_dB_phiP mul hassoc, evalB_phiP, evalP_dP]
  apply evalP_congr
  intro t ht
  rw [hΦ k t.2.2 hk (hy t ht) _, evalB_phiP]
  apply evalP_congr
  intro s _
  apply evalB_congr
  intro s' _
  rw [hassoc]

include hassoc hl hr hr0 hS hc0 hcs hΦ0 hΦlen hΦ in
/-- **`∂h + h∂ = id − φψ` through degree `4`**: `∂h[u] = z[u]` for `[u]` of length `k ≤ 4`. -/
theorem Hom_chain : ∀ k, k ≤ 4 → ∀ u : List (Fin n), u.length = k → ∀ F,
    evalB F (dB mul (Hom mul e Φ S k u)) =
      evalB F (Zof mul e (Φ k) (Psi mul e S k) (Hprev mul e Φ S k) u) := by
  have key : ∀ z : BChain n, (∀ G, evalB G (dB mul z) = 0) →
      (∀ c, evalB (fun _ u => atEmpty c u) z = 0) →
      ∀ F, evalB F (dB mul (sB e z)) = evalB F z := by
    intro z h1 h2 F
    have h := dB_sB mul e hl F z
    rw [evalB_sB, h1, h2] at h
    grind
  intro k
  induction k with
  | zero =>
    intro _ u hu F
    match u, hu with
    | [], _ =>
      rw [Hom_eq]
      have hz : ∀ G, evalB G (Zof mul e (Φ 0) (Psi mul e S 0) (Hprev mul e Φ S 0) []) = 0 := by
        intro G
        rw [evalB_Zof, evalB_phiP,
          show hB mul (Hprev mul e Φ S 0) (dB mul [(1, e, [])]) = [] from rfl, evalB_nil,
          show Psi mul e S 0 [] = [(1, e, 0)] from rfl, evalP_single, hΦ0 _, evalB_single, hl]
        push_cast; grind
      apply key
      · intro G; rw [evalB_dB_lin]; exact hz _
      · intro c; exact hz _
  | succ k ih =>
    intro hk u hu F
    rw [Hom_eq]
    apply key
    · intro G
      rw [evalB_dB_Zof]
      simp only [Hprev]
      rw [dB_phiP_chain mul hassoc r D Φ hΦ k (by omega) (Psi mul e S (k + 1) u)
        (Psi_index mul e r S hr0 hS (k + 1) u) G]
      rw [evalB_phiP, Psi_chain mul e hassoc hl hr r D S hr0 hS hc0 hcs k (by omega) u
        (by omega), ← evalB_phiP]
      rw [evalB_dB_hB mul hassoc]
      rw [evalB_congr (fun g v => evalB (fun g' w => G (mul g g') w) (dB mul (Hom mul e Φ S k v)))
        (fun g v =>
          evalB (fun g' w => G (mul g g') w) [(1, e, v)] -
          evalB (fun g' w => G (mul g g') w) (phiP mul (Φ k) (Psi mul e S k v)) -
          evalB (fun g' w => G (mul g g') w) (hB mul (Hprev mul e Φ S k) (dB mul [(1, e, v)])))]
      · rw [evalB_sub, evalB_sub, lin_single mul e hr, lin_phipsi mul hassoc,
          lin_hdB mul e hassoc hr, evalB_hB, bar_dd_eq mul e hassoc hl hr]
        grind
      · intro t ht
        rw [ih (by omega) t.2.2 (by have := dB_length mul 1 e u t ht; omega), evalB_Zof,
          evalB_single]
        push_cast; grind
    · intro c
      apply evalB_atEmpty_zero
      intro t ht
      have := Zof_length mul e r S Φ hr0 hS hΦlen (k + 1) (Hprev mul e Φ S (k + 1))
        (fun v hv w hw => Hom_length mul e r S Φ hr0 hS hΦlen k v (by omega) w hw) u hu t ht
      intro h
      rw [h] at this
      simp at this

end Chain

/-! ## The comparison theorem in degree `4` -/

/-- **Brown, *Cohomology of Groups*, I.7 and III.1, in degree `4` with coefficients `ℚ/ℤ`, proved**:
for every finite group, every free resolution with a contracting homotopy through `P₃` and every
chain map `φ : P → B` over the identity through degree `4`, a bar `4`-cocycle whose pullback is a
coboundary of `P` is a coboundary. The cited `Cited.Comparison.ComparisonH4` is a theorem. -/
theorem comparisonH4 (mul : Fin n → Fin n → Fin n) (e : Fin n) : ComparisonH4 mul e := by
  intro r D S Φ hassoc hunit _ hr0 _ _ _ hS hc0 hcs hΦ0 hΦlen hΦ f hf hpull
  obtain ⟨η, hη⟩ := hpull
  have hl : ∀ a, mul e a = a := fun a => (hunit a).1
  have hr : ∀ a, mul a e = a := fun a => (hunit a).2
  refine ⟨fun a b c => evalP (fun _ i => η i) (Psi mul e S 3 [a, b, c]) +
    ev4 f (Hom mul e Φ S 3 [a, b, c]), ?_⟩
  intro a b c d _ _ _ _
  have hC := Hom_chain mul e hassoc hl hr r D S Φ hr0 hS hc0 hcs hΦ0 hΦlen hΦ 4 (by omega)
    [a, b, c, d] rfl (fun _ w => f4 f w)
  rw [evalB_Zof] at hC
  simp only [Hprev] at hC
  obtain ⟨m1, hm1⟩ := ev4_dB_int mul f hf (Hom mul e Φ S 4 [a, b, c, d])
    (Hom_length mul e r S Φ hr0 hS hΦlen 4 _ rfl)
  have hphi : evalB (fun _ w => f4 f w) (phiP mul (Φ 4) (Psi mul e S 4 [a, b, c, d])) =
      evalP (fun _ i => ev4 f (Φ 4 i)) (Psi mul e S 4 [a, b, c, d]) := by
    rw [evalB_phiP]; rfl
  obtain ⟨m2, hm2⟩ := evalP_int (fun _ i => ev4 f (Φ 4 i) - evalP (fun _ i' => η i') (D 3 i))
    (Psi mul e S 4 [a, b, c, d])
    (fun t ht => hη t.2.2 (Psi_index mul e r S hr0 hS 4 _ t ht))
  rw [evalP_sub] at hm2
  have hdη : evalP (fun _ i => evalP (fun _ i' => η i') (D 3 i)) (Psi mul e S 4 [a, b, c, d]) =
      evalB (fun _ v => evalP (fun _ i => η i) (Psi mul e S 3 v)) (dB mul [(1, e, [a, b, c, d])]) := by
    have h := evalP_dP mul D 3 (fun _ i => η i) (Psi mul e S 4 [a, b, c, d])
    rw [← h, Psi_chain mul e hassoc hl hr r D S hr0 hS hc0 hcs 3 (by omega) _ rfl, evalP_psiB]
  have hh : evalB (fun _ w => f4 f w) (hB mul (Hom mul e Φ S 3) (dB mul [(1, e, [a, b, c, d])])) =
      evalB (fun _ v => ev4 f (Hom mul e Φ S 3 v)) (dB mul [(1, e, [a, b, c, d])]) := by
    rw [evalB_hB]; rfl
  have hβ := evalB_add (fun _ v => evalP (fun _ i => η i) (Psi mul e S 3 v))
    (fun _ v => ev4 f (Hom mul e Φ S 3 v)) (dB mul [(1, e, [a, b, c, d])])
  have hcob : ∀ β : List (Fin n) → Rat, evalB (fun _ v => β v) (dB mul [(1, e, [a, b, c, d])]) =
      cob3 mul (fun a b c => β [a, b, c]) a b c d := by
    intro β
    simp only [dB, bdTail, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
      List.append_nil, evalB_cons, evalB_nil, cob3, hl]
    push_cast; grind
  rw [← hcob (fun v => evalP (fun _ i => η i) (Psi mul e S 3 v) + ev4 f (Hom mul e Φ S 3 v))]
  refine ⟨m1 + m2, ?_⟩
  rw [hphi, hh] at hC
  rw [hdη] at hm2
  rw [hβ]
  simp only [ev4, f4] at hC hm1 hm2 ⊢
  push_cast
  grind

/-! ## `Q₈ × ℤ/2`: the theorems that took the comparison theorem, with no hypothesis -/

section Quaternion

open ObeliskV6.Bridges.QuaternionFourClass (G gmul om xa3 ya3 half4 univ Mi Mj)

/-- **`H⁴(Q₈ × ℤ/2; ℚ/ℤ)` is spanned by `ω, xa3/2, ya3/2`**, with no hypothesis. -/
theorem spanned_by_three : SpannedBy3 gmul (half4 om) (half4 xa3) (half4 ya3) :=
  QuaternionResolution.spanned_by_three (comparisonH4 gmul 0)

/-- **A `ℚ/ℤ` 4-cocycle trivial on `⟨i⟩ × ℤ/2` and on `⟨j⟩ × ℤ/2` is `0` or `ω`** up to a
coboundary, with no hypothesis. -/
theorem only_blind (f : G → G → G → G → Rat) (hf : CocycleQZ gmul f)
    (hi : TrivialOn gmul Mi f) (hj : TrivialOn gmul Mj f) :
    TrivialOn gmul univ f ∨ TrivialOn gmul univ (fun g h k l => f g h k l - half4 om g h k l) :=
  QuaternionResolution.only_blind (comparisonH4 gmul 0) f hf hi hj

/-- **An abelian-blind class whose wall reduction pairs to a non-integer is `ω`**, with no
hypothesis. -/
theorem forced_twist (f : G → G → G → G → Rat) (hf : CocycleQZ gmul f)
    (hi : TrivialOn gmul Mi f) (hj : TrivialOn gmul Mj f)
    (hs : ∀ M : Int, QuaternionDomainWall.sp f ≠ M) :
    TrivialOn gmul univ (fun g h k l => f g h k l - half4 om g h k l) :=
  QuaternionResolution.forced_twist (comparisonH4 gmul 0) f hf hi hj hs

/-- **An abelian-blind class whose wall reduction pairs to an integer is `0`**, with no
hypothesis. -/
theorem forced_zero (f : G → G → G → G → Rat) (hf : CocycleQZ gmul f)
    (hi : TrivialOn gmul Mi f) (hj : TrivialOn gmul Mj f)
    (hs : ∃ M : Int, QuaternionDomainWall.sp f = M) : TrivialOn gmul univ f :=
  QuaternionResolution.forced_zero (comparisonH4 gmul 0) f hf hi hj hs

/-- **The fusion 2-category of the boundary**, with neither Künneth nor the comparison theorem as
a hypothesis. -/
theorem boundary_two_category
    (isZero : List (Nat × Nat × Nat × Nat) → Prop) (hasQ8 : Prop)
    (hF : ObeliskV6.Cited.QuaternionEmbedding.FaddeevSymbols isZero)
    (hW : ObeliskV6.Cited.QuaternionEmbedding.WittQ8 isZero hasQ8)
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
  QuaternionResolution.boundary_two_category isZero hasQ8 hF hW (comparisonH4 gmul 0) morita hD
    centreEquiv hCe

end Quaternion

end ObeliskV6.Bridges.ComparisonTheorem

