import ObeliskV6.Bridges.ModularCover

/-!
# Join: a symmetry of the Farey tessellation is fixed by one triangle

Lean core only. Continues `Bridges.ModularCover` (`generate_SL2Z`: `T` and `U` generate
`SL(2, ℤ)`; the harmonic reflections from `{0, 1, ∞}` are the first steps of the Farey
tessellation), where the symmetry group of the tessellation was cited. Here the rigidity half is
proved.

**Choice.** A point of the boundary is a vector `u ∈ ℤ²` up to sign (`Same`); two points are
joined by a Farey edge when `det(u, w) = ±1` (`Adj`); a vertex is a vector with a partner of
determinant `1`. No gcd is used: a vertex is by definition an endpoint of an edge.

* `common_neighbours`: two joined points `a, b` (`det(a, b) = 1`) have exactly the two common
  neighbours `a + b` and `a − b`: the two Farey triangles on an edge.
* `sl2_preserves`: every integer matrix of determinant `1` keeps the edges.
* `rigidity`: a map of the points (well defined up to sign) that keeps the edges and is
  injective on points, and fixes
  `∞ = (1, 0)`, `0 = (0, 1)` and `1 = (1, 1)`, fixes every vertex. So a symmetry of the
  tessellation is determined by where it sends one triangle, and with `sl2_preserves` and
  `ModularCover.generate_SL2Z` (any oriented triangle is the image of `(∞, 0, 1)` under the
  matrix of its first two vertices) the orientation-preserving symmetries are `PSL(2, ℤ)`.
-/

namespace ObeliskV6.Bridges.FareyRigidity

open ObeliskV6.Forms.HarmonicQuadruple (M2)
open ObeliskV6.Bridges.ModularCover

abbrev V := Int × Int

def det (u w : V) : Int := u.1 * w.2 - u.2 * w.1

def add (u w : V) : V := (u.1 + w.1, u.2 + w.2)
def sub (u w : V) : V := (u.1 - w.1, u.2 - w.2)

/-- The same point of the boundary. -/
def Same (u w : V) : Prop := u = w ∨ u = (-w.1, -w.2)

/-- A Farey edge. -/
def Adj (u w : V) : Prop := det u w = 1 ∨ det u w = -1

theorem same_refl (u : V) : Same u u := Or.inl rfl

theorem same_symm {u w : V} (h : Same u w) : Same w u := by
  rcases h with rfl | rfl
  · exact Or.inl rfl
  · right; simp

theorem same_trans {u w x : V} (h : Same u w) (h' : Same w x) : Same u x := by
  rcases h with rfl | rfl <;> rcases h' with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · right; rfl
  · left; simp

theorem same_iff (u w : V) : Same u w ↔ (u.1 = w.1 ∧ u.2 = w.2) ∨ (u.1 = -w.1 ∧ u.2 = -w.2) := by
  obtain ⟨u1, u2⟩ := u; obtain ⟨w1, w2⟩ := w
  simp only [Same, Prod.mk.injEq]

theorem adj_same {u u' w w' : V} (hu : Same u u') (hw : Same w w') (h : Adj u w) : Adj u' w' := by
  obtain ⟨u1, u2⟩ := u; obtain ⟨w1, w2⟩ := w; obtain ⟨u1', u2'⟩ := u'; obtain ⟨w1', w2'⟩ := w'
  rw [same_iff] at hu hw
  simp only [Adj, det] at h ⊢
  rcases hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> grind

/-- **The two common neighbours of an edge.** -/
theorem common_neighbours (a b x : V) (hab : det a b = 1) (ha : Adj a x) (hb : Adj x b) :
    Same x (add a b) ∨ Same x (sub a b) := by
  obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b; obtain ⟨x1, x2⟩ := x
  simp only [det] at hab
  simp only [Adj, det] at ha hb
  have e1 : x1 = (x1 * b2 - x2 * b1) * a1 + (a1 * x2 - a2 * x1) * b1 := by grind
  have e2 : x2 = (x1 * b2 - x2 * b1) * a2 + (a1 * x2 - a2 * x1) * b2 := by grind
  simp only [Same, add, sub, Prod.mk.injEq]
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha] at e1 e2 <;> rw [hb] at e1 e2 <;>
    omega

theorem add_ne_sub (a b : V) (hab : det a b = 1) : ¬ Same (add a b) (sub a b) := by
  obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b
  simp only [det] at hab
  simp only [Same, add, sub, Prod.mk.injEq]
  intro h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have : b1 = 0 := by omega
    have : b2 = 0 := by omega
    subst_vars; simp at hab
  · have : a1 = 0 := by omega
    have : a2 = 0 := by omega
    subst_vars; simp at hab

theorem adj_add (a b : V) (hab : det a b = 1) : Adj a (add a b) ∧ Adj (add a b) b := by
  obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b
  simp only [det] at hab; simp only [Adj, det, add]
  constructor <;> left <;> grind

theorem adj_sub (a b : V) (hab : det a b = 1) : Adj a (sub a b) ∧ Adj (sub a b) b := by
  obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b
  simp only [det] at hab; simp only [Adj, det, sub]
  constructor
  · right; grind
  · left; grind

/-- Matrices act on vectors. -/
def act (M : M2 Int) (u : V) : V := (M.a * u.1 + M.b * u.2, M.c * u.1 + M.d * u.2)

theorem det_act (M : M2 Int) (u w : V) : det (act M u) (act M w) = detI M * det u w := by
  simp only [det, act, detI]; grind

/-- **`SL(2, ℤ)` keeps the Farey edges.** -/
theorem sl2_preserves (M : M2 Int) (hM : detI M = 1) (u w : V) : Adj u w ↔ Adj (act M u) (act M w) := by
  simp only [Adj, det_act, hM, Int.one_mul]

/-- Products of the generators on the right. -/
inductive GenR : M2 Int → Prop
  | one : GenR M2.one
  | t (M : M2 Int) : GenR M → GenR (M.mul T)
  | ti (M : M2 Int) : GenR M → GenR (M.mul Ti)
  | u (M : M2 Int) : GenR M → GenR (M.mul U)
  | ui (M : M2 Int) : GenR M → GenR (M.mul Ui)

theorem genR_of_gen (M : M2 Int) (h : Gen M) : GenR M.tr := by
  induction h with
  | one => exact GenR.one
  | t M _ ih =>
    have := GenR.u _ ih
    have e : M.tr.mul U = (T.mul M).tr := by
      obtain ⟨a, b, c, d⟩ := M; simp only [M2.tr, M2.mul, T, U, M2.mk.injEq]; omega
    rwa [e] at this
  | ti M _ ih =>
    have := GenR.ui _ ih
    have e : M.tr.mul Ui = (Ti.mul M).tr := by
      obtain ⟨a, b, c, d⟩ := M; simp only [M2.tr, M2.mul, Ti, Ui, M2.mk.injEq]; omega
    rwa [e] at this
  | u M _ ih =>
    have := GenR.t _ ih
    have e : M.tr.mul T = (U.mul M).tr := by
      obtain ⟨a, b, c, d⟩ := M; simp only [M2.tr, M2.mul, T, U, M2.mk.injEq]; omega
    rwa [e] at this
  | ui M _ ih =>
    have := GenR.ti _ ih
    have e : M.tr.mul Ti = (Ui.mul M).tr := by
      obtain ⟨a, b, c, d⟩ := M; simp only [M2.tr, M2.mul, Ti, Ui, M2.mk.injEq]; omega
    rwa [e] at this

theorem genR_all (M : M2 Int) (hM : detI M = 1) : GenR M := by
  have h := genR_of_gen M.tr (generate_SL2Z M.tr (by
    obtain ⟨a, b, c, d⟩ := M; simp only [detI, M2.tr] at hM ⊢; grind))
  have e : M.tr.tr = M := by obtain ⟨a, b, c, d⟩ := M; rfl
  rwa [e] at h

theorem genR_det (M : M2 Int) (h : GenR M) : detI M = 1 := by
  induction h with
  | one => rfl
  | t M _ ih => obtain ⟨a, b, c, d⟩ := M; simp only [detI, M2.mul, T] at ih ⊢; grind
  | ti M _ ih => obtain ⟨a, b, c, d⟩ := M; simp only [detI, M2.mul, Ti] at ih ⊢; grind
  | u M _ ih => obtain ⟨a, b, c, d⟩ := M; simp only [detI, M2.mul, U] at ih ⊢; grind
  | ui M _ ih => obtain ⟨a, b, c, d⟩ := M; simp only [detI, M2.mul, Ui] at ih ⊢; grind

section Rigidity

variable (φ : V → V) (hwd : ∀ u w, Same u w → Same (φ u) (φ w))
  (hadj : ∀ u w, Adj u w → Adj (φ u) (φ w))
  (hinj : ∀ u w, Same (φ u) (φ w) → Same u w)

theorem fix_same (hwd : ∀ u w, Same u w → Same (φ u) (φ w)) (u w : V) (h : Same u w)
    (hw : Same (φ w) w) : Same (φ u) u :=
  same_trans (hwd u w h) (same_trans hw (same_symm h))

include hadj hinj in
/-- If `φ` fixes `a`, `b` and one of the two common neighbours, it fixes the other. -/
theorem fix_other (a b : V) (hab : det a b = 1) (ha : Same (φ a) a) (hb : Same (φ b) b)
    (x y : V) (hxy : (x = add a b ∧ y = sub a b) ∨ (x = sub a b ∧ y = add a b))
    (hy : Same (φ y) y) : Same (φ x) x := by
  have hxa : Adj a x ∧ Adj x b := by
    rcases hxy with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact adj_add a b hab
    · exact adj_sub a b hab
  have h1 := adj_same ha (same_refl _) (hadj _ _ hxa.1)
  have h2 := adj_same (same_refl _) hb (hadj _ _ hxa.2)
  have hne : ¬ Same x y := by
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact add_ne_sub a b hab
    · exact fun h => add_ne_sub a b hab (same_symm h)
  rcases common_neighbours a b (φ x) hab h1 h2 with h | h <;>
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h
  · exact absurd (hinj _ _ (same_trans h (same_symm hy))) hne
  · exact absurd (hinj _ _ (same_trans h (same_symm hy))) hne
  · exact h

/-- The columns of `M` and their sum are fixed. -/
def Fixed (M : M2 Int) : Prop :=
  Same (φ (M.a, M.c)) (M.a, M.c) ∧ Same (φ (M.b, M.d)) (M.b, M.d) ∧
    Same (φ (M.a + M.b, M.c + M.d)) (M.a + M.b, M.c + M.d)

include hwd hadj hinj in
theorem fixed_step (M : M2 Int) (hM : GenR M) (hf : Fixed φ M) :
    Fixed φ (M.mul T) ∧ Fixed φ (M.mul Ti) ∧ Fixed φ (M.mul U) ∧ Fixed φ (M.mul Ui) := by
  obtain ⟨a, b, c, d⟩ := M
  have hd : a * d - b * c = 1 := genR_det _ hM
  obtain ⟨f1, f2, f3⟩ := hf
  simp only at f1 f2 f3
  have f4 : Same (φ (a - b, c - d)) (a - b, c - d) :=
    fix_other φ hadj hinj (a, c) (b, d) (by simp only [det]; grind) f1 f2 _ _
      (Or.inr ⟨rfl, rfl⟩) f3
  have f5 : Same (φ (2 * a + b, 2 * c + d)) (2 * a + b, 2 * c + d) := by
    have := fix_other φ hadj hinj (a, c) (a + b, c + d) (by simp only [det]; grind) f1 f3
      (add (a, c) (a + b, c + d)) (sub (a, c) (a + b, c + d)) (Or.inl ⟨rfl, rfl⟩)
      (fix_same φ hwd _ (b, d) (by simp only [same_iff, sub]; omega) f2)
    exact fix_same φ hwd _ _ (by simp only [same_iff, add]; omega) this
  have f6 : Same (φ (a + 2 * b, c + 2 * d)) (a + 2 * b, c + 2 * d) := by
    have := fix_other φ hadj hinj (a + b, c + d) (b, d) (by simp only [det]; grind) f3 f2
      (add (a + b, c + d) (b, d)) (sub (a + b, c + d) (b, d)) (Or.inl ⟨rfl, rfl⟩)
      (fix_same φ hwd _ (a, c) (by simp only [same_iff, sub]; omega) f1)
    exact fix_same φ hwd _ _ (by simp only [same_iff, add]; omega) this
  simp only [Fixed, M2.mul, T, Ti, U, Ui]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · exact fix_same φ hwd _ _ (by simp only [same_iff]; omega) f1
  · exact fix_same φ hwd _ _ (by simp only [same_iff]; omega) f3
  · exact fix_same φ hwd _ _ (by simp only [same_iff]; omega) f5
  · exact fix_same φ hwd _ _ (by simp only [same_iff]; omega) f1
  · exact fix_same φ hwd _ _ (by simp only [same_iff]; omega) f4
  · exact fix_same φ hwd _ _ (by simp only [same_iff]; omega) f2
  · exact fix_same φ hwd _ _ (by simp only [same_iff]; omega) f3
  · exact fix_same φ hwd _ _ (by simp only [same_iff]; omega) f2
  · exact fix_same φ hwd _ _ (by simp only [same_iff]; omega) f6
  · exact fix_same φ hwd _ _ (by simp only [same_iff]; omega) f4
  · exact fix_same φ hwd _ _ (by simp only [same_iff]; omega) f2
  · exact fix_same φ hwd _ _ (by simp only [same_iff]; omega) f1

include hwd hadj hinj in
/-- **Rigidity**: a symmetry of the Farey tessellation that fixes the triangle `(∞, 0, 1)` fixes
every vertex. -/
theorem rigidity (h0 : Same (φ (1, 0)) (1, 0)) (h1 : Same (φ (0, 1)) (0, 1))
    (h2 : Same (φ (1, 1)) (1, 1)) (u v : V) (huv : det u v = 1) : Same (φ u) u := by
  have all : ∀ M, GenR M → Fixed φ M := by
    intro M hM
    induction hM with
    | one => exact ⟨h0, h1, h2⟩
    | t M hM ih => exact (fixed_step φ hwd hadj hinj M hM ih).1
    | ti M hM ih => exact (fixed_step φ hwd hadj hinj M hM ih).2.1
    | u M hM ih => exact (fixed_step φ hwd hadj hinj M hM ih).2.2.1
    | ui M hM ih => exact (fixed_step φ hwd hadj hinj M hM ih).2.2.2
  have hM : detI ⟨u.1, v.1, u.2, v.2⟩ = 1 := by
    simp only [detI]; simp only [det] at huv; grind
  exact (all _ (genR_all _ hM)).1

end Rigidity

end ObeliskV6.Bridges.FareyRigidity
