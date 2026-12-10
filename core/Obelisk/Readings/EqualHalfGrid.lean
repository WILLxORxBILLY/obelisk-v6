import Obelisk.Readings.FoldKernel

/-! **Carried into v6** from obelisk-v5 `Obelisk/Bridges/EqualHalfGrid.lean` (main `cfbdb4f`). Proofs unchanged; only imports changed, and names that v6 had already defined are taken from v6. Adds a heat law on a grid with equal halves. -/

/-! The finite equal-half kernel for the native reciprocal odd weights.
On the symmetric grid, take a forward difference of the commutator in each
index. The mixed differences have a skew nearest-neighbor coupling in the
interior. The split-diagonal equations determine the diagonal boundary term.
Summing the mixed equations against the mixed differences therefore leaves a
sum of squares weighted by differences of successive slopes of the native
profile. Strict convexity forces each difference to vanish. -/

namespace Obelisk.EqualHalfGrid

def q (i : Nat) : Rat := 1 / (2 * (i : Rat) + 1)

theorem q_diff (i : Nat) :
    (q (i+1) - q i) * ((2 * (i : Rat)+1) * (2 * (i : Rat)+3)) = -2 := by
  have hi : (0 : Rat) ≤ (i : Rat) := by exact_mod_cast Nat.zero_le i
  have hp : 0 < 2 * (i : Rat) + 1 := by grind
  have hr : 0 < 2 * (i : Rat) + 3 := by grind
  have hi' : (1 / (2 * (i : Rat) + 1)) * (2*(i : Rat)+1) = 1 := by grind
  have hj' : (1 / (2 * (i : Rat) + 3)) * (2*(i : Rat)+3) = 1 := by grind
  simp [q]
  grind

theorem strict_slope {i j : Nat} (h : i < j) :
    q (i+1) - q i < q (j+1) - q j := by
  have hi : (0 : Rat) ≤ (i : Rat) := by exact_mod_cast Nat.zero_le i
  have hj : (0 : Rat) ≤ (j : Rat) := by exact_mod_cast Nat.zero_le j
  have hij : (i : Rat) < (j : Rat) := by exact_mod_cast h
  have e := q_diff i
  have f := q_diff j
  let a := (2*(i : Rat)+1)*(2*(i : Rat)+3)
  let b := (2*(j : Rat)+1)*(2*(j : Rat)+3)
  have ap : 0 < a := by dsimp [a]; exact Rat.mul_pos (by grind) (by grind)
  have bp : 0 < b := by dsimp [b]; exact Rat.mul_pos (by grind) (by grind)
  have ab : a < b := by
    dsimp [a,b]
    calc
      _ < (2*(j : Rat)+1)*(2*(i : Rat)+3) := Rat.mul_lt_mul_of_pos_right (by grind) (by grind)
      _ < _ := Rat.mul_lt_mul_of_pos_left (by grind) (by grind)
  change (q (i+1) - q i)*a = -2 at e
  change (q (j+1) - q j)*b = -2 at f
  have ng : q (j+1) - q j < 0 := by
    apply Classical.byContradiction
    intro nh
    have h0 := Rat.mul_nonneg (show 0 ≤ q (j+1) - q j by grind) (show 0 ≤ b by grind)
    grind
  have hab := Rat.mul_lt_mul_of_pos_left ab (show 0 < -(q (j+1) - q j) by grind)
  apply Classical.byContradiction
  intro nh
  have hh := Rat.mul_le_mul_of_nonneg_right (show q (j+1) - q j ≤ q (i+1) - q i by grind)
    (show 0 ≤ a by grind)
  grind

/-- Vertices are numbered 1 through n+1. The two exterior indices reflect
onto their nearest vertex, implementing zero normal difference at either end. -/
def atGrid (n k : Nat) : Fin (n+1) := ⟨min (k-1) n, by omega⟩
def g {n} (f : FoldPattern n) (i j : Nat) := f (atGrid n i) (atGrid n j)
def w (i : Nat) := q (i-1)
def t (i : Nat) := w (i+1) - w i
/-- Forward mixed difference on the face with lower vertex (i,j). -/
def x {n} (f : FoldPattern n) (i j : Nat) :=
  g f (i+1) (j+1) - g f i (j+1) - g f (i+1) j + g f i j
/-- First forward difference at a diagonal vertex. -/
def d {n} (f : FoldPattern n) (i : Nat) := g f i (i+1) - g f i i

theorem atNext {n i : Nat} (hi : 1 ≤ i) (hb : i ≤ n+1) :
    foldNext (atGrid n i) = atGrid n (i+1) := by
  apply Fin.ext
  simp [atGrid, foldNext]
  omega

theorem atPrev {n i : Nat} (hi : 1 ≤ i) (hb : i ≤ n+1) :
    foldPrev (atGrid n i) = atGrid n (i-1) := by
  apply Fin.ext
  simp [atGrid, foldPrev]
  omega

theorem atQ {n i : Nat} (hb : i ≤ n+1) :
    foldQ (atGrid n i) = w i := by
  simp [foldQ, atGrid, w, q, Nat.min_eq_left (show i-1 ≤ n by omega)]

theorem row {n} {f : FoldPattern n} (s : ∀ i j, f i j = f j i)
    (c : ∀ i j, foldRowAction f i j = foldRowAction f j i)
    {i j : Nat} (hil : 1 ≤ i) (hib : i ≤ n+1) (hjl : 1 ≤ j) (hjb : j ≤ n+1) :
    w i * (g f (i+1) j - g f (i-1) j) = w j * (g f i (j+1) - g f i (j-1)) := by
  have h := c (atGrid n i) (atGrid n j)
  simp only [foldRowAction, atNext hil hib, atPrev hil hib, atNext hjl hjb, atPrev hjl hjb,
    atQ hib, atQ hjb] at h
  rw [s (atGrid n (j+1)) _, s (atGrid n (j-1)) _] at h
  exact h

/-- Taking two differences of the native commuting rows produces the face equation. -/
theorem face {n} {f : FoldPattern n} (s : ∀ i j, f i j = f j i)
    (c : ∀ i j, foldRowAction f i j = foldRowAction f j i)
    {i j : Nat} (hil : 1 ≤ i) (hib : i ≤ n) (hjl : 1 ≤ j) (hjb : j ≤ n) :
    (t i-t j)*x f i j + w (i+1)*x f (i+1) j - w i*x f (i-1) j -
    w (j+1)*x f i (j+1) + w j*x f i (j-1) = 0 := by
  have r00 := row s c hil (show i ≤ n+1 by omega) hjl (show j ≤ n+1 by omega)
  have r10 := row s c (show 1 ≤ i+1 by omega) (show i+1 ≤ n+1 by omega) hjl (show j ≤ n+1 by omega)
  have r01 := row s c hil (show i ≤ n+1 by omega) (show 1 ≤ j+1 by omega) (show j+1 ≤ n+1 by omega)
  have r11 := row s c (show 1 ≤ i+1 by omega) (show i+1 ≤ n+1 by omega)
    (show 1 ≤ j+1 by omega) (show j+1 ≤ n+1 by omega)
  simp only [x,t, Nat.sub_add_cancel hil, Nat.sub_add_cancel hjl, Nat.add_sub_cancel] at *
  grind

theorem g_symm {n} {f : FoldPattern n} (s : ∀ i j, f i j = f j i) (i j : Nat) :
    g f i j = g f j i := s _ _

theorem diag {n} {f : FoldPattern n}
    (e : ∀ i, f (foldNext i) i + f i (foldPrev i) = 2*f i i)
    (s : ∀ i j, f i j = f j i)
    {i : Nat} (hil : 1 ≤ i) (hib : i ≤ n+1) :
    g f i i - g f (i-1) i = d f i := by
  have h := e (atGrid n i)
  rw [atPrev hil hib, atNext hil hib, s (atGrid n (i+1)) _, s (atGrid n i) (atGrid n (i-1))] at h
  unfold d g
  grind

theorem xdiag {n} {f : FoldPattern n}
    (e : ∀ i, f (foldNext i) i + f i (foldPrev i) = 2*f i i)
    (s : ∀ i j, f i j = f j i)
    {i : Nat} (hib : i ≤ n) :
    x f i i = d f (i+1) - d f i := by
  have h := diag e s (show 1 ≤ i+1 by omega) (show i+1 ≤ n+1 by omega)
  simp only [Nat.add_sub_cancel] at h
  unfold x
  rw [g_symm s (i+1) i]; unfold d at *; grind

/-- The vertex row for an adjacent pair relates the two neighboring faces
to the two diagonal increments. -/
theorem adj {n} {f : FoldPattern n}
    (e : ∀ i, f (foldNext i) i + f i (foldPrev i) = 2*f i i)
    (s : ∀ i j, f i j = f j i) (c : ∀ i j, foldRowAction f i j = foldRowAction f j i)
    {i : Nat} (hil : 1 ≤ i) (hib : i ≤ n) :
    w i*x f (i-1) i + w (i+1)*x f i (i+1) = t i*(d f i+d f (i+1)) := by
  have h := row s c hil (show i ≤ n+1 by omega) (show 1 ≤ i+1 by omega) (show i+1 ≤ n+1 by omega)
  have hi := diag e s hil (show i ≤ n+1 by omega)
  have hh := diag e s (show 1 ≤ i+1 by omega) (show i+1 ≤ n+1 by omega)
  simp only [x,t,d, Nat.sub_add_cancel hil, Nat.add_sub_cancel] at *
  grind

/-- Sum on the index interval 1 through n, inclusive. -/
def sum : Nat → (Nat → Rat) → Rat
  | 0, _ => 0
  | n+1, v => sum n v + v (n+1)

theorem sum_congr {n} {a b : Nat → Rat} (h : ∀ i, 1 ≤ i → i ≤ n → a i = b i) :
    sum n a = sum n b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change sum n a+a (n+1) = sum n b+b (n+1)
    rw [ih (fun i hi hb => h i hi (by omega)), h _ (by omega) (by omega)]

theorem sum_zero (n : Nat) : sum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sum, ih] <;> grind

theorem sum_add (n) (a b : Nat → Rat) :
    sum n (fun i => a i+b i) = sum n a+sum n b := by
  induction n with
  | zero => simp [sum] <;> grind
  | succ n ih => simp only [sum, ih]; grind

theorem sum_swap (n m) (v : Nat → Nat → Rat) :
    sum n (fun i => sum m (v i)) = sum m (fun j => sum n (fun i => v i j)) := by
  induction n with
  | zero => simp [sum, sum_zero]
  | succ n ih => simp only [sum, sum_add, ih]

theorem telescope (n) (a : Nat → Rat) :
    sum n (fun i => a i-a (i-1)) = a n-a 0 := by
  induction n with
  | zero => simp [sum] <;> grind
  | succ n ih => simp [sum, ih]; grind

theorem skew (n) (a v : Nat → Rat) (h0 : v 0 = 0) (hn : v (n+1)=0) :
    sum n (fun i => v i*(a (i+1)*v (i+1)-a i*v (i-1))) = 0 := by
  let z i := a (i+1)*v (i+1)*v i
  have hh : sum n (fun i => v i*(a (i+1)*v (i+1)-a i*v (i-1))) =
      sum n (fun i => z i - z (i-1)) := by
    apply sum_congr; intro i hi _
    simp [z, Nat.sub_add_cancel hi]; grind
  rw [hh,telescope]
  simp [z,h0,hn] <;> grind

theorem sum_neg (n) (a : Nat → Rat) :
    sum n (fun i => -a i) = -sum n a := by
  induction n with
  | zero => simp [sum]
  | succ n ih => simp only [sum, ih]; grind

theorem sum_nonpos {n} {a : Nat → Rat} (h : ∀ i, 1 ≤ i → i ≤ n → a i ≤ 0) :
    sum n a ≤ 0 := by
  induction n with
  | zero => simp [sum]
  | succ n ih =>
    have h' := ih (fun i hi hb => h i hi (by omega))
    have h'' := h (n+1) (by omega) (by omega)
    simp only [sum]; grind

theorem sum_nonpos_eq {n} {a : Nat → Rat} (h : ∀ i, 1 ≤ i → i ≤ n → a i ≤ 0)
    (h0 : sum n a = 0) {i} (hil : 1 ≤ i) (hib : i ≤ n) : a i=0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hh : ∀ i, 1 ≤ i → i ≤ n → a i ≤ 0 := fun i hi hb => h i hi (by omega)
    have h' := sum_nonpos hh
    have hr := h (n+1) (by omega) (by omega)
    simp only [sum] at h0
    by_cases he : i = n+1
    · subst i; grind
    · exact ih hh (by grind) (by omega)

theorem sum_single {n k} (a : Rat) (hk : 1 ≤ k) :
    sum n (fun i => if i = k then a else 0) = if k ≤ n then a else 0 := by
  induction n with
  | zero => simp [sum]; omega
  | succ n ih =>
    simp only [sum,ih]; split <;> split <;> split <;> first | omega | grind

/-- Keep only strict upper-triangular faces. The omitted diagonal contribution
is accounted for explicitly in the border identity. -/
def y {n} (f : FoldPattern n) (i j : Nat) : Rat := if i < j then x f i j else 0

theorem x_halo {n} (f : FoldPattern n) (i j : Nat) (h : i=0 ∨ n<i ∨ j=0 ∨ n<j) :
    x f i j=0 := by
  have ix (k : Nat) (h : k=0 ∨ n<k) : atGrid n (k+1)=atGrid n k := by
    apply Fin.ext; simp [atGrid]; omega
  unfold x g; rcases h with h|h|h|h
  · rw [ix i (Or.inl h)]; grind
  · rw [ix i (Or.inr h)]; grind
  · rw [ix j (Or.inl h)]; grind
  · rw [ix j (Or.inr h)]; grind

theorem y_halo {n} (f : FoldPattern n) (i j : Nat) (h : i=0 ∨ n<i ∨ j=0 ∨ n<j) :
    y f i j=0 := by simp [y,x_halo f i j h]

def B {n} (f : FoldPattern n) (i : Nat) := w (i+1)*y f i (i+1)

def E {n} (f : FoldPattern n) (i j : Nat) := (t i-t j)*y f i j*y f i j
def Ai {n} (f : FoldPattern n) (i j : Nat) :=
  y f i j * (w (i+1)*y f (i+1) j - w i*y f (i-1) j)
def Aj {n} (f : FoldPattern n) (i j : Nat) :=
  y f i j * (w (j+1)*y f i (j+1) - w j*y f i (j-1))
def border {n} (f : FoldPattern n) (i : Nat) := B f i * (d f (i+2)-d f i)

theorem local_energy {n} {f : FoldPattern n}
    (e : ∀ i, f (foldNext i) i + f i (foldPrev i) = 2*f i i)
    (s : ∀ i j, f i j = f j i) (c : ∀ i j, foldRowAction f i j = foldRowAction f j i)
    {i j : Nat} (hil : 1 ≤ i) (hib : i ≤ n) (hjl : 1 ≤ j) (hjb : j ≤ n) :
    E f i j + Ai f i j + -Aj f i j + (if j=i+1 then border f i else 0) = 0 := by
  have hh := face s c hil hib hjl hjb
  by_cases h : i<j
  · by_cases ha : j=i+1
    · subst j
      have di := xdiag e s hib
      have dj := xdiag e s hjb
      simp [E, Ai, Aj, y, border, B, show i-1<i+1 by omega] at *
      grind
    · simp [E, Ai, Aj, y, h, ha, show i-1 < j by omega, show i+1<j by omega,
        show i<j+1 by omega, show i<j-1 by omega]
      grind
  · simp [E,Ai,Aj,y,h,show j≠i+1 by omega] <;> grind


def rect (n) (v : Nat → Nat → Rat) := sum n (fun i => sum n (v i))
theorem rect_add (n) (a b : Nat → Nat → Rat) :
    rect n (fun i j => a i j + b i j) = rect n a + rect n b := by simp [rect,sum_add]
theorem rect_neg (n) (a : Nat → Nat → Rat) :
    rect n (fun i j => -a i j) = -rect n a := by simp [rect,sum_neg]

/-- Opposite edge terms cancel in each coordinate. The upper triangle leaves
one contribution along its diagonal boundary. -/
theorem rect_local {n} {f : FoldPattern n}
    (e : ∀ i, f (foldNext i) i + f i (foldPrev i) = 2*f i i)
    (s : ∀ i j, f i j = f j i) (c : ∀ i j, foldRowAction f i j = foldRowAction f j i) :
    rect n (E f) + sum n (border f) = 0 := by
  have z := sum_zero n
  have entire : rect n (fun i j => E f i j + Ai f i j + -Aj f i j +
      (if j = i+1 then border f i else 0)) = 0 := by
    unfold rect; apply Eq.trans _ z
    apply sum_congr; intro i hil hib
    apply Eq.trans _ z; apply sum_congr; intro j hjl hjb
    simpa [sum_zero] using (local_energy e s c hil hib hjl hjb)
  have ai : rect n (Ai f) = 0 := by
    unfold rect; rw [sum_swap, ← z]
    apply sum_congr; intro j _ _
    exact skew n w (fun i => y f i j) (y_halo f 0 j (by omega)) (y_halo f (n+1) j (by omega))
  have aj : rect n (Aj f) = 0 := by
    unfold rect; rw [← z]; apply sum_congr; intro i _ _
    exact skew n w (y f i) (y_halo f i 0 (by omega)) (y_halo f i (n+1) (by omega))
  have b : rect n (fun i j => if j=i+1 then border f i else 0) = sum n (border f) := by
    unfold rect; apply sum_congr; intro i _ hi
    rw [sum_single (border f i) (by omega)]
    split
    · rfl
    · simp [border,B,y_halo f i (i+1) (by omega)]
  rw [rect_add, rect_add, rect_add, rect_neg, ai, aj, b] at entire; grind

theorem d_ends {n} {f : FoldPattern n}
    (e : ∀ i, f (foldNext i) i + f i (foldPrev i) = 2*f i i)
    (s : ∀ i j, f i j = f j i) :
    d f 1=0 ∧ d f (n+1)=0 := by
  have h := diag e s (show 1 ≤ 1 by omega) (show 1 ≤ n+1 by omega)
  have h1 : g f (1-1) 1 = g f 1 1 := rfl
  have h2 : atGrid n (n+1+1) = atGrid n (n+1) := by apply Fin.ext; simp [atGrid]
  constructor
  · rw [h1] at h; grind
  · unfold d g; rw [h2]; grind

def D {n} (f : FoldPattern n) (i : Nat) := (t (i-1)-t i)*d f i*d f i

/-- The adjacent vertex equation converts the boundary contribution into
a sum of squared diagonal increments with successive slope differences. -/
theorem border_sum {n} {f : FoldPattern n}
    (e : ∀ i, f (foldNext i) i + f i (foldPrev i) = 2*f i i)
    (s : ∀ i j, f i j = f j i) (c : ∀ i j, foldRowAction f i j = foldRowAction f j i) :
    sum n (border f) = sum n (D f) := by
  let a i := B f i*(d f (i+2)-d f (i+1)) + t i*d f (i+1)*d f (i+1)
  have eq (i : Nat) (hil : 1 ≤ i) (hib : i ≤ n) :
      border f i = D f i + (a i - a (i-1)) := by
    have h := adj e s c hil hib
    have hh := congrArg (fun a : Rat => a*(d f (i+1)-d f i)) h
    simp [a,B,border,D,y, Nat.sub_add_cancel hil,
      show i-1+2=i+1 by omega]
    grind
  have e0 := d_ends e s
  have z0 : a 0=0 := by simp [a,B,e0.1,y_halo f 0 1 (by omega)] <;> grind
  have zn : a n=0 := by simp [a,B,e0.2,y_halo f n (n+1) (by omega)] <;> grind
  rw [sum_congr eq,sum_add,telescope,z0,zn]; grind

theorem t_strict {i j : Nat} (hil : 1 ≤ i) (h : i<j) : t i<t j := by
  have hh := strict_slope (show i-1<j-1 by omega)
  simp only [t,w, Nat.add_sub_cancel, Nat.sub_add_cancel hil,
    Nat.sub_add_cancel (show 1 ≤ j by omega)] at *
  exact hh

theorem energy_nonpos {a v : Rat} (ha : a≤0) : a*v*v ≤ 0 := by
  have sq : 0 ≤ v*v := by
    by_cases hv : 0 ≤ v
    · exact Rat.mul_nonneg hv hv
    · have hp : 0 ≤ -v := by grind
      have hm := Rat.mul_nonneg hp hp; grind
  have hh := Rat.mul_nonneg (show 0 ≤ -a by grind) sq
  grind

theorem energy_zero {a v : Rat} (ha : a<0) (h : a*v*v=0) : v=0 := by grind

theorem E_nonpos {n} (f : FoldPattern n) {i j : Nat} (hil : 1 ≤ i) : E f i j ≤ 0 := by
  unfold E; by_cases h : i<j
  · have hh := t_strict hil h; apply energy_nonpos; grind
  · simp [y,h] <;> grind

theorem D_nonpos {n} {f : FoldPattern n} (h1 : d f 1=0) {i : Nat} (hil : 1 ≤ i) :
    D f i ≤ 0 := by
  by_cases h : i=1
  · subst i; simp [D,h1] <;> grind
  · have hh := t_strict (show 1 ≤ i-1 by omega) (show i-1<i by omega)
    apply energy_nonpos; grind

/-- Strict increase of the slopes forces every strict mixed difference and
every diagonal increment to vanish. -/
theorem zero_fields {n} {f : FoldPattern n}
    (e : ∀ i, f (foldNext i) i + f i (foldPrev i) = 2*f i i)
    (s : ∀ i j, f i j = f j i) (c : ∀ i j, foldRowAction f i j = foldRowAction f j i) :
    (∀ i j, 1 ≤ i → i<j → j≤n → x f i j=0) ∧ (∀ i, 1 ≤ i → i≤n → d f i=0) := by
  have h := rect_local e s c
  rw [border_sum e s c] at h
  have hd := (d_ends e s).1
  have inner (i : Nat) (hi : 1 ≤ i) : sum n (E f i) ≤ 0 :=
    sum_nonpos (fun j _ _ => E_nonpos f hi)
  have hx : rect n (E f) ≤ 0 := sum_nonpos (fun i hi _ => inner i hi)
  have hz := sum_nonpos (n := n) (fun i hi _ => D_nonpos hd hi)
  constructor
  · intro i j hil hij hjb
    have rr : rect n (E f)=0 := by grind
    have ri := sum_nonpos_eq (fun i hi _ => inner i hi) rr hil (show i≤n by omega)
    have rj := sum_nonpos_eq (fun j _ _ => E_nonpos f hil) ri (show 1≤j by omega) hjb
    have ord := t_strict hil hij
    have zy := energy_zero (show t i-t j<0 by grind) rj
    simpa [y,hij] using zy
  · intro i hi hb
    by_cases he : i=1
    · subst i; exact hd
    · have ord := t_strict (show 1 ≤ i-1 by omega) (show i-1<i by omega)
      have rz := sum_nonpos_eq (fun i hi _ => D_nonpos hd hi)
        (show sum n (D f)=0 by grind) hi hb
      exact energy_zero (by grind) rz

theorem first_constant {n} {f : FoldPattern n}
    (e : ∀ i, f (foldNext i) i + f i (foldPrev i) = 2*f i i)
    (s : ∀ i j, f i j = f j i) (c : ∀ i j, foldRowAction f i j = foldRowAction f j i) :
    ∀ j, f 0 j=f 0 0 := by
  have ⟨hx, hd⟩ := zero_fields e s c
  have step (j : Nat) (hl : 1 ≤ j) (hb : j ≤ n) : g f 1 (j+1)=g f 1 j := by
    have travel (i : Nat) (hi : 1≤i) (hij : i≤j) :
        g f i (j+1)-g f i j = g f 1 (j+1)-g f 1 j := by
      induction i with
      | zero => omega
      | succ i ih =>
        by_cases z : i=0
        · subst i; rfl
        · have prev := ih (by omega) (by omega)
          have flat := hx i j (by omega) (by omega) hb
          unfold x at flat
          grind
    have h := travel j hl (by omega)
    have hdj := hd j hl hb
    unfold d at hdj
    grind
  have fixed (k : Nat) (hb : k≤n) : g f 1 (k+1) = f 0 0 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      exact (step (k+1) (by omega) hb).trans (ih (by omega))
  intro j
  have ix : atGrid n (j.val+1)=j := by apply Fin.ext; simp [atGrid]; omega
  have hh := fixed j.val (by omega)
  unfold g at hh; rw [ix] at hh
  exact hh

end Obelisk.EqualHalfGrid

namespace Obelisk

/-- Every safe symmetric array for the finite native equal-half stencil is constant. -/
theorem equalHalfFoldKernel (n : Nat) (hn : 1 ≤ n) (f : FoldPattern n)
    (symm : ∀ i j, f i j = f j i)
    (safe : ∀ i j, j ≤ i → (foldHeatRows f i j).1 = (foldHeatRows f i j).2) :
    ∃ c : Rat, ∀ i j, f i j = c := by
  suffices allSizes : equalHalfFoldKernelConjecture from allSizes n hn f symm safe
  apply fold_conjecture_iff_first_row.mpr
  intro n _ f s c e
  exact ⟨f 0 0, EqualHalfGrid.first_constant e s c⟩

end Obelisk
