import Obelisk.Pairs

/-!
# What the endpoint totals cannot see

Lean core only. Finite sums of rationals over pairs of setpoint bins `i ≤ j`; no distance,
angle, measure or step in time.

* `kernel_is_square_span`: an assignment on the pairs `i ≤ j` with every radial total and every
  vertical total zero is a sum of unit squares (`+ − − +` on four pairs).
* `corner_membership`, `corners_nodup`, `twice_free_coordinate_count`: those squares are indexed
  by the pairs `0 < a < b < n`, so there are `(n - 1)(n - 2) / 2` of them.
* `table_difference_iff_square_span`: two assignments have the same totals exactly when they
  differ by such a sum.
* `determined_iff_endpoint_sum`: a reading is fixed by the totals exactly when it is a sum of a
  function of the radial bin and a function of the vertical bin.
* `endpoint_margin_range`: which pairs of total profiles occur.

Source: obelisk-v5 `Obelisk/EndpointKernel.lean` (main, cfbdb4f), unchanged below this header.
-/

namespace Obelisk.EndpointKernel
abbrev Grid := Nat → Nat → Rat

/-- Both endpoints take values in 0,...,n−1. -/
def zeroMargins (n : Nat) (v : Grid) :=
  (∀ i, i<n → sumTo n (v i) = 0) ∧ (∀ j, j<n → sumTo n (fun i => v i j) = 0)

def prefixMass (v : Grid) (a b : Nat) := sumTo a (fun i => sumTo b (v i))

theorem sum_add (n : Nat) (f g : Nat → Rat) :
    sumTo n (fun i => f i + g i) = sumTo n f + sumTo n g := by
  induction n with
  | zero => simp only [sumTo]; grind
  | succ n ih => simp only [sumTo, ih]; grind

theorem prefix_transpose (v : Grid) (a b : Nat) :
    prefixMass v a b = sumTo b (fun j => sumTo a (fun i => v i j)) := by
  induction b with
  | zero => exact sumTo_zero a _ (fun _ _ => rfl)
  | succ b ih =>
    unfold prefixMass at ih ⊢
    simp only [sumTo]
    rw [sum_add, ih]

theorem truncate_sum (f : Nat → Rat) (a n : Nat) (le : a ≤ n)
    (tail : ∀ i, a ≤ i → i<n → f i = 0) : sumTo n f = sumTo a f := by
  induction n with
  | zero =>
    have z : a=0 := by omega
    rw [z]
  | succ n ih =>
    by_cases eq : a=n+1
    · rw [eq]
    · rw [sumTo, tail n (by omega) (by omega), ih (by omega) (fun i l h => tail i l (by omega))]
      grind

/-- A coefficient c a b contributes +,−,−,+ at (a−1,b−1), (a,b−1),
(a−1,b), (a,b). Exactly the interior corners 0<a<b<n have four legal cells. -/
def squareSum (c : Grid) (i j : Nat) :=
  c (i+1) (j+1) - c i (j+1) - c (i+1) j + c i j

theorem prefix_inversion (v : Grid) (i j : Nat) : squareSum (prefixMass v) i j = v i j := by
  simp only [squareSum,prefixMass,sumTo]
  rw [sum_add]
  grind

theorem prefix_boundary (v : Grid) (n a b : Nat) (ha : a ≤ n) (hb : b ≤ n)
    (tri : ∀ i j, j<i → v i j=0) (zero : zeroMargins n v)
    (edge : ¬ (0<a ∧ a<b ∧ b<n)) : prefixMass v a b = 0 := by
  by_cases left : a=0
  · subst a; rfl
  by_cases top : b=n
  · subst b; exact sumTo_zero a _ (fun i hi => zero.1 i (by omega))
  have ba : b ≤ a := by omega
  rw [prefix_transpose]
  apply sumTo_zero
  intro j hj
  rw [← truncate_sum (fun i => v i j) a n ha (fun i l _ => tri i j (by omega))]
  exact zero.2 j (by omega)

theorem edge_telescope (f : Nat → Rat) (n : Nat) :
    sumTo n (fun i => f (i+1)-f i) = f n-f 0 := by
  induction n with
  | zero => simp only [sumTo]; grind
  | succ n ih => simp only [sumTo, ih]; grind

/-- Constructive span certificate. The forward coefficients are rectangular
prefix sums. Conversely each interior-corner coefficient generates one unit
square, and telescoping kills both margins for any choice of coefficients. -/
theorem kernel_is_square_span (v : Grid) (n : Nat) (tri : ∀ i j, j<i → v i j=0) :
    zeroMargins n v ↔ ∃ c : Grid, (∀ a b, ¬ (0<a ∧ a<b ∧ b<n) → c a b=0) ∧
      ∀ i j, i<n → j<n → v i j = squareSum c i j := by
  constructor
  · intro zero
    let c := fun a b => if 0<a ∧ a<b ∧ b<n then prefixMass v a b else 0
    have agree (a b : Nat) (ha : a≤n) (hb : b≤n) : c a b = prefixMass v a b := by
      dsimp [c]; split
      · rfl
      · exact (prefix_boundary v n a b ha hb tri zero (by assumption)).symm
    refine ⟨c, fun a b edge => by simp [c,edge], ?_⟩
    intro i j hi hj
    unfold squareSum
    rw [agree _ _ (by omega) (by omega), agree _ _ (by omega) (by omega),
        agree _ _ (by omega) (by omega), agree _ _ (by omega) (by omega)]
    exact (prefix_inversion v i j).symm
  · rintro ⟨c, support, gen⟩
    have sum_of_diff (f g : Nat → Rat) (eq : ∀ i, i<n → f i=g (i+1)-g i) :
        sumTo n f = g n-g 0 := by
      have z := sumTo_zero n (fun i => f i-(g (i+1)-g i)) (by intro i h; rw [eq i h]; grind)
      rw [← sumTo_sub, edge_telescope] at z
      grind
    constructor
    · intro i hi
      have h := sum_of_diff (v i) (fun j => c (i+1) j-c i j)
        (by intro j hj; rw [gen i j hi hj]; unfold squareSum; grind)
      rw [h, support _ n (by omega), support _ n (by omega),
        support _ 0 (by omega), support _ 0 (by omega)]; grind
    · intro j hj
      have h := sum_of_diff (fun i => v i j) (fun i => c i (j+1)-c i j)
        (by intro i hi; rw [gen i j hi hj]; unfold squareSum; grind)
      rw [h, support n _ (by omega), support n _ (by omega),
        support 0 _ (by omega), support 0 _ (by omega)]; grind

/-- Reading rectangular prefixes recovers every square coefficient. -/
theorem square_prefix (c : Grid) (a b : Nat) :
    prefixMass (squareSum c) a b = c a b - c 0 b - c a 0 + c 0 0 := by
  have column (i : Nat) : sumTo b (squareSum c i) =
      (c (i+1) b - c (i+1) 0) - (c i b - c i 0) := by
    let f := fun j => c (i+1) j - c i j
    have e : squareSum c i = fun j => f (j+1)-f j := by
      funext j; unfold squareSum f; grind
    rw [e,edge_telescope]; dsimp [f]; grind
  let g := fun i => c i b - c i 0
  have all : (fun i => sumTo b (squareSum c i)) = fun i => g (i+1)-g i := by
    funext i; exact column i
  rw [prefixMass, all, edge_telescope]; dsimp [g]; grind

/-- Every assignment to the legal corners yields a triangular zero-margin grid,
and the rectangular prefix is a left inverse. Thus the coefficients are free
and independent, as well as spanning by kernel_is_square_span. -/
theorem free_square_coordinates (n : Nat) (c : Grid)
    (support : ∀ a b, ¬ (0<a ∧ a<b ∧ b<n) → c a b=0) :
    zeroMargins n (squareSum c) ∧ (∀ i j, j<i → squareSum c i j=0) ∧
      ∀ a b, prefixMass (squareSum c) a b = c a b := by
  have tri (i j : Nat) (lt : j<i) : squareSum c i j = 0 := by
    unfold squareSum
    rw [support _ _ (by omega), support i (j+1) (by omega),
      support (i+1) j (by omega), support i j (by omega)]
    grind
  refine ⟨(kernel_is_square_span _ n tri).2 ⟨c,support,by intros; rfl⟩, tri, ?_⟩
  intro a b
  rw [square_prefix, support 0 b (by omega), support a 0 (by omega), support 0 0 (by omega)]
  grind

/-- Enumerate the legal corner coordinates, adjoining the column at upper endpoint n. -/
def corners : Nat → List (Nat × Nat)
  | 0 => []
  | n+1 => corners n ++ (List.range (n-1)).map (fun i => (i+1,n))

theorem corner_membership (n a b : Nat) : (a,b) ∈ corners n ↔ 0<a ∧ a<b ∧ b<n := by
  induction n with
  | zero => simp [corners]
  | succ n ih =>
    simp only [corners,List.mem_append,ih,List.mem_map,List.mem_range,Prod.mk.injEq]
    constructor
    · rintro (old | ⟨i,hi,ha,hb⟩) <;> omega
    · rintro ⟨ha,hab,hb⟩
      by_cases eq : b=n
      · right; exact ⟨a-1,by omega,by omega,by omega⟩
      · left; omega

theorem corners_nodup (n : Nat) : (corners n).Nodup := by
  induction n with
  | zero => simp [corners]
  | succ n ih =>
    rw [corners,List.nodup_append]
    refine ⟨ih, ?_, ?_⟩
    · apply List.pairwise_map.2
      apply List.Pairwise.imp _ (List.nodup_range (n := n-1))
      intro i j ne eq
      exact ne (by have e := congrArg Prod.fst eq; simpa using e)
    · intro p old q newmem same
      subst q
      obtain ⟨a,b⟩ := p
      have bound := (corner_membership n a b).1 old
      obtain ⟨i,_,eq⟩ := List.mem_map.1 newmem
      have := congrArg Prod.snd eq
      simp only at this
      omega

theorem twice_free_coordinate_count (n : Nat) :
    2*(corners n).length = (n-1)*(n-2) := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [corners,List.length_append,List.length_map,List.length_range,Nat.mul_add,ih]
    cases n with
    | zero => decide
    | succ n =>
      cases n with
      | zero => decide
      | succ n => simp [Nat.succ_mul,Nat.mul_succ]; omega

/-- Sparse signed tables use the same endpoint totals as the v5 preparations. -/
def fits (n : Nat) (s : Table) := ∀ e ∈ s, e.1 ≤ e.2.1 ∧ e.2.1 < n

def reading (f : Grid) (s : Table) : Rat :=
  s.foldr (fun (i,j,w) z => w*f i j + z) 0

theorem separated_reading (n : Nat) (F G : Nat → Rat) (s : Table) (hs : fits n s) :
    reading (fun i j => F i + G j) s =
    sumTo n (fun i => F i*radialTotal s i + G i*verticalTotal s i) := by
  induction s with
  | nil =>
    apply Eq.symm
    apply sumTo_zero
    intro i _
    simp only [radialTotal,verticalTotal,List.foldr]; grind
  | cons e s ih =>
    obtain ⟨i,j,w⟩ := e
    have legal := hs (i,j,w) (List.mem_cons_self ..)
    have hin : i<n := by obtain ⟨_,_⟩ := legal; omega
    have hjn : j<n := legal.2
    have ih' := ih (fun e he => hs e (List.mem_cons_of_mem _ he))
    let fi := fun k => if i=k then w*F i else 0
    let gj := fun k => if j=k then w*G j else 0
    have si := sumTo_single n i fi hin (by intro k _ hk; simp [fi,Ne.symm hk])
    have sj := sumTo_single n j gj hjn (by intro k _ hk; simp [gj,Ne.symm hk])
    have split (k : Nat) : F k*radialTotal ((i,j,w)::s) k + G k*verticalTotal ((i,j,w)::s) k =
        (F k*radialTotal s k + G k*verticalTotal s k) + (fi k + gj k) := by
      simp only [radialTotal,verticalTotal,List.foldr,fi,gj]; grind
    rw [show (fun k => F k*radialTotal ((i,j,w)::s) k + G k*verticalTotal ((i,j,w)::s) k) = _ from funext split]
    rw [sum_add, sum_add n fi gj, si, sj, ← ih']
    simp only [reading,List.foldr,fi,gj,ite_true]; grind

def determined (n : Nat) (f : Grid) :=
  ∀ s t : Table, fits n s → fits n t →
    (∀ k, radialTotal s k = radialTotal t k ∧ verticalTotal s k = verticalTotal t k) →
    reading f s = reading f t

private theorem separated_on_table (n : Nat) (s : Table) (hs : fits n s)
    (f : Grid) (F G : Nat → Rat) (repr : ∀ i j, i ≤ j → j < n → f i j = F i + G j) :
    reading f s = sumTo n (fun i => F i * radialTotal s i + G i * verticalTotal s i) := by
  rw [← separated_reading n F G s hs]
  induction s with
  | nil => rfl
  | cons e t ih =>
    obtain ⟨i,j,w⟩ := e
    have legal := hs (i,j,w) (List.mem_cons_self ..)
    have tail := ih (fun e he => hs e (List.mem_cons_of_mem _ he))
    simp only [reading,List.foldr] at tail ⊢
    rw [repr i j legal.1 legal.2,tail]

theorem determined_iff_endpoint_sum (n : Nat) (f : Grid) :
    determined n f ↔ ∃ F G : Nat → Rat, ∀ i j, i≤j → j<n → f i j=F i+G j := by
  constructor
  · intro det
    let last := n-1
    refine ⟨fun i => f i last - f 0 last, fun j => f 0 j, ?_⟩
    intro i j hij hj
    have jl : j≤last := by dsimp [last]; omega
    have ln : last<n := by dsimp [last]; omega
    have eq := det [(i,j,1),(0,last,1)] [(i,last,1),(0,j,1)]
      (by intro e he; simp only [List.mem_cons,List.not_mem_nil,or_false] at he; grind)
      (by intro e he; simp only [List.mem_cons,List.not_mem_nil,or_false] at he; grind)
      (fun k => swapped_pairs_same_totals i 0 j last k 1)
    simp only [reading,List.foldr] at eq; grind
  · rintro ⟨F,G,repr⟩ s t hs ht totals
    rw [separated_on_table n s hs f F G repr, separated_on_table n t ht f F G repr]
    apply congrArg (sumTo n)
    funext k
    rw [(totals k).1,(totals k).2]

theorem cut_determined (n k : Nat) :
    determined n (fun i j => if i≤k ∧ k<j then 1 else 0) := by
  apply (determined_iff_endpoint_sum ..).2
  refine ⟨fun i => if i≤k then 1 else 0, fun j => if j≤k then -1 else 0, ?_⟩
  intro i j hij _; grind

theorem departure_mean_determined (n : Nat) (depth : Nat → Rat) :
    determined n (fun i j => depth j-depth i) := by
  apply (determined_iff_endpoint_sum ..).2
  exact ⟨fun i => -depth i, depth, by intros; grind⟩

theorem departure_square_lost :
    (∀ k, radialTotal prepI k=radialTotal prepII k ∧ verticalTotal prepI k=verticalTotal prepII k) ∧
    reading (fun i j => ((j : Rat)-(i : Rat))^2) prepI = 1 ∧
    reading (fun i j => ((j : Rat)-(i : Rat))^2) prepII = 2 := by
  exact ⟨table_same_totals, by decide +kernel, by decide +kernel⟩

/-- Every legal sparse table has the same endpoint profiles in its dense representation. -/
theorem ofTable_margins (n : Nat) (s : Table) (hs : fits n s) (k : Nat) :
    sumTo n (ofTable s k) = radialTotal s k ∧
    sumTo n (fun i => ofTable s i k) = verticalTotal s k := by
  induction s with
  | nil =>
    have z := sumTo_zero n (fun _ => (0 : Rat)) (by intros; rfl)
    exact ⟨z,z⟩
  | cons e t ih =>
    obtain ⟨i,j,w⟩ := e
    have legal := hs (i,j,w) (List.mem_cons_self ..)
    change i ≤ j ∧ j < n at legal
    have limits : i < n ∧ j < n := by omega
    have tail := ih (fun e he => hs e (List.mem_cons_of_mem _ he))
    let row := fun l => if i = k ∧ j = l then w else 0
    let col := fun l => if i = l ∧ j = k then w else 0
    have r := sumTo_single n j row limits.2 (by intro l _ ne; simp [row, Ne.symm ne])
    have c := sumTo_single n i col limits.1 (by intro l _ ne; simp [col, Ne.symm ne])
    change sumTo n (fun l => row l + ofTable t k l) = _ ∧
      sumTo n (fun l => col l + ofTable t l k) = _
    rw [sum_add,sum_add,tail.1,tail.2,r,c]
    simp [row,col,radialTotal,verticalTotal]

theorem ofTable_triangular (n : Nat) (s : Table) (hs : fits n s) (i j : Nat) (h : j < i) :
    ofTable s i j = 0 := by
  induction s with
  | nil => rfl
  | cons e t ih =>
    obtain ⟨a,b,w⟩ := e
    have hab := (hs (a,b,w) (List.mem_cons_self ..)).1
    have tail := ih (fun e he => hs e (List.mem_cons_of_mem _ he))
    change (if a = i ∧ b = j then w else 0) + ofTable t i j = 0
    grind

/-- Agreement of the two measured profiles on the n bins exactly characterizes differences
generated by the interior unit squares. -/
theorem table_difference_iff_square_span (n : Nat) (s t : Table) (hs : fits n s) (ht : fits n t) :
    (∀ k, k<n → radialTotal s k = radialTotal t k ∧ verticalTotal s k = verticalTotal t k) ↔
      ∃ c : Grid, (∀ a b, ¬ (0<a ∧ a<b ∧ b<n) → c a b=0) ∧
        ∀ i j, i<n → j<n → ofTable s i j - ofTable t i j = squareSum c i j := by
  let v := fun i j => ofTable s i j - ofTable t i j
  have tri : ∀ i j, j<i → v i j=0 := by
    intro i j h
    unfold v
    rw [ofTable_triangular n s hs i j h, ofTable_triangular n t ht i j h]; grind
  rw [← kernel_is_square_span v n tri]
  have row (k : Nat) : sumTo n (v k) = radialTotal s k - radialTotal t k := by
    dsimp [v]; rw [← sumTo_sub,(ofTable_margins n s hs k).1,(ofTable_margins n t ht k).1]
  have col (k : Nat) : sumTo n (fun i => v i k) = verticalTotal s k - verticalTotal t k := by
    dsimp [v]; rw [← sumTo_sub,(ofTable_margins n s hs k).2,(ofTable_margins n t ht k).2]
  simp only [zeroMargins,row,col]
  constructor
  · intro same; constructor <;> intro k hk <;> obtain ⟨_,_⟩ := same k hk <;> grind
  · rintro ⟨a,b⟩ k hk
    have := a k hk; have := b k hk
    grind

/-- The mass crossing the edge of any initial segment is the accumulated radial
mass less the accumulated vertical mass in that segment. Signed entries are allowed. -/
theorem cut_mass_eq_cumulative_totals (n : Nat) (s : Table) (hs : fits n s)
    (left : Nat → Prop) [DecidablePred left]
    (initial : ∀ i j, i ≤ j → j < n → left j → left i) :
    reading (fun i j => if left i ∧ ¬ left j then 1 else 0) s =
      sumTo n (fun i => if left i then radialTotal s i - verticalTotal s i else 0) := by
  let F := fun i => if left i then (1 : Rat) else 0
  let G := fun i => if left i then (-1 : Rat) else 0
  rw [separated_on_table n s hs _ F G (by
    intro i j hij hj
    have closure := initial i j hij hj
    unfold F G
    grind)]
  apply congrArg (sumTo n)
  funext i
  unfold F G
  grind

/-- V3 uses a cut in *height*. With increasing depths and threshold t=1−height,
the radial depth lies strictly below t and the vertical depth lies at or above t. -/
theorem height_cut_mass_eq (n : Nat) (s : Table) (hs : fits n s) (depth : Nat → Rat)
    (increasing : ∀ i j, i ≤ j → j < n → depth i ≤ depth j) (t : Rat) :
    reading (fun i j => if depth i < t ∧ t ≤ depth j then 1 else 0) s =
      sumTo n (fun i => if depth i < t then radialTotal s i - verticalTotal s i else 0) := by
  have h := cut_mass_eq_cumulative_totals n s hs (fun i => depth i < t)
    (by intro i j ij jn hj; have := increasing i j ij jn; grind)
  exact (by simpa only [Rat.not_lt] using h)

/-- The first moment is an explicit difference of endpoint moments. -/
theorem departure_moment_eq (n : Nat) (s : Table) (hs : fits n s) (depth : Nat → Rat) :
    reading (fun i j => depth j - depth i) s =
      sumTo n (fun k => depth k * (verticalTotal s k - radialTotal s k)) := by
  rw [separated_on_table n s hs _ (fun i => -depth i) depth (by intros; grind)]
  apply congrArg (sumTo n)
  funext k
  grind

/-- Same departure means and unequal second moments at legal physical depths
1/2, 3/4 and 1. The amounts in both preparations sum to one. -/
theorem physical_departure_square_lost :
    let depth := fun k : Nat => ((k : Rat)+1)/4
    let d := fun i j => depth j-depth i
    (∀ k, radialTotal prepI k=radialTotal prepII k ∧ verticalTotal prepI k=verticalTotal prepII k) ∧
    reading d prepI = 1/4 ∧ reading d prepII = 1/4 ∧
    reading (fun i j => (d i j)^2) prepI = 1/16 ∧
    reading (fun i j => (d i j)^2) prepII = 1/8 := by
  exact ⟨table_same_totals, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

/-- All signed endpoint profiles on a nonempty triangle occur precisely when
their total masses match. The diagonal and first row suffice to realize them. -/
theorem endpoint_margin_range (n : Nat) (hn : 0 < n) (r c : Nat → Rat) :
    (∃ t : Grid, (∀ i j, j<i → t i j=0) ∧
      (∀ i, i<n → sumTo n (t i) = r i) ∧
      (∀ j, j<n → sumTo n (fun i => t i j) = c j)) ↔ sumTo n r = sumTo n c := by
  constructor
  · rintro ⟨t,_,rows,cols⟩
    have congruent (f g : Nat → Rat) (e : ∀ k, k<n → f k = g k) : sumTo n f = sumTo n g := by
      have z := sumTo_zero n (fun k => f k-g k) (by intro k hk; rw [e k hk]; grind)
      rw [← sumTo_sub] at z
      grind
    calc
      sumTo n r = prefixMass t n n := (congruent _ _ rows).symm
      _ = sumTo n (fun j => sumTo n (fun i => t i j)) := prefix_transpose t n n
      _ = sumTo n c := congruent _ _ cols
  · intro eq
    let t : Grid := fun i j =>
      (if i=j then r i else 0) + (if i=0 then c j-r j else 0)
    refine ⟨t,by intro i j h; dsimp [t]; grind, ?_, ?_⟩
    · intro i hi
      have d := sumTo_single n i (fun j => if i=j then r i else 0) hi
        (by intro j _ ne; simp [Ne.symm ne])
      unfold t
      rw [sum_add,d]
      by_cases iz : i=0
      · simp only [iz,ite_true]
        rw [← sumTo_sub,eq]; grind
      · simp only [iz,ite_false,ite_true]
        rw [sumTo_zero _ _ (fun _ _ => rfl)]; grind
    · intro j hj
      have d := sumTo_single n j (fun i => if i=j then r i else 0) hj
        (by intro i _ ne; simp [ne])
      have e := sumTo_single n 0 (fun i => if i=0 then c j - r j else 0) hn
        (by intro i _ ne; simp [ne])
      unfold t
      rw [sum_add,d,e]; simp only [ite_true]; grind

end Obelisk.EndpointKernel
