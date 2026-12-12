/-!
# The parity of `Y` on every component, for every number of cells

Lean core only. Extends `Bridges.RelationalCoordinate` (§4, the graphs on three cells), where a
Pauli string on `n` cells is a bit vector, and a quarter-turn by a generator string `g` sends an
anticommuting string `v` to `g v` (up to sign). There the count `(4ⁿ + 2ⁿ)/2` and the
parity argument were checked for `n ≤ 4` in the engine; here they hold for every `n`.

A string is a list of letters `(x, z) : Bool × Bool` (`I = (0,0)`, `X = (1,0)`, `Z = (0,1)`,
`Y = (1,1)`). The product is the letterwise xor `xorS`, the commutation form is `sympl`, and the
parity of the number of `Y`s is `ypar`, read on a component (a mask `c`) as `yparOn c`.

* `ypar_xor`: `ypar(v·g) = ypar v + ypar g + ⟨v, g⟩` (mod 2), and the same on any mask
  (`yparOn_xor`). So a quarter-turn by a generator with an odd number of `Y`s (an
  antisymmetric, real generator: the local `Y`, and `Y_iX_j`, `X_iY_j`) keeps the parity.
* `reached_even`: from strings with an even number of `Y`s (the real symmetric ones; the local
  products have none), every string reached by quarter-turns with odd-`Y` generators has an even
  number of `Y`s. `reached_even_on`: if each generator lies inside or outside each component,
  with an odd number of `Y`s, the parity is kept **on every component**.
* `even_count`: the strings on `n` cells with an even number of `Y`s number **`(4ⁿ + 2ⁿ)/2`**
  (`2·E = 4ⁿ + 2ⁿ`, from `E + O = 4ⁿ` and `E − O = 2ⁿ`), the dimension of the real symmetric
  `2ⁿ × 2ⁿ` matrices.

So for every graph and every `n`, the strings reached are at most the even-`Y` ones of each
component. That they are all reached on a connected path is `closure_path` at `n = 3`; for every
connected graph it is checked in the engine for `n ≤ 4` and not proved here.
-/

namespace ObeliskV6.Bridges.EvenYCount

/-- A Pauli string: letters `(x, z)`. -/
abbrev Str := List (Bool × Bool)

/-- The product of two strings (up to phase): letterwise xor. -/
def xorS : Str → Str → Str
  | p :: v, q :: w => (xor p.1 q.1, xor p.2 q.2) :: xorS v w
  | _, _ => []

/-- The commutation form: `true` when the strings anticommute. -/
def sympl : Str → Str → Bool
  | p :: v, q :: w => xor (xor (p.1 && q.2) (p.2 && q.1)) (sympl v w)
  | _, _ => false

/-- The parity of the number of `Y`s. -/
def ypar : Str → Bool
  | [] => false
  | p :: v => xor (p.1 && p.2) (ypar v)

/-- The commutation form on a mask. -/
def symplOn : List Bool → Str → Str → Bool
  | c :: cs, p :: v, q :: w => xor (c && xor (p.1 && q.2) (p.2 && q.1)) (symplOn cs v w)
  | _, _, _ => false

/-- The parity of `Y` on a mask (a component). -/
def yparOn : List Bool → Str → Bool
  | c :: cs, p :: v => xor (c && p.1 && p.2) (yparOn cs v)
  | _, _ => false

theorem letter (a b c d A B C : Bool) :
    xor (xor a c && xor b d) (xor (xor A B) C) =
      xor (xor (xor (a && b) A) (xor (c && d) B)) (xor (xor (a && d) (b && c)) C) := by
  revert a b c d A B C; decide

theorem letterOn (k a b c d A B C : Bool) :
    xor (k && xor a c && xor b d) (xor (xor A B) C) =
      xor (xor (xor (k && a && b) A) (xor (k && c && d) B))
        (xor (k && xor (a && d) (b && c)) C) := by
  revert k a b c d A B C; decide

/-- **`ypar(v·g) = ypar v + ypar g + ⟨v, g⟩`** for strings of the same length. -/
theorem ypar_xor : ∀ (v w : Str), v.length = w.length →
    ypar (xorS v w) = xor (xor (ypar v) (ypar w)) (sympl v w)
  | [], [], _ => rfl
  | p :: v, q :: w, h => by
    simp only [xorS, ypar, sympl]
    rw [ypar_xor v w (by simpa using h)]
    exact letter _ _ _ _ _ _ _

/-- The same on any mask. -/
theorem yparOn_xor : ∀ (c : List Bool) (v w : Str), v.length = w.length →
    yparOn c (xorS v w) = xor (xor (yparOn c v) (yparOn c w)) (symplOn c v w)
  | [], _, _, _ => by simp [yparOn, symplOn]
  | _ :: _, [], [], _ => by simp [yparOn, symplOn, xorS]
  | k :: c, p :: v, q :: w, h => by
    simp only [xorS, yparOn, symplOn]
    rw [yparOn_xor c v w (by simpa using h)]
    exact letterOn _ _ _ _ _ _ _ _

theorem length_xorS : ∀ (v w : Str), v.length = w.length → (xorS v w).length = v.length
  | [], [], _ => rfl
  | _ :: v, _ :: w, h => by simp [xorS, length_xorS v w (by simpa using h)]

/-- The strings on `n` cells reached from a set of base strings by quarter-turns with the
generators `gens`: `v ↦ g v` whenever `g` anticommutes with `v`. -/
inductive Reached (n : Nat) (base : Str → Prop) (gens : List Str) : Str → Prop
  | base (v : Str) : v.length = n → base v → Reached n base gens v
  | step (v g : Str) : Reached n base gens v → g ∈ gens → sympl v g = true →
      Reached n base gens (xorS v g)

theorem reached_length {n : Nat} {base : Str → Prop} {gens : List Str}
    (hg : ∀ g ∈ gens, g.length = n) {v : Str} (h : Reached n base gens v) : v.length = n := by
  induction h with
  | base v hv _ => exact hv
  | step v g _ hgm _ ih => rw [length_xorS v g (by rw [ih, hg g hgm]), ih]

/-- **Real operations keep the parity of `Y`**: from even-`Y` strings, with generators each
having an odd number of `Y`s, only even-`Y` strings are reached. -/
theorem reached_even {n : Nat} {gens : List Str} (hg : ∀ g ∈ gens, g.length = n)
    (hodd : ∀ g ∈ gens, ypar g = true) {v : Str}
    (h : Reached n (fun u => ypar u = false) gens v) : ypar v = false := by
  induction h with
  | base v _ hv => exact hv
  | step v g hv hgm hs ih =>
    rw [ypar_xor v g (by rw [reached_length hg hv, hg g hgm]), ih, hodd g hgm, hs]; rfl

/-- `g` lies inside the mask `c`: every letter off `c` is `I`. -/
def Inside : List Bool → Str → Prop
  | c :: cs, p :: v => (c = false → p = (false, false)) ∧ Inside cs v
  | _, _ => True

/-- `g` lies outside the mask `c`: every letter on `c` is `I`. -/
def Outside : List Bool → Str → Prop
  | c :: cs, p :: v => (c = true → p = (false, false)) ∧ Outside cs v
  | _, _ => True

theorem inside_sympl : ∀ (c : List Bool) (v g : Str), c.length = g.length → Inside c g →
    symplOn c v g = sympl v g ∧ yparOn c g = ypar g
  | [], _, [], _, _ => by simp [symplOn, sympl, yparOn, ypar]
  | k :: c, [], q :: g, hl, hi => by
    obtain ⟨h1, h2⟩ := hi
    refine ⟨by simp [symplOn, sympl], ?_⟩
    simp only [yparOn, ypar]
    rw [(inside_sympl c [] g (by simpa using hl) h2).2]
    cases k
    · rw [h1 rfl]; rfl
    · rfl
  | k :: c, p :: v, q :: g, hl, hi => by
    obtain ⟨h1, h2⟩ := hi
    have ih := inside_sympl c v g (by simpa using hl) h2
    simp only [symplOn, sympl, yparOn, ypar, ih.1, ih.2]
    cases k
    · rw [h1 rfl]; simp
    · simp

theorem outside_sympl : ∀ (c : List Bool) (v g : Str), Outside c g →
    symplOn c v g = false ∧ yparOn c g = false
  | [], _, _, _ => by simp [symplOn, yparOn]
  | _ :: _, _, [], _ => by simp [symplOn, yparOn]
  | k :: c, [], q :: g, ho => by
    obtain ⟨h1, h2⟩ := ho
    refine ⟨by simp [symplOn], ?_⟩
    simp only [yparOn]
    rw [(outside_sympl c [] g h2).2]
    cases k
    · simp
    · rw [h1 rfl]; rfl
  | k :: c, p :: v, q :: g, ho => by
    obtain ⟨h1, h2⟩ := ho
    have ih := outside_sympl c v g h2
    simp only [symplOn, yparOn, ih.1, ih.2]
    cases k
    · simp
    · rw [h1 rfl]; simp

/-- **The parity of `Y` is kept on every component**: if each generator has an odd number of
`Y`s and lies inside or outside each mask `c ∈ comps`, then from strings with even `Y` on every
component only such strings are reached. -/
theorem reached_even_on {n : Nat} {gens : List Str} (comps : List (List Bool))
    (hc : ∀ c ∈ comps, c.length = n) (hg : ∀ g ∈ gens, g.length = n)
    (hodd : ∀ g ∈ gens, ypar g = true)
    (hio : ∀ g ∈ gens, ∀ c ∈ comps, Inside c g ∨ Outside c g) {v : Str}
    (h : Reached n (fun u => ∀ c ∈ comps, yparOn c u = false) gens v) :
    ∀ c ∈ comps, yparOn c v = false := by
  induction h with
  | base v _ hv => exact hv
  | step v g hv hgm hs ih =>
    intro c hcm
    have hl : v.length = g.length := by rw [reached_length hg hv, hg g hgm]
    rw [yparOn_xor c v g hl, ih c hcm]
    rcases hio g hgm c hcm with hin | hout
    · have := inside_sympl c v g (by rw [hc c hcm, hg g hgm]) hin
      rw [this.1, this.2, hodd g hgm, hs]; rfl
    · have := outside_sympl c v g hout
      rw [this.1, this.2]; rfl

/-! ## The count `(4ⁿ + 2ⁿ)/2` -/

/-- The four letters. -/
def letters : List (Bool × Bool) := [(false, false), (true, false), (false, true), (true, true)]

/-- All strings on `n` cells. -/
def allStr : Nat → List Str
  | 0 => [[]]
  | n + 1 => (allStr n).flatMap fun v => letters.map (· :: v)

theorem length_children : ∀ l : List Str,
    (l.flatMap fun v => letters.map (· :: v)).length = 4 * l.length
  | [] => rfl
  | v :: l => by
    have ih := length_children l
    simp only [List.flatMap_cons, List.length_append, letters, List.map,
      List.length_cons, List.length_nil] at ih ⊢
    omega

theorem allStr_length : ∀ n, (allStr n).length = 4 ^ n
  | 0 => rfl
  | n + 1 => by
    simp only [allStr]
    rw [length_children, allStr_length n, Nat.pow_succ, Nat.mul_comm]

/-- Even and odd counts. -/
def E (l : List Str) : Nat := l.countP fun v => !ypar v
def O (l : List Str) : Nat := l.countP fun v => ypar v

theorem E_add_O (l : List Str) : E l + O l = l.length := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    simp only [E, O, List.countP_cons, List.length_cons] at *
    cases ypar v <;> simp <;> omega

theorem step_counts (l : List Str) :
    E (l.flatMap fun v => letters.map (· :: v)) = 3 * E l + O l ∧
      O (l.flatMap fun v => letters.map (· :: v)) = 3 * O l + E l := by
  induction l with
  | nil => simp [E, O]
  | cons v l ih =>
    simp only [E, O, List.flatMap_cons, List.countP_append, List.countP_cons] at *
    obtain ⟨h1, h2⟩ := ih
    rw [h1, h2]
    cases hv : ypar v <;> simp [letters, ypar, hv] <;> omega

/-- `E − O = 2ⁿ`. -/
theorem E_sub_O : ∀ n, E (allStr n) = O (allStr n) + 2 ^ n
  | 0 => by decide
  | n + 1 => by
    have ih := E_sub_O n
    have hs := step_counts (allStr n)
    simp only [allStr]
    rw [hs.1, hs.2, Nat.pow_succ]; omega

/-- **The even-`Y` strings on `n` cells number `(4ⁿ + 2ⁿ)/2`**: `2·E = 4ⁿ + 2ⁿ`. -/
theorem even_count (n : Nat) : 2 * E (allStr n) = 4 ^ n + 2 ^ n := by
  have h1 := E_sub_O n
  have h2 := E_add_O (allStr n)
  rw [allStr_length] at h2
  omega

end ObeliskV6.Bridges.EvenYCount
