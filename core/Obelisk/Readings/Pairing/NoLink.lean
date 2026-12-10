
/-! **Carried into v6** from the v5 locality workspace (kept unbuilt on branch `archive/arkenos-locality`). Proofs unchanged; namespaces renamed, agent names and scratch paths removed from comments. Reading: it adds a touching ratio `ρ`, a Hilbert space or a Hamiltonian, none of which the invariants give. No overlap-preserving map links the Majorana and singlet pairing triples; a plain linear map can. -/

/-!
# no overlap-preserving map links the 45° (Majorana) and 60° (singlet) pairing triples

Each model has three pairing states spanning a 2-dimensional space. Normalised squared overlaps
are `½` (Majorana) and `¼` (singlet). A map that preserves squared overlaps up to normalisation
(Wigner's transition probabilities; every isometry, unitary or antiunitary does) cannot send a
pair of one kind to a pair of the other (§4). A plain *linear* map can (§5): the referee's
argument rules out isometric links only.

* §1 copies the Majorana density states from `Majorana.lean`; §2 copies the singlet density states
  from `../pairings/Spectator.lean` (not imported). §3 gives explicit Gaussian-integer state
  vectors and checks by kernel that they are those density states.
* Exact arithmetic throughout: Gaussian integers `Int × Int`; normalisations kept as integers
  (`k·|⟨a,b⟩|² = ⟨a,a⟩⟨b,b⟩`).

Lean core only, no Mathlib, no `sorry`.
-/
namespace ObeliskPairing.NoLink.NoLink

/-! ## 0. Gaussian integers and vectors -/

abbrev G := Int × Int

def gadd (a b : G) : G := (a.1 + b.1, a.2 + b.2)
def gmul (a b : G) : G := (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)
def gconj (a : G) : G := (a.1, -a.2)
def gI : G := (0, 1)
def gneg (a : G) : G := (-a.1, -a.2)
def gsmul (c : G) (v : List G) : List G := v.map (gmul c)

/-- `⟨u, v⟩ = Σ conj(u_j) v_j`. -/
def ip : List G → List G → G
  | x :: u, y :: v => gadd (gmul (gconj x) y) (ip u v)
  | _, _ => (0, 0)

/-- Squared overlap `|⟨u,v⟩|²`. -/
def tpOf {V : Type} (ip' : V → V → G) (u v : V) : Int :=
  (ip' u v).1 * (ip' u v).1 + (ip' u v).2 * (ip' u v).2
/-- Norm `⟨u,u⟩` (real part). -/
def nmOf {V : Type} (ip' : V → V → G) (u : V) : Int := (ip' u u).1

def tp (u v : List G) : Int := tpOf ip u v
def nm (u : List G) : Int := nmOf ip u

def realV (l : List Int) : List G := l.map (fun x => (x, 0))

/-! ## 1. Majorana density states (copied from `Majorana.lean`)

`ρ = ¼ Σ c_m g^m`; a state is a list `(Re c, Im c, m)`. `ovl ψ φ = 4 tr(ρ_ψ ρ_φ)`.
Parity convention: all three in the sector `P = −g₀g₁g₂g₃ = +1`; `B` uses signs `(+,−)`. -/

def par : Nat → Nat → Bool
  | 0, _ => false
  | k + 1, m => par k m ^^ m.testBit k

def cross : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | k + 1, a, b => cross k a b ^^ (a.testBit k && par k b)

def sgn (b : Bool) : Int := if b then -1 else 1

abbrev MSt := List (Int × Int × Nat)

def gsum (l : List (Int × Int)) : Int × Int := ((l.map Prod.fst).sum, (l.map Prod.snd).sum)

def coefC (ψ : MSt) (L : Nat) : Int × Int :=
  gsum ((ψ.filter (fun t => t.2.2 == L)).map (fun t => (t.1, t.2.1)))

def ovl (n : Nat) (ψ φ : MSt) : Int × Int :=
  gsum (ψ.map (fun x =>
    (sgn (cross n x.2.2 x.2.2) * (x.1 * (coefC φ x.2.2).1 - x.2.1 * (coefC φ x.2.2).2),
     sgn (cross n x.2.2 x.2.2) * (x.1 * (coefC φ x.2.2).2 + x.2.1 * (coefC φ x.2.2).1))))

def A4 : MSt := [(1, 0, 0), (0, 1, 3), (0, 1, 12), (-1, 0, 15)]
def B4 : MSt := [(1, 0, 0), (0, 1, 5), (0, -1, 10), (-1, 0, 15)]
def C4 : MSt := [(1, 0, 0), (0, 1, 6), (0, 1, 9), (-1, 0, 15)]

/-- **Majorana, density form**: `4 tr(ρρ') = 2 = ½ · 4 tr ρ²`, pairwise. -/
theorem maj_density_half :
    ovl 4 A4 A4 = (4, 0) ∧ ovl 4 B4 B4 = (4, 0) ∧ ovl 4 C4 C4 = (4, 0) ∧
    2 * (ovl 4 A4 B4).1 = (ovl 4 A4 A4).1 ∧ 2 * (ovl 4 A4 C4).1 = (ovl 4 A4 A4).1 ∧
    2 * (ovl 4 B4 C4).1 = (ovl 4 B4 B4).1 := by
  decide +kernel

/-! ## 2. Singlet density states (copied from `pairings/Spectator.lean`)

`16 ρ = Σ c_{x,z} X^x Z^z` on four qubits (qubit `i` = bit `i`). -/

abbrev L := Fin 16
abbrev State := L → L → Int
abbrev Term := Int × L × L

def dot (a b : L) : Bool :=
  let c := a.val &&& b.val
  c.testBit 0 ^^ c.testBit 1 ^^ c.testBit 2 ^^ c.testBit 3

def ofList (T : List Term) : State := fun x z =>
  (T.map (fun t => if t.2.1 = x ∧ t.2.2 = z then t.1 else 0)).sum

def LA : List Term := [(1, 0, 0), (-1, 0, 3), (-1, 0, 12), (1, 0, 15), (-1, 3, 0), (1, 3, 3),
  (1, 3, 12), (-1, 3, 15), (-1, 12, 0), (1, 12, 3), (1, 12, 12), (-1, 12, 15), (1, 15, 0),
  (-1, 15, 3), (-1, 15, 12), (1, 15, 15)]
def LB : List Term := [(1, 0, 0), (-1, 0, 5), (-1, 0, 10), (1, 0, 15), (-1, 5, 0), (1, 5, 5),
  (1, 5, 10), (-1, 5, 15), (-1, 10, 0), (1, 10, 5), (1, 10, 10), (-1, 10, 15), (1, 15, 0),
  (-1, 15, 5), (-1, 15, 10), (1, 15, 15)]
def LC : List Term := [(1, 0, 0), (-1, 0, 6), (-1, 0, 9), (1, 0, 15), (-1, 6, 0), (1, 6, 6),
  (1, 6, 9), (-1, 6, 15), (-1, 9, 0), (1, 9, 6), (1, 9, 9), (-1, 9, 15), (1, 15, 0),
  (-1, 15, 6), (-1, 15, 9), (1, 15, 15)]

/-- `16 tr(ρ_ψ ρ_φ)`, using `(X^x Z^z)² = (−1)^{z·x}` and `tr(X^x Z^z) = 0` off the identity. -/
def ovlS (ψ φ : List Term) : Int :=
  (ψ.map (fun t => t.1 * ofList φ t.2.1 t.2.2 * sgn (dot t.2.2 t.2.1))).sum

/-- **Singlet, density form**: `16 tr(ρρ') = 4 = ¼ · 16 tr ρ²`, pairwise. -/
theorem singlet_density_quarter :
    ovlS LA LA = 16 ∧ ovlS LB LB = 16 ∧ ovlS LC LC = 16 ∧
    4 * ovlS LA LB = 16 ∧ 4 * ovlS LA LC = 16 ∧ 4 * ovlS LB LC = 16 := by
  decide +kernel

/-! ## 3. The same states as Gaussian-integer vectors -/

/-- Majorana: two qubits, index `2·q₀ + q₁`; Jordan–Wigner `g₀ = XI, g₁ = YI, g₂ = ZX, g₃ = ZY`. -/
def aA : List G := [(0, 0), (0, 0), (0, 0), (1, 0)]
def aB : List G := [(1, 0), (0, 0), (0, 0), (0, 1)]
def aC : List G := [(1, 0), (0, 0), (0, 0), (-1, 0)]

/-- Action of one Majorana on a 4-vector. -/
def gact (i : Nat) (v : List G) : List G :=
  match i, v with
  | 0, [x0, x1, x2, x3] => [x2, x3, x0, x1]
  | 1, [x0, x1, x2, x3] => [gmul (gneg gI) x2, gmul (gneg gI) x3, gmul gI x0, gmul gI x1]
  | 2, [x0, x1, x2, x3] => [x1, x0, gneg x3, gneg x2]
  | 3, [x0, x1, x2, x3] => [gmul (gneg gI) x1, gmul gI x0, gmul gI x3, gmul (gneg gI) x2]
  | _, v => v

/-- `g^m v = g_{i₁}(⋯(g_{i_k} v))` for the set bits `i₁ < ⋯ < i_k` of `m`. -/
def gstr (m : Nat) (v : List G) : List G :=
  (List.range 4).foldr (fun i acc => if m.testBit i then gact i acc else acc) v

def e (j : Nat) : List G := (List.range 4).map (fun k => if k = j then (1, 0) else (0, 0))

/-- **Jordan–Wigner = the Clifford sign rule of `Majorana.lean`**, for `n = 4`:
`g^a g^b = (−1)^{cross(a,b)} g^{a⊕b}` on every basis vector, all 256 pairs. -/
theorem jw_matches_cross : ∀ a b : Fin 16, ∀ j : Fin 4,
    gstr a.val (gstr b.val (e j.val)) =
      gsmul (sgn (cross 4 a.val b.val), 0) (gstr (a.val ^^^ b.val) (e j.val)) := by
  decide +kernel

/-- The vectors are the §1 states: `⟨v,v⟩ c_m = (−1)^{cross(m,m)} ⟨v, g^m v⟩` for all 16 strings
(`c_m = tr((g^m)† ρ)`, with `(g^m)† = (−1)^{cross(m,m)} g^m`). -/
theorem maj_vectors_are_states : ∀ m : Fin 16,
    gsmul (nm aA, 0) [coefC A4 m.val] = gsmul (sgn (cross 4 m.val m.val), 0) [ip aA (gstr m.val aA)] ∧
    gsmul (nm aB, 0) [coefC B4 m.val] = gsmul (sgn (cross 4 m.val m.val), 0) [ip aB (gstr m.val aB)] ∧
    gsmul (nm aC, 0) [coefC C4 m.val] = gsmul (sgn (cross 4 m.val m.val), 0) [ip aC (gstr m.val aC)] := by
  decide +kernel

/-- Singlet: four qubits, qubit `i` = bit `i` of the index; `|01⟩ − |10⟩` on each pair. -/
def sAi : List Int := [0, 0, 0, 0, 0, 1, -1, 0, 0, -1, 1, 0, 0, 0, 0, 0]
def sBi : List Int := [0, 0, 0, 1, 0, 0, -1, 0, 0, -1, 0, 0, 1, 0, 0, 0]
def sCi : List Int := [0, 0, 0, 1, 0, -1, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0]
def sA : List G := realV sAi
def sB : List G := realV sBi
def sC : List G := realV sCi

/-- `⟨v,v⟩ c_{x,z} = Σ_k v_{k⊕x} v_k (−1)^{z·k}` (matrix elements of `X^x Z^z`). -/
def pauliExp (v : List Int) (x z : L) : Int :=
  ((List.range 16).map (fun k =>
    v.getD (k ^^^ x.val) 0 * v.getD k 0 * sgn (dot z ⟨k % 16, Nat.mod_lt _ (by decide)⟩))).sum

/-- The singlet vectors are the §2 states (`⟨v,v⟩ = 4`). -/
theorem singlet_vectors_are_states : ∀ x z : L,
    4 * ofList LA x z = pauliExp sAi x z ∧ 4 * ofList LB x z = pauliExp sBi x z ∧
    4 * ofList LC x z = pauliExp sCi x z := by
  decide +kernel

/-- **(1) Majorana, vector form**: `2|⟨a,b⟩|² = ⟨a,a⟩⟨b,b⟩` for all three pairs. -/
theorem maj_half :
    2 * tp aA aB = nm aA * nm aB ∧ 2 * tp aA aC = nm aA * nm aC ∧
    2 * tp aB aC = nm aB * nm aC := by
  decide +kernel

/-- **(1) Singlet, vector form**: `4|⟨a,b⟩|² = ⟨a,a⟩⟨b,b⟩` for all three pairs. -/
theorem singlet_quarter :
    4 * tp sA sB = nm sA * nm sB ∧ 4 * tp sA sC = nm sA * nm sC ∧
    4 * tp sB sC = nm sB * nm sC := by
  decide +kernel

/-- Each triple spans a 2-dimensional space: the third is a combination of the first two, and the
first two are independent (Gram determinant `≠ 0`). -/
theorem spans_two :
    aC = (List.zipWith gadd (gsmul (-1, -1) aA) aB) ∧
    sC = (List.zipWith gadd (gsmul (-1, 0) sA) sB) ∧
    nm aA * nm aB - tp aA aB = 1 ∧ nm sA * nm sB - tp sA sB = 12 := by
  decide +kernel

theorem norms_ne_zero :
    nm aA ≠ 0 ∧ nm aB ≠ 0 ∧ nm aC ≠ 0 ∧ nm sA ≠ 0 ∧ nm sB ≠ 0 ∧ nm sC ≠ 0 := by
  decide +kernel

/-! ## 4. (2) No overlap-preserving map -/

/-- The arithmetic core: `k₁ p = N`, `k₂ q = M`, `q N = p M`, `k₁ ≠ k₂` force `N = 0` or `M = 0`. -/
theorem key (k₁ k₂ p q : Int) (hk : k₁ ≠ k₂) (hT : q * (k₁ * p) = p * (k₂ * q))
    (hN : k₁ * p ≠ 0) (hM : k₂ * q ≠ 0) : False := by
  have e1 : q * (k₁ * p) = k₁ * (p * q) := by rw [Int.mul_left_comm, Int.mul_comm q p]
  have e2 : p * (k₂ * q) = k₂ * (p * q) := by rw [Int.mul_left_comm]
  rw [e1, e2] at hT
  have hz : (k₁ - k₂) * (p * q) = 0 := by rw [Int.sub_mul, hT, Int.sub_self]
  rcases Int.mul_eq_zero.mp hz with h | h
  · exact hk (by omega)
  · rcases Int.mul_eq_zero.mp h with h | h
    · exact hN (by rw [h, Int.mul_zero])
    · exact hM (by rw [h, Int.mul_zero])

/-- **No transition-probability-preserving map** sends a pair with normalised squared overlap
`1/k₁` to a pair with `1/k₂ ≠ 1/k₁`. The hypothesis `hT` is scale-free (Wigner's condition
`|⟨Tu,Tv⟩|²/(‖Tu‖²‖Tv‖²) = |⟨u,v⟩|²/(‖u‖²‖v‖²)`, cross-multiplied), so it covers isometries,
unitaries, antiunitaries and their rescalings. Stated over any two types. -/
theorem no_tp_map {V W : Type} (tp₁ : V → V → Int) (nm₁ : V → Int)
    (tp₂ : W → W → Int) (nm₂ : W → Int) (T : V → W)
    (hT : ∀ u v, tp₂ (T u) (T v) * (nm₁ u * nm₁ v) = tp₁ u v * (nm₂ (T u) * nm₂ (T v)))
    (k₁ k₂ : Int) (hk : k₁ ≠ k₂) (a b : V)
    (h₁ : k₁ * tp₁ a b = nm₁ a * nm₁ b) (h₂ : k₂ * tp₂ (T a) (T b) = nm₂ (T a) * nm₂ (T b))
    (hN : nm₁ a * nm₁ b ≠ 0) (hM : nm₂ (T a) * nm₂ (T b) ≠ 0) : False := by
  have h := hT a b
  rw [← h₁, ← h₂] at h
  rw [← h₁] at hN
  rw [← h₂] at hM
  exact key k₁ k₂ (tp₁ a b) (tp₂ (T a) (T b)) hk h hN hM

/-- Inner-product preservation implies the Wigner condition. -/
theorem isometry_tp {V W : Type} (ip₁ : V → V → G) (ip₂ : W → W → G) (T : V → W)
    (hT : ∀ u v, ip₂ (T u) (T v) = ip₁ u v) :
    ∀ u v, tpOf ip₂ (T u) (T v) * (nmOf ip₁ u * nmOf ip₁ v)
      = tpOf ip₁ u v * (nmOf ip₂ (T u) * nmOf ip₂ (T v)) := by
  intro u v
  unfold tpOf nmOf
  rw [hT u v, hT u u, hT v v]

/-- **(2) The referee's statement**: an inner-product-preserving map (over any Gaussian-integer
inner-product types) never sends a 45° pair to a 60° pair. -/
theorem no_isometry {V W : Type} (ip₁ : V → V → G) (ip₂ : W → W → G) (T : V → W)
    (hT : ∀ u v, ip₂ (T u) (T v) = ip₁ u v) (a b : V)
    (h45 : 2 * tpOf ip₁ a b = nmOf ip₁ a * nmOf ip₁ b)
    (h60 : 4 * tpOf ip₂ (T a) (T b) = nmOf ip₂ (T a) * nmOf ip₂ (T b))
    (hN : nmOf ip₁ a * nmOf ip₁ b ≠ 0) : False := by
  have hM : nmOf ip₂ (T a) * nmOf ip₂ (T b) ≠ 0 := by
    unfold nmOf at *
    rw [hT a a, hT b b]
    exact hN
  exact no_tp_map (tpOf ip₁) (nmOf ip₁) (tpOf ip₂) (nmOf ip₂) T (isometry_tp ip₁ ip₂ T hT)
    2 4 (by decide) a b h45 h60 hN hM

/-- **Concrete**: no Wigner map on Gaussian-integer vectors sends the Majorana triple to the singlet
triple (the first pair already fails). -/
theorem no_link_maj_to_singlet (T : List G → List G)
    (hT : ∀ u v, tp (T u) (T v) * (nm u * nm v) = tp u v * (nm (T u) * nm (T v))) :
    ¬ (T aA = sA ∧ T aB = sB ∧ T aC = sC) := by
  intro ⟨hA, hB, _⟩
  have h₂ : 4 * tp (T aA) (T aB) = nm (T aA) * nm (T aB) := by
    rw [hA, hB]; exact singlet_quarter.1
  have hM : nm (T aA) * nm (T aB) ≠ 0 := by rw [hA, hB]; decide +kernel
  exact no_tp_map tp nm tp nm T hT 2 4 (by decide) aA aB maj_half.1 h₂ (by decide +kernel) hM

/-- …nor the other way round. -/
theorem no_link_singlet_to_maj (T : List G → List G)
    (hT : ∀ u v, tp (T u) (T v) * (nm u * nm v) = tp u v * (nm (T u) * nm (T v))) :
    ¬ (T sA = aA ∧ T sB = aB ∧ T sC = aC) := by
  intro ⟨hA, hB, _⟩
  have h₂ : 2 * tp (T sA) (T sB) = nm (T sA) * nm (T sB) := by
    rw [hA, hB]; exact maj_half.1
  have hM : nm (T sA) * nm (T sB) ≠ 0 := by rw [hA, hB]; decide +kernel
  exact no_tp_map tp nm tp nm T hT 4 2 (by decide) sA sB singlet_quarter.1 h₂ (by decide +kernel) hM

/-- Any representatives: an isometry cannot send `aA, aB` to *any* vectors `u, v` at 60°. -/
theorem no_isometric_link (T : List G → List G) (hT : ∀ u v, ip (T u) (T v) = ip u v)
    (u v : List G) (h60 : 4 * tp u v = nm u * nm v) : ¬ (T aA = u ∧ T aB = v) := by
  intro ⟨hA, hB⟩
  exact no_isometry ip ip T hT aA aB maj_half.1 (by rw [hA, hB]; exact h60) (by decide +kernel)

/-! ## 5. A non-isometric linear link does exist -/

/-- A 16 × 4 Gaussian-integer matrix (rows). -/
def Tm : List (List G) :=
  [[], [], [], [(2, 0), (0, 0), (0, 0), (0, 0)], [], [(-1, -1), (0, 0), (0, 0), (1, -1)],
   [(-1, 1), (0, 0), (0, 0), (-1, 1)], [], [], [(-1, 1), (0, 0), (0, 0), (-1, 1)],
   [(-1, -1), (0, 0), (0, 0), (1, -1)], [], [(2, 0), (0, 0), (0, 0), (0, 0)], [], [], []]

/-- Matrix action (an empty row is a zero row). -/
def applyT (v : List G) : List G :=
  Tm.map (fun row => if row = [] then (0, 0) else ip (row.map gconj) v)

/-- **Linear link**: `T aA = (1−i) sA`, `T aB = 2 sB`, `T aC = 2 sC`; each Majorana ray goes to
the matching singlet ray. -/
theorem linear_link :
    applyT aA = gsmul (1, -1) sA ∧ applyT aB = gsmul (2, 0) sB ∧ applyT aC = gsmul (2, 0) sC := by
  decide +kernel

/-- …and it is not an isometry: it changes norms unevenly and the squared overlaps' ratio. -/
theorem linear_link_not_isometric :
    nm (applyT aA) = 8 ∧ nm aA = 1 ∧ nm (applyT aB) = 16 ∧ nm aB = 2 ∧
    4 * tp (applyT aA) (applyT aB) = nm (applyT aA) * nm (applyT aB) := by
  decide +kernel

end ObeliskPairing.NoLink.NoLink

