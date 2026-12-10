import Obelisk.Readings.Ceiling

/-! **Carried into v6** from the v5 locality workspace (kept unbuilt on branch `archive/arkenos-locality`). Proofs unchanged; namespaces renamed, agent names and scratch paths removed from comments. Reading: it adds a touching ratio `ρ`, a Hilbert space or a Hamiltonian, none of which the invariants give. The spectator lemma and its converse in a tensor model `K ⊗ V`: one F-move term makes a port history depend on `V`. -/

/-!
# Spectator lemma and its converse in the K⊗V tensor model

Source of the claim, an earlier numerical report:
"if H=H_K⊗1 and B=B_K⊗v₀ then every port transcript is independent of the V-component. Add the
converse: a single F-move term in H makes some port history depend on V." It was computed in
floating point (§5 of that report: term `h ⊗ |vP⟩⟨vP|`, moments differ 1.8e-15, then 0.548).

Model. `K = ℤ^n`, `V = ℤ^2` (basis = the two channels of pairing P), states `Fin n → Fin 2 → Int`.
A transcript is `Obelisk.Ceiling.Sys.run`: one tick applies `H` and adds `u · B`; the reading is
the port pairing `⟨p⊗w, ·⟩`. Preparation `y⊗v`. With all drives `0` the readings are the moments
`⟨p⊗w|Hʲ|y⊗v⟩`.

Exact arithmetic. The 45° (Ising) F-move is `F = [[1,1],[1,-1]]/√2`. We use the integer matrix
`Fm = √2·F` (`Fm·Fm = 2·1`, `Fm_sq`). Pairing Q's channel states are `q0 = Fm·e0 = (1,1)` and
`q1 = Fm·e1 = (1,-1)`, each `√2` times a unit vector. Readings are compared after normalising
by `‖v‖²`, cross-multiplied: `r(v)·‖v'‖² = r(v')·‖v‖²`. Nothing is rounded.

* §2 `spectator_tensor`: `H = H_K⊗1`, drive `B_K⊗v`, port `p⊗w`, preparation `y⊗v` ⇒ every
  transcript equals `⟨w,v⟩ ·` (the K-only transcript). `spectator_fixed_port`: for a FIXED port
  `w` the reading is `⟨w,v⟩ ×` a v-independent transcript, so it scales with `v` (not blind).
  `spectator_port_moves_with_state`: blindness holds only when the port V-state equals the
  preparation (and drive) V-state; then the `‖v‖²`-normalised transcript is the same for all `v`.
* §3 `Pi_P_is_Fmove_in_Q`, `Z_is_pure_Fmove_in_Q`: bookkeeping. The wave-3a term `Π_P = diag(1,0)`
  is diagonal in P and has nonzero off-diagonal entries in Q. This plays no role in separation.
* §4 `first_reading`: `⟨p⊗v|H|y⊗v⟩ = ⟨p,H_K y⟩⟨v,v⟩ + ⟨p,h y⟩⟨v,Tv⟩`. `nonscalar_sees`: for any
  symmetric integer `T` that is not scalar and `⟨p,h y⟩ ≠ 0`, two of `e0, e1, q0, q1` give
  different normalised first readings. The separating property is "non-scalar", not "F-move".
  `converse_3a` (kernel computation, 2 sites) is an instance: the mean of `Π_P` is 1 on `vP` and
  1/2 on `vQ`.
* §5 `q_channels_blind`: every term diagonal in P commutes with `1⊗Z`, so it never separates Q's
  two channels `q0`, `q1` (any `n`, `H_K`, `h`, drive, port, history). Which states a term
  separates depends on the term.
-/
namespace ObeliskPairing.FMove.FMove
open Obelisk.Ceiling

/-! ## 1. Finite tensor model -/

abbrev Vec (n : Nat) := Fin n → Int
abbrev Mat (n : Nat) := Fin n → Fin n → Int
abbrev V2 := Fin 2 → Int
abbrev M2 := Fin 2 → Fin 2 → Int
abbrev TV (n : Nat) := Fin n → Fin 2 → Int

def sum {n : Nat} (f : Fin n → Int) : Int := ((List.finRange n).map f).sum

theorem list_sum_mul {α : Type} (l : List α) (f : α → Int) (c : Int) :
    (l.map fun k => f k * c).sum = (l.map f).sum * c := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih, Int.add_mul]

theorem list_sum_neg {α : Type} (l : List α) (f : α → Int) :
    (l.map fun k => -f k).sum = -(l.map f).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem sum_mul {n : Nat} (f : Fin n → Int) (c : Int) :
    sum (fun k => f k * c) = sum f * c := list_sum_mul _ f c

theorem sum_neg {n : Nat} (f : Fin n → Int) : sum (fun k => -f k) = -sum f := list_sum_neg _ f

theorem sum_congr {n : Nat} {f g : Fin n → Int} (h : ∀ k, f k = g k) : sum f = sum g := by
  have : f = g := funext h
  rw [this]

theorem fin2_cases {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ a, P a := by
  intro ⟨a, ha⟩
  match a, ha with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | k + 2, h => exact absurd h (by omega)

def mv {n : Nat} (H : Mat n) (y : Vec n) : Vec n := fun i => sum fun k => H i k * y k
def dotK {n : Nat} (p y : Vec n) : Int := sum fun i => p i * y i
def app2 (T : M2) (v : V2) : V2 := fun a => T a 0 * v 0 + T a 1 * v 1
def dotV (w v : V2) : Int := w 0 * v 0 + w 1 * v 1
def one2 : M2 := fun a b => if a = b then 1 else 0
/-- `y ⊗ v`. -/
def tens {n : Nat} (y : Vec n) (v : V2) : TV n := fun i a => y i * v a
/-- `h ⊗ T` acting on `K⊗V`. -/
def kron {n : Nat} (h : Mat n) (T : M2) (x : TV n) : TV n :=
  fun i a => sum fun k => h i k * (T a 0 * x k 0 + T a 1 * x k 1)
def addT {n : Nat} (x y : TV n) : TV n := fun i a => x i a + y i a
def dotT {n : Nat} (p x : TV n) : Int := sum fun i => p i 0 * x i 0 + p i 1 * x i 1

/-- Tensor system: step `H`, drive `u·B`, port reading `⟨P, ·⟩`. -/
def sysT {n : Nat} (H : TV n → TV n) (B P : TV n) : Sys (TV n) Int Int where
  step := H
  inj u := fun i a => u * B i a
  add := addT
  read := dotT P

/-- K-only system, reading scaled by `c`. -/
def sysK {n : Nat} (HK : Mat n) (BK pK : Vec n) (c : Int) : Sys (Vec n) Int Int where
  step := mv HK
  inj u := fun i => u * BK i
  add f g := fun i => f i + g i
  read y := c * dotK pK y

theorem sysK_run {n : Nat} (HK : Mat n) (BK pK : Vec n) (c c' : Int) :
    ∀ (us : List Int) (y : Vec n), (sysK HK BK pK c).run y us = (sysK HK BK pK c').run y us := by
  intro us
  induction us with
  | nil => intro y; rfl
  | cons u us ih => intro y; simp only [Sys.run]; exact ih _

theorem kron_tens {n : Nat} (h : Mat n) (T : M2) (y : Vec n) (v : V2) :
    kron h T (tens y v) = tens (mv h y) (app2 T v) := by
  funext i a
  simp only [kron, tens, mv, app2]
  rw [← sum_mul]
  apply sum_congr
  intro k
  simp only [Int.mul_add, Int.mul_assoc, Int.mul_left_comm]

theorem app2_one (v : V2) : app2 one2 v = v := by
  funext a
  revert a
  apply fin2_cases <;> simp [app2, one2]

theorem list_sum_add {α : Type} (l : List α) (f g : α → Int) :
    (l.map fun k => f k + g k).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem sum_add {n : Nat} (f g : Fin n → Int) :
    sum (fun k => f k + g k) = sum f + sum g := list_sum_add _ f g

theorem dotT_add {n : Nat} (P x y : TV n) : dotT P (addT x y) = dotT P x + dotT P y := by
  simp only [dotT, addT]
  rw [← sum_add]
  apply sum_congr; intro i
  simp only [Int.mul_add]; omega

theorem dotT_tens {n : Nat} (p x : Vec n) (w v : V2) :
    dotT (tens p w) (tens x v) = dotV w v * dotK p x := by
  simp only [dotT, dotK, tens, dotV]
  rw [Int.mul_comm, ← sum_mul]
  apply sum_congr; intro i
  simp only [Int.mul_add, Int.mul_assoc, Int.mul_left_comm]

/-! ## 2. Spectator lemma -/

/-- **Spectator lemma, tensor form.** `H = H_K⊗1`, drive `B_K⊗v`, port `p⊗w`, preparation `y⊗v`:
every transcript equals `⟨w,v⟩` times the K-only transcript. -/
theorem spectator_tensor {n : Nat} (HK : Mat n) (BK pK : Vec n) (v w : V2) :
    ∀ (us : List Int) (y : Vec n),
      (sysT (kron HK one2) (tens BK v) (tens pK w)).read
          ((sysT (kron HK one2) (tens BK v) (tens pK w)).run (tens y v) us)
        = (sysK HK BK pK (dotV w v)).read ((sysK HK BK pK (dotV w v)).run y us) := by
  intro us y
  exact intertwined_readings (sysK HK BK pK (dotV w v))
    (sysT (kron HK one2) (tens BK v) (tens pK w)) (fun y => tens y v)
    (by intro x; show tens (mv HK x) v = kron HK one2 (tens x v)
        rw [kron_tens, app2_one])
    (by intro u; funext i a; simp only [sysK, sysT, tens, Int.mul_assoc])
    (by intro f g; funext i a; simp only [sysK, sysT, addT, tens, Int.add_mul])
    (by intro x
        show dotT (tens pK w) (tens x v) = dotV w v * dotK pK x
        exact dotT_tens pK x w v)
    us y

/-- **Fixed port: the reading scales with `v`.** For a fixed port `p⊗w`, the transcript is
`⟨w,v⟩` times a transcript that does not depend on `v`. So the reading is *not* blind to `v` in
general: e.g. `w = e0` reads `v = e0` and `v = e1` differently whenever the K-transcript is
nonzero. Blindness needs the port to move with the state (next lemma). -/
theorem spectator_fixed_port {n : Nat} (HK : Mat n) (BK pK y : Vec n) (v w : V2) (us : List Int) :
    (sysT (kron HK one2) (tens BK v) (tens pK w)).read
        ((sysT (kron HK one2) (tens BK v) (tens pK w)).run (tens y v) us)
      = dotV w v * (sysK HK BK pK 1).read ((sysK HK BK pK 1).run y us) := by
  rw [spectator_tensor, sysK_run HK BK pK (dotV w v) 1]
  simp only [sysK, Int.one_mul]

/-- **Blindness when the port moves with the state.** Port V-state = preparation V-state = drive
V-state = `v`. Normalised by `‖v‖²`, every transcript is the same for all `v, v' ∈ ℤ²`
(cross-multiplied). This is the only sense in which `H_K⊗1` is blind to V. -/
theorem spectator_port_moves_with_state {n : Nat} (HK : Mat n) (BK pK y : Vec n) (v v' : V2)
    (us : List Int) :
    (sysT (kron HK one2) (tens BK v) (tens pK v)).read
        ((sysT (kron HK one2) (tens BK v) (tens pK v)).run (tens y v) us) * dotV v' v'
      = (sysT (kron HK one2) (tens BK v') (tens pK v')).read
        ((sysT (kron HK one2) (tens BK v') (tens pK v')).run (tens y v') us) * dotV v v := by
  rw [spectator_tensor, spectator_tensor, sysK_run HK BK pK (dotV v' v') (dotV v v)]
  simp only [sysK]
  rw [Int.mul_comm (dotV v v), Int.mul_comm (dotV v' v'), Int.mul_assoc, Int.mul_assoc,
    Int.mul_comm (dotV v v)]

/-! ## 3. Pairings P and Q, and the F-move (integer form `Fm = √2·F`) -/

/-- `Fm = [[1,1],[1,-1]] = √2 · F`. -/
def Fm : M2 := fun a b => if a = 1 ∧ b = 1 then -1 else 1
def mm (A B : M2) : M2 := fun a c => A a 0 * B 0 c + A a 1 * B 1 c
/-- Wave-3a boundary term on V: projector on P's channel `e0`. -/
def PiP : M2 := fun a b => if a = 0 ∧ b = 0 then 1 else 0
/-- `Z = diag(1,-1)` in the P basis. -/
def Zm : M2 := fun a b => if a = b then (if a = 0 then 1 else -1) else 0

def e0 : V2 := fun a => if a = 0 then 1 else 0
def e1 : V2 := fun a => if a = 0 then 0 else 1
/-- `√2 ×` Q's channel states. -/
def q0 : V2 := fun _ => 1
def q1 : V2 := fun a => if a = 0 then 1 else -1

theorem Fm_sq : ∀ a b, mm Fm Fm a b = 2 * one2 a b := by decide
theorem q0_eq : ∀ a, app2 Fm e0 a = q0 a := by decide
theorem q1_eq : ∀ a, app2 Fm e1 a = q1 a := by decide

/-- `Fm·Π_P·Fm = [[1,1],[1,1]]`, so `Π_P` in the Q basis is `½[[1,1],[1,1]]`. It is diagonal in P
and has nonzero off-diagonal entries in Q, so it is an F-move term in pairing Q. -/
theorem Pi_P_is_Fmove_in_Q :
    (PiP 0 1 = 0 ∧ PiP 1 0 = 0) ∧ (∀ a b, mm Fm (mm PiP Fm) a b = 1) := by decide

/-- `Fm·Z·Fm = [[0,2],[2,0]]`: `Z` is diagonal in P and purely off-diagonal (pure F-move) in Q. -/
theorem Z_is_pure_Fmove_in_Q :
    (Zm 0 1 = 0 ∧ Zm 1 0 = 0) ∧
    (∀ a b, mm Fm (mm Zm Fm) a b = if a = b then 0 else 2) := by decide

/-! ## 4. Converse on the wave-3a instance (kernel computation) -/

/-- K: two sites with hopping `[[0,1],[1,0]]`. -/
def HK2 : Mat 2 := fun i k => if i = k then 0 else 1
/-- `h = diag(1,0)`: the term sits on the port site, as in that report. -/
def h2 : Mat 2 := fun i k => if i = 0 ∧ k = 0 then 1 else 0
def b2 : Vec 2 := fun i => if i = 0 then 1 else 0

/-- `H = H_K⊗1 + h⊗T`. -/
def Hterm {n : Nat} (HK h : Mat n) (T : M2) (x : TV n) : TV n := addT (kron HK one2 x) (kron h T x)

/-- Port reading after history `us`; preparation, drive and port all `b⊗v`. -/
def rd (H : TV 2 → TV 2) (v : V2) (us : List Int) : Int :=
  (sysT H (tens b2 v) (tens b2 v)).read ((sysT H (tens b2 v) (tens b2 v)).run (tens b2 v) us)

/-! ### First reading and the general separation (`nonscalar_sees`) -/

/-- First reading (one tick, drive `0`) on `H = H_K⊗1 + h⊗T`, with preparation `y⊗v`, port `p⊗v`. -/
def rd1 {n : Nat} (HK h : Mat n) (T : M2) (BK p y : Vec n) (v : V2) : Int :=
  (sysT (Hterm HK h T) (tens BK v) (tens p v)).read
    ((sysT (Hterm HK h T) (tens BK v) (tens p v)).run (tens y v) [0])

theorem list_sum_zero {α : Type} (l : List α) : (l.map fun _ => (0 : Int)).sum = 0 := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem dotT_zero_drive {n : Nat} (P B : TV n) : dotT P (fun i a => 0 * B i a) = 0 := by
  simp only [dotT, Int.zero_mul, Int.mul_zero, Int.add_zero]
  exact list_sum_zero _

/-- **First reading.** `⟨p⊗v | H | y⊗v⟩ = ⟨p,H_K y⟩⟨v,v⟩ + ⟨p,h y⟩⟨v,Tv⟩`. -/
theorem first_reading {n : Nat} (HK h : Mat n) (T : M2) (BK p y : Vec n) (v : V2) :
    rd1 HK h T BK p y v = dotK p (mv HK y) * dotV v v + dotK p (mv h y) * dotV v (app2 T v) := by
  show dotT (tens p v) (addT (Hterm HK h T (tens y v)) (fun i a => 0 * tens BK v i a)) = _
  rw [dotT_add, dotT_zero_drive, Int.add_zero]
  simp only [Hterm]
  rw [dotT_add, kron_tens, kron_tens, app2_one, dotT_tens, dotT_tens,
    Int.mul_comm (dotV v v), Int.mul_comm (dotV v (app2 T v))]

theorem norm_e0 : dotV e0 e0 = 1 := by decide
theorem norm_e1 : dotV e1 e1 = 1 := by decide
theorem norm_q0 : dotV q0 q0 = 2 := by decide
theorem norm_q1 : dotV q1 q1 = 2 := by decide
theorem mean_e0 (T : M2) : dotV e0 (app2 T e0) = T 0 0 := by simp [dotV, app2, e0]
theorem mean_e1 (T : M2) : dotV e1 (app2 T e1) = T 1 1 := by simp [dotV, app2, e1]
theorem mean_q0 (T : M2) : dotV q0 (app2 T q0) = T 0 0 + T 0 1 + T 1 0 + T 1 1 := by
  simp [dotV, app2, q0]; omega
theorem mean_q1 (T : M2) : dotV q1 (app2 T q1) = T 0 0 - T 0 1 - T 1 0 + T 1 1 := by
  simp [dotV, app2, q1]; omega

/-- **Any non-scalar term is seen.** For any `n`, `H_K`, `h`, drive, port `p` and preparation `y`
with `⟨p,h y⟩ ≠ 0`, and any symmetric integer `T` that is not a multiple of the identity, two of
`e0, e1, q0, q1` give different normalised first readings (cross-multiplied by `‖·‖²`).
If `T₀₀ ≠ T₁₁`, `e0` and `e1` differ; otherwise `T₀₁ ≠ 0` and `q0`, `q1` differ. Nothing about
F-moves is used: the separating property is "non-scalar". -/
theorem nonscalar_sees {n : Nat} (HK h : Mat n) (T : M2) (BK p y : Vec n)
    (hsym : T 0 1 = T 1 0) (hns : ¬ (T 0 1 = 0 ∧ T 0 0 = T 1 1)) (hc : dotK p (mv h y) ≠ 0) :
    ∃ v ∈ [e0, e1, q0, q1], ∃ v' ∈ [e0, e1, q0, q1],
      rd1 HK h T BK p y v * dotV v' v' ≠ rd1 HK h T BK p y v' * dotV v v := by
  simp only [first_reading]
  generalize dotK p (mv HK y) = a at *
  generalize hcd : dotK p (mv h y) = c at *
  by_cases hd : T 0 0 = T 1 1
  · have h01 : T 0 1 ≠ 0 := fun h0 => hns ⟨h0, hd⟩
    refine ⟨q0, by simp, q1, by simp, ?_⟩
    rw [mean_q0, mean_q1, norm_q0, norm_q1, ← hsym]
    intro heq
    have hz : c * T 0 1 = 0 := by
      simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul] at heq
      omega
    rcases Int.mul_eq_zero.mp hz with h0 | h0
    · exact hc h0
    · exact h01 h0
  · refine ⟨e0, by simp, e1, by simp, ?_⟩
    rw [mean_e0, mean_e1, norm_e0, norm_e1]
    intro heq
    have hz : c * (T 0 0 - T 1 1) = 0 := by
      simp only [Int.mul_one] at heq
      rw [Int.mul_sub]
      omega
    rcases Int.mul_eq_zero.mp hz with h0 | h0
    · exact hc h0
    · exact hd (by omega)

/-- That report's `Π_P` is symmetric and non-scalar, so `nonscalar_sees` applies to it. -/
theorem PiP_nonscalar : PiP 0 1 = PiP 1 0 ∧ ¬ (PiP 0 1 = 0 ∧ PiP 0 0 = PiP 1 1) := by decide

/-- Mean of `Π_P`: `⟨e0,Π_P e0⟩/‖e0‖² = 1`, `⟨q0,Π_P q0⟩/‖q0‖² = 1/2`. -/
theorem PiP_means : dotV e0 (app2 PiP e0) = 1 ∧ dotV q0 (app2 PiP q0) = 1 := by decide

/-- **Wave-3a instance.** With `H_K⊗1` alone the normalised first moments of `vP = e0` and
`vQ = q0/√2` agree. After adding `h⊗Π_P` they are `1` and `1/2`: the difference is the mean
`⟨v,Π_P v⟩/⟨v,v⟩` of `Π_P` (1 on `e0`, 1/2 on `q0`), as `first_reading` shows in general. It is
an instance of `nonscalar_sees` (`Π_P` is not scalar), not an effect of `Π_P` being an F-move in Q.
Cross-multiplied (`‖e0‖² = 1`, `‖q0‖² = 2`): `2 ≠ 1`. -/
theorem converse_3a :
    rd (kron HK2 one2) e0 [0] * dotV q0 q0 = rd (kron HK2 one2) q0 [0] * dotV e0 e0 ∧
    rd (Hterm HK2 h2 PiP) e0 [0] = 1 ∧ rd (Hterm HK2 h2 PiP) q0 [0] = 1 ∧
    dotV q0 q0 = 2 ∧ dotV e0 e0 = 1 ∧
    rd (Hterm HK2 h2 PiP) e0 [0] * dotV q0 q0 ≠ rd (Hterm HK2 h2 PiP) q0 [0] * dotV e0 e0 := by
  decide +kernel

/-- The same at higher order, with nonzero drives (a genuine history). -/
theorem converse_3a_history :
    rd (Hterm HK2 h2 PiP) e0 [1, 0, 2] * dotV q0 q0
      ≠ rd (Hterm HK2 h2 PiP) q0 [1, 0, 2] * dotV e0 e0 := by
  decide +kernel

/-- The pure F-move `h⊗Z` separates P's channels: first moments `+1` and `-1`. -/
theorem pureZ_sees_P :
    rd (Hterm HK2 h2 Zm) e0 [0] = 1 ∧ rd (Hterm HK2 h2 Zm) e1 [0] = -1 := by
  decide +kernel

/-! ## 5. Limit: terms diagonal in P never separate Q's two channels -/

/-- `1 ⊗ Z`. -/
def zflip {n : Nat} (x : TV n) : TV n := fun i a => if a = 0 then x i 0 else -x i 1

theorem zflip_kron_diag {n : Nat} (h : Mat n) (T : M2) (h01 : T 0 1 = 0) (h10 : T 1 0 = 0)
    (x : TV n) : zflip (kron h T x) = kron h T (zflip x) := by
  funext i a
  revert a
  apply fin2_cases
  · simp only [zflip, kron, h01]
    apply sum_congr; intro k; simp
  · simp only [zflip, kron, h10]
    rw [← sum_neg]
    apply sum_congr; intro k; simp [Int.mul_neg]

theorem zflip_add {n : Nat} (x y : TV n) : zflip (addT x y) = addT (zflip x) (zflip y) := by
  funext i a
  revert a
  apply fin2_cases <;> simp [zflip, addT] <;> omega

theorem zflip_q0 {n : Nat} (y : Vec n) : zflip (tens y q0) = tens y q1 := by
  funext i a
  revert a
  apply fin2_cases <;> simp [zflip, tens, q0, q1]

/-- **Q-channel blindness.** For any `n`, `H_K`, `h`, any `T` diagonal in pairing P (for example
`Π_P`, or the pure F-move `Z`), any drive `B_K`, port `p_K`, preparation `y` and history `us`:
preparing, driving and reading in Q's channel `q0` gives the same transcript as `q1`. -/
theorem q_channels_blind {n : Nat} (HK h : Mat n) (T : M2) (h01 : T 0 1 = 0) (h10 : T 1 0 = 0)
    (BK pK y : Vec n) (us : List Int) :
    (sysT (Hterm HK h T) (tens BK q1) (tens pK q1)).read
        ((sysT (Hterm HK h T) (tens BK q1) (tens pK q1)).run (tens y q1) us)
      = (sysT (Hterm HK h T) (tens BK q0) (tens pK q0)).read
        ((sysT (Hterm HK h T) (tens BK q0) (tens pK q0)).run (tens y q0) us) := by
  rw [← zflip_q0 y]
  exact intertwined_readings (sysT (Hterm HK h T) (tens BK q0) (tens pK q0))
    (sysT (Hterm HK h T) (tens BK q1) (tens pK q1)) zflip
    (by intro x
        show zflip (Hterm HK h T x) = Hterm HK h T (zflip x)
        simp only [Hterm]
        rw [zflip_add, zflip_kron_diag HK one2 (by decide) (by decide),
          zflip_kron_diag h T h01 h10])
    (by intro u; funext i a; revert a
        apply fin2_cases <;> simp [sysT, zflip, tens, q0, q1, Int.mul_neg])
    (by intro x x'; exact zflip_add x x')
    (by intro x
        show dotT (tens pK q1) (zflip x) = dotT (tens pK q0) x
        simp only [dotT]
        apply sum_congr; intro i
        simp [tens, zflip, q0, q1, Int.neg_mul_neg])
    us (tens y q0)

/-- Wave-3a's own term is diagonal in P, so it is blind to Q's channels. -/
theorem wave3a_term_q_blind (BK pK y : Vec 2) (us : List Int) :
    (sysT (Hterm HK2 h2 PiP) (tens BK q1) (tens pK q1)).read
        ((sysT (Hterm HK2 h2 PiP) (tens BK q1) (tens pK q1)).run (tens y q1) us)
      = (sysT (Hterm HK2 h2 PiP) (tens BK q0) (tens pK q0)).read
        ((sysT (Hterm HK2 h2 PiP) (tens BK q0) (tens pK q0)).run (tens y q0) us) :=
  q_channels_blind HK2 h2 PiP (by decide) (by decide) BK pK y us

end ObeliskPairing.FMove.FMove

