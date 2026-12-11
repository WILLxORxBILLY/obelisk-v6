import Obelisk.Readings.Pairing.PairingIsingCyclotomic
import Obelisk.Readings.Pairing.PairingIsingDiagramAction

/-!
# Extension of the exact diagram action to the bracket coefficient algebra

Lean core only. **Stated choice:** componentwise extension of the `Scalar`-linear `A₃` path action to the eight-dimensional Kauffman bracket coefficient ring of `PairingIsingCyclotomic`.

Every scalar-linear path operator extends componentwise through the two
quadratic extensions. This preserves composition and the original relations,
and makes the extended operators linear over the full bracket algebra.
-/

namespace ObeliskV6.Bridges.PairingCyclotomicAction

open Obelisk.Readings.Pairing.PairingIsing
open Obelisk.Readings.Pairing.PairingIsing.Cyclotomic
open Obelisk.Readings.Pairing.PairingIsing.Charges
open Obelisk.Readings.Pairing.PairingIsing.PathMaps
open Obelisk.Readings.Pairing.PairingIsing.Diagrams

def liftQuadratic {R : Type} {d : R} {α β : Type} (T : (α → R) → (β → R))
    (f : α → Quadratic R d) : β → Quadratic R d :=
  fun p => ⟨T (fun q => (f q).re) p, T (fun q => (f q).im) p⟩

theorem liftQuadratic_congr {R : Type} {d : R} {α β : Type}
    {T U : (α → R) → (β → R)} (h : ∀ f, T f = U f)
    (f : α → Quadratic R d) : liftQuadratic T f = liftQuadratic U f := by
  funext p
  apply Quadratic.ext
  · exact congrFun (h _) p
  · exact congrFun (h _) p

theorem liftQuadratic_comp {R : Type} {d : R} {α β γ : Type}
    (T : (β → R) → (γ → R)) (U : (α → R) → (β → R))
    (f : α → Quadratic R d) :
    liftQuadratic (fun x => T (U x)) f = liftQuadratic T (liftQuadratic U f) := rfl

theorem liftQuadratic_add {R : Type} [Lean.Grind.CommRing R] {d : R} {α β : Type}
    (T : (α → R) → (β → R))
    (hadd : ∀ f g, T (fun p => f p + g p) = fun p => T f p + T g p)
    (f g : α → Quadratic R d) :
    liftQuadratic T (fun p => f p + g p) =
      fun p => liftQuadratic T f p + liftQuadratic T g p := by
  funext p
  apply Quadratic.ext
  · exact congrFun (hadd _ _) p
  · exact congrFun (hadd _ _) p

theorem liftQuadratic_scale {R : Type} [Lean.Grind.CommRing R] {d : R} {α β : Type}
    (T : (α → R) → (β → R))
    (hadd : ∀ f g, T (fun p => f p + g p) = fun p => T f p + T g p)
    (hscale : ∀ z f, T (fun p => z * f p) = fun p => z * T f p)
    (z : Quadratic R d) (f : α → Quadratic R d) :
    liftQuadratic T (fun p => z * f p) =
      fun p => z * liftQuadratic T f p := by
  funext p
  apply Quadratic.ext
  · change T (fun q => z.re * (f q).re + (d * z.im) * (f q).im) p = _
    rw [hadd, hscale, hscale]
    rfl
  · change T (fun q => z.re * (f q).im + z.im * (f q).re) p = _
    rw [hadd, hscale, hscale]
    rfl

theorem liftQuadratic_scale_operator {R : Type} [Lean.Grind.CommRing R]
    {d : R} {α β : Type} (z : R) (T : (α → R) → (β → R))
    (f : α → Quadratic R d) :
    liftQuadratic (fun v p => z * T v p) f =
      fun p => Quadratic.embed z * liftQuadratic T f p := by
  funext p
  apply Quadratic.ext <;>
    simp only [liftQuadratic, Quadratic.mul_re, Quadratic.mul_im,
      Quadratic.embed_re, Quadratic.embed_im] <;> grind

theorem liftQuadratic_zero {R : Type} [Lean.Grind.CommRing R] {d : R} {α β : Type}
    (T : (α → R) → (β → R)) (hz : T (fun _ => 0) = fun _ => 0) :
    liftQuadratic T (fun _ => (0 : Quadratic R d)) = fun _ => 0 := by
  funext p
  apply Quadratic.ext
  · exact congrFun hz p
  · exact congrFun hz p

theorem liftQuadratic_embed {R : Type} [Lean.Grind.CommRing R] {d : R} {α β : Type}
    (T : (α → R) → (β → R)) (hz : T (fun _ => 0) = fun _ => 0) (f : α → R) :
    liftQuadratic T (fun p => Quadratic.embed (d := d) (f p)) =
      fun p => Quadratic.embed (T f p) := by
  funext p
  apply Quadratic.ext
  · rfl
  · exact congrFun hz p

abbrev VecC (n : Nat) (a b : Charge) := Path n a b → Coeff

def addC {α : Type} (f g : α → Coeff) : α → Coeff := fun p => f p + g p
def scaleC {α : Type} (z : Coeff) (f : α → Coeff) : α → Coeff := fun p => z * f p
def zeroC {α : Type} : α → Coeff := fun _ => 0
def embedVec {n : Nat} {a b : Charge} (f : Vec n a b) : VecC n a b :=
  fun p => ofScalar (f p)

def evalComplex {n m : Nat} (d : Term n m) {a b : Charge}
    (f : Path n a b → Complex) : Path m a b → Complex := liftQuadratic (eval d) f

def evalC {n m : Nat} (d : Term n m) {a b : Charge}
    (f : VecC n a b) : VecC m a b := liftQuadratic (evalComplex d) f

theorem evalComplex_add {n m : Nat} (d : Term n m) {a b : Charge}
    (f g : Path n a b → Complex) :
    evalComplex d (fun p => f p + g p) = fun p => evalComplex d f p + evalComplex d g p :=
  liftQuadratic_add (eval d) (eval_addVec d) f g

theorem evalComplex_scale {n m : Nat} (d : Term n m) {a b : Charge}
    (z : Complex) (f : Path n a b → Complex) :
    evalComplex d (fun p => z * f p) = fun p => z * evalComplex d f p :=
  liftQuadratic_scale (eval d) (eval_addVec d) (eval_scaleVec d) z f

theorem evalC_add {n m : Nat} (d : Term n m) {a b : Charge} (f g : VecC n a b) :
    evalC d (addC f g) = addC (evalC d f) (evalC d g) :=
  liftQuadratic_add (evalComplex d) (evalComplex_add d) f g

theorem evalC_scale {n m : Nat} (d : Term n m) {a b : Charge}
    (z : Coeff) (f : VecC n a b) : evalC d (scaleC z f) = scaleC z (evalC d f) :=
  liftQuadratic_scale (evalComplex d) (evalComplex_add d) (evalComplex_scale d) z f

theorem evalComplex_zero {n m : Nat} (d : Term n m) {a b : Charge} :
    evalComplex d (fun _ : Path n a b => 0) = fun _ => 0 :=
  liftQuadratic_zero (eval d) (eval_zeroVec d)

theorem evalC_zero {n m : Nat} (d : Term n m) {a b : Charge} :
    evalC d (zeroC : VecC n a b) = zeroC :=
  liftQuadratic_zero (evalComplex d) (evalComplex_zero d)

theorem evalC_comp {n m k : Nat} (d : Term m k) (e : Term n m)
    {a b : Charge} (f : VecC n a b) : evalC (.comp d e) f = evalC d (evalC e f) := rfl

theorem evalC_identity {n : Nat} {a b : Charge} (f : VecC n a b) :
    evalC (.identity n) f = f := rfl

theorem evalC_congr {n m : Nat} {d e : Term n m}
    (h : ∀ (a b : Charge) (f : Vec n a b), eval d f = eval e f)
    {a b : Charge} (f : VecC n a b) : evalC d f = evalC e f :=
  liftQuadratic_congr (fun v => liftQuadratic_congr (h a b) v) f

theorem evalC_related {n m : Nat} {d e : Term n m} (h : Related d e)
    {a b : Charge} (f : VecC n a b) : evalC d f = evalC e f :=
  evalC_congr (fun _ _ v => eval_related h v) f

theorem evalComplex_scale_term {n m : Nat} (z : Scalar) (d : Term n m)
    {a b : Charge} (f : Path n a b → Complex) :
    evalComplex (.scale z d) f = fun p => Quadratic.embed z * evalComplex d f p :=
  liftQuadratic_scale_operator z (eval d) f

theorem evalC_scale_term {n m : Nat} (z : Scalar) (d : Term n m)
    {a b : Charge} (f : VecC n a b) :
    evalC (.scale z d) f = scaleC (ofScalar z) (evalC d f) := by
  have h : @evalComplex n m (.scale z d) a b =
      fun v p => Quadratic.embed z * evalComplex d v p := by
    funext v
    exact evalComplex_scale_term z d v
  unfold evalC
  rw [h]
  exact liftQuadratic_scale_operator (Quadratic.embed z) (evalComplex d) f

theorem evalComplex_embed {n m : Nat} (d : Term n m) {a b : Charge} (f : Vec n a b) :
    evalComplex d (fun p => Quadratic.embed (f p)) =
      fun p => Quadratic.embed (eval d f p) :=
  liftQuadratic_embed (eval d) (eval_zeroVec d) f

/-- Scalar extension agrees exactly with the original path action on original coefficients. -/
theorem evalC_embed {n m : Nat} (d : Term n m) {a b : Charge} (f : Vec n a b) :
    evalC d (embedVec f) = embedVec (eval d f) := by
  change liftQuadratic (evalComplex d)
    (fun p => Quadratic.embed (Quadratic.embed (f p))) = _
  rw [liftQuadratic_embed (evalComplex d) (evalComplex_zero d)]
  rw [evalComplex_embed]
  rfl

end ObeliskV6.Bridges.PairingCyclotomicAction
