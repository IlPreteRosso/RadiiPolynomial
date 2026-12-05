import RadiiPolynomial.Algebra.Polynomial.CompPoly.Core

/-!
# Polynomial interpretation on finite data

The stored data only need executable operations. The same interpreter
evaluates numerical descriptions and exact expressions.
An operation-preserving relation gives expression soundness. Exact decoding
uses the graph of the decoder, and interval evaluation uses membership.
-/

namespace MvPolyBridge.CompPoly

/-- The executable operations consumed by a computable rational polynomial. -/
structure Ops (D : Type*) where
  constant : ℚ → D
  add : D → D → D
  sub : D → D → D
  mul : D → D → D
  neg : D → D
  scale : ℚ → D → D

/-- Evaluate a polynomial with explicit operations on its representation. -/
def evalWith {D : Type*} (op : Ops D) (x : Fin L → D) : CompPoly L → D
  | .C q => op.constant q
  | .X i => x i
  | .add p q => op.add (evalWith op x p) (evalWith op x q)
  | .sub p q => op.sub (evalWith op x p) (evalWith op x q)
  | .mul p q => op.mul (evalWith op x p) (evalWith op x q)
  | .neg p => op.neg (evalWith op x p)
  | .smul q p => op.scale q (evalWith op x p)

/-- The operations used by the existing exact real-algebra interpretation. -/
def Ops.realAlgebra (A : Type*) [CommRing A] [Algebra ℝ A] : Ops A where
  constant := fun q => algebraMap ℝ A (q : ℝ)
  add := (· + ·)
  sub := (· - ·)
  mul := (· * ·)
  neg := (- ·)
  scale := fun q x => (q : ℝ) • x

/-- The shared interpreter with real-algebra operations reads the existing
semantic evaluator. -/
theorem evalWith_realAlgebra {A : Type*} [CommRing A] [Algebra ℝ A]
    (x : Fin L → A) (p : CompPoly L) :
    evalWith (Ops.realAlgebra A) x p = p.evalBanach x := by
  induction p <;> simp_all only [evalWith, Ops.realAlgebra, evalBanach]

/-- A relation preserved by each primitive operation on two descriptions.
The types and operations can differ; even constants must be related. -/
structure Ops.Relates {D A : Type*} (num : Ops D) (model : Ops A) (R : D → A → Prop) : Prop where
  constant : ∀ q, R (num.constant q) (model.constant q)
  add : ∀ {a b x y}, R a x → R b y → R (num.add a b) (model.add x y)
  sub : ∀ {a b x y}, R a x → R b y → R (num.sub a b) (model.sub x y)
  mul : ∀ {a b x y}, R a x → R b y → R (num.mul a b) (model.mul x y)
  neg : ∀ {a x}, R a x → R (num.neg a) (model.neg x)
  scale : ∀ q {a x}, R a x → R (num.scale q a) (model.scale q x)

/-- Related variables give related values of every polynomial. -/
theorem Ops.Relates.evalWith {D A : Type*} {num : Ops D} {model : Ops A} {R : D → A → Prop}
    (h : Relates num model R) {d : Fin L → D} {x : Fin L → A}
    (hx : ∀ i, R (d i) (x i)) (p : CompPoly L) :
    R (CompPoly.evalWith num d p) (CompPoly.evalWith model x p) := by
  induction p with
  | C q => exact h.constant q
  | X i => exact hx i
  | add p q hp hq => exact h.add hp hq
  | sub p q hp hq => exact h.sub hp hq
  | mul p q hp hq => exact h.mul hp hq
  | neg p hp => exact h.neg hp
  | smul q p hp => exact h.scale q hp

/-- The decoder preserves the primitive operations into the exact real algebra.
These are equations on decoded values, so padded rows and duplicated list
indices can retain their original representation. -/
structure ExactDecoder {D A : Type*} [CommRing A] [Algebra ℝ A]
    (op : Ops D) (decode : D → A) : Prop where
  constant : ∀ q, decode (op.constant q) = algebraMap ℝ A (q : ℝ)
  add : ∀ a b, decode (op.add a b) = decode a + decode b
  sub : ∀ a b, decode (op.sub a b) = decode a - decode b
  mul : ∀ a b, decode (op.mul a b) = decode a * decode b
  neg : ∀ a, decode (op.neg a) = -decode a
  scale : ∀ q a, decode (op.scale q a) = (q : ℝ) • decode a

/-- Primitive exact decoder equations say that the graph of the decoder
is preserved by the operations. -/
theorem ExactDecoder.relates {D A : Type*} [CommRing A] [Algebra ℝ A]
    {op : Ops D} {decode : D → A} (h : ExactDecoder op decode) :
    op.Relates (Ops.realAlgebra A) (fun d a => decode d = a) where
  constant := h.constant
  add ha hb := (h.add _ _).trans (congrArg₂ (· + ·) ha hb)
  sub ha hb := (h.sub _ _).trans (congrArg₂ (· - ·) ha hb)
  mul ha hb := (h.mul _ _).trans (congrArg₂ (· * ·) ha hb)
  neg ha := (h.neg _).trans (congrArg Neg.neg ha)
  scale := fun q {_ _} ha => (h.scale q _).trans (congrArg ((q : ℝ) • ·) ha)

/-- Primitive compatibility gives interpretation of the whole expression. -/
theorem ExactDecoder.evalWith {D A : Type*} [CommRing A] [Algebra ℝ A]
    {op : Ops D} {decode : D → A} (h : ExactDecoder op decode)
    (x : Fin L → D) (p : CompPoly L) :
    decode (CompPoly.evalWith op x p) = p.evalBanach (fun i => decode (x i)) := by
  have hp := h.relates.evalWith (x := fun i => decode (x i)) (fun _ => rfl) p
  exact hp.trans (evalWith_realAlgebra _ _)

end MvPolyBridge.CompPoly
