import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.CycleNumbers

import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Matrix.SparseBounds

namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive.Matrix
open scoped BigOperators

def increment (a : Array GaussianInt) (x : GaussianInt) (e : Entry) :=
  a.modify e.row fun old => old + gaussian e*x

theorem coord_increment (a : Array GaussianInt) (x : GaussianInt) (e : Entry) (k : Nat)
    (hk : k<a.size) :
    coord (increment a x e) k = coord a k + (if e.row = k then gaussian e*x else 0) := by
  simp only [coord,increment,Array.getElem?_modify,Array.getElem?_eq_getElem hk]
  split <;> simp

def addColumn (a : Array GaussianInt) (x : GaussianInt) (entries : List Entry) :=
  entries.foldl (fun b e => increment b x e) a

theorem addColumn_size (a : Array GaussianInt) (x : GaussianInt) (es : List Entry) :
    (addColumn a x es).size=a.size := by
  induction es generalizing a with
  | nil => rfl
  | cons e es ih => exact (ih _).trans (Array.size_modify ..)

def numeratorAt (es : List Entry) (k : Nat) : GaussianInt :=
  (es.map fun e => if e.row=k then gaussian e else 0).sum

theorem coord_addColumn (a : Array GaussianInt) (x : GaussianInt) (es : List Entry)
    (k : Nat) (hk : k<a.size) :
    coord (addColumn a x es) k = coord a k + numeratorAt es k*x := by
  induction es generalizing a with
  | nil => simp [addColumn,numeratorAt]
  | cons e es h =>
    change coord (addColumn (increment a x e) x es) k = _
    rw [h _ (by simpa [increment] using hk),coord_increment _ _ _ _ hk]
    simp only [numeratorAt,List.map_cons,List.sum_cons,add_mul]
    by_cases eq : e.row=k <;> simp [eq,add_assoc]

def applyColumns (cols : Array (List Entry)) (x : Array GaussianInt)
    (indices : List Nat) (start : Array GaussianInt) :=
  indices.foldl (fun a k => addColumn a (coord x k) (atColumn cols k)) start

theorem coord_applyColumns (cols : Array (List Entry)) (x : Array GaussianInt)
    (indices : List Nat) (start : Array GaussianInt) (k : Nat) (hk : k<start.size) :
    coord (applyColumns cols x indices start) k = coord start k +
      (indices.map fun j => numeratorAt (atColumn cols j) k * coord x j).sum := by
  induction indices generalizing start with
  | nil => simp [applyColumns]
  | cons j js h =>
    change coord (applyColumns cols x js (addColumn start (coord x j) (atColumn cols j))) k = _
    rw [h _ (by simpa only [addColumn_size] using hk),coord_addColumn _ _ _ _ hk]
    simp [add_assoc]

def applyNumerator (cols : Array (List Entry)) (x : Array GaussianInt) (n : Nat) :=
  applyColumns cols x (List.range n) (Array.replicate n 0)

theorem applyNumerator_eq (cols : Array (List Entry)) (x : Array GaussianInt)
    (n k : Nat) (hk : k<n) :
    coord (applyNumerator cols x n) k =
      ((List.range n).map fun j => numeratorAt (atColumn cols j) k * coord x j).sum := by
  rw [applyNumerator,coord_applyColumns _ _ _ _ _ (by simpa using hk)]
  simp [coord,hk]

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive.Matrix
