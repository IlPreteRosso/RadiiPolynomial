import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.FiniteBounds

/-! Two rational row products suffice even though the diagonal dispersion
symbol is transcendental. The output factor is the Hilbert normalization
of the cosine coordinates. -/
noncomputable section
open scoped Matrix BigOperators
namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Graph RadiiPolynomial.Examples.Fourier.WhithamSolitary

private def rationalMode (p : WaveData) (n : ℕ) : ℚ :=
  if h : n < p.order+1 then p.projected ⟨n,h⟩ else 0

def rationalEntry (p : WaveData) (k j : ℕ) : ℚ :=
  rationalMode p (Int.natAbs ((k:ℤ)-j)) + if j=0 then 0 else rationalMode p (k+j)

def rowMoment (p : WaveData) (B : Matrix (Fin (p.order+1)) (Fin (p.order+1)) ℚ)
    (power : ℕ) (i j : Fin (p.order+1)) : ℚ :=
  ∑ k, B i k * (k.val:ℚ)^power * rationalEntry p k.val j.val

def alpha (m : GraphModel) (p : WaveData) : ℝ := m.lift*(Real.pi/(p.halfWidth:ℝ))^2

theorem center_row (p : WaveData) (k j : ℕ) :
    centerMulRow p k j = 2*(rationalEntry p k j:ℝ) := by
  have h (i : ℕ) : storedCenter p i=(rationalMode p i:ℝ) := by
    unfold storedCenter rationalMode; split <;> simp
  simp only [centerMulRow,rationalEntry,Rat.cast_add,h]
  split_ifs <;> simp

theorem lift_row (m : GraphModel) (p : WaveData) (k : ℕ) :
    cellLiftSymbol m p.halfWidth k = 1+ alpha m p*(k:ℝ)^2 := by
  unfold cellLiftSymbol alpha cellFrequency
  push_cast
  ring

def rawResidual (m : GraphModel) (p : WaveData) (B : Matrix (Fin (p.order+1)) (Fin (p.order+1)) ℚ)
    (i j : Fin (p.order+1)) : ℝ :=
  (if i=j then 1 else 0) - B i j - 2*((rowMoment p B 0 i j:ℝ)+alpha m p*(rowMoment p B 2 i j:ℝ))/
    cellLinearSymbol m p.halfWidth j.val

theorem signed_entry (m : GraphModel) (p : WaveData)
    (B : Matrix (Fin (p.order+1)) (Fin (p.order+1)) ℚ) (i j : Fin (p.order+1)) :
    (1-normalizedMatrix B * finiteReference m p) i j =
      (modeMass i.val / modeMass j.val)*rawResidual m p B i j := by
  let w := fun k : Fin (p.order+1) => modeMass k.val
  let f := fun k : Fin (p.order+1) => (B i k:ℝ)
  let u := fun k : Fin (p.order+1) => (rationalEntry p k.val j.val:ℝ)
  let h := cellLinearSymbol m p.halfWidth j.val
  have hn (k : Fin (p.order+1)) : w k ≠ 0 := (modeMass_pos _).ne'
  have term (k : Fin (p.order+1)) :
      normalizedMatrix B i k * finiteReference m p k j =
      (if k=j then w i/w j*f j else 0) +
      w i/w j*2/h*(f k*u k + alpha m p*(f k*(k.val:ℝ)^2*u k)) := by
    unfold normalizedMatrix finiteReference
    rw [center_row,lift_row]
    change (w i*f k/w k)*((if k=j then 1 else 0)+w k/w j*(1+alpha m p*(k.val:ℝ)^2)*(2*u k)/h)=_
    split_ifs with he
    · subst k
      simp only [div_self (hn j)]
      ring
    · rw [zero_add,zero_add]
      field_simp [hn k,hn j]
  have h0 : (rowMoment p B 0 i j:ℝ) = ∑ k, f k*u k := by simp [rowMoment,f,u]
  have h2 : (rowMoment p B 2 i j:ℝ) = ∑ k, f k*(k.val:ℝ)^2*u k := by simp [rowMoment,f,u]
  rw [Matrix.sub_apply,Matrix.mul_apply]
  simp_rw [term]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true,Matrix.one_apply,rawResidual,h0,h2]
  change (if i=j then 1 else 0) - (w i / w j * f j + _) = w i / w j * ((if i=j then 1 else 0) - f j - 2*_/h)
  split_ifs with eq
  · subst i;simp only [div_self (hn j),one_mul];ring
  · ring

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic
