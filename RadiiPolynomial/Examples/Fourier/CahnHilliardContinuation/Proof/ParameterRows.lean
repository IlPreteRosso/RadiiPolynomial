import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Proof.NormalizedSurjectivity
import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.OperatorBounds

/-! The spatial head records finitely many rows in the real parameter
coefficient algebra. The parameter algebra retains both infinite index axes. -/

noncomputable section
namespace RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation
open RadiiPolynomial RadiiPolynomial.lpOneAlg

private theorem band_zero : SpatialBand 0 (0 : Family) := by
  intro n _
  simp [toRealSeq_zero]

private theorem band_one : SpatialBand 0 (1 : Family) := by
  intro n hn
  rw [one_eq_single_zero,toRealSeq_single,ite_eq_right]
  intro h
  simp [h] at hn

private theorem cosine_zero : CosineFamily (0 : Family) := by
  constructor <;> simp [toRealSeq_zero]

private theorem cosine_neg {x : Family} (h : CosineFamily x) : CosineFamily (-x) := by
  have h0 := (cosine_zero).sub h
  simpa only [zero_sub] using h0

def parameterRing : Subring Family where
  carrier := {a | CosineFamily a ∧ SpatialBand 0 a}
  zero_mem' := ⟨cosine_zero,band_zero⟩
  one_mem' := ⟨CosineFamily.one,band_one⟩
  add_mem' hx hy := ⟨hx.1.add hy.1,hx.2.add hy.2⟩
  mul_mem' hx hy := ⟨hx.1.mul hy.1,hx.2.mul hy.2⟩
  neg_mem' hx :=
    ⟨cosine_neg hx.1, by simpa only [zero_sub] using band_zero.sub hx.2⟩

private def projectRowColumn (j : ℤ) (n : Grid) : Family :=
  if n.1=j then familyAtom (0,n.2) else 0

def projectRow (j : ℤ) : Family →L[ℂ] Family :=
  liftCLM (projectRowColumn j) 1 fun n => by
    rw [WeightedScalar.fiberTrivialization_weight,unitWeight,mul_one,projectRowColumn]
    split_ifs <;> simp [norm_familyAtom]

private theorem projectRow_atom (j : ℤ) (n : Grid) :
    projectRow j (familyAtom n) = projectRowColumn j n := by simp [projectRow]

theorem projectRow_coeff (j : ℤ) (x : Family) (n : Grid) :
    toRealSeq (projectRow j x) n = if n.1=0 then toRealSeq x (j,n.2) else 0 := by
  let c : Family →L[ℂ] ℂ := coeffCLM n
  have hsum := (hasSum_single_mapCLM (projectRow j) x).mapL c
  change c (projectRow j x) = _
  rw [← hsum.tsum_eq]
  have hi (i : Grid) : c (projectRow j (single i (toRealSeq x i))) =
      if i.1=j ∧ n=(0,i.2) then toRealSeq x i else 0 := by
    rw [single_smul,map_smul,projectRow_atom,projectRowColumn,map_smul,coeffCLM_apply]
    by_cases h : i.1=j
    · simp [h,toRealSeq_single,smul_eq_mul]
    · simp [h,toRealSeq_zero]
  simp_rw [hi]
  by_cases h : n.1=0
  · rw [ite_eq_left h,tsum_eq_single (j,n.2)]
    · have hn : n=(0,n.2) := by rcases n with ⟨k,p⟩; simp_all
      exact ite_eq_left ⟨rfl,hn⟩
    · intro i hi
      apply ite_eq_right
      rintro ⟨h₁,h₂⟩
      have he : n.2=i.2 := @congrArg Grid (ℤ×ℤ) n (0,i.2) Prod.snd h₂
      exact hi (Prod.ext h₁ he.symm)
  · rw [ite_eq_right h]
    have ho (i : Grid) : ¬(i.1=j ∧ n=(0,i.2)) :=
      fun ht => h (congrArg Prod.fst ht.2)
    simp_rw [ite_eq_right (ho _),tsum_zero]

theorem projectRow_parameter {x : Family} (hx : CosineFamily x) (j : ℤ) :
    projectRow j x ∈ parameterRing := by
  refine ⟨?_,?_⟩
  · constructor
    · intro n; simp [projectRow_coeff,neg_eq_zero]
    · intro n
      simp only [projectRow_coeff]
      rw [hx.param₁ (j,n.2)]
    · intro n
      simp only [projectRow_coeff]
      rw [hx.param₂ (j,n.2)]
    · intro n
      rw [projectRow_coeff]
      split_ifs <;> simp [hx.real]
  · intro n hn
    rw [projectRow_coeff,ite_eq_right (by intro h; simp [h] at hn)]

abbrev ParameterRows := Fin 21 → parameterRing

def cosineHeadRead : CosineCoefficients →+ ParameterRows where
  toFun x j := ⟨projectRow (j.val:ℤ) (x:Family),projectRow_parameter (cosine_state x) _⟩
  map_zero' := by
    funext j
    apply Subtype.ext
    exact map_zero (projectRow (j.val:ℤ))
  map_add' x y := by
    funext j
    apply Subtype.ext
    exact map_add (projectRow (j.val:ℤ)) (x:Family) (y:Family)

end RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Validation
