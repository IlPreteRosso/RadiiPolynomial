import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.RowSynthesis

namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
open RadiiPolynomial RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Fourier
open scoped BigOperators
noncomputable section

def convolutionValue (n : Fin 2) (i j : Fin 3) (t : ℝ) : State →L[ℂ] State →L[ℂ] ℂ :=
  ∑ a : Fin 2, ∑ b : Fin 2, if a.val+b.val=n.val then
    (value a i t).smulRight (value b j t) else 0

def quadraticValue (n : Fin 2) (c : Fin 3) (t : ℝ) : State →L[ℂ] State →L[ℂ] ℂ :=
  (lpOneAlg.coeffCLM .frequency : State →L[ℂ] ℂ).smulRight (slope n c t) +
  (n.val:ℂ) • (lpOneAlg.coeffCLM .rate : State →L[ℂ] ℂ).smulRight (value n c t) +
  (if c=1 then convolutionValue n 0 2 t else 0) -
  (if c=2 then convolutionValue n 0 1 t else 0)

theorem value_atom (n : Fin 2) (j : Fin 3) (t : ℝ) (p : Slot) :
    value n j t (lpOneAlg.single p 1) = waveAtom t n j p := by simp [value]
theorem slope_atom (n : Fin 2) (j : Fin 3) (t : ℝ) (p : Slot) :
    slope n j t (lpOneAlg.single p 1) = dWaveAtom t n j p := by simp [slope]
theorem row_atom (n : Fin 2) (j : Fin 3) (t : ℝ) (p : Slot) (z : ℂ) :
    rowValue n j t (lpOneAlg.single p z) = z*waveAtom t n j p := by simp [rowValue,smul_eq_mul]

theorem conv_apply (n : Fin 2) (i j : Fin 3) (t : ℝ) (x y : State) :
    convolutionValue n i j t x y = ∑ a : Fin 2, ∑ b : Fin 2, if a.val+b.val=n.val then
      value a i t x * value b j t y else 0 := by
  unfold convolutionValue
  simp only [sum_apply]
  apply Finset.sum_congr rfl;intro a _
  apply Finset.sum_congr rfl;intro b _
  split_ifs <;> simp [ContinuousLinearMap.smulRight_apply,smul_eq_mul]

private theorem bilinear_if (p : Prop) [Decidable p] (A : State →L[ℂ] State →L[ℂ] ℂ) (x y : State) :
    (if p then A else 0) x y = if p then A x y else 0 := by split <;> rfl

theorem qvalue_apply (n : Fin 2) (c : Fin 3) (t : ℝ) (x y : State) :
    quadraticValue n c t x y = lpOneAlg.toRealSeq x .frequency * slope n c t y +
    (n.val:ℂ) * (lpOneAlg.toRealSeq x .rate * value n c t y) +
    (if c=1 then convolutionValue n 0 2 t x y else 0) -
    (if c=2 then convolutionValue n 0 1 t x y else 0) := by
  simp only [quadraticValue,add_apply,sub_apply,smul_apply,ContinuousLinearMap.smulRight_apply,
    smul_eq_mul,lpOneAlg.coeffCLM_apply,bilinear_if]

private theorem conv_on_modes (n a b : Fin 2) (i j r s : Fin 3) (k l : ℤ) (t : ℝ) :
    convolutionValue n i j t (lpOneAlg.single (.mode a r k) 1) (lpOneAlg.single (.mode b s l) 1) =
      if a.val+b.val=n.val ∧ i=r ∧ j=s then character (k+l) t else 0 := by
  rw [conv_apply]
  simp only [value_atom,waveAtom,character_add]
  fin_cases a <;> fin_cases b <;> fin_cases n <;>
    by_cases h:i=r <;> by_cases h':j=s <;> simp [Fin.sum_univ_two,h,h']

private theorem conv_scalar (n : Fin 2) (i j : Fin 3) (t : ℝ) (p q : Slot)
    (h : p=.frequency ∨ p=.rate ∨ q=.frequency ∨ q=.rate) :
    convolutionValue n i j t (lpOneAlg.single p 1) (lpOneAlg.single q 1)=0 := by
  rw [conv_apply]
  rcases h with rfl|rfl|rfl|rfl <;> simp [value_atom,waveAtom]

theorem quadratic_synthesis (n : Fin 2) (c : Fin 3) (t : ℝ) (x y : State) :
    rowValue n c t (quadratic x y) = quadraticValue n c t x y := by
  let left := (ContinuousLinearMap.compL ℂ State Rows ℂ (rowValue n c t)).comp quadratic
  have h : left=quadraticValue n c t := by
    apply lpOneAlg.continuousLinearMap_ext;intro p
    apply lpOneAlg.continuousLinearMap_ext;intro q
    change rowValue n c t (quadratic (lpOneAlg.single p 1) (lpOneAlg.single q 1))=_
    rw [quadratic_single]
    rw [qvalue_apply]
    simp only [lpOneAlg.toRealSeq_single,slope_atom,value_atom]
    cases p <;> cases q
    all_goals try solve | simp [atom,select,row_atom,waveAtom,dWaveAtom,conv_scalar]
    case rate.mode a r k =>
      by_cases he : n=a ∧ c=r
      · obtain ⟨rfl,rfl⟩:=he;simp [atom,select,row_atom,waveAtom,dWaveAtom,conv_scalar]
      · simp [atom,select,row_atom,waveAtom,dWaveAtom,conv_scalar,he]
    case mode.mode a r k b s l =>
      simp only [conv_on_modes]
      by_cases ha : a.val+b.val<2
      · have hlev : n=(⟨a.val+b.val,ha⟩:Fin 2) ↔ a.val+b.val=n.val := by rw [Fin.ext_iff];exact eq_comm
        by_cases hr:r=0 <;> by_cases h1:s=1 <;> by_cases h2:s=2 <;>
          by_cases c1:c=1 <;> by_cases c2:c=2 <;> by_cases hn:a.val+b.val=n.val <;>
          simp_all [atom,select,row_atom,waveAtom,eq_comm]
        all_goals intro contra; exfalso; apply contra; apply Fin.ext;change n.val=a.val+b.val; omega
      · have hn:a.val+b.val≠n.val := by omega
        simp [atom,select,ha,hn]
  exact DFunLike.congr_fun (DFunLike.congr_fun h x) y

end
end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
