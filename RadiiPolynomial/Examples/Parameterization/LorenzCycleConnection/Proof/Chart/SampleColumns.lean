import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Chart.SampleCandidate

/-! Returning the nominal Fourier column splits into the square
head defect and the off-head convolution remainder. -/
noncomputable section
namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head
open RadiiPolynomial RadiiPolynomial.lpOneAlg RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle Finset

/-- Boundedness of a map on the strong Fourier carrier follows from
uniform bounds on the weighted column norms. -/
theorem flat_norm_of_columns (ν : PosReal) (T : FlatStage ν→L[ℂ] FlatStage ν)
    (q : ℝ) (hq : 0≤q)
    (h : ∀ p, ‖T (single p 1)‖≤q*flatWeight ν p) : ‖T‖≤q := by
  have hb (p : Fin 3×ℤ) : ‖T (single p 1)‖≤q*
      FiberTrivialization.weight (E:=WeightedScalar ℂ (flatWeight ν)) p := by
    rw [WeightedScalar.fiberTrivialization_weight]
    exact h p
  let T' : FlatStage ν→L[ℂ] FlatStage ν := liftCLM (fun p=>T (single p 1)) q hb
  have he : T=T' := by
    apply continuousLinearMap_ext
    intro p
    dsimp [T']
    rw [liftCLM_single,one_smul]
  rw [he]
  exact norm_liftCLM_le _ _ hq

def flatReturn (o : Label) (n : ℕ) : WeakStage chartNu→L[ℂ]FlatStage chartNu :=
  weakPreconditioner chartNu (rawInverseMatrix (inverseMatrix o n)) (tailReturnSymbol o n)
    ((scale:ℝ)/(frequency (center o):ℝ)) (tail_return_weak_column o n)

theorem return_atom (o : Label) (n : ℕ) (p : Fin 3×ℤ) :
    flatReturn o n (single p 1)=
      match flatHead p with
      | some j => pushHead chartNu (matCLM chartNu (rawInverseMatrix (inverseMatrix o n)) (single j 1))
      | none => single p (tailReturnSymbol o n p) := by
  have hread : pullHead chartNu (weakWeight chartNu) (single p 1)=
      ((flatHead p).map (fun j=>single j 1)).getD 0 := by
    apply ext_toRealSeq
    funext j
    rw [pullHead_coeff,toRealSeq_single]
    cases hp : flatHead p with
    | none =>
      have h : atKey j≠p := by
        intro h;rw [←h,flatHead_atKey] at hp;contradiction
      simp [h,toRealSeq_zero]
    | some k =>
      have hk := atKey_flatHead hp
      simp [←hk,atKey_injective.eq_iff,toRealSeq_single]
  have hdiag : returnedTail chartNu _ _
      (tail_return_weak_column o n) (single p 1) =
      diagonalAtom chartNu (tailReturnSymbol o n) p := by
    rw [returnedTail,liftCLM_single,one_smul]
  rw [flatReturn,weakPreconditioner,_root_.add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,hread,hdiag]
  have hzero : (single p 0:FlatStage chartNu)=0 := by rw [single_smul,zero_smul]
  cases hp : flatHead p with
  | none =>
    simp only [Option.map_none,Option.getD_none,map_zero,zero_add,diagonalAtom,hp,ite_true]
  | some j =>
    have hv : ¬flatHead p=none := by rw [hp];simp
    simp only [Option.map_some,Option.getD_some,diagonalAtom,ite_eq_right hv,hzero,add_zero]

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head
