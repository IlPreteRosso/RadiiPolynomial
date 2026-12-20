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
    (h : ∀ p, ‖T (single p 1)‖≤q*flatWeight ν p) : ‖T‖≤q :=
  T.opNorm_le_bound hq (norm_le_of_cols T (by simpa only [WeightedScalar.fiberTrivialization_weight] using h))

/-- The head layer placed in the strong carrier is the head vector of the chart layout. -/
private theorem pushHead_eq_embed (ν : PosReal) (y : FiniteLayer ν) :
    pushHead ν y=BlockReturn.embed (flatWeight ν) chartLayout (toRealSeq y) := by
  apply ext_toRealSeq
  funext q
  rw [pushHead_coeff]
  cases h : flatHead q with
  | none => exact (BlockReturn.toRealSeq_embed_tail (flatWeight ν) chartLayout _ h).symm
  | some i =>
    obtain rfl := atKey_flatHead h
    exact (BlockReturn.toRealSeq_embed_head (flatWeight ν) chartLayout _ i).symm

def flatReturn (o : Label) (n : ℕ) : WeakStage chartNu→L[ℂ]FlatStage chartNu :=
  weakPreconditioner chartNu (rawInverseMatrix (inverseMatrix o n)) (tailReturnSymbol o n)
    ((scale:ℝ)/(frequency (center o):ℝ)) (tail_return_weak_column o n)

theorem return_atom (o : Label) (n : ℕ) (p : Fin 3×ℤ) :
    flatReturn o n (single p 1)=
      match flatHead p with
      | some j => pushHead chartNu (matCLM chartNu (rawInverseMatrix (inverseMatrix o n)) (single j 1))
      | none => single p (tailReturnSymbol o n p) := by
  rw [flatReturn,weakPreconditioner]
  cases hp : flatHead p with
  | none =>
    rw [BlockReturn.blockCLM_single_tail _ _ chartLayout _ _ _ hp,one_mul]
  | some j =>
    obtain rfl := atKey_flatHead hp
    refine (BlockReturn.blockCLM_single_head _ _ chartLayout _ _ _ j 1).trans ?_
    dsimp only
    rw [one_smul,pushHead_eq_embed]
    refine congrArg _ (funext fun i => ?_)
    rw [matCLM_rows]
    simp [Matrix.mulVec,dotProduct,toRealSeq_single]

end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Chart.Head
