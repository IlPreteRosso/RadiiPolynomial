import RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Proof.Cycles.CycleResidual

namespace RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
open RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive.Matrix RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Archive.MatrixSoundness
open scoped BigOperators

noncomputable section
def nu (k : Int) : ℝ := (103/100:ℝ)^k.natAbs

theorem weight_majorant (k : Int) : nu k ≤ (weightUp k:ℝ)/(massGrid:ℝ) := by
  have h := Nat.le_ceil ((massGrid:ℚ)*(103/100:ℚ)^k.natAbs)
  have hq : (103/100:ℚ)^k.natAbs ≤ (weightUp k:ℚ)/(massGrid:ℚ) := by
    apply (le_div_iff₀ (by norm_num [massGrid])).mpr
    simpa only [weightUp,mul_comm] using h
  have hcast : (((103/100:ℚ)^k.natAbs : ℚ):ℝ) ≤ (((weightUp k:ℚ)/(massGrid:ℚ):ℚ):ℝ) := Rat.cast_le.mpr hq
  push_cast at hcast
  exact hcast

theorem modulus_majorant (z : GI) : ‖(z:ℂ)‖ ≤ (ceilMod z:ℝ) := by
  apply gaussian_modulus_bound
  exact cap_sound (⟨0,z.re,z.im⟩:Entry)

def matrixRow (cols : Array (List Entry)) (x : Array GI) (k : Nat) : ℂ :=
  ((List.range dim).map fun j =>
    ((numeratorAt (atColumn cols j) k:GI):ℂ)/(inverseDen:ℂ) *
    (((coord x j:GI):ℂ)/(residualDen:ℂ))).sum

private theorem decodeDot (l : List Nat) (b x : Nat → GI) :
    (l.map (fun j => ((b j:ℂ)/(inverseDen:ℂ))*((x j:ℂ)/(residualDen:ℂ)))).sum =
    (((l.map fun j => b j*x j).sum:GI):ℂ)/((inverseDen:ℂ)*residualDen) := by
  induction l with
  | nil => simp
  | cons j js h =>
    simp only [List.map_cons,List.sum_cons,map_add,map_mul,add_div]
    rw [h,div_mul_div_comm]

theorem decoded_matrix_row (cols : Array (List Entry)) (x : Array GI) (i : Fin dim) :
    matrixRow cols x i.val =
      ((coord (applyNumerator cols x dim) i.val:GI):ℂ)/((inverseDen:ℂ)*residualDen) := by
  rw [matrixRow, applyNumerator_eq cols x _ _ i.isLt]
  exact decodeDot _ _ _

def tailSymbol (v : Array GI) (n : Nat) (k : Int) : ℂ :=
  ⟨(n:ℝ)*(exponent v:ℝ)/(scale:ℝ),(k:ℝ)*(frequency v:ℝ)/(scale:ℝ)⟩

theorem imag_lower (v : Array GI) (n : Nat) (k : Int) (hω : 0 < frequency v) :
    (k.natAbs:ℝ)*(frequency v:ℝ)/(scale:ℝ) ≤ ‖tailSymbol v n k‖ := by
  have hf : (0:ℝ) < frequency v := by exact_mod_cast hω
  have hs : (0:ℝ) < scale := by norm_num [scale]
  simpa [tailSymbol,abs_div,abs_mul,abs_of_pos hf,abs_of_pos hs,Int.natCast_natAbs] using
    Complex.abs_im_le_norm (tailSymbol v n k)

def headCost (cols : Array (List Entry)) (rhs : Array GI) : ℝ :=
  ∑ i : Fin dim, nu (headK i.val)*‖matrixRow cols rhs i.val‖

def tailTerm (v rows : Array GI) (i : Fin 2406) : ℝ :=
  let k:=((i.val/3%401:Nat):Int)-200
  if k.natAbs>100 then nu k*‖((coord rows i.val:GI):ℂ)/(residualDen:ℂ)/tailSymbol v (i.val/1203) k‖ else 0

def ResidualData.cost (d : ResidualData) : ℝ :=
  headCost d.cols d.rhs + ∑ i : Fin 2406, tailTerm d.center d.rows i

def physicalCost (o : Label) : ℝ := (dataFor o).cost

theorem cap_head_entry (k : Int) (z : GI) :
    nu k*‖(z:ℂ)/((inverseDen:ℂ)*residualDen)‖ ≤
      ((weightUp k*ceilMod z:Nat):ℝ)/((massGrid*inverseDen*residualDen:Nat):ℝ) := by
  have hg : (0:ℝ)<massGrid := by norm_num [massGrid]
  have hd : (0:ℝ)<residualDen := by norm_num [residualDen,scale]
  have hq : (0:ℝ) < inverseDen := by norm_num [inverseDen]
  rw [norm_div,norm_mul,Complex.norm_natCast,Complex.norm_natCast]
  push_cast
  calc
    _ ≤ ((weightUp k:ℝ)/massGrid)*((ceilMod z:ℝ)/((inverseDen:ℝ)*residualDen)) := by
      apply mul_le_mul (weight_majorant _) _ (by positivity) (by positivity)
      apply div_le_div_of_nonneg_right (modulus_majorant _)
      positivity
    _ = _ := by ring

theorem generic_sum {n : ℕ} (a : Fin n → ℝ) (b : Fin n → Nat) (D : Nat)
    (h : ∀ j, a j ≤ (b j:ℝ)/(D:ℝ)) :
    ∑ j, a j ≤ ((∑ j, b j : Nat):ℝ)/(D:ℝ) := by
  rw [Nat.cast_sum,Finset.sum_div]
  exact Finset.sum_le_sum fun j _ => h j

theorem cap_tail_entry (k : Int) (n : Nat) (z : GI) (v : Array GI)
    (hω : 0 < frequency v) (hk : 0<k.natAbs) :
    nu k*‖(z:ℂ)/(residualDen:ℂ)/tailSymbol v n k‖ ≤
      ((weightUp k*ceilMod z*scale:Nat):ℝ)/(((massGrid*residualDen*k.natAbs:Nat):ℝ)*(frequency v:ℝ)) := by
  have hg : (0:ℝ)<massGrid := by norm_num [massGrid]
  have hd : (0:ℝ)<residualDen := by norm_num [residualDen,scale]
  have hs : (0:ℝ)<scale := by norm_num [scale]
  have hk' : (0:ℝ)<k.natAbs := by exact_mod_cast hk
  have hw : (0:ℝ)<frequency v := by exact_mod_cast hω
  rw [norm_div,norm_div,Complex.norm_natCast]
  calc
    _ ≤ ((weightUp k:ℝ)/massGrid)*((ceilMod z:ℝ)/residualDen /
        ((k.natAbs:ℝ)*(frequency v:ℝ)/scale)) := by
      apply mul_le_mul (weight_majorant _) _ (by positivity) (by positivity)
      exact div_le_div₀ (by positivity) (div_le_div_of_nonneg_right (modulus_majorant _) hd.le)
        (by positivity) (imag_lower _ _ _ hω)
    _ = _ := by push_cast; field_simp

end
end RadiiPolynomial.Examples.Parameterization.LorenzCycleConnection.Data.Cycle
