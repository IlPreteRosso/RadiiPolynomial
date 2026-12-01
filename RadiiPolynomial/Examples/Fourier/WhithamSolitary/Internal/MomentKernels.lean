import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.LaurentTables
import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.TailGridCheck
noncomputable section
namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell
open RadiiPolynomial.Examples.Fourier.WhithamSolitary

def signedArray (N : ℕ) (a : Array ℤ) (q : ℕ) : Array ℤ :=
  Array.ofFn fun r : Fin (2*N+1) =>
    let m := (r.val:ℤ)-(N:ℤ)
    m^q * rawMode N a m

def storedKernel (N : ℕ) (u : Array ℤ) (q d : ℕ) : Kernel :=
  kernel (Finset.Icc (-(N:ℤ)) N) (fun r => (((r^q*rawMode N u r:ℤ):ℂ)/(d:ℂ)))

theorem placed_signed_array (N : ℕ) (hs : 2*N<4096) (a : Array ℤ) (q d : ℕ) :
    placedTable (signedArray N a q) N d = storedKernel N a q d := by
  apply LaurentPolynomial.ext; intro i
  rw [table_read,storedKernel,coeff_kernel]
  simp only [Finset.mem_Icc]
  by_cases h : -(N:ℤ)≤ i ∧ i≤N
  · have h0 : 0≤ i+N := by omega
    have hr : (i+N).toNat<2*N+1 := by omega
    have hh : (i+N).toNat<4096 := by omega
    have hm : ((i+N).toNat:ℤ)-N=i := by omega
    simp [signedArray,h0,h,hr,hh]
  · rw [ite_eq_right h]
    by_cases hn : 0≤ i+N ∧ (i+N).toNat<4096
    · have hr : ¬(i+N).toNat<2*N+1 := by omega
      simp [signedArray,hn,hr]
    · rw [ite_eq_right hn]

theorem retained_order (w : WaveCase) : 4*w.data.order < 4096 := by cases w <;> decide

def powerIndex : Power → Fin 3 | .zero => 0 | .one => 1 | .two => 2

private theorem center_raw (w : WaveCase) (i : ℤ) :
    (rawMode w.data.order (centerNums w) i:ℂ)/(w.ud:ℂ)=centerCoeff w.data i := by
  by_cases h : i.natAbs≤w.data.order
  · have hi : i.natAbs<w.data.order+1 := by omega
    have sz : (centerNums w).size=w.data.order+1 := by cases w <;> native_decide
    have ha : i.natAbs<(centerNums w).size := sz.symm ▸ hi
    simp only [centerCoeff,storedCenter,dite_eq_left hi,rawMode,ite_eq_left h,Array.getElem?_eq_getElem ha,
      Option.getD_some]
    have hc := center_exact w ⟨i.natAbs,hi⟩
    change ((centerNums w)[i.natAbs]!:ℚ)/(w.ud:ℚ)=w.data.projected ⟨i.natAbs,hi⟩ at hc
    rw [getElem!_pos (centerNums w) i.natAbs ha] at hc
    exact_mod_cast hc
  · have hn : ¬i.natAbs<w.data.order+1 := by omega
    simp [rawMode,h,centerCoeff,storedCenter,hn]

def archiveW (w : WaveCase) : Kernel := storedKernel w.data.order (weightData w) 0 (weightDen w)

theorem packed_moment_is_kernel (w : WaveCase) (k : Power) :
    composedMoment (archiveW w) (band w.data) (centerCoeff w.data) k =
      placedTable (momentData w (powerIndex k).val).coeff (2*w.data.order) ((weightDen w)*w.ud) := by
  let n:=w.data.order
  let q:=(powerIndex k).val
  let d:=momentData w q
  have hv := actual_moments_checked w (powerIndex k)
  rw [MomentData.valid,Bool.and_eq_true] at hv
  have h := checked_table_product d.weight d.weightedCenter d.coeff n n (weightDen w) w.ud hv.2
  rw [←two_mul] at h
  change archiveW w * kernel (band w.data) (fun r => moment k r*centerCoeff w.data r) = _
  apply Eq.trans _ h
  congr 1
  · change storedKernel n (weightData w) 0 _ = placedTable (signedArray n (weightData w) 0) n _
    exact (placed_signed_array n (by have hh:=retained_order w; dsimp [n];omega) _ _ _).symm
  · change _=placedTable (signedArray n (centerNums w) q) n _
    rw [placed_signed_array n (by have hh:=retained_order w; dsimp [n];omega),storedKernel,band]
    apply congrArg (kernel _);funext r
    rw [←center_raw]
    cases k <;> simp [moment,q,powerIndex,mul_div_assoc,n]

def wCaseFn : (w : WaveCase) → Fin (w.data.order+1) → ℚ
  | .gravityCase => gravityTail
  | .capillaryCase => capillaryTail

theorem weight_exact (w : WaveCase) (i : Fin (w.data.order+1)) :
    (rawMode w.data.order (weightData w) i.val:ℚ)/(weightDen w:ℚ)=wCaseFn w i := by
  have h (v : WaveCase) : ∀ j : Fin (v.data.order+1),
      (rawMode v.data.order (weightData v) j.val:ℚ)/(weightDen v:ℚ)=wCaseFn v j := by
    cases v <;> native_decide
  exact h w i

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic
