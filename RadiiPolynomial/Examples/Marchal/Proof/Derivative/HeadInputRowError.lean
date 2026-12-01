import RadiiPolynomial.Examples.Marchal.Proof.Derivative.HeadInputReadback

namespace RadiiPolynomial.Examples.Marchal.Internal.Validation
open RadiiPolynomial.Examples.Marchal.Internal.Residual RadiiPolynomial.Examples.Marchal.Internal.Center RadiiPolynomial.Examples.Marchal.Internal.FamilyResidual
open RadiiPolynomial RadiiPolynomial.lpOneAlg
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

theorem norm_decoded_derivativeCell_error
    (s count : ℕ) (text : String)
    (hInput : inputWitnessCheck (groupsInWindow s count) s count text=true)
    (c : ℕ) (hc : c<count) (q : Fin nearColumnCount) (hq : q.val=s+c)
    (i : Fin activeRows) :
    ‖paramSynth 100 (fun n => integerDecode (headNumerator q i n)) -
      pDecoded (derivativeCell (readShard s count text) c i) 100 returnGrid‖ ≤ 201/(returnGrid:ℝ) := by
  rw [pDecoded_derivativeCell]
  have hg : 0<derivativeDenom := by decide
  let f : ℤ → ℤ×ℤ := headNumerator q i
  let g : ℤ → ℤ×ℤ :=
    fun n => (readShard s count text)[(c*activeRows+i.val)*101+n.natAbs]!
  have hFormula : paramSynth 100 (fun n => gauss (g n).1 (g n).2/(returnGrid:ℂ)) =
      paramSynth 100 (fun n =>
        gauss (roundComplex (f n) derivativeDenom).1
          (roundComplex (f n) derivativeDenom).2/(returnGrid:ℂ)) := by
    apply ext_toRealSeq
    funext n
    rw [paramSynth_coeff,paramSynth_coeff]
    by_cases hn : n.natAbs≤100
    · have hn' : g n=roundComplex (f n) derivativeDenom :=
        headNumerator_round_readback s count text hInput c hc q hq i n hn
      simp only [hn,ite_true,hn']
    · simp [hn]
  change ‖paramSynth 100 (fun n => integerDecode (f n)) -
      paramSynth 100 (fun n => gauss (g n).1 (g n).2/(returnGrid:ℂ))‖ ≤ _
  rw [hFormula]
  have hp := signed_param_entry_error 100 derivativeDenom hg f
  simpa only [integerDecode,gaussianValue,div_eq_mul_inv,mul_comm,
    show 2*100+1=201 by decide,Nat.cast_ofNat] using hp

end
end RadiiPolynomial.Examples.Marchal.Internal.Validation
