import Mathlib.Data.Int.Interval
import Mathlib.Analysis.Complex.Basic

noncomputable section

namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative

theorem sum_bilateral_split (N : ℕ) (f : ℤ → ℂ) :
    (∑ j ∈ Finset.Icc (-(N:ℤ)) (N:ℤ), f j) =
      ∑ n : Fin (N+1), (if n.val=0 then (1/2:ℂ) else 1)*(f n.val+f (-(n.val:ℤ))) := by
  let pos := (Finset.univ : Finset (Fin (N+1))).image (fun n => (n.val:ℤ))
  let neg := (Finset.univ : Finset (Fin (N+1))).image (fun n => -(n.val:ℤ))
  have hp (j : ℤ) : j∈pos ↔ 0≤j ∧ j≤(N:ℤ) := by
    constructor
    · intro hj
      simp only [pos,Finset.mem_image,Finset.mem_univ,true_and] at hj
      obtain ⟨n,rfl⟩ := hj
      exact ⟨by positivity, by exact_mod_cast (show n.val ≤ N by omega)⟩
    · rintro ⟨h₁,h₂⟩
      apply Finset.mem_image.2
      have hN : j.toNat ≤ N := by omega
      exact ⟨⟨j.toNat,by omega⟩,Finset.mem_univ _,Int.toNat_of_nonneg h₁⟩
  have hn (j : ℤ) : j∈neg ↔ -(N:ℤ)≤j ∧ j≤0 := by
    have he : j∈neg ↔ -j∈pos := by
      simp only [neg,pos,Finset.mem_image,Finset.mem_univ,true_and]
      exact ⟨fun ⟨n,hn⟩ => ⟨n,by omega⟩,fun ⟨n,hn⟩ => ⟨n,by omega⟩⟩
    rw [he,hp]
    omega
  have hUnion : pos∪neg=Finset.Icc (-(N:ℤ)) (N:ℤ) := by
    ext j
    simp only [Finset.mem_union,hp,hn,Finset.mem_Icc]
    omega
  have hInter : pos∩neg={0} := by
    ext j
    simp only [Finset.mem_inter,hp,hn,Finset.mem_singleton]
    omega
  have h := Finset.sum_union_inter (s₁:=pos) (s₂:=neg) (f:=f)
  rw [hUnion,hInter,Finset.sum_singleton] at h
  have he₁ : ∑ j∈pos, f j = ∑ n : Fin (N+1), f n.val := by
    unfold pos
    rw [Finset.sum_image]
    intro x _ y _ he
    apply Fin.ext
    change (x.val:ℤ)=(y.val:ℤ) at he
    exact_mod_cast he
  have he₂ : ∑ j∈neg, f j = ∑ n : Fin (N+1), f (-(n.val:ℤ)) := by
    unfold neg
    rw [Finset.sum_image]
    intro x _ y _ he
    apply Fin.ext
    change -(x.val:ℤ)=-(y.val:ℤ) at he
    have he' : (x.val:ℤ)=(y.val:ℤ) := by omega
    exact_mod_cast he'
  rw [he₁,he₂,← Finset.sum_add_distrib] at h
  let A := fun n : Fin (N+1) => f n.val+f (-(n.val:ℤ))
  have hE : (∑ n : Fin (N+1), (if n.val=0 then (1/2:ℂ) else 1)*A n) + f 0 =
      ∑ n : Fin (N+1), A n := by
    let i₀ : Fin (N+1) := 0
    have h0 : i₀∈(Finset.univ : Finset (Fin (N+1))) := Finset.mem_univ _
    rw [← Finset.sum_erase_add _ (fun n : Fin (N+1) => (if n.val=0 then (1/2:ℂ) else 1)*A n) h0,
      ← Finset.sum_erase_add _ A h0]
    have hF : ∑ n ∈ (Finset.univ.erase i₀), (if n.val=0 then (1/2:ℂ) else 1)*A n =
        ∑ n ∈ (Finset.univ.erase i₀), A n := by
      apply Finset.sum_congr rfl
      intro n hn
      have h₀ : n.val ≠ 0 := by
        intro he
        exact (Finset.mem_erase.1 hn).1 (Fin.ext he)
      simp [h₀]
    rw [hF]
    change _ + (if (i₀.val)=0 then (1/2:ℂ) else 1)*A i₀+f 0 = _+A i₀
    simp [A,i₀]
    ring
  change _ = ∑ n, (if n.val=0 then (1/2:ℂ) else 1)*A n
  exact add_right_cancel (h.trans hE.symm)

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Derivative
