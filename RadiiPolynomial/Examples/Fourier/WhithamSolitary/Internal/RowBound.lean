import RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.TailRaw

noncomputable section
namespace RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic
open RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Cell

private theorem affine_abs_on_interval {m b l u x R : ℝ} (hl : l ≤ x) (hu : x ≤ u)
    (hfitl : |m*l+b| ≤ R) (hfitu : |m*u+b| ≤ R) : |m*x+b| ≤ R := by
  obtain ⟨hll,hlu⟩ := abs_le.mp hfitl
  obtain ⟨hul,huu⟩ := abs_le.mp hfitu
  rcases le_total 0 m with hp | hm
  · exact abs_le.mpr ⟨hll.trans (add_le_add (mul_le_mul_of_nonneg_left hl hp) le_rfl),
      (add_le_add (mul_le_mul_of_nonneg_left hu hp) le_rfl).trans huu⟩
  · exact abs_le.mpr ⟨hul.trans (add_le_add (mul_le_mul_of_nonpos_left hu hm) le_rfl),
      (add_le_add (mul_le_mul_of_nonpos_left hl hm) le_rfl).trans hlu⟩

private theorem cast_natAbs_real (z : ℤ) : (z.natAbs:ℝ)=|(z:ℝ)| := by
  calc
    _ = ((z.natAbs:ℤ):ℝ) := by simp
    _ = _ := by rw [Int.natCast_natAbs,Int.cast_abs]

private theorem nat_div_round_up (a b : ℕ) (hb : 0 < b) :
    a ≤ b*((a+b-1)/b) := by
  have h₁ := Nat.mod_add_div (a+b-1) b
  have h₂ := Nat.mod_lt (a+b-1) hb
  omega

theorem symbolGrid_pos : 0 < symbolGrid := by norm_num [symbolGrid]
theorem symbolGrid_nat_pos : 0 < symbolGrid.toNat := by norm_num [symbolGrid]

theorem symbolGrid_cast : (symbolGrid.toNat:ℝ)=(symbolGrid:ℝ) := by
  rw [← Int.cast_natCast,Int.toNat_of_nonneg symbolGrid_pos.le]

private theorem positive_minNatAbs (lo hi : ℤ) (hab : lo ≤ hi)
    (h : hi < 0 ∨ 0 < lo) : 0 < min lo.natAbs hi.natAbs := by
  have hl : lo ≠ 0 := by rcases h with h|h <;> omega
  have hh : hi ≠ 0 := by rcases h with h|h <;> omega
  exact lt_min (Int.natAbs_pos.2 hl) (Int.natAbs_pos.2 hh)

/-- Bound a signed affine two-variable numerator on all four corners, and
round upward on the same grid as the actual symbol data. -/
theorem signed_corner_ceil_bound (q b k : ℤ) {D : ℕ} (hD : 0 < D)
    (A H : GridBox) {α h : ℝ} (hA : A.encloses α) (hH : H.encloses h)
    (hSign : H.hi < 0 ∨ 0 < H.lo) :
    let val := fun x y : ℤ => (q*y+2*(symbolGrid*b+x*k)).natAbs
    let top := max (max (val A.lo H.lo) (val A.hi H.lo))
      (max (val A.lo H.hi) (val A.hi H.hi))
    let den := D*min H.lo.natAbs H.hi.natAbs
    |((q:ℝ)+2*((b:ℝ)+α*(k:ℝ))/h)/(D:ℝ)| ≤
      (((symbolGrid.toNat*top+den-1)/den : ℕ):ℝ)/(symbolGrid:ℝ) := by
  let G : ℝ := symbolGrid
  let M : ℕ := min H.lo.natAbs H.hi.natAbs
  let f := fun x y : ℝ => (q:ℝ)*y+2*(G*(b:ℝ)+x*(k:ℝ))
  let v := fun x y : ℤ => (q*y+2*(symbolGrid*b+x*k)).natAbs
  let T := max (max (v A.lo H.lo) (v A.hi H.lo)) (max (v A.lo H.hi) (v A.hi H.hi))
  let S : ℕ := D*M
  let Z : ℕ := (symbolGrid.toNat*T+S-1)/S
  change |((q:ℝ)+2*((b:ℝ)+α*(k:ℝ))/h)/(D:ℝ)| ≤ (Z:ℝ)/G
  have hG : 0 < G := by norm_num [G,symbolGrid]
  have hDR : 0 < (D:ℝ) := by exact_mod_cast hD
  obtain ⟨haL,haH⟩ := hA
  obtain ⟨hhL,hhH⟩ := hH
  have hOrder : H.lo ≤ H.hi := by exact_mod_cast hhL.trans hhH
  have hM : 0 < M := positive_minNatAbs H.lo H.hi hOrder hSign
  have hS := Nat.mul_pos hD hM
  have hV (x y : ℤ) : (v x y:ℝ)=|f x y| := by
    change ((q*y+2*(symbolGrid*b+x*k)).natAbs:ℝ) = _
    rw [cast_natAbs_real]
    unfold f G
    push_cast
    rfl
  have hCorner (x y : ℤ) (hxy : v x y ≤ T) :
      |f x y| ≤ (T:ℝ) := by rw [← hV]; exact_mod_cast hxy
  have ha (y : ℤ) (hl : v A.lo y ≤ T) (hh : v A.hi y ≤ T) :
      |f (G*α) y| ≤ (T:ℝ) := by
    have hef (x : ℝ) : f x y = (2*(k:ℝ))*x + ((q:ℝ)*y+2*G*(b:ℝ)) := by
      unfold f
      ring
    have h₁ := hCorner _ _ hl
    have h₂ := hCorner _ _ hh
    simp only [hef] at h₁ h₂ ⊢
    exact affine_abs_on_interval haL haH h₁ h₂
  have hTL : |f (G*α) H.lo| ≤ (T:ℝ) :=
    ha _ ((le_max_left _ _).trans (le_max_left _ _)) ((le_max_right _ _).trans (le_max_left _ _))
  have hTH : |f (G*α) H.hi| ≤ (T:ℝ) :=
    ha _ ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))
  have hT : |f (G*α) (G*h)| ≤ (T:ℝ) :=
    affine_abs_on_interval hhL hhH hTL hTH
  have hAbs : (M:ℝ) ≤ |G*h| := by
    unfold M
    rw [Nat.cast_min,cast_natAbs_real,cast_natAbs_real]
    rcases hSign with hs|hs
    · have hs' : (H.hi:ℝ) < 0 := by exact_mod_cast hs
      exact (min_le_right _ _).trans (by
        rw [abs_of_neg hs',abs_of_neg (hhH.trans_lt hs')]
        exact neg_le_neg hhH)
    · have hs' : 0 < (H.lo:ℝ) := by exact_mod_cast hs
      exact (min_le_left _ _).trans (by
        rw [abs_of_pos hs',abs_of_pos (hs'.trans_le hhL)]
        exact hhL)
  have hPos : 0 < |G*h| := (Nat.cast_pos.2 hM).trans_le hAbs
  have hN : h ≠ 0 := (mul_ne_zero_iff.1 (abs_pos.1 hPos)).2
  have hEq : ((q:ℝ)+2*((b:ℝ)+α*(k:ℝ))/h)/(D:ℝ) = f (G*α) (G*h) / ((D:ℝ)*(G*h)) := by
    unfold f
    field_simp
  have hgT : G*(T:ℝ) ≤ (S:ℝ)*(Z:ℝ) := by
    change (symbolGrid:ℝ)*(T:ℝ) ≤ _
    rw [← symbolGrid_cast]
    have hp : symbolGrid.toNat*T ≤ S*Z := nat_div_round_up (symbolGrid.toNat*T) S hS
    exact_mod_cast hp
  rw [hEq,abs_div,abs_mul,abs_of_pos hDR]
  apply (div_le_iff₀ (mul_pos hDR hPos)).mpr
  calc
    _ ≤ (T:ℝ) := hT
    _ ≤ ((Z:ℝ)/G)*(S:ℝ) := by
      calc
        (T:ℝ) ≤ ((Z:ℝ)*(S:ℝ))/G :=
          (le_div_iff₀ hG).2 (by simpa [mul_comm] using hgT)
        _ = _ := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (div_nonneg (by positivity) hG.le)
      dsimp only [S]
      push_cast
      exact mul_le_mul_of_nonneg_left hAbs hDR.le

theorem tailPacket_den_pos (w : WaveCase) : 0 < (tailPacket w).den := by
  cases w <;> native_decide

theorem highRowCeil_sound (w : WaveCase) (i : ℕ) (j : Fin (w.data.order+1)) :
    |boundaryValue w i j.val| ≤ (highRowCeil (tailPacket w) i j.val:ℝ)/(symbolGrid:ℝ) := by
  let P := tailPacket w
  let t := boundaryNumerators P i j.val
  let A := P.alphaI
  let H := P.headI[j.val]!
  have hA : A.encloses (alpha (caseModel w) w.data) := symbolAlpha_sound w
  have hH : H.encloses (cellLinearSymbol (caseModel w) w.data.halfWidth j.val) :=
    symbolHead_sound w j
  have hSign : H.hi<0 ∨ 0<H.lo := actual_symbol_signs w j
  exact signed_corner_ceil_bound t.1 t.2.1 t.2.2 (tailPacket_den_pos w) A H hA hH hSign

end RadiiPolynomial.Examples.Fourier.WhithamSolitary.Internal.Periodic
