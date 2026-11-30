import RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation.Analytic

/-! Exact binary64 decoding of the regenerated center and finite inverse. All
three mode signs use the symmetric Laurent convention. See `data/README.md`. -/

namespace RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation
open RadiiPolynomial RadiiPolynomial.lpOneAlg BigOperators

private def hexWord (s : String) : Nat :=
  s.foldl (fun n c =>
    16 * n + if c.toNat < 97 then c.toNat - 48 else c.toNat - 87) 0

private def words (s : String) : Array Nat :=
  ((s.splitOn "\n").filter (· ≠ "")).toArray.map hexWord

private def binary64 (w : Nat) : ℚ :=
  let e : Nat := (w / 2^52) % 2048
  let m : Nat := w % 2^52 + (if e = 0 then 0 else 2^52)
  let sign : ℚ := if w / 2^63 = 0 then 1 else -1
  sign * (m : ℚ) * (2 : ℚ) ^ (max (e : ℤ) 1 - 1075)

def centerWords : Array Nat := words (include_str "data"/"center.hex")
def inverseWords : Array Nat := words (include_str "data"/"inverse.hex")

def centerCoefficient (k n m : ℕ) : ℚ :=
  if k ≤ 20 ∧ n ≤ 24 ∧ m ≤ 24 then binary64 (centerWords[((m * 25 + n) * 21 + k)]!)
  else 0

/-- The finite inverse sends the cosine basis vector at spatial mode `j` to
a tensor Chebyshev series of cosine coefficient vectors. -/
def inverseCoefficient (i j n m : ℕ) : ℚ :=
  if i ≤ 20 ∧ j ≤ 20 ∧ n ≤ 24 ∧ m ≤ 24 then
    binary64 (inverseWords[(((m * 25 + n) * 21 + j) * 21 + i)]!)
  else 0

private def validWord (n : Nat) : Bool :=
  decide (n < 2^64 ∧ (n / 2^52) % 2048 < 2047)

theorem dataShape :
    centerWords.size = 13125 ∧ inverseWords.size = 275625 ∧
    centerWords.all validWord = true ∧ inverseWords.all validWord = true := by native_decide

def modeBox : Finset Grid :=
  Finset.Icc (-20 : ℤ) 20 ×ˢ (Finset.Icc (-24 : ℤ) 24 ×ˢ Finset.Icc (-24 : ℤ) 24)

noncomputable def approximation : Family :=
  ∑ n ∈ modeBox, single n ((centerCoefficient n.1.natAbs n.2.1.natAbs n.2.2.natAbs : ℝ) : ℂ)

theorem approximation_coeff (n : Grid) : toRealSeq approximation n =
    if n ∈ modeBox then ((centerCoefficient n.1.natAbs n.2.1.natAbs n.2.2.natAbs : ℝ) : ℂ) else 0 := by
  classical
  rw [approximation, toRealSeq_finset_sum]
  simp only [toRealSeq_single]
  simp

theorem cosine_approximation : CosineFamily approximation := by
  constructor
  · intro n
    rcases n with ⟨k,p,q⟩
    simp only [approximation_coeff, modeBox, Finset.mem_product, Finset.mem_Icc,
      Int.natAbs_neg]
    have h : (-20 ≤ -k ∧ -k ≤ 20) ↔ (-20 ≤ k ∧ k ≤ 20) := by omega
    simp only [h]
  · intro n
    rcases n with ⟨k,p,q⟩
    simp only [approximation_coeff, modeBox, Finset.mem_product, Finset.mem_Icc,
      Int.natAbs_neg]
    have h : (-24 ≤ -p ∧ -p ≤ 24) ↔ (-24 ≤ p ∧ p ≤ 24) := by omega
    simp only [h]
  · intro n
    rcases n with ⟨k,p,q⟩
    simp only [approximation_coeff, modeBox, Finset.mem_product, Finset.mem_Icc,
      Int.natAbs_neg]
    have h : (-24 ≤ -q ∧ -q ≤ 24) ↔ (-24 ≤ q ∧ q ≤ 24) := by omega
    simp only [h]
  · intro n
    rw [approximation_coeff]
    split <;> simp

end RadiiPolynomial.Examples.Fourier.CahnHilliardContinuation
