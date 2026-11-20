import RadiiPolynomial.Applications.Fourier.Quadratic
import RadiiPolynomial.Certification.Fourier.Head

/-!
# Rational-leaf adapter for the quadratic Fourier family on `ℓ²`

A certificate of the quadratic Fourier family `Applications/Fourier/Quadratic.lean` at a finite
head `headF N = Icc (−N) N`, a band `headF B` of `β = 2ā`, a positive weight `m : ℤ → ℝ` with
`hm : Moderate m m 1` and a symbol `μ` is, on the numerical side, an exact rational leaf: the
head record `HeadFourierLeafQ` of `Certification/Fourier/Head.lean` (the rational weight
`wQ : ℤ → ℚ`, the symbol mirror `muQ`, the candidate `ā` and the head matrix `M` as integer pairs
over a common denominator `D`, the `Z₀` and `Z₁` constants and the row and column chunks),
extended by the forcing mirror `forcQ`, the `Y₀` and `Z₂` constants, the tail-sum bound and the
chunks of the `Y₀` residual and of the `U_row` sum. This module is the adapter from such a leaf to
the family's head certificate `Cert (headF N) μ hm` on the carrier
`X = WeightedLp ℤ (WeightedScalar ℂ m) 2` and its bounds, generic in the weight, the symbol, the
forcing, `N` and `B` (no equation-specific data); the geometric carrier `X₂ ℂ ν` is the instance
`m_k = ν^|k|`, `wQ k = q^|k|`:

* **the symbol mirror** `symQ = cscale 2 ∘ abarQ` of `β = 2ā`, at which the leaf reads the maps of
  the head record (`z0RowQ`, `z0ColQ`, `kmRowQ`, `kmColQ`, `betaQ`), and the quadratic mirror maps
  `convQ`, `residQ`, `GQ`, the `Y₀` summand `y0Term` and the `U_row` row sum `urowRowQ` over the
  index list `idx N` and the residual support `idx2 N`;
* **the leaf** `QuadFourierLeafQ` and its two decidable obligations: `Checks` (support of `ā` in
  the band, reality of `ā`, the chunk coverage of the index lists, the four bound combinations,
  nonnegativity; one `decide +kernel`) and `ChunkChecks` (the per-chunk row, column and part
  bounds, which a consumer can check separately or in one conjunction); they contain the
  obligations `ChecksZ symQ` and `ChunkChecksZ symQ` of the head record (`checksZ`,
  `chunkChecksZ`); the radii inequality is checked by the consumer through the rational check
  `generalRadiiPolynomial_neg_of_Q_const` of `Certification/RadiiPolynomialQ.lean`;
* **the bridges** from the mirror to the complex objects, under the bridge hypotheses
  `hw : m n = wQ n` (every `n`), `hμ : μ n = toC (muQ n)`, `hg : coeff g n = toC (forcQ n)`; the
  symbol bridge `rawSymbol (betaOf …) = toC ∘ symQ` feeds the soundness lemmas of the head record;
* **the certificate** `QuadFourierLeafQ.cert` and the **soundness theorem**
  `QuadFourierLeafQ.cert_spec`: the `Y₀` bound, the squared `Z₁` inequality for every tail factor
  `x` with `(x²)⁻¹ ≤ tailInvSqQ`, the squared `Z₂` inequality with `T2 = t2Q`, and `0 ≤ Z1c`,
  `0 ≤ Z2c`, in the shape the family's existence theorems consume; the reality of the candidate
  on the geometric carrier is `conjRefl_abar`.

The finite checks evaluate `wQ` at the listed indices only; the cast `hw`, the tail facts of the
symbol (nonvanishing off the head, the tail-sum bound `T2`, the tail factor) and the support of
the forcing stay with the consuming theorem.
-/

open scoped ENNReal NNReal

namespace RadiiPolynomial.Certification.Fourier.Quadratic

/-! ### A. The residual support -/

section Mirror

/-- The residual support `F ∪ (F + F) = {|n| ≤ 2N}` of the head `F = headF N`. -/
def idx2 (N : ℕ) : List ℤ := (List.range (4 * N + 1)).map fun (j : ℕ) => (j : ℤ) - 2 * N

end Mirror

/-! ### B. The rational leaf and its obligations -/

section Leaf

/-- **The exact rational leaf** of a quadratic Fourier certificate on the head `|n| ≤ N` with the
band `|b| ≤ B` of `β = 2ā`: the head record (the weight `wQ`, the symbol mirror, the candidate and
the head matrix as numerator pairs over `D`, the `Z₀` and `Z₁` constants of record, the square of
the tail factor `tailInvSqQ` and the chunks of the head rows and band columns), the forcing
mirror, the `Y₀` and `Z₂` constants of record, the tail constant `t2Q` (the `T2` bound) and the
chunks of the `Y₀` residual and of the `U_row` sum (each with its generated upper bound). The
chunks are an engineering choice; `Checks` verifies that they cover the index lists. -/
structure QuadFourierLeafQ extends HeadFourierLeafQ where
  /-- The forcing mirror. -/
  forcQ : ℤ → ℚ × ℚ
  /-- The `Y₀` constant of record. -/
  Y0c : ℚ
  /-- The `Z₂` constant of record. -/
  Z2c : ℚ
  /-- The tail-sum bound `T2`. -/
  t2Q : ℚ
  /-- The `Y₀` chunks of `idx2 N` with their upper bounds. -/
  y0Parts : List (List ℤ × ℚ)
  /-- The `U_row²` chunks of `idx N` with their upper bounds. -/
  uParts : List (List ℤ × ℚ)

namespace QuadFourierLeafQ

variable (L : QuadFourierLeafQ)

/-- **The symbol mirror** `2 ā_n` of `β = 2ā`. -/
def symQ (n : ℤ) : ℚ × ℚ := cscale 2 (L.abarQ n)

/-- The normalized `Z₀` row sum of the head record at the symbol mirror `symQ`. -/
def z0RowQ (i : ℤ) : ℚ := L.toHeadFourierLeafQ.z0RowQ L.symQ i

/-- The normalized `Z₀` column sum of the head record at the symbol mirror `symQ`. -/
def z0ColQ (j : ℤ) : ℚ := L.toHeadFourierLeafQ.z0ColQ L.symQ j

/-- The normalized composed-kernel row sum of the head record at the symbol mirror `symQ`. -/
def kmRowQ (i : ℤ) : ℚ := L.toHeadFourierLeafQ.kmRowQ L.symQ i

/-- The normalized composed-kernel column sum of the head record at the symbol mirror `symQ`. -/
def kmColQ (k : ℤ) : ℚ := L.toHeadFourierLeafQ.kmColQ L.symQ k

/-- The symbol-norm majorant `∑_k (|Re| + |Im|)(2 ā_k) w_k` of `‖β‖` (UPPER). -/
def betaQ : ℚ := L.toHeadFourierLeafQ.betaQ L.symQ

/-- The raw product `(ā ⋆ ā)_n = ∑_{k ∈ head} ā_k ā_{n−k}`. -/
def convQ (n : ℤ) : ℚ × ℚ := csum (idx L.N) fun k => cmul (L.abarQ k) (L.abarQ (n - k))

/-- The raw residual `F_n(ā) = μ_n ā_n − (ā ⋆ ā)_n − g_n`. -/
def residQ (n : ℤ) : ℚ × ℚ := csub (csub (cmul (L.muQ n) (L.abarQ n)) (L.convQ n)) (L.forcQ n)

/-- The coefficients of `G ā`: `∑_j M_nj F_j(ā)` on the head, `F_n(ā)/μ_n` off it. -/
def GQ (n : ℤ) : ℚ × ℚ :=
  if -(L.N : ℤ) ≤ n ∧ n ≤ L.N then csum (idx L.N) (fun j => cmul (L.MQ n j) (L.residQ j))
  else cmul (cinv (L.muQ n)) (L.residQ n)

/-- The `Y₀` summand `‖coeff (G ā) n‖² w_n²` (EXACT). -/
def y0Term (n : ℤ) : ℚ := cnormSq (L.GQ n) * L.wQ n ^ 2

/-- The `U_row` row sum `∑_j (|Re| + |Im|)(M_ij) w_i / w_j` (UPPER for the moduli). -/
def urowRowQ (i : ℤ) : ℚ :=
  qsum (idx L.N) fun j => reim (L.MQ i j) * L.wQ i / L.wQ j

/-- **The leaf obligations** (ONE conjunction, decided by `decide +kernel`): the band fits the
head, the candidate is supported in the band and real, the chunks cover the index lists, the four
bound combinations of record hold, and the constants are nonnegative. -/
abbrev Checks : Prop :=
  L.B ≤ L.N ∧
  (∀ n ∈ idx L.N, (L.B : ℤ) < |n| → L.abarQ n = (0, 0)) ∧
  (∀ n ∈ idx L.N, L.abarQ (-n) = cconj (L.abarQ n)) ∧
  idx2 L.N = (L.y0Parts.map Prod.fst).flatten ∧
  idx L.N = (L.uParts.map Prod.fst).flatten ∧
  idx L.N = L.rowChunks.flatten ∧
  leakColsQ L.N L.B = L.colChunks.flatten ∧
  (L.y0Parts.map Prod.snd).sum ≤ L.Y0c ^ 2 ∧
  L.RzC * L.CzC ≤ L.Z0c ^ 2 ∧
  L.RmC * L.CmC + L.betaQ ^ 2 * L.tailInvSqQ ≤ L.Z1c ^ 2 ∧
  4 * ((L.uParts.map Prod.snd).sum + L.t2Q) ≤ L.Z2c ^ 2 ∧
  0 ≤ L.Y0c ∧ 0 ≤ L.Z0c ∧ 0 ≤ L.Z1c ∧ 0 ≤ L.Z2c ∧
  0 ≤ L.RzC ∧ 0 ≤ L.CzC ∧ 0 ≤ L.RmC ∧ 0 ≤ L.CmC

/-- **The per-chunk obligations**: each `Y₀` part and each `U_row²` part is at most its bound, and
the normalized rows and columns of every chunk are at most `RzC`, `CzC`, `RmC`, `CmC`. The
geometric examples assemble per-chunk proofs. Each polynomial or combined leaf discharges the
conjunction with one `native_decide`. -/
abbrev ChunkChecks : Prop :=
  (∀ p ∈ L.y0Parts, qsum p.1 L.y0Term ≤ p.2) ∧
  (∀ c ∈ L.rowChunks, ∀ i ∈ c, L.z0RowQ i ≤ L.RzC) ∧
  (∀ c ∈ L.rowChunks, ∀ j ∈ c, L.z0ColQ j ≤ L.CzC) ∧
  (∀ c ∈ L.rowChunks, ∀ i ∈ c, L.kmRowQ i ≤ L.RmC) ∧
  (∀ c ∈ L.colChunks, ∀ k ∈ c, L.kmColQ k ≤ L.CmC) ∧
  (∀ p ∈ L.uParts, qsum p.1 (fun i => L.urowRowQ i ^ 2) ≤ p.2)

/-- The leaf obligations contain the obligations of the linear part at the symbol mirror. -/
theorem checksZ (hL : L.Checks) : L.toHeadFourierLeafQ.ChecksZ L.symQ := by
  obtain ⟨hB, -, -, -, -, hcR, hcC, -, hZ0, hZ1, -, -, hZ0c, hZ1c, -, hRz, hCz, hRm, hCm⟩ := hL
  exact ⟨hB, hcR, hcC, hZ0, hZ1, hZ0c, hZ1c, hRz, hCz, hRm, hCm⟩

/-- The per-chunk obligations contain those of the linear part at the symbol mirror. -/
theorem chunkChecksZ (hC : L.ChunkChecks) : L.toHeadFourierLeafQ.ChunkChecksZ L.symQ :=
  ⟨hC.2.1, hC.2.2.1, hC.2.2.2.1, hC.2.2.2.2.1⟩

end QuadFourierLeafQ

end Leaf

noncomputable section

open RadiiPolynomial RadiiPolynomial.WeightedLp RadiiPolynomial.WeightedLp.Bilateral
  RadiiPolynomial.Fourier.Quadratic RadiiPolynomial.Fourier.IkData
open RadiiPolynomial.Fourier (rawA coeff_headOfRaw)

/-- The carrier `ℓ²_m(ℤ; ℂ)` of a weight `m`. -/
local notation "X[" m "]" => WeightedLp ℤ (WeightedScalar ℂ m) 2

/-! ### C. The residual support as a `Finset` -/

section Bridges

theorem mem_idx2 {N : ℕ} {k : ℤ} : k ∈ idx2 N ↔ -(2 * N : ℤ) ≤ k ∧ k ≤ 2 * N := by
  simp only [idx2, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩
    omega
  · rintro ⟨h1, h2⟩
    exact ⟨(k + 2 * N).toNat, by omega, by omega⟩

theorem nodup_idx2 (N : ℕ) : (idx2 N).Nodup :=
  (List.nodup_range).map fun a b h => by omega

/-- The residual support `F ∪ (F + F) = {|n| ≤ 2N}` of the head `F = headF N`. -/
theorem mem_support_iff (N : ℕ) (n : ℤ) :
    n ∈ headF N ∪ (headF N).image₂ (· + ·) (headF N) ↔ n ∈ idx2 N := by
  rw [mem_idx2, Finset.mem_union, Finset.mem_image₂, Finset.mem_Icc]
  constructor
  · rintro (h | ⟨a, ha, b, hb, rfl⟩)
    · omega
    · rw [Finset.mem_Icc] at ha hb
      omega
  · intro h
    by_cases h' : -(N : ℤ) ≤ n ∧ n ≤ N
    · exact Or.inl h'
    · right
      rcases le_or_gt n 0 with hn | hn
      · exact ⟨-(N : ℤ), Finset.mem_Icc.2 (by omega), n + N, Finset.mem_Icc.2 (by omega), by ring⟩
      · exact ⟨(N : ℤ), Finset.mem_Icc.2 (by omega), n - N, Finset.mem_Icc.2 (by omega), by ring⟩

end Bridges

/-! ### D. The leaf as complex objects -/

namespace QuadFourierLeafQ

variable (L : QuadFourierLeafQ)

section Data

variable {m : ℤ → ℝ} [PosWeight m]

/-- **The symbol bridge**: the raw coefficients of `β = 2ā` are the symbol mirror `symQ`. -/
theorem rawSymbol_betaOf_abar (l : ℤ) :
    rawSymbol (betaOf (headF L.N) (L.abar m) (L.abar_supp m)) l = toC (L.symQ l) := by
  simp only [rawSymbol_betaOf, L.coeff_abar, symQ, toC_cscale, Rat.cast_ofNat]

/-- The symbol mirror vanishes off the head. -/
theorem symQ_eq_zero_of_notMem_head : ∀ l ∉ headF L.N, L.symQ l = (0, 0) := fun l hl => by
  rw [symQ, L.abarQ_eq_zero hl]
  exact Prod.ext (mul_zero _) (mul_zero _)

/-- **The band of `β = 2ā`**: the symbol mirror vanishes off the band (the support clause). -/
theorem symQ_eq_zero (hL : L.Checks) : ∀ l ∉ headF L.B, L.symQ l = (0, 0) := fun l hl => by
  by_cases h : l ∈ idx L.N
  · have hB : (L.B : ℤ) < |l| := lt_abs.2 (by rw [Finset.mem_Icc] at hl; omega)
    rw [symQ, hL.2.1 l h hB]
    exact Prod.ext (mul_zero _) (mul_zero _)
  · exact L.symQ_eq_zero_of_notMem_head l fun h' => h (mem_idx.2 (Finset.mem_Icc.1 h'))

theorem convCoeff_abar (n : ℤ) : convCoeff (L.abar m) (L.abar m) n = toC (L.convQ n) := by
  rw [convCoeff_eq_sum (headF L.N) (L.abar_supp m) (L.abar m) n, convQ, toC_csum,
    sum_headF_eq_list]
  simp only [L.coeff_abar, toC_cmul]

/-- The raw Fourier map at the candidate is the mirror residual. -/
theorem rawF_abar {μ : ℤ → ℂ} (hμ : ∀ n, μ n = toC (L.muQ n)) {g : X[m]}
    (hg : ∀ n, coeff g n = toC (L.forcQ n)) (j : ℤ) :
    rawF μ g (L.abar m) j = toC (L.residQ j) := by
  rw [rawF, hμ, L.coeff_abar, L.convCoeff_abar, hg, residQ, toC_csub, toC_csub, toC_cmul]

/-- **The symbol norm** `‖β‖ = ∑ 2 ‖ā_k‖ m_k ≤ betaQ` (UPPER through `|Re| + |Im|`). -/
theorem norm_beta_le (hw : ∀ n, m n = (L.wQ n : ℝ)) :
    ‖betaOf (headF L.N) (L.abar m) (L.abar_supp m)‖ ≤ (L.betaQ : ℝ) :=
  L.toHeadFourierLeafQ.norm_beta_le hw L.rawSymbol_betaOf_abar L.symQ_eq_zero_of_notMem_head

/-- **Reality of the candidate** `R ā = ā` on the geometric carrier `X₂ ℂ ν` (the reality clause;
the conjugate reflection `R` is stated at the symmetric weight `ν^|k|`). -/
theorem conjRefl_abar {ν : PosReal} (hL : L.Checks) :
    conjRefl (L.abar fun k => (ν : ℝ) ^ k.natAbs) = L.abar fun k => (ν : ℝ) ^ k.natAbs :=
  ext_coeff <| funext fun n => by
    rw [coeff_conjRefl, L.coeff_abar, L.coeff_abar]
    by_cases h : n ∈ idx L.N
    · have hn : -n ∈ idx L.N := mem_idx.2 (by have := mem_idx.1 h; omega)
      have e := hL.2.2.1 (-n) hn
      rw [neg_neg] at e
      rw [e, toC_cconj]
    · have hn : -n ∉ headF L.N := fun h' =>
        h (mem_idx.2 (by have := Finset.mem_Icc.1 h'; omega))
      rw [L.abarQ_eq_zero hn, L.abarQ_eq_zero fun h' => h (mem_idx.2 (Finset.mem_Icc.1 h')),
        toC_zero, map_zero]

variable (hm : Moderate m m 1)

/-- **The coefficients of `G ā`** are the mirror `GQ` (the coefficient identity `coeff_G`, with
the forcing support and the nonvanishing tail symbol). -/
theorem coeff_G_abar_eq {μ : ℤ → ℂ} (hμ : ∀ n, μ n = toC (L.muQ n)) {g : X[m]}
    (hg : ∀ n, coeff g n = toC (L.forcQ n)) (hgs : ∀ k ∉ headF L.N, coeff g k = 0)
    (hμ0 : ∀ k ∉ headF L.N, μ k ≠ 0)
    (hs : Summable fun k => ‖tailSymbol ((headF L.N : Finset ℤ) : Set ℤ) μ k‖ ^ 2) (n : ℤ) :
    coeff (G hm (headF L.N) μ hs (L.Mop m) g (L.abar m)) n = toC (L.GQ n) := by
  have h := congrFun (coeff_G hm (headF L.N) μ hs (L.Mop m) g hgs hμ0 (L.abar m)) n
  rw [h, rawA, HeadFourierLeafQ.Mop, coeff_finMatrixCLM, GQ]
  by_cases hn : n ∈ headF L.N
  · rw [ite_eq_left hn, ite_eq_left (Finset.mem_Icc.1 hn), tailSymbol_of_mem (Finset.mem_coe.2 hn),
      zero_mul, add_zero, toC_csum, ← sum_headF_eq_list]
    exact Finset.sum_congr rfl fun j hj => by
      rw [coeff_headOfRaw, ite_eq_left hj, L.rawF_abar hμ hg, toC_cmul]
  · rw [ite_eq_right hn, ite_eq_right fun h' => hn (Finset.mem_Icc.2 h'),
      tailSymbol_of_notMem fun h' => hn (Finset.mem_coe.1 h'), zero_add, L.rawF_abar hμ hg,
      hμ, toC_cmul, toC_cinv]

end Data

/-! ### E. The bounds, the certificate and its soundness -/

section Bounds

variable {m : ℤ → ℝ} [PosWeight m] (hm : Moderate m m 1)

private theorem Y0_le (hL : L.Checks) (hC : L.ChunkChecks) (hw : ∀ n, m n = (L.wQ n : ℝ))
    {μ : ℤ → ℂ} (hμ : ∀ n, μ n = toC (L.muQ n)) {g : X[m]} (hg : ∀ n, coeff g n = toC (L.forcQ n))
    (hgs : ∀ k ∉ headF L.N, coeff g k = 0) (hμ0 : ∀ k ∉ headF L.N, μ k ≠ 0)
    (hs : Summable fun k => ‖tailSymbol ((headF L.N : Finset ℤ) : Set ℤ) μ k‖ ^ 2) :
    ‖G hm (headF L.N) μ hs (L.Mop m) g (L.abar m)‖ ≤ (L.Y0c : ℝ) := by
  have hval : ‖G hm (headF L.N) μ hs (L.Mop m) g (L.abar m)‖ ^ 2 =
      ((qsum (idx2 L.N) L.y0Term : ℚ) : ℝ) := by
    rw [norm_sq_G_abar hm (headF L.N) μ hs (L.Mop m) g (L.hPM m) (L.abar_supp m),
      sum_eq_list (nodup_idx2 L.N) (mem_support_iff L.N), cast_qsum]
    congr 1
    refine List.map_congr_left fun n _ => ?_
    rw [L.coeff_G_abar_eq hm hμ hg hgs hμ0 hs, sq_norm_toC, y0Term, Rat.cast_mul, Rat.cast_pow, hw]
  have hle : ((qsum (idx2 L.N) L.y0Term : ℚ) : ℝ) ≤ (L.Y0c : ℝ) ^ 2 := by
    exact_mod_cast (qsum_le_of_parts hL.2.2.2.1 hC.1).trans hL.2.2.2.2.2.2.2.1
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by exact_mod_cast hL.2.2.2.2.2.2.2.2.2.2.2.1)
    two_ne_zero).1 (hval.trans_le hle)

private theorem U_le (hL : L.Checks) (hC : L.ChunkChecks) (hw : ∀ n, m n = (L.wQ n : ℝ)) :
    ‖L.Mop m ∘L headReal (headF L.N)‖ ≤ √((((L.uParts.map Prod.snd).sum : ℚ) : ℝ)) := by
  refine (norm_comp_headReal_le_urow (headF L.N) (L.Mop m) (L.hPM m)).trans (Real.sqrt_le_sqrt ?_)
  have hsum : ((qsum (idx L.N) fun i => L.urowRowQ i ^ 2 : ℚ) : ℝ) =
      ∑ i ∈ headF L.N, ((L.urowRowQ i : ℚ) : ℝ) ^ 2 := by
    rw [cast_qsum, sum_headF_eq_list]
    simp only [Rat.cast_pow]
  refine le_trans ?_ (show ((qsum (idx L.N) fun i => L.urowRowQ i ^ 2 : ℚ) : ℝ) ≤
      (((L.uParts.map Prod.snd).sum : ℚ) : ℝ) by
    exact_mod_cast qsum_le_of_parts hL.2.2.2.2.1 hC.2.2.2.2.2)
  rw [hsum]
  refine Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (Finset.sum_nonneg fun j _ =>
    div_nonneg (mul_nonneg (norm_nonneg _) (PosWeight.weight_pos _).le)
      (PosWeight.weight_pos _).le) ?_ 2
  rw [urowRowQ, cast_qsum, ← sum_headF_eq_list]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [L.matrixOf_Mop]
  exact weighted_le_reim hw _ i j

private theorem uParts_sum_nonneg (hL : L.Checks) (hC : L.ChunkChecks) :
    (0 : ℝ) ≤ (((L.uParts.map Prod.snd).sum : ℚ) : ℝ) := by
  have h := qsum_le_of_parts hL.2.2.2.2.1 hC.2.2.2.2.2
  have h0 : (0 : ℚ) ≤ qsum (idx L.N) fun i => L.urowRowQ i ^ 2 := by
    rw [qsum_eq_sum]
    exact List.sum_nonneg fun x hx => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
      exact sq_nonneg _
  exact_mod_cast h0.trans h

/-- **The certificate of the leaf**: the candidate `L.abar m`, the head matrix `L.Mop m`, the
numbers `Z₀ = Z0c`, `H = √(RmC CmC)`, `U = √(∑ U_row² bounds)` and their operator bounds, under
the leaf obligations and the bridges `m = wQ`, `μ = toC ∘ muQ`. -/
def cert (hL : L.Checks) (hC : L.ChunkChecks) (hw : ∀ n, m n = (L.wQ n : ℝ)) {μ : ℤ → ℂ}
    (hμ : ∀ n, μ n = toC (L.muQ n)) : Cert (headF L.N) μ hm where
  abar := L.abar m
  M := L.Mop m
  Z₀ := L.Z0c
  H := √((L.RmC : ℝ) * L.CmC)
  U := √((((L.uParts.map Prod.snd).sum : ℚ) : ℝ))
  abar_supp := L.abar_supp m
  hPM := L.hPM m
  hZ₀ := L.Z0_le hm (L.checksZ hL) (L.chunkChecksZ hC) hw hμ L.rawSymbol_betaOf_abar
  hH := L.H_le hm (L.checksZ hL) (L.chunkChecksZ hC) hw L.rawSymbol_betaOf_abar (L.symQ_eq_zero hL)
  hU := L.U_le hL hC hw

/-- **THE SOUNDNESS THEOREM of the adapter**: under the leaf obligations, the bridges `m = wQ`,
`μ = toC ∘ muQ`, `coeff g = toC ∘ forcQ`, the forcing support, the nonvanishing tail symbol and
its square summability, the certificate `L.cert` satisfies the `Y₀` bound `‖G ā‖ ≤ Y0c`, the
squared `Z₁` inequality `H² + (‖β‖ / x)² ≤ Z1c²` for every tail factor `x` with
`(x²)⁻¹ ≤ tailInvSqQ`, the squared `Z₂` inequality `4 (U² + t2Q) ≤ Z2c²`, and `0 ≤ Z1c`,
`0 ≤ Z2c`: the bound hypotheses of the family's existence theorems at `T2 = t2Q`. -/
theorem cert_spec (hL : L.Checks) (hC : L.ChunkChecks) (hw : ∀ n, m n = (L.wQ n : ℝ)) {μ : ℤ → ℂ}
    (hμ : ∀ n, μ n = toC (L.muQ n)) {g : X[m]} (hg : ∀ n, coeff g n = toC (L.forcQ n))
    (hgs : ∀ k ∉ headF L.N, coeff g k = 0) (hμ0 : ∀ k ∉ headF L.N, μ k ≠ 0)
    (hs : Summable fun k => ‖tailSymbol ((headF L.N : Finset ℤ) : Set ℤ) μ k‖ ^ 2) :
    ‖G hm (headF L.N) μ hs (L.cert hm hL hC hw hμ).M g (L.cert hm hL hC hw hμ).abar‖ ≤
        (L.Y0c : ℝ) ∧
      (∀ x : ℝ, (x ^ 2)⁻¹ ≤ (L.tailInvSqQ : ℝ) →
        (L.cert hm hL hC hw hμ).H ^ 2 + (‖betaOf (headF L.N) (L.cert hm hL hC hw hμ).abar
          (L.cert hm hL hC hw hμ).abar_supp‖ / x) ^ 2 ≤ (L.Z1c : ℝ) ^ 2) ∧
      4 * ((L.cert hm hL hC hw hμ).U ^ 2 + (L.t2Q : ℝ)) ≤ (L.Z2c : ℝ) ^ 2 ∧
      (0 : ℝ) ≤ L.Z1c ∧ (0 : ℝ) ≤ L.Z2c := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hZ2, -, -, hZ1c, hZ2c, -, -, -, -⟩ := id hL
  refine ⟨L.Y0_le hm hL hC hw hμ hg hgs hμ0 hs,
    L.toHeadFourierLeafQ.Z1_sq_le (L.checksZ hL) hw L.rawSymbol_betaOf_abar
      L.symQ_eq_zero_of_notMem_head, ?_, by exact_mod_cast hZ1c, by exact_mod_cast hZ2c⟩
  rw [show (L.cert hm hL hC hw hμ).U ^ 2 = (((L.uParts.map Prod.snd).sum : ℚ) : ℝ) from
    Real.sq_sqrt (L.uParts_sum_nonneg hL hC)]
  exact_mod_cast hZ2

end Bounds

end QuadFourierLeafQ

end

end RadiiPolynomial.Certification.Fourier.Quadratic
