import RadiiPolynomial.Certification.Fourier.System.Data
import RadiiPolynomial.Certification.RadiiPolynomialQ

/-!
# The checks of the rational record

The computable quantities of a record `Q : SystemFourierLeafQ L T` and its two decidable
predicates:

* `Q.Checks` (combinations; one decision): `Sinv S = 1`; the mask condition on `c₂`;
  `Pinv · principal(S c₁, S c₂) = 1`; `Dinv n · μmix(n) = 1` at every mode off the head with
  `|n| < N₁` (`n = 0` included when the head is empty); the producer's absorption `x` with
  `x ≤ θ < 1`, `1 ≤ N₁`; the head inside the window `|n| < N₁`; the declared bandwidths against
  the computed atoms (kernel, centre, forcing, mixed rows at the centre); conjugate symmetry of
  the centre and of `g₀`, `g₁`; the row sums of the three budgets; the variation of the mixed
  collected rows (`lipschitzBoundK` over `ℚ` with `κ = 1`, unit `1`); `Λ Nvar ≤ Z₂ r₀`;
  `0 < r₀`; the radii inequality `Z₂ r₀² − (1 − Z₀ − Z₁) r₀ + Y₀ < 0`; the nonnegativities.
* `Q.ChunkChecks` (the masses; one decision): the columns of `Z₀` (head × head, exact); the
  near columns `|k| < N₁ + w` of `Z₁` (head outputs and window outputs exact and signed, outputs
  `|n| ≥ N₁` through the producer on the signed vector `kernel(n − k) e_j`); the far columns of
  `Z₁` (producer at `N₁`, summed over the kernel band); the columns of `A_X` (head: table masses;
  window: `Dinv`; beyond: producer entry caps); `Y₀` (constant part and slope, each split head /
  window / beyond); `‖xBar i‖ ≤ β i`.

Both predicates close by `decide +kernel` on small records (the two examples of the library).
On a record with a long centre (61 modes per component) and a cubic term, the two band clauses
of `Checks` that compute convolution atoms (`band_kernel`, `band_fmixEval`) stop with the
kernel's recursion-depth error; such a record is closed by `native_decide`, which adds its
axioms.

The shared tables (the kernel of the Jacobian at the centre and the two residual parts) are
arrays computed once, as the argument of `ChunkChecksWith`: each polynomial evaluation enters its
row as an argument, and every read is in constant time. The producer collects each vector by
`Pinv` once (`pinvU`). Every modulus is bounded above by `cabsU`.

The untrusted authoring helpers that propose `Mh`, `x` and the budgets by `#eval` are in
`Propose.lean`, outside the trusted path (no soundness file imports it).

The soundness lemmas, one per hypothesis of `PolynomialSystem.existsUnique_rawF_jacXL` at the
mixed data, are in `SoundBasic.lean` and `SoundColumns.lean`; the end theorems are in
`Certify.lean`. The proofs read the clauses of both predicates only through the named
projections `Checks.pinv`, `ChunkChecksWith.near`, … at the end of this file.
-/

open scoped ENNReal NNReal Matrix
open MvPolyBridge

namespace RadiiPolynomial.Certification.Fourier.System

/-! ### Computable quantities -/

/-- An entry of a rational matrix, as a function value (the decidability of a quantifier over
both indices is found through this function, not through `Matrix`). -/
def entQ {L : ℕ} (A : Matrix (Fin L) (Fin L) ℚ) (i j : Fin L) : ℚ := A i j

/-- The maximum of a list of rationals and `0`. -/
def qmax (l : List ℚ) : ℚ := l.foldr max 0

/-- A member of a list is at most its `qmax`. -/
theorem le_qmax {l : List ℚ} {a : ℚ} (ha : a ∈ l) : a ≤ qmax l := by
  induction l with
  | nil => exact absurd ha List.not_mem_nil
  | cons b l ih =>
    rcases List.mem_cons.1 ha with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

/-- **The shared tables** of the mass checks, as arrays (constant-time reads): the kernel of the
Jacobian at the centre (`ker[l][j][δ + w]`) and the constant and slope parts of the mixed residual
at the centre (`res₀[i][n + wRes]`, `res₁[i][n + wRes]`). -/
structure Tables where
  /-- The kernel, rows `l`, columns `j`, modes `δ = −w … w`. -/
  ker : Array (Array (Array (ℚ × ℚ)))
  /-- The constant part of the mixed residual, components `i`, modes `n = −wRes … wRes`. -/
  res₀ : Array (Array (ℚ × ℚ))
  /-- The slope (in `ε`) of the mixed residual, same layout. -/
  res₁ : Array (Array (ℚ × ℚ))

/-- The coefficients of finite data `a` at the modes `ds`, as an array (`a` is an argument, so it
is evaluated once by the caller, not once per mode). -/
def coeffRow (a : FinCoeff ℤ GaussianRat) (ds : List ℤ) : Array (ℚ × ℚ) :=
  (ds.map (pairCoeff a)).toArray

namespace SystemFourierLeafQ

variable {L T : ℕ} (Q : SystemFourierLeafQ L T)

/-- The window `|n| < N₁` of exactly inverted modes (with the head). -/
def window : List ℤ := idx (Q.N₁ - 1)

/-- The modes off the head with `|n| < N₁`: the domain of `Dinv`. -/
def offWindow : List ℤ := Q.window.filter fun n => !Q.inHead n

/-- Membership in the window, as a Boolean. -/
def inWindow (n : ℤ) : Bool := decide (|n| < (Q.N₁ : ℤ))

/-- The kernel band `−w … w`. -/
def kerList : List ℤ := idx Q.w

/-- The residual band `−wRes … wRes`. -/
def resList : List ℤ := idx Q.wRes

/-- The near columns `|k| < N₁ + w` (every column with an output in the window). -/
def nearCols : List ℤ := idx (Q.N₁ + Q.w - 1)

/-- The head fits inside the window. -/
def headFits : Prop :=
  match Q.head with
  | none => True
  | some N => N < Q.N₁

/-- `Q.headFits` is decidable (a comparison of naturals when the head is present). -/
instance : Decidable Q.headFits := by
  unfold headFits
  cases Q.head <;> infer_instance

/-- The decay `1/n²` on the mask, `1/|n|` off it (rational for integer `n`). -/
def decayQ (i : Fin L) (n : ℤ) : ℚ := if Q.second i then 1 / (n : ℚ) ^ 2 else 1 / |(n : ℚ)|

/-- The envelope of the error matrix of the mixed symbol at `N₁`
(`SystemTransfer.symbol2ErrBound` of the mixed data, over `ℚ`). -/
def errQ (m l : Fin L) : ℚ :=
  if Q.second l then |Q.c₁m m l| / Q.N₁ + |Q.c₀m m l| / (Q.N₁ : ℚ) ^ 2 else |Q.c₀m m l| / Q.N₁

/-- The absorption factor `x i / (1 − θ)`. -/
def absorb (i : Fin L) : ℚ := Q.x i / (1 - Q.θ)

/-- The signed collection `Pinv v` of a Gaussian-rational vector. -/
def pinvApply (v : Fin L → ℚ × ℚ) (i : Fin L) : ℚ × ℚ := ∑ m, cscale (Q.Pinv i m) (v m)

/-- The bounds `U((Pinv v)_l)`, `l = 0 … L − 1`, of the signed collection of `v` (`U = cabsU`). -/
def pinvU (v : Fin L → ℚ × ℚ) : List ℚ := (List.finRange L).map fun l => cabsU (Q.pinvApply v l)

/-- The producer's price at the decay `ρ` from the bounds `u = pinvU v`, read at `i`:
`ρ (u_i + x_i / (1 − θ) · max_l u_l)`. -/
def producerOf (ρ : ℚ) (u : List ℚ) (i : Fin L) : ℚ := ρ * (u.getD i.val 0 + Q.absorb i * qmax u)

/-- **The producer's price** of `(μmix(n)⁻¹ v)_i` at the decay `ρ`:
`ρ (U((Pinv v)_i) + x_i / (1 − θ) · max_l U((Pinv v)_l))`, `U = cabsU`; the collection `Pinv v`
is computed once (`pinvU v` is an argument of `producerOf`). -/
def producerBound (ρ : ℚ) (v : Fin L → ℚ × ℚ) (i : Fin L) : ℚ := Q.producerOf ρ (Q.pinvU v) i

/-- **The price of `(μmix(n)⁻¹ v)_i` at a mode `n` off the head**: exact (`Dinv`) in the window,
the producer at the decay of `n` beyond it. -/
def invBound (n : ℤ) (v : Fin L → ℚ × ℚ) (i : Fin L) : ℚ :=
  if Q.inWindow n then cabsU (∑ l, cmul (Q.Dinv n i l) (v l))
  else Q.producerBound (Q.decayQ i n) v i

/-- The constant part of the mixed residual at the centre, component `i`, mode `n`. -/
def resQ₀ (i : Fin L) (n : ℤ) : ℚ × ℚ :=
  csub (csub (∑ j, cmul (Q.muMixQ n i j) (pairCoeff (Q.centre j) n))
    (pairCoeff (Q.fmixEval i) n)) (pairCoeff (Q.gMix₀ i) n)

/-- The slope of the mixed residual at the centre (`rawF = res₀ + ε res₁`). -/
def resQ₁ (i : Fin L) (n : ℤ) : ℚ × ℚ := csub (0, 0) (pairCoeff (Q.gMix₁ i) n)

/-- The row of `resQ₀ i` on the residual band, from the evaluated mixed row `e = fmixEval i` and
the mixed forcing `g = gMix₀ i` (arguments, so each is evaluated once by the caller). -/
def resRow₀ (i : Fin L) (e g : FinCoeff ℤ GaussianRat) : Array (ℚ × ℚ) :=
  (Q.resList.map fun n => csub (csub (∑ j, cmul (Q.muMixQ n i j) (pairCoeff (Q.centre j) n))
    (pairCoeff e n)) (pairCoeff g n)).toArray

/-- The row of `resQ₁ i` on the residual band, from the mixed forcing slope `g = gMix₁ i`. -/
def resRow₁ (g : FinCoeff ℤ GaussianRat) : Array (ℚ × ℚ) :=
  (Q.resList.map fun n => csub (0, 0) (pairCoeff g n)).toArray

/-- **The tables of the record**: every polynomial evaluation (`kernelFin l j`, `fmixEval i`) and
every mixed forcing is computed once and passed to its row. -/
def tables : Tables where
  ker := ((List.finRange L).map fun l => ((List.finRange L).map fun j =>
    coeffRow (Q.kernelFin l j) Q.kerList).toArray).toArray
  res₀ := ((List.finRange L).map fun i => Q.resRow₀ i (Q.fmixEval i) (Q.gMix₀ i)).toArray
  res₁ := ((List.finRange L).map fun i => Q.resRow₁ (Q.gMix₁ i)).toArray

variable (t : Tables)

/-- The kernel read from the table in constant time (`0` off the band). -/
def kerAt (l j : Fin L) (δ : ℤ) : ℚ × ℚ :=
  if |δ| ≤ (Q.w : ℤ) then ((t.ker.getD l.val #[]).getD j.val #[]).getD (δ + Q.w).toNat (0, 0)
  else (0, 0)

/-- The constant residual read from the table in constant time (`0` off the band). -/
def resAt₀ (i : Fin L) (n : ℤ) : ℚ × ℚ :=
  if |n| ≤ (Q.wRes : ℤ) then (t.res₀.getD i.val #[]).getD (n + Q.wRes).toNat (0, 0) else (0, 0)

/-- The residual slope read from the table in constant time (`0` off the band). -/
def resAt₁ (i : Fin L) (n : ℤ) : ℚ × ℚ :=
  if |n| ≤ (Q.wRes : ℤ) then (t.res₁.getD i.val #[]).getD (n + Q.wRes).toNat (0, 0) else (0, 0)

/-- **The common sum** `∑ l, ∑_{k' ∈ F} Mh_{inlk'} c_{lj}(k' − k)` of the head defect and the head
leakage, collected before any modulus (for `k` off the head it is the leakage entry). -/
def headLeak (i j : Fin L) (k n : ℤ) : ℚ × ℚ :=
  ∑ l, csum Q.headList fun k' => cmul (Q.Mh i n l k') (Q.kerAt t l j (k' - k))

/-- **The entry of `P_F − M_h K_F(J)`**, column `(j, k)`, output `(i, n)`, `k, n` in the head:
`[n = k ∧ i = j] − ∑ l, Mh_{inlk} μmix(k)_{lj} + headLeak t i j k n`. -/
def z0Entry (i j : Fin L) (k n : ℤ) : ℚ × ℚ :=
  cadd (csub (if n = k ∧ i = j then (1, 0) else (0, 0))
    (∑ l, cmul (Q.Mh i n l k) (Q.muMixQ k l j))) (Q.headLeak t i j k n)

/-- The mass of the column `(j, k)` of `P_F − M_h K_F(J)` in the component `i` (UPPER). -/
def z0Mass (i j : Fin L) (k : ℤ) : ℚ := qsum Q.headList fun n => cabsU (Q.z0Entry t i j k n)

/-- The outputs `F ∪ (k + [−w, w])` of a near column, each once. -/
def nearOutputs (k : ℤ) : List ℤ :=
  Q.headList ++ (Q.kerList.map fun δ => k + δ).filter fun n => !Q.inHead n

/-- The price of the output `(i, n)` of the near column `(j, k)` of `T_F J + M_h P_F J Q_F`:
in the head, the leakage (only for `k` off the head); off the head, `(μmix(n)⁻¹ c_{·j}(n−k))_i`
(exact in the window, the producer beyond it). -/
def nearEntryBound (i j : Fin L) (k n : ℤ) : ℚ :=
  if Q.inHead n then (if Q.inHead k then 0 else cabsU (Q.headLeak t i j k n))
  else Q.invBound n (fun l => Q.kerAt t l j (n - k)) i

/-- The mass of a near column (UPPER). -/
def nearMass (i j : Fin L) (k : ℤ) : ℚ := qsum (Q.nearOutputs k) (Q.nearEntryBound t i j k)

/-- The mass of every far column `|k| ≥ N₁ + w` (UPPER): the producer at `N₁` on each signed
vector `c_{·j}(δ)`, summed over the band. -/
def farMass (i j : Fin L) : ℚ :=
  qsum Q.kerList fun δ => Q.producerBound (Q.decayQ i Q.N₁) (fun l => Q.kerAt t l j δ) i

/-- The head-row defect part `∑_{n ∈ F} U(∑ i, ∑_{k ∈ F} Mh_{lnik} r_{ik})` of a residual `r`. -/
def y0Head (r : Fin L → ℤ → ℚ × ℚ) (l : Fin L) : ℚ :=
  qsum Q.headList fun n => cabsU (∑ i, csum Q.headList fun k => cmul (Q.Mh l n i k) (r i k))

/-- The tail defect part `∑_{n ∈ S \ F} price((μmix(n)⁻¹ r_{·n})_l)` of a residual `r`. -/
def y0Tail (r : Fin L → ℤ → ℚ × ℚ) (l : Fin L) : ℚ :=
  qsum (Q.resList.filter fun n => !Q.inHead n) fun n => Q.invBound n (fun j => r j n) l

/-- **The defect row bound** at every `|ε| ≤ epsBar`: constant part plus `epsBar` times slope. -/
def y0Row (l : Fin L) : ℚ :=
  Q.y0Head (Q.resAt₀ t) l + Q.y0Tail (Q.resAt₀ t) l +
    Q.epsBar * (Q.y0Head (Q.resAt₁ t) l + Q.y0Tail (Q.resAt₁ t) l)

/-- The preconditioner mass of a head column: `∑_{n ∈ F} U(Mh_{injk})`. -/
def axHeadMass (i j : Fin L) (k : ℤ) : ℚ := qsum Q.headList fun n => cabsU (Q.Mh i n j k)

/-- The producer's entry cap of `μmix(n)⁻¹` for `|n| ≥ N₁`:
`ρ_i(N₁) (|Pinv_{ij}| + x_i/(1 − θ) · max_l |Pinv_{lj}|)`. -/
def axFarEntry (i j : Fin L) : ℚ :=
  Q.decayQ i Q.N₁ *
    (|Q.Pinv i j| + Q.absorb i * qmax ((List.finRange L).map fun l => |Q.Pinv l j|))

/-- The norm bound `∑_n U(centre_{i,n})` of a centre component (UPPER). -/
def centreNorm (i : Fin L) : ℚ := qsum Q.resList fun n => cabsU (pairCoeff (Q.centre i) n)

/-- The variation of the mixed collected row `l` over `ℚ` (`κ = 1`, unit `1`). -/
def variation (l : Fin L) : ℚ :=
  (Q.fmix l).lipschitzBoundK (1 : ℚ) 1 (Q.β + fun _ => Q.r₀) -
    (Q.fmix l).lipschitzBoundK (1 : ℚ) 1 Q.β

/-! ### The two predicates -/

/-- **The combination checks** (one conjunction; `decide +kernel` on small records; on the record
with a long centre described in the module text the band clauses stopped at the kernel's
recursion depth, and that record is closed by `native_decide`). -/
abbrev Checks : Prop :=
  Q.Sinv * Q.S = 1 ∧
  (∀ i j, Q.second j = false → entQ Q.c₂ i j = 0) ∧
  Q.Pinv * Q.principalMix = 1 ∧
  (∀ n ∈ Q.offWindow, ∀ i j,
    (∑ l, cmul (Q.Dinv n i l) (Q.muMixQ n l j)) = if i = j then ((1, 0) : ℚ × ℚ) else (0, 0)) ∧
  1 ≤ Q.N₁ ∧
  (∀ i, ∑ l, ∑ m, |Q.Pinv i m| * Q.errQ m l ≤ Q.x i) ∧ (∀ i, Q.x i ≤ Q.θ) ∧ Q.θ < 1 ∧
  Q.headFits ∧
  (∀ l j, ∀ p ∈ (Q.kernelFin l j).atoms, |p.1| ≤ (Q.w : ℤ)) ∧
  (∀ i, ∀ p ∈ (Q.centre i).atoms, |p.1| ≤ (Q.wRes : ℤ)) ∧
  (∀ i, ∀ p ∈ (Q.fmixEval i).atoms, |p.1| ≤ (Q.wRes : ℤ)) ∧
  (∀ i, ∀ p ∈ (Q.g₀ i).atoms, |p.1| ≤ (Q.wRes : ℤ)) ∧
  (∀ i, ∀ p ∈ (Q.g₁ i).atoms, |p.1| ≤ (Q.wRes : ℤ)) ∧
  (∀ i, ∀ n ∈ Q.resList, pairCoeff (Q.centre i) (-n) = cconj (pairCoeff (Q.centre i) n)) ∧
  (∀ i, ∀ n ∈ Q.resList, pairCoeff (Q.g₀ i) (-n) = cconj (pairCoeff (Q.g₀ i) n)) ∧
  (∀ i, ∀ n ∈ Q.resList, pairCoeff (Q.g₁ i) (-n) = cconj (pairCoeff (Q.g₁ i) n)) ∧
  (∀ i, ∑ j, Q.bZ₀ i j ≤ Q.Z₀) ∧ (∀ i, ∑ j, Q.bZ₁ i j ≤ Q.Z₁) ∧ (∀ i, ∑ j, Q.bΛ i j ≤ Q.Λ) ∧
  (∀ l, Q.variation l ≤ Q.Nvar) ∧
  Q.Λ * Q.Nvar ≤ Q.Z₂ * Q.r₀ ∧ 0 < Q.r₀ ∧
  Q.Z₂ * Q.r₀ ^ 2 - (1 - Q.Z₀ - Q.Z₁) * Q.r₀ + Q.Y₀ < 0 ∧
  0 ≤ Q.epsBar ∧ 0 ≤ Q.Z₀ ∧ 0 ≤ Q.Z₁ ∧ 0 ≤ Q.Λ ∧ 0 ≤ Q.Y₀

/-- **The mass checks at given tables** (one conjunction); only `ChunkChecks`, at the record's own
tables `Q.tables`, is consumed by the soundness lemmas: at other tables it certifies nothing. -/
abbrev ChunkChecksWith : Prop :=
  (∀ k ∈ Q.headList, ∀ i j, Q.z0Mass t i j k ≤ Q.bZ₀ i j) ∧
  (∀ k ∈ Q.nearCols, ∀ i j, Q.nearMass t i j k ≤ Q.bZ₁ i j) ∧
  (∀ i j, Q.farMass t i j ≤ Q.bZ₁ i j) ∧
  (∀ k ∈ Q.headList, ∀ i j, Q.axHeadMass i j k ≤ Q.bΛ i j) ∧
  (∀ k ∈ Q.offWindow, ∀ i j, cabsU (Q.Dinv k i j) ≤ Q.bΛ i j) ∧
  (∀ i j, Q.axFarEntry i j ≤ Q.bΛ i j) ∧
  (∀ l, Q.y0Row t l ≤ Q.Y₀) ∧
  (∀ i, Q.centreNorm i ≤ Q.β i)

/-- **The mass checks of the record** at its own tables (`decide +kernel` on small records;
`native_decide` on the record with a long centre described in the module text). -/
abbrev ChunkChecks : Prop := Q.ChunkChecksWith Q.tables

/-- `Q.Checks` is decidable (a conjunction of decidable clauses). -/
instance decidableChecks : Decidable Q.Checks := inferInstance

/-- `Q.ChunkChecksWith t` is decidable (a conjunction of decidable clauses). -/
instance decidableChunkChecksWith : Decidable (Q.ChunkChecksWith t) := inferInstance

/-- `Q.ChunkChecks` is decidable (the mass checks at the record's own tables, which are passed as
one argument and so computed once). -/
instance decidableChunkChecks : Decidable Q.ChunkChecks := Q.decidableChunkChecksWith Q.tables

/-! ### The clauses of the two predicates, by name

Every proof reads a clause through one of these projections, never by its position. -/

section Clauses

variable {Q} {t}

namespace Checks

variable (hL : Q.Checks)
include hL

/-- `Sinv` is a left inverse of the row mix `S`. -/
theorem sinv : Q.Sinv * Q.S = 1 := hL.1

/-- The second-order matrix `c₂` vanishes on the columns off the mask. -/
theorem mask : ∀ i j, Q.second j = false → Q.c₂ i j = 0 := hL.2.1

/-- `Pinv` is a left inverse of the mixed principal matrix. -/
theorem pinv : Q.Pinv * Q.principalMix = 1 := hL.2.2.1

/-- `Dinv n` is a left inverse of the mixed symbol at every mode of `offWindow`. -/
theorem dinv : ∀ n ∈ Q.offWindow, ∀ i j,
    (∑ l, cmul (Q.Dinv n i l) (Q.muMixQ n l j)) = if i = j then ((1, 0) : ℚ × ℚ) else (0, 0) :=
  hL.2.2.2.1

/-- The window size is positive. -/
theorem one_le_N₁ : 1 ≤ Q.N₁ := hL.2.2.2.2.1

/-- The producer's absorption sums are at most `x`. -/
theorem absorption : ∀ i, ∑ l, ∑ m, |Q.Pinv i m| * Q.errQ m l ≤ Q.x i := hL.2.2.2.2.2.1

/-- Every absorption factor is at most `θ`. -/
theorem x_le_θ : ∀ i, Q.x i ≤ Q.θ := hL.2.2.2.2.2.2.1

/-- The contraction factor `θ` is below one. -/
theorem θ_lt_one : Q.θ < 1 := hL.2.2.2.2.2.2.2.1

/-- The head lies inside the window. -/
theorem headFits : Q.headFits := hL.2.2.2.2.2.2.2.2.1

/-- The kernel of the Jacobian at the centre has its atoms in the band `[−w, w]`. -/
theorem band_kernel : ∀ l j, ∀ p ∈ (Q.kernelFin l j).atoms, |p.1| ≤ (Q.w : ℤ) :=
  hL.2.2.2.2.2.2.2.2.2.1

/-- The centre has its atoms in the band `[−wRes, wRes]`. -/
theorem band_centre : ∀ i, ∀ p ∈ (Q.centre i).atoms, |p.1| ≤ (Q.wRes : ℤ) :=
  hL.2.2.2.2.2.2.2.2.2.2.1

/-- The mixed rows at the centre have their atoms in the band `[−wRes, wRes]`. -/
theorem band_fmixEval : ∀ i, ∀ p ∈ (Q.fmixEval i).atoms, |p.1| ≤ (Q.wRes : ℤ) :=
  hL.2.2.2.2.2.2.2.2.2.2.2.1

/-- The constant forcing `g₀` has its atoms in the band `[−wRes, wRes]`. -/
theorem band_g₀ : ∀ i, ∀ p ∈ (Q.g₀ i).atoms, |p.1| ≤ (Q.wRes : ℤ) :=
  hL.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- The forcing slope `g₁` has its atoms in the band `[−wRes, wRes]`. -/
theorem band_g₁ : ∀ i, ∀ p ∈ (Q.g₁ i).atoms, |p.1| ≤ (Q.wRes : ℤ) :=
  hL.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- The centre is conjugate-symmetric on the residual band. -/
theorem conj_centre :
    ∀ i, ∀ n ∈ Q.resList, pairCoeff (Q.centre i) (-n) = cconj (pairCoeff (Q.centre i) n) :=
  hL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- The constant forcing `g₀` is conjugate-symmetric on the residual band. -/
theorem conj_g₀ :
    ∀ i, ∀ n ∈ Q.resList, pairCoeff (Q.g₀ i) (-n) = cconj (pairCoeff (Q.g₀ i) n) :=
  hL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- The forcing slope `g₁` is conjugate-symmetric on the residual band. -/
theorem conj_g₁ :
    ∀ i, ∀ n ∈ Q.resList, pairCoeff (Q.g₁ i) (-n) = cconj (pairCoeff (Q.g₁ i) n) :=
  hL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- The row sums of the column budgets `bZ₀` are at most `Z₀`. -/
theorem rowSum_bZ₀ : ∀ i, ∑ j, Q.bZ₀ i j ≤ Q.Z₀ :=
  hL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- The row sums of the column budgets `bZ₁` are at most `Z₁`. -/
theorem rowSum_bZ₁ : ∀ i, ∑ j, Q.bZ₁ i j ≤ Q.Z₁ :=
  hL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- The row sums of the column budgets `bΛ` are at most `Λ`. -/
theorem rowSum_bΛ : ∀ i, ∑ j, Q.bΛ i j ≤ Q.Λ :=
  hL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- The variation of every mixed collected row is at most `Nvar`. -/
theorem variation_le : ∀ l, Q.variation l ≤ Q.Nvar :=
  hL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- The second-order bound: `Λ Nvar ≤ Z₂ r₀`. -/
theorem Λ_mul_Nvar_le : Q.Λ * Q.Nvar ≤ Q.Z₂ * Q.r₀ :=
  hL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- The radius is positive. -/
theorem radius_pos : 0 < Q.r₀ :=
  hL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- The radii polynomial is negative at `r₀`. -/
theorem radii_neg : Q.Z₂ * Q.r₀ ^ 2 - (1 - Q.Z₀ - Q.Z₁) * Q.r₀ + Q.Y₀ < 0 :=
  hL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- The parameter bound `epsBar` is nonnegative. -/
theorem epsBar_nonneg : 0 ≤ Q.epsBar :=
  hL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- The bound `Z₀` is nonnegative. -/
theorem Z₀_nonneg : 0 ≤ Q.Z₀ :=
  hL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- The bound `Z₁` is nonnegative. -/
theorem Z₁_nonneg : 0 ≤ Q.Z₁ :=
  hL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- The bound `Λ` is nonnegative. -/
theorem Λ_nonneg : 0 ≤ Q.Λ :=
  hL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- The bound `Y₀` is nonnegative. -/
theorem Y₀_nonneg : 0 ≤ Q.Y₀ :=
  hL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

end Checks

namespace ChunkChecksWith

variable (hC : Q.ChunkChecksWith t)
include hC

/-- The head columns of `P_F − M_h K_F(J)` have their masses within `bZ₀`. -/
theorem z0 : ∀ k ∈ Q.headList, ∀ i j, Q.z0Mass t i j k ≤ Q.bZ₀ i j := hC.1

/-- The near columns of `T_F J + M_h P_F J Q_F` have their masses within `bZ₁`. -/
theorem near : ∀ k ∈ Q.nearCols, ∀ i j, Q.nearMass t i j k ≤ Q.bZ₁ i j := hC.2.1

/-- The far columns of `T_F J + M_h P_F J Q_F` have their masses within `bZ₁`. -/
theorem far : ∀ i j, Q.farMass t i j ≤ Q.bZ₁ i j := hC.2.2.1

/-- The head columns of `A_X` have their masses within `bΛ`. -/
theorem axHead : ∀ k ∈ Q.headList, ∀ i j, Q.axHeadMass i j k ≤ Q.bΛ i j := hC.2.2.2.1

/-- The window entries `Dinv k` of `A_X` are within `bΛ`. -/
theorem axWindow : ∀ k ∈ Q.offWindow, ∀ i j, cabsU (Q.Dinv k i j) ≤ Q.bΛ i j := hC.2.2.2.2.1

/-- The producer's entry caps of `A_X` beyond the window are within `bΛ`. -/
theorem axFar : ∀ i j, Q.axFarEntry i j ≤ Q.bΛ i j := hC.2.2.2.2.2.1

/-- The defect rows are at most `Y₀`. -/
theorem y0Row : ∀ l, Q.y0Row t l ≤ Q.Y₀ := hC.2.2.2.2.2.2.1

/-- The centre components have their norm bounds within `β`. -/
theorem centreNorm : ∀ i, Q.centreNorm i ≤ Q.β i := hC.2.2.2.2.2.2.2

end ChunkChecksWith

end Clauses

end SystemFourierLeafQ

end RadiiPolynomial.Certification.Fourier.System
