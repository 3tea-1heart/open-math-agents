import OMAStatements.S_mo_311595_c2

open OMA.S_mo_311595_c2

namespace OMA.P_mo_311595_c2

open Matrix Filter Topology
open scoped BigOperators

section Helpers

lemma posSemidef_isClosed (n : ℕ) :
    IsClosed {M : Matrix (Fin n) (Fin n) ℝ | M.PosSemidef} := by
  have h_eq : {M : Matrix (Fin n) (Fin n) ℝ | M.PosSemidef} =
      {M | Mᴴ = M} ∩ ⋂ v : Fin n → ℝ, {M | 0 ≤ star v ⬝ᵥ M *ᵥ v} := by
    ext M
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter,
      posSemidef_iff_dotProduct_mulVec, IsHermitian]
  rw [h_eq]
  refine IsClosed.inter (isClosed_eq ?_ continuous_id) (isClosed_iInter fun v => ?_)
  · exact continuous_id.matrix_conjTranspose
  · refine isClosed_le continuous_const ?_
    exact continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)

lemma posSemidef_trace_mul_nonneg {n : ℕ} {P Q : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) : 0 ≤ (P * Q).trace := by
  let U : Matrix (Fin n) (Fin n) ℝ := hP.isHermitian.eigenvectorUnitary
  let d : Fin n → ℝ := hP.isHermitian.eigenvalues
  have hspec : P = U * diagonal d * star U := by
    simpa [U, d] using hP.isHermitian.spectral_theorem
  rw [hspec, mul_assoc (U * diagonal d), trace_mul_comm (U * diagonal d) (star U * Q),
    ← mul_assoc (star U * Q) U (diagonal d), trace_mul_comm (star U * Q * U) (diagonal d)]
  have hUQU : (star U * Q * U).PosSemidef := by
    simpa [Matrix.star_eq_conjTranspose] using hQ.conjTranspose_mul_mul_same U
  simp only [Matrix.trace, Matrix.diag, diagonal_mul]
  refine Finset.sum_nonneg fun i _ => ?_
  exact mul_nonneg (hP.eigenvalues_nonneg i) hUQU.diag_nonneg

lemma posSemidef_zero_diag_row_zero {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) {i : Fin n} (hi : M i i = 0) (j : Fin n) : M i j = 0 := by
  have hdot : star (Pi.single i (1 : ℝ)) ⬝ᵥ M *ᵥ Pi.single i (1 : ℝ) = 0 := by
    simp only [dotProduct, mulVec, star_trivial, Pi.single_apply, ite_mul, one_mul, zero_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact hi
  have hmv : M *ᵥ Pi.single i (1 : ℝ) = 0 := (hM.dotProduct_mulVec_zero_iff _).mp hdot
  have hj := congr_fun hmv j
  simp only [mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.zero_apply] at hj
  have hsym := hM.isHermitian.apply j i
  simpa using hsym.trans hj

lemma trace_le_zero_of_roots_re_neg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ)
    (hM : ∀ μ : ℂ, (M.charpoly.map (algebraMap ℝ ℂ)).IsRoot μ → μ.re < 0) :
    M.trace ≤ 0 := by
  let Mc : Matrix ι ι ℂ := M.map (algebraMap ℝ ℂ)
  have htr : Mc.trace = (M.trace : ℂ) := by
    simp only [Mc, Matrix.trace, Matrix.diag, Matrix.map_apply, algebraMap_apply,
      Complex.coe_algebraMap, Complex.ofReal_sum]
  have hcp : Mc.charpoly = M.charpoly.map (algebraMap ℝ ℂ) := by
    simpa [Mc] using M.charpoly_map (algebraMap ℝ ℂ)
  have hsum := Mc.trace_eq_sum_roots_charpoly
  rw [htr, hcp] at hsum
  have hre := congr_arg Complex.re hsum
  simp only [Complex.ofReal_re] at hre
  rw [hre]
  have hmap : ((M.charpoly.map (algebraMap ℝ ℂ)).roots.sum).re =
      ((M.charpoly.map (algebraMap ℝ ℂ)).roots.map Complex.re).sum := by
    induction (M.charpoly.map (algebraMap ℝ ℂ)).roots using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simp [ih]
  rw [hmap]
  have hnonpos : ∀ l : Multiset ℝ, (∀ r ∈ l, r ≤ 0) → l.sum ≤ 0 := by
    intro l hl
    induction l using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.sum_cons]
      linarith [hl a (Multiset.mem_cons_self _ _), ih fun r hr => hl r (Multiset.mem_cons_of_mem hr)]
  refine hnonpos _ fun r hr => ?_
  rw [Multiset.mem_map] at hr
  obtain ⟨μ, hμ, rfl⟩ := hr
  have hroot : (M.charpoly.map (algebraMap ℝ ℂ)).IsRoot μ :=
    Polynomial.isRoot_of_mem_roots hμ
  exact (hM μ hroot).le

end Helpers

section Part1

lemma part1 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hHur : IsHurwitz A) (htr : A.trace = -1)
    (X : Matrix (Fin n) (Fin n) ℝ) (hF : Feasible A X) :
    -1 / 2 ≤ (A * X).trace := by
  rcases hF with ⟨hX, hAX, hHalf⟩
  let U : Matrix (Fin n) (Fin n) ℝ := hX.isHermitian.eigenvectorUnitary
  let d : Fin n → ℝ := hX.isHermitian.eigenvalues
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self hX.isHermitian.eigenvectorUnitary
  have hUstarU : star U * U = 1 := Unitary.coe_star_mul_self hX.isHermitian.eigenvectorUnitary
  have hU_tr : Uᴴ = Uᵀ := Matrix.conjTranspose_eq_transpose_of_trivial U
  have hX_spec : X = U * diagonal d * star U := by
    simpa [U, d] using hX.isHermitian.spectral_theorem
  let A' : Matrix (Fin n) (Fin n) ℝ := star U * A * U
  have hA'_tr : A'.trace = -1 := by
    rw [← htr]
    simpa [A', mul_assoc] using (trace_mul_cycle (star U) A U).trans (by rw [hUU, one_mul])
  have hA'_cp : A'.charpoly = A.charpoly := by
    simpa [A', mul_assoc] using (charpoly_mul_comm (star U) (A * U)).trans
      (by rw [mul_assoc, hUU, mul_one])
  have hA'_hur : IsHurwitz A' := by
    intro μ hμ
    rw [hA'_cp] at hμ
    exact hHur μ hμ
  have hX_conj : star U * X * U = diagonal d := by
    calc star U * X * U
        = star U * (U * diagonal d * star U) * U := by rw [hX_spec]
      _ = (star U * U) * diagonal d * (star U * U) := by simp only [mul_assoc]
      _ = diagonal d := by rw [hUstarU, one_mul, mul_one]
  have hd_nonneg : ∀ i, 0 ≤ d i := hX.eigenvalues_nonneg
  have hd_le : ∀ i, d i ≤ 1 / 2 := by
    intro i
    have hconj : (star U * ((1 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - X) * U).PosSemidef := by
      simpa [Matrix.star_eq_conjTranspose] using hHalf.conjTranspose_mul_mul_same U
    have hdiag_eq : star U * ((1 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - X) * U =
        diagonal (fun j => 1 / 2 - d j) := by
      rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, Matrix.mul_one, hUstarU, hX_conj]
      ext a b
      by_cases hab : a = b <;> simp [hab, diagonal]
    rw [hdiag_eq, posSemidef_diagonal_iff] at hconj
    exact sub_nonneg.mp (hconj i)
  let M : Matrix (Fin n) (Fin n) ℝ := -(A' * diagonal d + diagonal d * A'ᵀ)
  have hM_eq : M = star U * (-(A * X + X * Aᵀ)) * U := by
    have hA'_T : A'ᵀ = star U * Aᵀ * U := by
      have hstar : star U = Uᵀ := by simpa [Matrix.star_eq_conjTranspose] using hU_tr
      simp only [A', hstar, transpose_mul, transpose_transpose, mul_assoc]
    have h1 : A' * diagonal d = star U * (A * X) * U := by
      calc A' * diagonal d
          = (star U * A * U) * (star U * X * U) := by rw [hX_conj]
        _ = star U * A * (U * star U) * X * U := by simp only [mul_assoc]
        _ = star U * (A * X) * U := by rw [hUU, mul_one]; simp only [mul_assoc]
    have h2 : diagonal d * A'ᵀ = star U * (X * Aᵀ) * U := by
      calc diagonal d * A'ᵀ
          = (star U * X * U) * (star U * Aᵀ * U) := by rw [hX_conj, hA'_T]
        _ = star U * X * (U * star U) * Aᵀ * U := by simp only [mul_assoc]
        _ = star U * (X * Aᵀ) * U := by rw [hUU, mul_one]; simp only [mul_assoc]
    simp only [M, h1, h2, mul_neg, neg_mul, ← mul_add, ← add_mul]
  have hM_psd : M.PosSemidef := by
    rw [hM_eq]
    simpa [Matrix.star_eq_conjTranspose] using hAX.conjTranspose_mul_mul_same U
  have hAX_tr : (A * X).trace = ∑ i, A' i i * d i := by
    have h1 : A' * diagonal d = star U * (A * X) * U := by
      calc A' * diagonal d
          = (star U * A * U) * (star U * X * U) := by rw [hX_conj]
        _ = star U * A * (U * star U) * X * U := by simp only [mul_assoc]
        _ = star U * (A * X) * U := by rw [hUU, mul_one]; simp only [mul_assoc]
    calc (A * X).trace
        = (A * X * (U * star U)).trace := by rw [hUU, mul_one]
      _ = (star U * (A * X) * U).trace := by
          simpa [mul_assoc] using trace_mul_cycle (A * X) U (star U)
      _ = (A' * diagonal d).trace := by rw [h1]
      _ = ∑ i, A' i i * d i := by simp [Matrix.trace, Matrix.diag, mul_diagonal]
  have hM_diag : ∀ i, M i i = -2 * (A' i i * d i) := by
    intro i
    simp [M, mul_diagonal, diagonal_mul]
    ring
  have hA'_diag_nonpos : ∀ i, 0 < d i → A' i i ≤ 0 := by
    intro i hdi
    have h0 : 0 ≤ M i i := hM_psd.diag_nonneg
    rw [hM_diag i] at h0
    nlinarith
  have hA'_off_zero : ∀ i j, d i = 0 → d j ≠ 0 → A' i j = 0 := by
    intro i j hdi hdj
    have hMi : M i i = 0 := by rw [hM_diag, hdi]; ring
    have hMij : M i j = 0 := posSemidef_zero_diag_row_zero hM_psd hMi j
    have h_entry : M i j = -(A' i j * d j + d i * A' j i) := by
      simp [M, mul_diagonal, diagonal_mul]
    rw [h_entry, hdi, zero_mul, add_zero, neg_eq_zero, mul_eq_zero] at hMij
    exact hMij.resolve_right hdj
  let e : {i : Fin n // d i ≠ 0} ⊕ {i : Fin n // d i = 0} ≃ Fin n :=
    (Equiv.sumComm _ _).trans (Equiv.sumCompl (fun i => d i = 0))
  let B : Matrix ({i // d i ≠ 0} ⊕ {i // d i = 0}) ({i // d i ≠ 0} ⊕ {i // d i = 0}) ℝ :=
    A'.reindex e.symm e.symm
  let B₁₁ : Matrix {i // d i ≠ 0} {i // d i ≠ 0} ℝ := Matrix.of fun a b => A' a.1 b.1
  let B₂₂ : Matrix {i // d i = 0} {i // d i = 0} ℝ := Matrix.of fun a b => A' a.1 b.1
  have hB_blocks : B = fromBlocks B₁₁ (Matrix.of fun a b => A' a.1 b.1) 0 B₂₂ := by
    ext x y
    rcases x with x | x <;> rcases y with y | y
    · simp [B, B₁₁, e, Equiv.sumCompl]
    · simp [B, e, Equiv.sumCompl]
    · simp [B, e, Equiv.sumCompl, hA'_off_zero x.1 y.1 x.2 y.2]
    · simp [B, B₂₂, e, Equiv.sumCompl]
  have hB_cp : B.charpoly = B₁₁.charpoly * B₂₂.charpoly := by
    rw [hB_blocks, charpoly_fromBlocks_zero₂₁]
  have hB_cp_eq : B.charpoly = A'.charpoly := by
    simpa [B] using charpoly_reindex e.symm A'
  have hB₂₂_hur : ∀ μ : ℂ,
      (B₂₂.charpoly.map (algebraMap ℝ ℂ)).IsRoot μ → μ.re < 0 := by
    intro μ hμ
    apply hA'_hur μ
    rw [← hB_cp_eq, hB_cp, Polynomial.map_mul, Polynomial.IsRoot.def, Polynomial.eval_mul,
      hμ.eq_zero, mul_zero]
  have hB₂₂_tr : B₂₂.trace ≤ 0 := trace_le_zero_of_roots_re_neg B₂₂ hB₂₂_hur
  have h_sum_split : A'.trace = B₁₁.trace + B₂₂.trace := by
    have htr_re : B.trace = A'.trace := by
      simp only [B, Matrix.trace, Matrix.diag, reindex_apply, submatrix_apply, Equiv.symm_symm]
      exact Equiv.sum_comp e (fun i => A' i i)
    rw [← htr_re, hB_blocks]
    simp [Matrix.trace, Matrix.diag, Fintype.sum_sum_type]
  have hB₁₁_tr : -1 ≤ B₁₁.trace := by linarith [hA'_tr, hB₂₂_tr, h_sum_split]
  have hsum_nz : ∑ i : Fin n, A' i i * d i = ∑ a : {i // d i ≠ 0}, A' a.1 a.1 * d a.1 := by
    rw [← Equiv.sum_comp e]
    simp only [Fintype.sum_sum_type, e, Equiv.trans_apply, Equiv.sumComm_apply,
      Equiv.sumCompl_apply_inl, Equiv.sumCompl_apply_inr, Sum.swap_inl, Sum.swap_inr]
    have hzero : ∑ b : {i // d i = 0}, A' b.1 b.1 * d b.1 = 0 :=
      Finset.sum_eq_zero fun b _ => by simp [b.2]
    rw [hzero, add_zero]
  have h_lower : (1 / 2 : ℝ) * B₁₁.trace ≤ ∑ a : {i // d i ≠ 0}, A' a.1 a.1 * d a.1 := by
    have htr_eq : (1 / 2 : ℝ) * B₁₁.trace = ∑ a : {i // d i ≠ 0}, A' a.1 a.1 * (1 / 2) := by
      simp [B₁₁, Matrix.trace, Matrix.diag, Finset.mul_sum, mul_comm]
    rw [htr_eq]
    refine Finset.sum_le_sum fun a _ => ?_
    have ha_pos : 0 < d a.1 := lt_of_le_of_ne (hd_nonneg a.1) (Ne.symm a.2)
    have ha_nonpos : A' a.1 a.1 ≤ 0 := hA'_diag_nonpos a.1 ha_pos
    exact mul_le_mul_of_nonpos_left (hd_le a.1) ha_nonpos
  rw [hAX_tr, hsum_nz]
  linarith

end Part1

section Part2

open scoped MatrixOrder

structure SymMat (n : ℕ) where
  val : Matrix (Fin n) (Fin n) ℝ
  herm : val.IsHermitian

namespace SymMat

variable {n : ℕ}

lemma ext {X Y : SymMat n} (h : X.val = Y.val) : X = Y := by
  cases X; cases Y; congr

instance : Add (SymMat n) where
  add X Y := ⟨X.val + Y.val, X.herm.add Y.herm⟩

instance : Zero (SymMat n) where
  zero := ⟨0, isHermitian_zero⟩

instance : Neg (SymMat n) where
  neg X := ⟨-X.val, X.herm.neg⟩

instance : Sub (SymMat n) where
  sub X Y := ⟨X.val - Y.val, X.herm.sub Y.herm⟩

instance : SMul ℕ (SymMat n) where
  smul k X := ⟨k • X.val, by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    ext i j
    simp only [transpose_apply, Matrix.smul_apply]
    exact congrArg (k • ·) (X.herm.apply j i).symm⟩

instance : SMul ℤ (SymMat n) where
  smul k X := ⟨k • X.val, by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    ext i j
    simp only [transpose_apply, Matrix.smul_apply]
    exact congrArg (k • ·) (X.herm.apply j i).symm⟩

instance : SMul ℝ (SymMat n) where
  smul c X := ⟨c • X.val, X.herm.smul (IsSelfAdjoint.all c)⟩

instance : AddCommGroup (SymMat n) where
  add_assoc a b c := ext (add_assoc a.val b.val c.val)
  zero_add a := ext (zero_add a.val)
  add_zero a := ext (add_zero a.val)
  nsmul := (· • ·)
  nsmul_zero a := ext (zero_nsmul a.val)
  nsmul_succ k a := ext (succ_nsmul a.val k)
  zsmul := (· • ·)
  zsmul_zero' a := ext (zero_zsmul a.val)
  zsmul_succ' k a := ext (SubNegMonoid.zsmul_succ' k a.val)
  zsmul_neg' k a := ext (SubNegMonoid.zsmul_neg' k a.val)
  neg_add_cancel a := ext (neg_add_cancel a.val)
  add_comm a b := ext (add_comm a.val b.val)

instance : Module ℝ (SymMat n) where
  one_smul a := ext (one_smul ℝ a.val)
  mul_smul c d a := ext (mul_smul c d a.val)
  smul_zero c := ext (smul_zero c)
  smul_add c a b := ext (smul_add c a.val b.val)
  add_smul c d a := ext (add_smul c d a.val)
  zero_smul a := ext (zero_smul ℝ a.val)

def valLM (n : ℕ) : SymMat n →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ where
  toFun := SymMat.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma valLM_injective (n : ℕ) : Function.Injective (valLM n) :=
  fun _ _ h => ext h

instance : FiniteDimensional ℝ (SymMat n) :=
  FiniteDimensional.of_injective (valLM n) (valLM_injective n)

private abbrev core (n : ℕ) : InnerProductSpace.Core ℝ (SymMat n) where
  inner X Y := (X.val * Y.val).trace
  conj_inner_symm X Y := by
    simp only [starRingEnd_apply, star_trivial]
    exact trace_mul_comm Y.val X.val
  re_inner_nonneg X := by
    have hX : X.valᴴ = X.val := X.herm
    have hsq : (X.valᴴ * X.val).PosSemidef := posSemidef_conjTranspose_mul_self X.val
    rw [hX] at hsq
    simpa using hsq.trace_nonneg
  definite X hX := by
    apply ext
    have hX' : X.valᴴ = X.val := X.herm
    have h0 : (X.valᴴ * X.val).trace = 0 := by rw [hX']; exact hX
    exact trace_conjTranspose_mul_self_eq_zero_iff.mp h0
  add_left X Y Z := by
    change ((X.val + Y.val) * Z.val).trace = (X.val * Z.val).trace + (Y.val * Z.val).trace
    rw [add_mul, trace_add]
  smul_left X Y c := by
    change ((c • X.val) * Y.val).trace = c * (X.val * Y.val).trace
    rw [smul_mul_assoc, trace_smul, smul_eq_mul]

noncomputable instance : NormedAddCommGroup (SymMat n) :=
  (core n).toNormedAddCommGroup

noncomputable instance : InnerProductSpace ℝ (SymMat n) where
  inner X Y := (X.val * Y.val).trace
  norm_smul_le r x := by
    change √((r • x.val * (r • x.val)).trace) ≤ ‖r‖ * √((x.val * x.val).trace)
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, trace_smul, smul_eq_mul,
      Real.sqrt_mul (mul_self_nonneg r), Real.sqrt_mul_self_eq_abs]
    rfl
  norm_sq_eq_re_inner x := by
    change (√((x.val * x.val).trace)) ^ 2 = (x.val * x.val).trace
    exact Real.sq_sqrt ((core n).re_inner_nonneg x)
  conj_inner_symm := (core n).conj_inner_symm
  add_left := (core n).add_left
  smul_left := (core n).smul_left

lemma inner_eq (X Y : SymMat n) : inner ℝ X Y = (X.val * Y.val).trace := rfl

lemma norm_sq_eq (X : SymMat n) : ‖X‖ ^ 2 = (X.val * X.val).trace := by
  rw [← real_inner_self_eq_norm_sq, inner_eq]

end SymMat

lemma isCoprime_of_no_common_root {p q : Polynomial ℂ} (_hp : p ≠ 0)
    (hno : ∀ μ : ℂ, ¬(p.IsRoot μ ∧ q.IsRoot μ)) : IsCoprime p q := by
  by_contra hnc
  let g := EuclideanDomain.gcd p q
  have hg_dvd_p : g ∣ p := EuclideanDomain.gcd_dvd_left p q
  have hg_dvd_q : g ∣ q := EuclideanDomain.gcd_dvd_right p q
  have hg_not_unit : ¬IsUnit g := by
    rintro ⟨u, hu⟩
    apply hnc
    refine ⟨(u⁻¹ : (Polynomial ℂ)ˣ) * EuclideanDomain.gcdA p q,
      (u⁻¹ : (Polynomial ℂ)ˣ) * EuclideanDomain.gcdB p q, ?_⟩
    have hbez : g = p * EuclideanDomain.gcdA p q + q * EuclideanDomain.gcdB p q :=
      EuclideanDomain.gcd_eq_gcd_ab p q
    calc (u⁻¹ : (Polynomial ℂ)ˣ) * EuclideanDomain.gcdA p q * p +
          (u⁻¹ : (Polynomial ℂ)ˣ) * EuclideanDomain.gcdB p q * q
        = (u⁻¹ : (Polynomial ℂ)ˣ) *
            (p * EuclideanDomain.gcdA p q + q * EuclideanDomain.gcdB p q) := by ring
      _ = (u⁻¹ : (Polynomial ℂ)ˣ) * g := by rw [← hbez]
      _ = (u⁻¹ : (Polynomial ℂ)ˣ) * (u : Polynomial ℂ) := by rw [← hu]
      _ = 1 := u.inv_mul
  have hg_deg : g.degree ≠ 0 := by
    intro hdeg
    exact hg_not_unit (Polynomial.isUnit_iff_degree_eq_zero.mpr hdeg)
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_root g hg_deg
  exact hno μ ⟨hμ.dvd hg_dvd_p, hμ.dvd hg_dvd_q⟩

lemma lyapunov_injective {n : ℕ} (A X : Matrix (Fin n) (Fin n) ℝ)
    (hHur : IsHurwitz A) (hAX : A * X + X * Aᵀ = 0) : X = 0 := by
  have h1 : X * Aᵀ = (-A) * X := by
    have := eq_neg_of_add_eq_zero_right hAX
    simpa [neg_mul] using this
  have hpow : ∀ k : ℕ, X * (Aᵀ) ^ k = (-A) ^ k * X := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc X * (Aᵀ) ^ (k + 1)
          = (X * (Aᵀ) ^ k) * Aᵀ := by rw [pow_succ, mul_assoc]
        _ = (-A) ^ k * (X * Aᵀ) := by rw [ih, mul_assoc]
        _ = (-A) ^ k * ((-A) * X) := by rw [h1]
        _ = (-A) ^ (k + 1) * X := by rw [pow_succ, mul_assoc]
  have hpoly : ∀ p : Polynomial ℝ,
      X * Polynomial.aeval Aᵀ p = Polynomial.aeval A (p.comp (-Polynomial.X)) * X := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [map_add, Polynomial.add_comp, mul_add, add_mul, hp, hq]
    | monomial k c =>
      simp only [Polynomial.aeval_monomial, Polynomial.monomial_comp,
        map_mul, map_pow, Polynomial.aeval_neg,
        Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, one_mul, mul_smul_comm]
      rw [hpow k]
  have hch_eq : Aᵀ.charpoly = A.charpoly := A.charpoly_transpose
  have hch_zero : Polynomial.aeval A (A.charpoly.comp (-Polynomial.X)) * X = 0 := by
    rw [← hpoly A.charpoly, ← hch_eq, Aᵀ.aeval_self_charpoly, mul_zero]
  let Ac : Matrix (Fin n) (Fin n) ℂ := A.map (algebraMap ℝ ℂ)
  let Xc : Matrix (Fin n) (Fin n) ℂ := X.map (algebraMap ℝ ℂ)
  let pc : Polynomial ℂ := A.charpoly.map (algebraMap ℝ ℂ)
  let qc : Polynomial ℂ := (A.charpoly.comp (-Polynomial.X)).map (algebraMap ℝ ℂ)
  have hpc_ne : pc ≠ 0 := (A.charpoly_monic.map (algebraMap ℝ ℂ)).ne_zero
  have hno_root : ∀ μ : ℂ, ¬(pc.IsRoot μ ∧ qc.IsRoot μ) := by
    intro μ ⟨hpμ, hqμ⟩
    have h1 : μ.re < 0 := hHur μ hpμ
    have hq_eq : qc = pc.comp (-Polynomial.X) := by
      simp [qc, pc, Polynomial.map_comp]
    rw [hq_eq, Polynomial.IsRoot.def, Polynomial.eval_comp, Polynomial.eval_neg,
      Polynomial.eval_X] at hqμ
    have h2 : (-μ).re < 0 := hHur (-μ) hqμ
    simp only [Complex.neg_re] at h2
    linarith
  obtain ⟨u, v, huv⟩ := isCoprime_of_no_common_root hpc_ne hno_root
  have heval : Polynomial.aeval Ac (u * pc + v * qc) = 1 := by
    rw [huv, map_one]
  have hpc_eval : Polynomial.aeval Ac pc = 0 := by
    have hcp : Ac.charpoly = pc := by simpa [Ac, pc] using A.charpoly_map (algebraMap ℝ ℂ)
    rw [← hcp]
    exact Ac.aeval_self_charpoly
  have hqc_eval_X : Polynomial.aeval Ac qc * Xc = 0 := by
    let f : Matrix (Fin n) (Fin n) ℝ →+* Matrix (Fin n) (Fin n) ℂ :=
      (algebraMap ℝ ℂ).mapMatrix
    have haev : ∀ p : Polynomial ℝ,
        Polynomial.aeval Ac (p.map (algebraMap ℝ ℂ)) = f (Polynomial.aeval A p) := by
      intro p
      induction p using Polynomial.induction_on' with
      | add p q hp hq => simp [hp, hq]
      | monomial k c =>
        simp only [Polynomial.map_monomial, Polynomial.aeval_monomial, map_mul, map_pow]
        have hc : algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) (algebraMap ℝ ℂ c) =
            f (algebraMap ℝ (Matrix (Fin n) (Fin n) ℝ) c) := by
          ext i j
          by_cases hij : i = j <;>
            simp [f, Algebra.algebraMap_eq_smul_one, hij]
        have hA_eq : Ac = f A := rfl
        rw [hc, hA_eq]
    have hmap : Polynomial.aeval Ac qc * Xc =
        f (Polynomial.aeval A (A.charpoly.comp (-Polynomial.X)) * X) := by
      change Polynomial.aeval Ac qc * f X = f (Polynomial.aeval A (A.charpoly.comp (-Polynomial.X)) * X)
      rw [haev (A.charpoly.comp (-Polynomial.X)), map_mul]
    rw [hmap, hch_zero, map_zero]
  have hXc_zero : Xc = 0 := by
    calc Xc = (1 : Matrix (Fin n) (Fin n) ℂ) * Xc := by rw [one_mul]
      _ = Polynomial.aeval Ac (u * pc + v * qc) * Xc := by rw [heval]
      _ = Polynomial.aeval Ac u * Polynomial.aeval Ac pc * Xc +
          Polynomial.aeval Ac v * (Polynomial.aeval Ac qc * Xc) := by
            simp only [map_add, map_mul, add_mul, mul_assoc]
      _ = 0 := by rw [hpc_eval, hqc_eval_X, mul_zero, zero_mul, mul_zero, add_zero]
  ext i j
  have hij := congr_fun (congr_fun hXc_zero i) j
  simpa [Xc] using hij

def lyapunovLM {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : SymMat n →ₗ[ℝ] SymMat n where
  toFun X := ⟨-(A * X.val + X.val * Aᵀ), by
    have hX : X.valᵀ = X.val := by
      simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using X.herm
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_neg, transpose_add,
      transpose_mul, transpose_mul, transpose_transpose, hX, add_comm]⟩
  map_add' X Y := by
    apply SymMat.ext
    change -(A * (X.val + Y.val) + (X.val + Y.val) * Aᵀ) =
      -(A * X.val + X.val * Aᵀ) + -(A * Y.val + Y.val * Aᵀ)
    simp [mul_add, add_mul]
    abel
  map_smul' c X := by
    apply SymMat.ext
    change -(A * (c • X.val) + (c • X.val) * Aᵀ) = c • -(A * X.val + X.val * Aᵀ)
    simp

lemma lyapunovLM_bijective {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hHur : IsHurwitz A) :
    Function.Bijective (lyapunovLM A) := by
  have hinj : Function.Injective (lyapunovLM A) := by
    rw [injective_iff_map_eq_zero]
    intro X hX
    apply SymMat.ext
    have h0 : -(A * X.val + X.val * Aᵀ) = 0 := congrArg SymMat.val hX
    rw [neg_eq_zero] at h0
    exact lyapunov_injective A X.val hHur h0
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

section CayleyGelfand

open scoped Matrix.Norms.L2Operator

lemma isUnit_sub_one_of_hurwitz {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hHur : IsHurwitz A) :
    IsUnit (A - 1) := by
  let Ac : Matrix (Fin n) (Fin n) ℂ := A.map (algebraMap ℝ ℂ)
  have hAc_unit : IsUnit (Ac - 1) := by
    by_contra hnu
    have hspec : (1 : ℂ) ∈ spectrum ℂ Ac := by
      rw [spectrum.mem_iff]
      intro hu
      apply hnu
      have hneg : -(Ac - 1) = algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) 1 - Ac := by
        simp [Algebra.algebraMap_eq_smul_one]
      rw [← hneg] at hu
      simpa using hu.neg
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly] at hspec
    have hcp : Ac.charpoly = A.charpoly.map (algebraMap ℝ ℂ) := by
      simpa [Ac] using A.charpoly_map (algebraMap ℝ ℂ)
    rw [hcp] at hspec
    have hre := hHur 1 hspec
    norm_num at hre
  rw [Matrix.isUnit_iff_isUnit_det] at hAc_unit ⊢
  have hmap : Ac - 1 = (A - 1).map (algebraMap ℝ ℂ) := by
    ext i j
    by_cases hij : i = j <;> simp [Ac, hij]
  have hdet : (algebraMap ℝ ℂ) (A - 1).det = (Ac - 1).det := by
    rw [hmap]
    exact RingHom.map_det (algebraMap ℝ ℂ) (A - 1)
  rw [isUnit_iff_ne_zero]
  intro h0
  rw [h0, map_zero] at hdet
  exact hAc_unit.ne_zero hdet.symm

lemma cayley_pow_tendsto_zero {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hHur : IsHurwitz A) :
    Tendsto (fun k : ℕ => ((A + 1) * (A - 1)⁻¹) ^ k) atTop (𝓝 0) := by
  have : NeZero n := ⟨by omega⟩
  let f : Matrix (Fin n) (Fin n) ℝ →+* Matrix (Fin n) (Fin n) ℂ :=
    (algebraMap ℝ ℂ).mapMatrix
  let Ac : Matrix (Fin n) (Fin n) ℂ := A.map (algebraMap ℝ ℂ)
  let B : Matrix (Fin n) (Fin n) ℝ := (A + 1) * (A - 1)⁻¹
  let Bc : Matrix (Fin n) (Fin n) ℂ := B.map (algebraMap ℝ ℂ)
  have hA1 : IsUnit (A - 1) := isUnit_sub_one_of_hurwitz A hHur
  have hmap : Ac - 1 = f (A - 1) := by
    ext i j
    by_cases hij : i = j <;> simp [f, Ac, hij]
  have hAc1 : IsUnit (Ac - 1) := by
    rw [hmap]
    exact hA1.map f
  have hBc_eq : Bc = (Ac + 1) * (Ac - 1)⁻¹ := by
    have h1 : f (A - 1)⁻¹ = (Ac - 1)⁻¹ := by
      have hmul1 : (A - 1) * (A - 1)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (by
        rwa [← isUnit_iff_isUnit_det])
      have h' : (Ac - 1) * f (A - 1)⁻¹ = 1 := by
        rw [hmap, ← map_mul, hmul1, map_one]
      exact (Matrix.inv_eq_right_inv h').symm
    calc Bc = f ((A + 1) * (A - 1)⁻¹) := rfl
      _ = f (A + 1) * f (A - 1)⁻¹ := map_mul f _ _
      _ = (Ac + 1) * (Ac - 1)⁻¹ := by
          have hadd : f (A + 1) = Ac + 1 := by
            ext i j
            by_cases hij : i = j <;> simp [f, Ac, hij]
          rw [hadd, h1]
  have hspec_lt : ∀ μ ∈ spectrum ℂ Bc, ‖μ‖₊ < 1 := by
    intro μ hμ
    rw [spectrum.mem_iff] at hμ
    have hmul : (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) μ - Bc) * (Ac - 1) =
        (μ - 1) • Ac - (μ + 1) • 1 := by
      rw [sub_mul, hBc_eq, mul_assoc, Matrix.nonsing_inv_mul _ (by
        rwa [← isUnit_iff_isUnit_det])]
      simp [Algebra.algebraMap_eq_smul_one, sub_smul, add_smul, mul_sub]
      module
    have hnu : ¬IsUnit ((μ - 1) • Ac - (μ + 1) • 1) := by
      rw [← hmul]
      intro hu
      apply hμ
      obtain ⟨u, hu_eq⟩ := hAc1
      have hdiv : algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) μ - Bc =
          ((algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) μ - Bc) * (Ac - 1)) * (u⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) := by
        rw [← hu_eq, mul_assoc, Units.mul_inv, mul_one]
      rw [hdiv]
      exact hu.mul u⁻¹.isUnit
    have hne1 : μ ≠ 1 := by
      rintro rfl
      apply hnu
      simp only [sub_self, zero_smul, zero_sub, IsUnit.neg_iff]
      rw [← Algebra.algebraMap_eq_smul_one]
      exact (IsUnit.mk0 ((1 : ℂ) + 1) (by norm_num)).map _
    let w : ℂ := (μ + 1) / (μ - 1)
    have hw_spec : w ∈ spectrum ℂ Ac := by
      rw [spectrum.mem_iff]
      intro hu
      apply hnu
      have heq : (μ - 1) • Ac - (μ + 1) • (1 : Matrix (Fin n) (Fin n) ℂ) =
          algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) (-(μ - 1)) *
            (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) w - Ac) := by
        have hsub : μ - 1 ≠ 0 := sub_ne_zero.mpr hne1
        rw [← Algebra.smul_def]
        simp only [Algebra.algebraMap_eq_smul_one, w, smul_sub, smul_smul,
          neg_mul, neg_smul, mul_div_cancel₀ _ hsub]
        module
      rw [heq]
      exact ((IsUnit.mk0 (-(μ - 1)) (neg_ne_zero.mpr (sub_ne_zero.mpr hne1))).map _).mul hu
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly] at hw_spec
    have hcp : Ac.charpoly = A.charpoly.map (algebraMap ℝ ℂ) := by
      simpa [Ac] using A.charpoly_map (algebraMap ℝ ℂ)
    rw [hcp] at hw_spec
    have hw_re : w.re < 0 := hHur w hw_spec
    have hre_calc : w.re = (‖μ‖ ^ 2 - 1) / Complex.normSq (μ - 1) := by
      rw [← Complex.normSq_eq_norm_sq]
      simp only [w, Complex.div_re, Complex.add_re, Complex.one_re, Complex.sub_re,
        Complex.add_im, Complex.one_im, Complex.sub_im, add_zero, sub_zero,
        Complex.normSq_apply]
      ring
    have hns_pos : 0 < Complex.normSq (μ - 1) :=
      Complex.normSq_pos.mpr (sub_ne_zero.mpr hne1)
    rw [hre_calc, div_neg_iff] at hw_re
    have hnorm_sq : ‖μ‖ ^ 2 < 1 := by
      rcases hw_re with ⟨h1, _⟩ | ⟨_, h2⟩
      · linarith
      · linarith
    have hnorm_lt : ‖μ‖ < 1 := by nlinarith [norm_nonneg μ]
    exact hnorm_lt
  have hrad_lt : spectralRadius ℂ Bc < 1 :=
    spectrum.spectralRadius_lt_of_forall_lt_of_nonempty (spectrum.nonempty Bc) hspec_lt
  let r : ℝ := (1 + (spectralRadius ℂ Bc).toReal) / 2
  have hrad_toReal_lt : (spectralRadius ℂ Bc).toReal < 1 := by
    simpa using ENNReal.toReal_strict_mono ENNReal.one_ne_top hrad_lt
  have hr_pos : 0 < r := by
    have : 0 ≤ (spectralRadius ℂ Bc).toReal := ENNReal.toReal_nonneg
    dsimp [r]; linarith
  have hr_lt1 : r < 1 := by dsimp [r]; linarith
  have hrad_lt_r : spectralRadius ℂ Bc < ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_toReal hrad_lt.ne_top]
    exact ENNReal.ofReal_lt_ofReal_iff hr_pos |>.mpr (by dsimp [r]; linarith)
  have htend := spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius Bc
  have hev : ∀ᶠ k : ℕ in atTop, ENNReal.ofReal (‖Bc ^ k‖ ^ (1 / (k : ℝ))) < ENNReal.ofReal r :=
    htend.eventually (gt_mem_nhds hrad_lt_r)
  have hev_norm : ∀ᶠ k : ℕ in atTop, ‖Bc ^ k‖ ≤ r ^ k := by
    filter_upwards [hev, eventually_ge_atTop 1] with k hk hk1
    have hkr : ‖Bc ^ k‖ ^ (1 / (k : ℝ)) < r := (ENNReal.ofReal_lt_ofReal_iff hr_pos).mp hk
    have hk_pos : (0 : ℝ) < k := by positivity
    calc ‖Bc ^ k‖
        = (‖Bc ^ k‖ ^ (1 / (k : ℝ))) ^ (k : ℝ) := by
          rw [← Real.rpow_mul (norm_nonneg _), one_div_mul_cancel hk_pos.ne', Real.rpow_one]
      _ ≤ r ^ (k : ℝ) := Real.rpow_le_rpow (by positivity) hkr.le hk_pos.le
      _ = r ^ k := Real.rpow_natCast r k
  have hBc_zero : Tendsto (fun k : ℕ => Bc ^ k) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun k => norm_nonneg _) hev_norm
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt1)
  have hpow_map : ∀ k : ℕ, Bc ^ k = (B ^ k).map (algebraMap ℝ ℂ) := by
    intro k
    induction k with
    | zero => simp [Bc]
    | succ k ih =>
      rw [pow_succ, ih, pow_succ, ← Matrix.map_mul]
  have hre : Continuous (fun M : Matrix (Fin n) (Fin n) ℂ => M.map Complex.re) :=
    continuous_id.matrix_map Complex.continuous_re
  have hB_lim := (hre.tendsto 0).comp hBc_zero
  convert hB_lim using 2 with k
  · dsimp
    rw [hpow_map k]
    ext i j
    simp [B]
  · ext i j
    simp

end CayleyGelfand

lemma lyapunov_posSemidef {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hHur : IsHurwitz A) {X S : Matrix (Fin n) (Fin n) ℝ}
    (_hX_sym : X.IsHermitian) (hS : S.PosSemidef)
    (hAX : -(A * X + X * Aᵀ) = S) : X.PosSemidef := by
  have hA1 : IsUnit (A - 1) := isUnit_sub_one_of_hurwitz A hHur
  let C : Matrix (Fin n) (Fin n) ℝ := (A - 1)⁻¹
  let B : Matrix (Fin n) (Fin n) ℝ := (A + 1) * C
  have hCA1 : C * (A - 1) = 1 := Matrix.nonsing_inv_mul _ (by rwa [← isUnit_iff_isUnit_det])
  have hA1C : (A - 1) * C = 1 := Matrix.mul_nonsing_inv _ (by rwa [← isUnit_iff_isUnit_det])
  have hA1T_CT : (A - 1)ᵀ * Cᵀ = 1 := by
    rw [← transpose_mul, hCA1, transpose_one]
  have hC_comm : C * (A + 1) = B := by
    calc C * (A + 1)
        = C * (A + 1) * 1 := (mul_one _).symm
      _ = C * (A + 1) * ((A - 1) * C) := by rw [hA1C]
      _ = C * ((A + 1) * (A - 1)) * C := by simp only [mul_assoc]
      _ = C * ((A - 1) * (A + 1)) * C := by
          have : (A + 1) * (A - 1) = (A - 1) * (A + 1) := by noncomm_ring
          rw [this]
      _ = (C * (A - 1)) * (A + 1) * C := by simp only [mul_assoc]
      _ = B := by rw [hCA1, one_mul]
  have h_id : (A - 1) * X * (A - 1)ᵀ - (A + 1) * X * (A + 1)ᵀ = (2 : ℝ) • S := by
    rw [← hAX]
    simp only [sub_mul, mul_sub, add_mul, mul_add, transpose_sub, transpose_add, transpose_one,
      one_mul, mul_one, smul_neg]
    module
  have h_step : X - B * X * Bᵀ = (2 : ℝ) • (C * S * Cᵀ) := by
    have h1 : C * ((A - 1) * X * (A - 1)ᵀ) * Cᵀ = X := by
      calc C * ((A - 1) * X * (A - 1)ᵀ) * Cᵀ
          = (C * (A - 1)) * X * ((A - 1)ᵀ * Cᵀ) := by simp only [mul_assoc]
        _ = X := by rw [hCA1, hA1T_CT, one_mul, mul_one]
    have h2 : C * ((A + 1) * X * (A + 1)ᵀ) * Cᵀ = B * X * Bᵀ := by
      calc C * ((A + 1) * X * (A + 1)ᵀ) * Cᵀ
          = (C * (A + 1)) * X * (C * (A + 1))ᵀ := by
              simp only [transpose_mul, mul_assoc]
        _ = B * X * Bᵀ := by rw [hC_comm]
    calc X - B * X * Bᵀ
        = C * ((A - 1) * X * (A - 1)ᵀ - (A + 1) * X * (A + 1)ᵀ) * Cᵀ := by
            rw [mul_sub, sub_mul, h1, h2]
      _ = C * ((2 : ℝ) • S) * Cᵀ := by rw [h_id]
      _ = (2 : ℝ) • (C * S * Cᵀ) := by simp
  let S' : Matrix (Fin n) (Fin n) ℝ := (2 : ℝ) • (C * S * Cᵀ)
  have hS' : S'.PosSemidef := by
    have hCSC : (C * S * Cᵀ).PosSemidef := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hS.mul_mul_conjTranspose_same C
    exact hCSC.smul (by norm_num : (0 : ℝ) ≤ 2)
  have h_sum : ∀ k : ℕ, X - B ^ k * X * (B ^ k)ᵀ =
      ∑ j ∈ Finset.range k, B ^ j * S' * (B ^ j)ᵀ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ← ih]
      have hB_pow : B ^ (k + 1) = B ^ k * B := pow_succ B k
      have hBT_pow : (B ^ (k + 1))ᵀ = Bᵀ * (B ^ k)ᵀ := by
        rw [hB_pow, transpose_mul]
      calc X - B ^ (k + 1) * X * (B ^ (k + 1))ᵀ
          = (X - B ^ k * X * (B ^ k)ᵀ) +
            B ^ k * (X - B * X * Bᵀ) * (B ^ k)ᵀ := by
              conv_lhs => rw [hB_pow, transpose_mul]
              simp only [mul_sub, sub_mul, mul_assoc]
              abel
        _ = (X - B ^ k * X * (B ^ k)ᵀ) + B ^ k * S' * (B ^ k)ᵀ := by rw [h_step]
  have h_psd_k : ∀ k : ℕ, (X - B ^ k * X * (B ^ k)ᵀ).PosSemidef := by
    intro k
    rw [h_sum k]
    refine Finset.sum_induction _ (fun M : Matrix (Fin n) (Fin n) ℝ => M.PosSemidef)
      (fun _ _ ha hb => ha.add hb) PosSemidef.zero fun j _ => ?_
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hS'.mul_mul_conjTranspose_same (B ^ j)
  have hB_lim : Tendsto (fun k : ℕ => B ^ k) atTop (𝓝 0) :=
    cayley_pow_tendsto_zero hn A hHur
  have h_lim : Tendsto (fun k : ℕ => X - B ^ k * X * (B ^ k)ᵀ) atTop (𝓝 X) := by
    have hT : Tendsto (fun k : ℕ => (B ^ k)ᵀ) atTop (𝓝 0) :=
      (continuous_id.matrix_transpose.tendsto 0).comp hB_lim
    have hprod : Tendsto (fun k : ℕ => B ^ k * X * (B ^ k)ᵀ) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ => B ^ k * X) atTop (𝓝 (0 * X)) :=
        hB_lim.mul tendsto_const_nhds
      rw [zero_mul] at h1
      simpa [mul_zero] using h1.mul hT
    simpa using tendsto_const_nhds.sub hprod
  exact (posSemidef_isClosed n).mem_of_tendsto h_lim (Eventually.of_forall h_psd_k)

lemma symMat_posSemidef_isClosed (n : ℕ) :
    IsClosed {X : SymMat n | X.val.PosSemidef} := by
  have hcont : Continuous (SymMat.valLM n) := (SymMat.valLM n).continuous_of_finiteDimensional
  exact (posSemidef_isClosed n).preimage hcont

lemma part2 {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hHur : IsHurwitz A) (htr : A.trace = -1) :
    ∃ X : Matrix (Fin n) (Fin n) ℝ, Feasible A X ∧ (A * X).trace = -1 / 2 := by
  have hbij := lyapunovLM_bijective A hHur
  let e : SymMat n ≃ₗ[ℝ] SymMat n := LinearEquiv.ofBijective (lyapunovLM A) hbij
  let D₁ : Set (SymMat n) := {S : SymMat n | S.val.PosSemidef ∧ S.val.trace = 1}
  have hD₁_conv : Convex ℝ D₁ := by
    intro S₁ hS₁ S₂ hS₂ a b ha hb hab
    refine ⟨(hS₁.1.smul ha).add (hS₂.1.smul hb), ?_⟩
    change (a • S₁.val + b • S₂.val).trace = 1
    rw [trace_add, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul, hS₁.2, hS₂.2]
    linarith
  have hD₁_closed : IsClosed D₁ := by
    have htr_cont : Continuous (fun S : SymMat n => S.val.trace) := by
      let f : SymMat n →ₗ[ℝ] ℝ := (Matrix.traceLinearMap (Fin n) ℝ ℝ).comp (SymMat.valLM n)
      exact f.continuous_of_finiteDimensional
    exact (symMat_posSemidef_isClosed n).inter (isClosed_eq htr_cont continuous_const)
  have hD₁_bdd : Bornology.IsBounded D₁ := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨1, fun S hS => ?_⟩
    have h_sq_le : ‖S‖ ^ 2 ≤ 1 := by
      rw [S.norm_sq_eq]
      let U : Matrix (Fin n) (Fin n) ℝ := hS.1.isHermitian.eigenvectorUnitary
      let d : Fin n → ℝ := hS.1.isHermitian.eigenvalues
      have hspec : S.val = U * diagonal d * star U := by
        simpa [U, d] using hS.1.isHermitian.spectral_theorem
      have hUU : U * star U = 1 := Unitary.coe_mul_star_self hS.1.isHermitian.eigenvectorUnitary
      have hUstarU : star U * U = 1 := Unitary.coe_star_mul_self hS.1.isHermitian.eigenvectorUnitary
      have hsq : S.val * S.val = U * diagonal (fun i => d i ^ 2) * star U := by
        calc S.val * S.val
            = (U * diagonal d * star U) * (U * diagonal d * star U) := by rw [hspec]
          _ = U * diagonal d * (star U * U) * diagonal d * star U := by simp only [mul_assoc]
          _ = U * (diagonal d * diagonal d) * star U := by
              rw [hUstarU, mul_one, mul_assoc (U * diagonal d)]
              simp only [mul_assoc]
          _ = U * diagonal (fun i => d i ^ 2) * star U := by
              congr 1; congr 1
              ext i j
              by_cases hij : i = j <;> simp [hij, sq]
      have htr_sq : (S.val * S.val).trace = ∑ i, d i ^ 2 := by
        rw [hsq, trace_mul_comm (U * diagonal (fun i => d i ^ 2)) (star U), ← mul_assoc,
          hUstarU, one_mul, trace_diagonal]
      have htr_d : ∑ i, d i = 1 := by
        have := hS.2
        rw [hspec, trace_mul_comm (U * diagonal d) (star U), ← mul_assoc,
          hUstarU, one_mul, trace_diagonal] at this
        exact this
      rw [htr_sq]
      have h_le : ∑ i, d i ^ 2 ≤ (∑ i, d i) ^ 2 := by
        have h_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ d i := fun i _ =>
          hS.1.eigenvalues_nonneg i
        exact Finset.sum_sq_le_sq_sum_of_nonneg h_nonneg
      rw [htr_d, one_pow] at h_le
      exact h_le
    nlinarith [norm_nonneg S]
  have hD₁_comp : IsCompact D₁ := Metric.isCompact_of_isClosed_isBounded hD₁_closed hD₁_bdd
  have hD₁_ne : D₁.Nonempty := by
    let S₀ : SymMat n := ⟨(1 / (n : ℝ)) • 1, isHermitian_one.smul (IsSelfAdjoint.all _)⟩
    refine ⟨S₀, ?_, ?_⟩
    · exact PosSemidef.one.smul (by positivity)
    · have hn0 : (n : ℝ) ≠ 0 := by positivity
      simp [S₀, trace_smul, trace_one, hn0]
  let K : Set (SymMat n) := e.symm '' D₁
  have hK_conv : Convex ℝ K := hD₁_conv.linear_image e.symm.toLinearMap
  have hK_comp : IsCompact K :=
    hD₁_comp.image e.symm.toLinearMap.continuous_of_finiteDimensional
  have hK_ne : K.Nonempty := hD₁_ne.image e.symm
  let C : Set (SymMat n) := {M : SymMat n | ((1 / 2 : ℝ) • 1 - M.val).PosSemidef}
  have hC_conv : Convex ℝ C := by
    intro M₁ hM₁ M₂ hM₂ a b ha hb hab
    change ((1 / 2 : ℝ) • 1 - (a • M₁.val + b • M₂.val)).PosSemidef
    have heq : (1 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - (a • M₁.val + b • M₂.val) =
        a • ((1 / 2 : ℝ) • 1 - M₁.val) + b • ((1 / 2 : ℝ) • 1 - M₂.val) := by
      have : (1 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) =
          a • ((1 / 2 : ℝ) • 1) + b • ((1 / 2 : ℝ) • 1) := by
        rw [← add_smul, hab, one_smul]
      conv_lhs => rw [this]
      module
    rw [heq]
    exact (hM₁.smul ha).add (hM₂.smul hb)
  have hC_closed : IsClosed C := by
    have hcont : Continuous (fun M : SymMat n => (1 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - M.val) :=
      continuous_const.sub (SymMat.valLM n).continuous_of_finiteDimensional
    exact (posSemidef_isClosed n).preimage hcont
  by_cases hKC : (K ∩ C).Nonempty
  · obtain ⟨X, hXK, hXC⟩ := hKC
    obtain ⟨S, hSD₁, rfl⟩ := hXK
    refine ⟨(e.symm S).val, ⟨?_, ?_, hXC⟩, ?_⟩
    · have hAX_eq : -(A * (e.symm S).val + (e.symm S).val * Aᵀ) = S.val :=
        congrArg SymMat.val (e.apply_symm_apply S)
      exact lyapunov_posSemidef hn A hHur (e.symm S).herm hSD₁.1 hAX_eq
    · have hAX_eq : -(A * (e.symm S).val + (e.symm S).val * Aᵀ) = S.val :=
        congrArg SymMat.val (e.apply_symm_apply S)
      rw [hAX_eq]
      exact hSD₁.1
    · have hAX_eq : -(A * (e.symm S).val + (e.symm S).val * Aᵀ) = S.val :=
        congrArg SymMat.val (e.apply_symm_apply S)
      have htr_sym : ((e.symm S).val * Aᵀ).trace = (A * (e.symm S).val).trace := by
        have h1 : ((e.symm S).val * Aᵀ).trace = (A * (e.symm S).valᵀ).trace := by
          rw [← trace_transpose, transpose_mul, transpose_transpose]
        have hsym : (e.symm S).valᵀ = (e.symm S).val := by
          simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using (e.symm S).herm
        rw [h1, hsym]
      have htr_S : S.val.trace = 1 := hSD₁.2
      have htr_sum : -( (A * (e.symm S).val).trace + ((e.symm S).val * Aᵀ).trace ) = 1 := by
        rw [← trace_add, ← trace_neg, hAX_eq, htr_S]
      rw [htr_sym] at htr_sum
      linarith
  · exfalso
    rw [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty] at hKC
    obtain ⟨f, u, v, hfK, huv, hfC⟩ :=
      geometric_hahn_banach_compact_closed hK_conv hK_comp hC_conv hC_closed hKC
    let Y₀ : SymMat n := -((InnerProductSpace.toDual ℝ (SymMat n)).symm f)
    have hY₀_eq : ∀ Z : SymMat n, inner ℝ Y₀ Z = -f Z := by
      intro Z
      simp [Y₀, inner_neg_left, InnerProductSpace.toDual_symm_apply]
    have hfC' : ∀ M ∈ C, inner ℝ Y₀ M < -v := by
      intro M hM
      rw [hY₀_eq]
      linarith [hfC M hM]
    have hfK' : ∀ X ∈ K, -u < inner ℝ Y₀ X := by
      intro X hX
      rw [hY₀_eq]
      linarith [hfK X hX]
    have hY₀_psd : Y₀.val.PosSemidef := by
      rw [posSemidef_iff_dotProduct_mulVec]
      refine ⟨Y₀.herm, fun w => ?_⟩
      let W : SymMat n := ⟨vecMulVec w w, by
        ext i j; simp [vecMulVec, mul_comm]⟩
      have hW_psd : W.val.PosSemidef := by
        simpa [W, star_trivial] using posSemidef_vecMulVec_self_star w
      have hC_ray : ∀ t : ℝ, 0 ≤ t →
          (⟨(1 / 2 : ℝ) • 1 - t • W.val,
            (isHermitian_one.smul (IsSelfAdjoint.all _)).sub
              (W.herm.smul (IsSelfAdjoint.all _))⟩ : SymMat n) ∈ C := by
        intro t ht
        change ((1 / 2 : ℝ) • 1 - ((1 / 2 : ℝ) • 1 - t • W.val)).PosSemidef
        simp only [sub_sub_cancel]
        exact hW_psd.smul ht
      have h_ineq : ∀ t : ℝ, 0 ≤ t →
          (1 / 2 : ℝ) * Y₀.val.trace - t * (star w ⬝ᵥ Y₀.val *ᵥ w) < -v := by
        intro t ht
        have hmem := hfC' _ (hC_ray t ht)
        rw [SymMat.inner_eq] at hmem
        have htr_eq : (Y₀.val * ((1 / 2 : ℝ) • 1 - t • W.val)).trace =
            (1 / 2 : ℝ) * Y₀.val.trace - t * (star w ⬝ᵥ Y₀.val *ᵥ w) := by
          have hW_tr : (Y₀.val * W.val).trace = star w ⬝ᵥ Y₀.val *ᵥ w := by
            simp only [W, Matrix.trace, Matrix.diag, Matrix.mul_apply, vecMulVec_apply,
              dotProduct, mulVec, star_trivial]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            have hsym : Y₀.val j i = Y₀.val i j := (Y₀.herm.apply j i).symm
            rw [hsym]
            ring
          rw [mul_sub, trace_sub, mul_smul_comm, trace_smul, smul_eq_mul, Matrix.mul_one,
            mul_smul_comm, trace_smul, smul_eq_mul, hW_tr]
        rwa [← htr_eq]
      by_contra hlt
      push Not at hlt
      have h_neg : 0 < -(star w ⬝ᵥ Y₀.val *ᵥ w) := by linarith
      let t : ℝ := ((-v - (1 / 2 : ℝ) * Y₀.val.trace) + 1) / (-(star w ⬝ᵥ Y₀.val *ᵥ w))
      have ht0 : 0 ≤ max t 0 := le_max_right _ _
      have hbad := h_ineq (max t 0) ht0
      have h1 : (1 / 2 : ℝ) * Y₀.val.trace - max t 0 * (star w ⬝ᵥ Y₀.val *ᵥ w) =
          (1 / 2 : ℝ) * Y₀.val.trace + max t 0 * (-(star w ⬝ᵥ Y₀.val *ᵥ w)) := by ring
      rw [h1] at hbad
      have h2 : t ≤ max t 0 := le_max_left _ _
      have h3 : t * (-(star w ⬝ᵥ Y₀.val *ᵥ w)) ≤ max t 0 * (-(star w ⬝ᵥ Y₀.val *ᵥ w)) :=
        mul_le_mul_of_nonneg_right h2 h_neg.le
      have h4 : t * (-(star w ⬝ᵥ Y₀.val *ᵥ w)) = (-v - (1 / 2 : ℝ) * Y₀.val.trace) + 1 := by
        dsimp [t]; rw [div_mul_cancel₀ _ h_neg.ne']
      linarith
    have hHalf_C : (⟨(1 / 2 : ℝ) • 1, isHermitian_one.smul (IsSelfAdjoint.all _)⟩ : SymMat n) ∈ C := by
      change ((1 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - (1 / 2 : ℝ) • 1).PosSemidef
      rw [sub_self]
      exact PosSemidef.zero
    have hY₀_tr_pos : 0 < Y₀.val.trace := by
      by_contra hle
      have h0 : Y₀.val.trace = 0 := le_antisymm (not_lt.mp hle) hY₀_psd.trace_nonneg
      have hY0 : Y₀.val = 0 := hY₀_psd.trace_eq_zero_iff.mp h0
      have hY_zero : Y₀ = 0 := SymMat.ext hY0
      have hc1 := hfC' _ hHalf_C
      obtain ⟨X₀, hX₀⟩ := hK_ne
      have hc2 := hfK' X₀ hX₀
      rw [hY_zero, inner_zero_left] at hc1 hc2
      linarith
    have h_half_lt_K : ∀ S ∈ D₁, (1 / 2 : ℝ) * Y₀.val.trace < (Y₀.val * (e.symm S).val).trace := by
      intro S hS
      have h1 : inner ℝ Y₀ ⟨(1 / 2 : ℝ) • 1, isHermitian_one.smul (IsSelfAdjoint.all _)⟩ < -v :=
        hfC' _ hHalf_C
      have h2 : -u < inner ℝ Y₀ (e.symm S) := hfK' (e.symm S) ⟨S, hS, rfl⟩
      rw [SymMat.inner_eq] at h1 h2
      have h1' : (Y₀.val * ((1 / 2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))).trace =
          (1 / 2 : ℝ) * Y₀.val.trace := by
        simp [trace_smul]
      rw [h1'] at h1
      linarith
    let Y₁ : SymMat n := (Y₀.val.trace⁻¹) • Y₀
    have hY₁_psd : Y₁.val.PosSemidef := hY₀_psd.smul (inv_nonneg.mpr hY₀_tr_pos.le)
    have hY₁_tr : Y₁.val.trace = 1 := by
      change (Y₀.val.trace⁻¹ • Y₀.val).trace = 1
      rw [trace_smul, smul_eq_mul, inv_mul_cancel₀ hY₀_tr_pos.ne']
    have h_half_lt_Y₁ : ∀ S ∈ D₁, (1 / 2 : ℝ) < (Y₁.val * (e.symm S).val).trace := by
      intro S hS
      have h := h_half_lt_K S hS
      have hmul := mul_lt_mul_of_pos_left h (inv_pos.mpr hY₀_tr_pos)
      have h_lhs : Y₀.val.trace⁻¹ * ((1 / 2 : ℝ) * Y₀.val.trace) = 1 / 2 := by
        field_simp [hY₀_tr_pos.ne']
      have h_rhs : Y₀.val.trace⁻¹ * (Y₀.val * (e.symm S).val).trace =
          (Y₁.val * (e.symm S).val).trace := by
        change Y₀.val.trace⁻¹ * (Y₀.val * (e.symm S).val).trace =
          ((Y₀.val.trace⁻¹ • Y₀.val) * (e.symm S).val).trace
        rw [smul_mul_assoc, trace_smul, smul_eq_mul]
      linarith
    have hAT_hur : IsHurwitz Aᵀ := by
      intro μ hμ
      rw [A.charpoly_transpose] at hμ
      exact hHur μ hμ
    obtain ⟨P, hP⟩ := (lyapunovLM_bijective Aᵀ hAT_hur).2 Y₁
    have hP_eq : Aᵀ * P.val + P.val * A = -Y₁.val := by
      have h0 : -(Aᵀ * P.val + P.val * Aᵀᵀ) = Y₁.val := congrArg SymMat.val hP
      rw [transpose_transpose] at h0
      exact neg_eq_iff_eq_neg.mp h0
    have h_PS_eq : ∀ S ∈ D₁, (Y₁.val * (e.symm S).val).trace = (P.val * S.val).trace := by
      intro S _
      let X := (e.symm S).val
      have hAX : -(A * X + X * Aᵀ) = S.val := congrArg SymMat.val (e.apply_symm_apply S)
      calc (Y₁.val * X).trace
          = (-(Aᵀ * P.val + P.val * A) * X).trace := by rw [hP_eq, neg_neg]
        _ = -(Aᵀ * P.val * X + P.val * A * X).trace := by
            simp [neg_mul, add_mul, trace_neg]
        _ = -(P.val * X * Aᵀ + P.val * (A * X)).trace := by
            rw [trace_add, trace_add, mul_assoc Aᵀ P.val X, trace_mul_comm Aᵀ (P.val * X),
              mul_assoc P.val A X]
        _ = -(P.val * (A * X + X * Aᵀ)).trace := by
            rw [mul_assoc P.val X Aᵀ, ← mul_add, add_comm (X * Aᵀ) (A * X)]
        _ = (P.val * (-(A * X + X * Aᵀ))).trace := by
            rw [mul_neg, trace_neg]
        _ = (P.val * S.val).trace := by rw [hAX]
    have h_unit_vec : ∀ w : Fin n → ℝ, w ⬝ᵥ w = 1 → 1 / 2 < w ⬝ᵥ P.val *ᵥ w := by
      intro w hw
      let W : SymMat n := ⟨vecMulVec w w, by ext i j; simp [vecMulVec, mul_comm]⟩
      have hW_mem : W ∈ D₁ := by
        refine ⟨by simpa [W, star_trivial] using posSemidef_vecMulVec_self_star w, ?_⟩
        simpa [W, Matrix.trace, Matrix.diag, dotProduct, vecMulVec_apply] using hw
      have hlt := h_half_lt_Y₁ W hW_mem
      rw [h_PS_eq W hW_mem] at hlt
      have htrW : (P.val * W.val).trace = w ⬝ᵥ P.val *ᵥ w := by
        simp only [W, Matrix.trace, Matrix.diag, Matrix.mul_apply, vecMulVec_apply,
          dotProduct, mulVec]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hsym : P.val j i = P.val i j := (P.herm.apply j i).symm
        rw [hsym]
        ring
      rwa [htrW] at hlt
    have hP_half_posDef : (P.val - (1 / 2 : ℝ) • 1).PosDef := by
      rw [posDef_iff_dotProduct_mulVec]
      refine ⟨P.herm.sub (isHermitian_one.smul (IsSelfAdjoint.all _)), fun w hw => ?_⟩
      have hww_pos : 0 < w ⬝ᵥ w := by
        have hnn : 0 ≤ w ⬝ᵥ w := dotProduct_self_star_nonneg w |>.trans_eq (by simp)
        rcases eq_or_lt_of_le hnn with heq | hlt
        · exfalso; apply hw
          exact (dotProduct_self_eq_zero.mp heq.symm)
        · exact hlt
      let t : ℝ := Real.sqrt (w ⬝ᵥ w)
      have ht_pos : 0 < t := Real.sqrt_pos.mpr hww_pos
      let u : Fin n → ℝ := t⁻¹ • w
      have hu_norm : u ⬝ᵥ u = 1 := by
        simp only [u, smul_dotProduct, dotProduct_smul, smul_eq_mul]
        have ht_sq : t ^ 2 = w ⬝ᵥ w := Real.sq_sqrt hww_pos.le
        rw [← ht_sq]
        field_simp [ht_pos.ne']
      have hlt_u := h_unit_vec u hu_norm
      have h_scale : u ⬝ᵥ P.val *ᵥ u = (t⁻¹ * t⁻¹) * (w ⬝ᵥ P.val *ᵥ w) := by
        simp only [u, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
        ring
      rw [h_scale] at hlt_u
      have ht_sq : t ^ 2 = w ⬝ᵥ w := Real.sq_sqrt hww_pos.le
      have h_w : (1 / 2 : ℝ) * (w ⬝ᵥ w) < w ⬝ᵥ P.val *ᵥ w := by
        have hmul := mul_lt_mul_of_pos_left hlt_u (sq_pos_of_pos ht_pos)
        have h1 : t ^ 2 * (1 / 2 : ℝ) = (1 / 2 : ℝ) * (w ⬝ᵥ w) := by rw [ht_sq]; ring
        have h2 : t ^ 2 * (t⁻¹ * t⁻¹ * (w ⬝ᵥ P.val *ᵥ w)) = w ⬝ᵥ P.val *ᵥ w := by
          field_simp [ht_pos.ne']
        linarith
      simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul]
      linarith
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    let ε : ℝ := Finset.univ.inf' Finset.univ_nonempty
      hP_half_posDef.isHermitian.eigenvalues
    have hε_pos : 0 < ε := by
      rw [Finset.lt_inf'_iff]
      intro i _
      exact hP_half_posDef.eigenvalues_pos i
    have hP_eps_psd : (P.val - (1 / 2 + ε) • 1).PosSemidef := by
      let M := P.val - (1 / 2 : ℝ) • 1
      have hM_herm := hP_half_posDef.isHermitian
      let U : Matrix (Fin n) (Fin n) ℝ := hM_herm.eigenvectorUnitary
      let d : Fin n → ℝ := hM_herm.eigenvalues
      have hUU : U * star U = 1 := Unitary.coe_mul_star_self hM_herm.eigenvectorUnitary
      have hspec : M = U * diagonal d * star U := by
        simpa [M, U, d] using hM_herm.spectral_theorem
      have hMeps : P.val - (1 / 2 + ε) • 1 = U * diagonal (fun i => d i - ε) * star U := by
        have h1 : P.val - (1 / 2 + ε) • (1 : Matrix (Fin n) (Fin n) ℝ) = M - ε • 1 := by
          simp only [M, add_smul]; abel
        rw [h1, hspec]
        have h2 : ε • (1 : Matrix (Fin n) (Fin n) ℝ) = U * diagonal (fun _ => ε) * star U := by
          have hd : diagonal (fun _ : Fin n => ε) = ε • 1 := by
            ext i j; by_cases hij : i = j <;> simp [hij, diagonal]
          rw [hd, mul_smul_comm, smul_mul_assoc, Matrix.mul_one, hUU]
        rw [h2, ← sub_mul, ← mul_sub]
        congr 1; congr 1
        ext i j; by_cases hij : i = j <;> simp [hij, diagonal]
      rw [hMeps]
      have hdiag : (diagonal (fun i => d i - ε)).PosSemidef := by
        rw [posSemidef_diagonal_iff]
        intro i
        exact sub_nonneg.mpr (Finset.inf'_le _ (Finset.mem_univ i))
      simpa [Matrix.star_eq_conjTranspose] using hdiag.mul_mul_conjTranspose_same U
    have hP_posDef : P.val.PosDef := by
      have hsum : P.val = (P.val - (1 / 2 : ℝ) • 1) + (1 / 2 : ℝ) • 1 := by abel
      rw [hsum]
      exact hP_half_posDef.add_posSemidef (PosSemidef.one.smul (by norm_num))
    let R : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt P.val
    have hR_psd : R.PosSemidef := (CFC.sqrt_nonneg P.val).posSemidef
    have hR_sq : R * R = P.val := by
      change CFC.sqrt P.val * CFC.sqrt P.val = P.val
      rw [← sq, CFC.sq_sqrt P.val]
    have hR_unit : IsUnit R := by
      have hdet : R.det ^ 2 = P.val.det := by
        rw [sq, ← det_mul, hR_sq]
      rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
      intro h0
      rw [h0, zero_pow (by norm_num)] at hdet
      exact hP_posDef.det_pos.ne' hdet.symm
    have hR_inv_herm : (R⁻¹).IsHermitian := by
      have hRT : Rᵀ = R := by
        simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hR_psd.isHermitian
      rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, Matrix.transpose_nonsing_inv, hRT]
    let B : Matrix (Fin n) (Fin n) ℝ := R * A * R⁻¹
    let Q : Matrix (Fin n) (Fin n) ℝ := -(Bᵀ + B)
    have hQ_eq : Q = R⁻¹ * Y₁.val * R⁻¹ := by
      have hRRinv : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv _ (by
        rwa [← isUnit_iff_isUnit_det])
      have hRinvR : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul _ (by
        rwa [← isUnit_iff_isUnit_det])
      have hR_sym : Rᵀ = R := by
        simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hR_psd.isHermitian
      have hRinv_sym : (R⁻¹)ᵀ = R⁻¹ := by
        simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hR_inv_herm
      have hBT : Bᵀ = R⁻¹ * Aᵀ * R := by
        simp only [B, transpose_mul, hR_sym, hRinv_sym, mul_assoc]
      have h1 : R⁻¹ * (Aᵀ * (R * R)) * R⁻¹ = R⁻¹ * Aᵀ * R := by
        calc R⁻¹ * (Aᵀ * (R * R)) * R⁻¹
            = R⁻¹ * Aᵀ * R * (R * R⁻¹) := by simp only [mul_assoc]
          _ = R⁻¹ * Aᵀ * R := by rw [hRRinv, mul_one]
      have h2 : R⁻¹ * ((R * R) * A) * R⁻¹ = R * A * R⁻¹ := by
        calc R⁻¹ * ((R * R) * A) * R⁻¹
            = (R⁻¹ * R) * R * A * R⁻¹ := by simp only [mul_assoc]
          _ = R * A * R⁻¹ := by rw [hRinvR, one_mul]
      calc Q = -(R⁻¹ * Aᵀ * R + R * A * R⁻¹) := by rw [← hBT]
        _ = -(R⁻¹ * (Aᵀ * (R * R) + (R * R) * A) * R⁻¹) := by
            rw [mul_add, add_mul, h1, h2]
        _ = R⁻¹ * Y₁.val * R⁻¹ := by rw [hR_sq, hP_eq, mul_neg, neg_mul, neg_neg]
    have hQ_psd : Q.PosSemidef := by
      rw [hQ_eq]
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial,
        show (R⁻¹)ᵀ = R⁻¹ by simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hR_inv_herm]
        using hY₁_psd.mul_mul_conjTranspose_same R⁻¹
    have hQ_tr : Q.trace = 2 := by
      have hRRinv : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv _ (by
        rwa [← isUnit_iff_isUnit_det])
      have hB_tr : B.trace = A.trace := by
        have hRinvR : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul _ (by
          rwa [← isUnit_iff_isUnit_det])
        calc B.trace = (R * A * R⁻¹).trace := rfl
          _ = (R⁻¹ * (R * A)).trace := trace_mul_comm (R * A) R⁻¹
          _ = ((R⁻¹ * R) * A).trace := by rw [← mul_assoc]
          _ = A.trace := by rw [hRinvR, one_mul]
      simp only [Q, trace_neg, trace_add, trace_transpose, hB_tr, htr]
      ring
    have hPQ_tr : (P.val * Q).trace = 1 := by
      have hRRinv : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv _ (by
        rwa [← isUnit_iff_isUnit_det])
      have hRinvR : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul _ (by
        rwa [← isUnit_iff_isUnit_det])
      calc (P.val * Q).trace
          = (R * R * (R⁻¹ * Y₁.val * R⁻¹)).trace := by rw [hR_sq, hQ_eq]
        _ = (R * (R * R⁻¹) * Y₁.val * R⁻¹).trace := by simp only [mul_assoc]
        _ = (R * Y₁.val * R⁻¹).trace := by rw [hRRinv, mul_one]
        _ = (R⁻¹ * (R * Y₁.val)).trace := trace_mul_comm (R * Y₁.val) R⁻¹
        _ = ((R⁻¹ * R) * Y₁.val).trace := by rw [← mul_assoc]
        _ = Y₁.val.trace := by rw [hRinvR, one_mul]
        _ = 1 := hY₁_tr
    have h_contra : 0 ≤ ((P.val - (1 / 2 + ε) • 1) * Q).trace :=
      posSemidef_trace_mul_nonneg hP_eps_psd hQ_psd
    rw [sub_mul, smul_mul_assoc, one_mul, trace_sub, trace_smul, smul_eq_mul,
      hPQ_tr, hQ_tr] at h_contra
    linarith

end Part2

end OMA.P_mo_311595_c2

theorem OMA.solution : type_of% @OMA.S_mo_311595_c2.main := by
  intro n hn A hHur htr
  exact ⟨OMA.P_mo_311595_c2.part1 A hHur htr, OMA.P_mo_311595_c2.part2 hn A hHur htr⟩
