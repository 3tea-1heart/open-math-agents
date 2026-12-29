import OMAStatements.S_mo_184412

/-!
Proof of MathOverflow #184412: properties of the matrix geometric mean
`G = A^{1/2} (A^{-1/2} M A^{-1/2})^{1/2} A^{1/2}` for `A = -H⁻¹`, where `(-H)` and `M`
are real symmetric positive definite matrices.
-/

section

open Matrix OMA.S_mo_184412
open scoped MatrixOrder

variable {n : Type} [Fintype n] [DecidableEq n]

private lemma sqrtPD {A : Matrix n n ℝ} (hA : A.PosDef) : (CFC.sqrt A).PosDef :=
  (IsStrictlyPositive.sqrt A hA.isStrictlyPositive).posDef

private lemma conjPD {X B : Matrix n n ℝ} (hX : X.PosDef) (hB : B.PosDef) : (B * X * B).PosDef := by
  simpa only [hB.isHermitian.eq] using
    hX.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit hB.isUnit)

private lemma eigSq {R : Matrix n n ℝ} (hR : R.PosDef) {c : ℝ} (hc : 0 ≤ c) {w : n → ℝ}
    (h : (R * R) *ᵥ w = c ^ 2 • w) : R *ᵥ w = c • w := by
  refine sub_eq_zero.1 <| mulVec_injective_of_isUnit
    (hR.add_posSemidef (PosSemidef.one.smul hc)).isUnit ?_
  simp [mulVec_sub, mulVec_smul, add_mul, add_mulVec, smul_mulVec, h, smul_smul, sq, add_comm]

private lemma eigPos {A : Matrix n n ℝ} (hA : A.PosDef) {v w : n → ℝ} {c : ℝ} (hv : v ≠ 0)
    (h : A *ᵥ v = c • w) (hw : 0 < star v ⬝ᵥ w) : 0 < c := by
  have := hA.dotProduct_mulVec_pos hv
  rw [h, dotProduct_smul] at this
  exact (mul_pos_iff_of_pos_right hw).1 this

private lemma eigConj {B T : Matrix n n ℝ} (hB : B.PosDef) (v : n → ℝ) (c : ℝ) :
    (B⁻¹ * T * B) *ᵥ v = c • v ↔ T *ᵥ (B *ᵥ v) = c • (B *ᵥ v) := by
  rw [← (mulVec_injective_of_isUnit hB.isUnit).eq_iff]
  simp only [mulVec_mulVec, mulVec_smul, ← mul_assoc, mul_nonsing_inv _ hB.det_pos.ne'.isUnit, one_mul]

private lemma meanSpec {A M : Matrix n n ℝ} (hA : A.PosDef) (hM : M.PosDef) :
    (geomMean A M).PosDef ∧ geomMean A M * A⁻¹ * geomMean A M = M ∧
      ∀ X : Matrix n n ℝ, X.PosDef → X * A⁻¹ * X = M → X = geomMean A M := by
  have hB := sqrtPD hA
  have hAA := CFC.sqrt_mul_sqrt_self A
  unfold geomMean
  generalize CFC.sqrt A = B at hB hAA ⊢
  have hu := hB.det_pos.ne'.isUnit
  have hS := conjPD hM hB.inv
  have hRR := CFC.sqrt_mul_sqrt_self (B⁻¹ * M * B⁻¹)
  refine ⟨conjPD (sqrtPD hS) hB, ?_, fun X hX h => ?_⟩
  · generalize CFC.sqrt (B⁻¹ * M * B⁻¹) = R at hRR ⊢
    rw [← hAA, Matrix.mul_inv_rev]
    simp only [mul_assoc, mul_nonsing_inv_cancel_left _ _ hu, nonsing_inv_mul_cancel_left _ _ hu]
    rw [← mul_assoc R, hRR]
    simp only [mul_assoc, mul_nonsing_inv_cancel_left _ _ hu, nonsing_inv_mul _ hu, mul_one]
  · have hY : CFC.sqrt (B⁻¹ * M * B⁻¹) = B⁻¹ * X * B⁻¹ := by
      refine CFC.sqrt_unique ?_ (conjPD hX hB.inv).posSemidef.nonneg
      rw [← h, ← hAA, Matrix.mul_inv_rev]
      simp only [mul_assoc]
    rw [hY]
    simp only [mul_assoc, mul_nonsing_inv_cancel_left _ _ hu, nonsing_inv_mul _ hu, mul_one]

theorem OMA.solution : type_of% @OMA.S_mo_184412.main :=
  by
  refine ⟨fun n _ _ H M hH hM => ?_, fun H M hH hM => ?_, ?_⟩
  · intro A G
    have hA : A.PosDef := hH.inv
    obtain ⟨hG, hRic, hU⟩ := meanSpec hA hM
    change G * A⁻¹ * G = M at hRic
    have hBB := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
    have hB := sqrtPD hA
    set B := CFC.sqrt A
    have hS := conjPD hM hB.inv
    have hRR := CFC.sqrt_mul_sqrt_self _ hS.posSemidef.nonneg
    have hR := sqrtPD hS
    have hu := hB.det_pos.ne'.isUnit
    have hGR : G = B * CFC.sqrt (B⁻¹ * M * B⁻¹) * B := rfl
    set R := CFC.sqrt (B⁻¹ * M * B⁻¹)
    refine ⟨hG, hRic, hU, fun v lam hv h => eigPos hG hv h (hA.dotProduct_mulVec_pos hv),
      fun v lam hlam => ?_, fun hHM => ?_⟩
    · have hHB : -H = B⁻¹ * B⁻¹ := by
        rw [← Matrix.mul_inv_rev, hBB, nonsing_inv_nonsing_inv _ hH.det_pos.ne'.isUnit]
      have h1 : -H * G = B⁻¹ * R * B := by
        rw [hGR, hHB]; simp only [mul_assoc, nonsing_inv_mul_cancel_left _ _ hu]
      have h2 : -H * M = B⁻¹ * (R * R) * B := by
        rw [hHB, hRR]; simp only [mul_assoc, nonsing_inv_mul _ hu, mul_one]
      rw [h1, h2, eigConj hB, eigConj hB, ← mulVec_mulVec]
      exact ⟨fun h => by rw [h, mulVec_smul, h, smul_smul, sq],
        fun h => eigSq hR hlam (by rwa [← mulVec_mulVec])⟩
    · have hAM : Commute A M := by
        simpa only [A, Matrix.zpow_neg_one] using Matrix.Commute.zpow_left (Commute.neg_left hHM) (-1)
      have hBM : Commute B M := hAM.cfcₙ_nnreal _
      have hi : Commute B⁻¹ B := (nonsing_inv_mul _ hu).trans (mul_nonsing_inv _ hu).symm
      have hRB : Commute R B := ((hi.mul_left hBM.symm).mul_left hi).cfcₙ_nnreal _
      have hRA : Commute R A := hBB ▸ hRB.mul_right hRB
      have hGA : G = R * A := by rw [hGR, ← hRB.eq, mul_assoc, hBB]
      have hGG : G * G = A * M := by
        rw [hGA] at hRic ⊢
        rw [mul_nonsing_inv_cancel_right _ _ hA.det_pos.ne'.isUnit] at hRic
        rw [← hRic, ← mul_assoc A, ← hRA.eq]
      refine ⟨hGG, fun v α μ hvA hvM => ?_⟩
      rcases eq_or_ne v 0 with rfl | hv
      · simp
      have hv' := dotProduct_star_self_pos_iff.2 hv
      refine eigSq hG (Real.sqrt_nonneg _) ?_
      rw [Real.sq_sqrt (mul_pos (eigPos hA hv hvA hv') (eigPos hM hv hvM hv')).le, hGG,
        ← mulVec_mulVec, hvM, mulVec_smul, hvA, smul_smul, mul_comm]
  · intro A hA1 hM1
    have hA : A.PosDef := hH.inv
    have hAM := hA.add hM
    have hd := hAM.det_pos
    refine ((meanSpec hA hM).2.2 _ (hAM.smul (inv_pos.2 (Real.sqrt_pos.2 hd))) ?_).symm
    have h : A⁻¹ * (A + M) = (A + M).adjugate * M := by
      have hadj : (A + M).adjugate = A.adjugate + M.adjugate := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two, add_comm]
      rw [hadj]
      simp [inv_def, hA1, hM1, mul_add, add_mul, adjugate_mul, add_comm]
    rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_assoc, h, ← mul_assoc, mul_adjugate,
      smul_mul_assoc, one_mul, smul_smul, smul_smul, ← mul_inv, Real.mul_self_sqrt hd.le,
      inv_mul_cancel₀ hd.ne', one_smul]
  · let D := diagonal ![(1 : ℝ), 2]
    let M : Matrix (Fin 2) (Fin 2) ℝ := 1 + vecMulVec 1 1
    have hD : D.PosDef := PosDef.diagonal fun i => by fin_cases i <;> norm_num
    have hM : M.PosDef := PosDef.one.add_posSemidef (posSemidef_vecMulVec_self_star 1)
    refine ⟨-D, M, by rwa [neg_neg], hM, fun v lam μ hv hGv hHv => hv ?_⟩
    rw [neg_neg] at hGv
    have hRic := (meanSpec hD.inv hM).2.1
    rw [nonsing_inv_nonsing_inv _ hD.det_pos.ne'.isUnit] at hRic
    have hDv : D *ᵥ v = -μ • v := by rw [neg_smul, ← hHv, neg_mulVec, neg_neg]
    have hc : M *ᵥ v = (lam * -μ * lam) • v := by
      rw [← hRic, ← mulVec_mulVec, hGv, mulVec_smul, ← mulVec_mulVec, hDv, mulVec_smul, hGv,
        smul_smul, smul_smul]
    have h : (D * M - M * D) *ᵥ v = 0 := by
      rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hc, hDv, mulVec_smul, mulVec_smul, hc,
        hDv, smul_comm, sub_self]
    refine eq_zero_of_mulVec_eq_zero ?_ h
    norm_num [D, M, det_fin_two, vecMulVec_apply, one_apply]

end
