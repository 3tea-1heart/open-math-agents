import OMAStatements.S_mo_319173

-- Disproof with K_3 and k = 1: the three blocks are 0, the star at vertex 0 and the edge {1, 2},
-- with top eigenpairs (0, (1,0,0)), (sqrt 2, (sqrt 2/2, 1/2, 1/2)) and (1, (0, sqrt 2/2, sqrt 2/2)).
-- Their combination is (1, sqrt 2, sqrt 2), which is not parallel to e = (1,1,1)/sqrt 3.
-- Credit: @t1c1
-- Author: Thomas Ciszek

open OMA.S_mo_319173 Matrix

namespace OMA.P_mo_319173

private abbrev K3 : Matrix (Fin 3) (Fin 3) ℝ := (⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ
private lemma s2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

private lemma hnz {w : Fin 3 → ℝ} (hw : w ≠ 0) : 0 < w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 := by
  by_contra hle; apply hw; funext i
  have h : w 0 = 0 ∧ w 1 = 0 ∧ w 2 = 0 :=
    ⟨by nlinarith only [hle, sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)],
     by nlinarith only [hle, sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)],
     by nlinarith only [hle, sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]⟩
  fin_cases i <;> simp [h]

private lemma ev {P : Matrix (Fin 3) (Fin 3) ℝ} {μ : ℝ} {w : Fin 3 → ℝ} (he : P *ᵥ w = μ • w) :
    P 0 0 * w 0 + P 0 1 * w 1 + P 0 2 * w 2 = μ * w 0 ∧
    P 1 0 * w 0 + P 1 1 * w 1 + P 1 2 * w 2 = μ * w 1 ∧
    P 2 0 * w 0 + P 2 1 * w 1 + P 2 2 * w 2 = μ * w 2 :=
  ⟨by simpa [mulVec, dotProduct, Fin.sum_univ_three] using congrFun he 0,
   by simpa [mulVec, dotProduct, Fin.sum_univ_three] using congrFun he 1,
   by simpa [mulVec, dotProduct, Fin.sum_univ_three] using congrFun he 2⟩

private lemma tm : IsTopEigvec K3 2 ![1 / Real.sqrt 3, 1 / Real.sqrt 3, 1 / Real.sqrt 3] :=
  ⟨by funext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_three, K3] <;> ring,
   fun i => by fin_cases i <;> simp,
   by simp [Fin.sum_univ_three, Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]; norm_num,
   fun μ w hw he => by
     obtain ⟨a, b, c⟩ := ev he; simp [K3] at a b c
     have hid : (2 - μ) * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) =
         (w 0 - w 1) ^ 2 + (w 0 - w 2) ^ 2 + (w 1 - w 2) ^ 2 := by
       linear_combination w 0 * a + w 1 * b + w 2 * c
     by_contra hlt
     nlinarith only [hid, mul_neg_of_neg_of_pos (show 2 - μ < 0 by linarith) (hnz hw),
       sq_nonneg (w 0 - w 1), sq_nonneg (w 0 - w 2), sq_nonneg (w 1 - w 2)]⟩

private lemma ta : IsTopEigvec (blockA 1 K3) 0 ![1, 0, 0] :=
  ⟨by funext i; fin_cases i <;> simp [mulVec, dotProduct, K3, blockA],
   fun i => by fin_cases i <;> simp,
   by simp [Fin.sum_univ_three],
   fun μ w hw he => by
     obtain ⟨a, b, c⟩ := ev he; simp [K3, blockA] at a b c
     by_contra hlt; apply hw; funext i; fin_cases i <;> simp_all [ne_of_gt (not_le.mp hlt)]⟩

private lemma tb : IsTopEigvec (blockB 1 K3) (Real.sqrt 2) ![Real.sqrt 2 / 2, 1 / 2, 1 / 2] :=
  ⟨by funext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_three, K3, blockB] <;> nlinarith only [s2],
   fun i => by fin_cases i <;> (simp; try positivity),
   by simp [Fin.sum_univ_three, div_pow]; norm_num,
   fun μ w hw he => by
     obtain ⟨a, b, c⟩ := ev he; simp [K3, blockB] at a b c
     have h2p : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
     have hid : Real.sqrt 2 * (Real.sqrt 2 - μ) * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) =
         (w 0 - Real.sqrt 2 * w 1) ^ 2 + (w 0 - Real.sqrt 2 * w 2) ^ 2 := by
       linear_combination Real.sqrt 2 * (w 0 * a + w 1 * b + w 2 * c) + w 0 ^ 2 * s2
     by_contra hlt
     nlinarith only [hid, mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h2p (show Real.sqrt 2 - μ < 0 by linarith)) (hnz hw),
       sq_nonneg (w 0 - Real.sqrt 2 * w 1), sq_nonneg (w 0 - Real.sqrt 2 * w 2)]⟩

private lemma tc : IsTopEigvec (blockC 1 K3) 1 ![0, Real.sqrt 2 / 2, Real.sqrt 2 / 2] :=
  ⟨by funext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_three, K3, blockC],
   fun i => by fin_cases i <;> (simp; try positivity),
   by simp [Fin.sum_univ_three, div_pow]; norm_num,
   fun μ w hw he => by
     obtain ⟨a, b, c⟩ := ev he; simp [K3, blockC] at a b c
     by_contra hlt
     have h0 : w 0 = 0 := a.resolve_left (by linarith)
     have hid : (1 - μ) * (w 1 ^ 2 + w 2 ^ 2) = (w 1 - w 2) ^ 2 := by
       linear_combination w 1 * b + w 2 * c
     have hp : 0 < w 1 ^ 2 + w 2 ^ 2 := by have := hnz hw; rw [h0] at this; linarith
     nlinarith only [hid, mul_neg_of_neg_of_pos (show 1 - μ < 0 by linarith) hp, sq_nonneg (w 1 - w 2)]⟩

end OMA.P_mo_319173

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_319173.main) := by
  intro h
  obtain ⟨_, ht⟩ := h 3 1 (by norm_num) (by norm_num) 2 0 (Real.sqrt 2) 1 _ _ _ _
    OMA.P_mo_319173.tm OMA.P_mo_319173.ta (fun i hi => by fin_cases i <;> simp_all)
    OMA.P_mo_319173.tb OMA.P_mo_319173.tc (fun i hi => by fin_cases i <;> simp_all)
  have h0 := congrFun ht 0; have h1 := congrFun ht 1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  nlinarith only [OMA.P_mo_319173.s2, h0, h1]
