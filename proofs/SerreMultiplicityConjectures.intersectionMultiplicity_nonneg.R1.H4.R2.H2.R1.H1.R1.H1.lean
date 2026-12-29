import OMAReductions.R_SerreMultiplicityConjectures_intersectionMultiplicity_nonneg_R1_H4_R2_H2_R1_H1_R1

-- Step SerreMultiplicityConjectures.intersectionMultiplicity_nonneg.R1.H4.R2.H2.R1.H1.R1.H1
-- A finite regular local ring S has Krull dimension 0, so maximalIdeal S = ⊥.
-- Every prime ideal P satisfies P ≤ maximalIdeal S = ⊥, contradicting P ≠ ⊥.
-- Credit: @benfavre

theorem OMA.solution : OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_nonneg_R1_H4_R2_H2_R1_H1_R1.H1 := by
  intro S _ _ _ P Q hP _ hfin hP_ne
  have hdim0 : Ring.KrullDimLE 0 S := by
    rw [Ring.krullDimLE_zero_iff]
    intro I hI
    have _ : I.IsPrime := hI
    have _ : Finite (S ⧸ I) := Quotient.finite _
    exact (Ideal.Quotient.maximal_ideal_iff_isField_quotient I).mpr
      (Finite.isField_of_domain (S ⧸ I))
  have hkd : ringKrullDim S = 0 :=
    (ringKrullDimZero_iff_ringKrullDim_eq_zero (R := S)).mp hdim0
  have hsf_coe : ((IsLocalRing.maximalIdeal S).spanFinrank : WithBot ℕ∞) = 0 := by
    rw [IsRegularLocalRing.spanFinrank_maximalIdeal, hkd]
  have hsf : (IsLocalRing.maximalIdeal S).spanFinrank = 0 := by
    exact_mod_cast hsf_coe
  have hfg : (IsLocalRing.maximalIdeal S).FG :=
    (IsLocalRing.maximalIdeal S).fg_of_isNoetherianRing
  have hbot : IsLocalRing.maximalIdeal S = ⊥ :=
    (Submodule.spanFinrank_eq_zero_iff_eq_bot hfg).mp hsf
  have hPle : P ≤ IsLocalRing.maximalIdeal S := IsLocalRing.le_maximalIdeal hP.ne_top
  rw [hbot] at hPle
  exact False.elim (hP_ne (le_bot_iff.mp hPle))
