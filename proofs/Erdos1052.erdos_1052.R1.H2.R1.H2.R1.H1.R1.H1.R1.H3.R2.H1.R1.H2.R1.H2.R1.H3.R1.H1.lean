import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H2_R1_H2_R1_H3_R1

open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro r hr
  refine ⟨0, ?_⟩
  intro n _ _ S _ hbounds hprod
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hrS
  exfalso
  have hcard_nonneg : (0 : ℚ) ≤ (S.card : ℚ) := by positivity
  have hden (z : ℕ) (hz : z ∈ S) : 0 < (z : ℚ) - 2 - (S.card : ℚ) := by
    have hzq : (S.card : ℚ) + 3 ≤ (z : ℚ) := by
      exact_mod_cast (hbounds z hz).2
    linarith
  have hfactor (z : ℕ) (hz : z ∈ S) :
      1 ≤ ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)) := by
    apply (le_div_iff₀ (hden z hz)).2
    linarith
  have hsingle :
      ((r : ℚ) + 1) / ((r : ℚ) - 2 - (S.card : ℚ)) ≤
        ∏ z ∈ S, ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)) := by
    have hsub : ({r} : Finset ℕ) ⊆ S := Finset.singleton_subset_iff.mpr hrS
    simpa only [Finset.prod_singleton] using
      (Finset.prod_le_prod_of_subset_of_one_le
        (f := fun z : ℕ => ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) hsub
        (fun z hz => zero_le_one.trans (hfactor z (hsub hz)))
        (fun z hz _ => hfactor z hz))
  have hlarge : (2101 / 2097 : ℚ) <
      ((r : ℚ) + 1) / ((r : ℚ) - 2 - (S.card : ℚ)) := by
    apply (lt_div_iff₀ (hden r hrS)).2
    have hrq : (r : ℚ) ≤ 300 := by exact_mod_cast hr
    linarith
  exact (not_lt_of_ge (hsingle.trans hprod)) hlarge
