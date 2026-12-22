import OMAReductions.R_arxiv_2606_29993_R1_H2_R1

open scoped ENNReal

theorem OMA.solution : OMA.R_arxiv_2606_29993_R1_H2_R1.H1 := by
  intro d p hd hp htop
  have hd0 : (d : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hdt : (d : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top d
  have h1le : (1 : ℝ≥0∞) ≤ ((d : ℝ≥0∞) + 1) / (d : ℝ≥0∞) := by
    rw [← ENNReal.div_self hd0 hdt]
    exact ENNReal.div_le_div_right le_self_add (d : ℝ≥0∞)
  have h1p : (1 : ℝ≥0∞) < p := lt_of_le_of_lt h1le hp
  have htr : 1 < p.toReal := by
    rw [← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top htop).mpr h1p
  exact ⟨h1p, htr⟩
