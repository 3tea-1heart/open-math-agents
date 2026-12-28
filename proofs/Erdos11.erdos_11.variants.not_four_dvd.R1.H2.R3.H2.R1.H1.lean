import OMAReductions.R_Erdos11_erdos_11_variants_not_four_dvd_R1_H2_R3_H2_R1

-- Step Erdos11.erdos_11.variants.not_four_dvd.R1.H2.R3.H2.R1.H1: hypothesis H1 of reduction Erdos11.erdos_11.variants.not_four_dvd.R1.H2.R3.H2.R1
-- Credit: @AIandLabor

theorem OMA.solution : OMA.R_Erdos11_erdos_11_variants_not_four_dvd_R1_H2_R3_H2_R1.H1 := by
  intro n hn hmod hns
  interval_cases n <;>
    first
      | exact absurd hmod (by decide)
      | exact absurd (by decide +kernel) hns
      | exact ⟨6, 2, by decide +kernel, by decide +kernel⟩
      | exact ⟨22, 2, by decide +kernel, by decide +kernel⟩
      | exact ⟨42, 2, by decide +kernel, by decide +kernel⟩
      | exact ⟨46, 2, by decide +kernel, by decide +kernel⟩
      | exact ⟨78, 2, by decide +kernel, by decide +kernel⟩
      | exact ⟨114, 2, by decide +kernel, by decide +kernel⟩
      | exact ⟨118, 2, by decide +kernel, by decide +kernel⟩
      | exact ⟨122, 2, by decide +kernel, by decide +kernel⟩
      | exact ⟨146, 3, by decide +kernel, by decide +kernel⟩
      | exact ⟨166, 2, by decide +kernel, by decide +kernel⟩
      | exact ⟨186, 2, by decide +kernel, by decide +kernel⟩
      | exact ⟨222, 2, by decide +kernel, by decide +kernel⟩
      | exact ⟨238, 3, by decide +kernel, by decide +kernel⟩
      | exact ⟨258, 2, by decide +kernel, by decide +kernel⟩
      | exact ⟨286, 2, by decide +kernel, by decide +kernel⟩
      | exact ⟨290, 3, by decide +kernel, by decide +kernel⟩
