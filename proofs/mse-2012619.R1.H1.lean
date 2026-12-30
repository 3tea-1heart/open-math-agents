import OMAReductions.R_mse_2012619_R1

theorem OMA.solution : OMA.R_mse_2012619_R1.H1 := by
  intro k
  have h2 : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hfloor : ⌊(3 / 2 : ℝ) ^ k⌋ = ((3 : ℤ) ^ k / (2 : ℤ) ^ k) := by
    rw [Int.floor_eq_iff]
    constructor
    · have hle : ((3 : ℤ) ^ k / (2 : ℤ) ^ k) * (2 : ℤ) ^ k ≤ (3 : ℤ) ^ k :=
        Int.ediv_mul_le _ (by positivity)
      have hler : (((3 : ℤ) ^ k / (2 : ℤ) ^ k : ℤ) : ℝ) * (2 : ℝ) ^ k ≤ (3 : ℝ) ^ k := by
        exact_mod_cast hle
      rw [div_pow]
      exact (le_div_iff₀ h2).mpr hler
    · have hlt : (3 : ℤ) ^ k < ((3 : ℤ) ^ k / (2 : ℤ) ^ k + 1) * (2 : ℤ) ^ k := by
        have hmod : (3 : ℤ) ^ k % (2 : ℤ) ^ k < (2 : ℤ) ^ k :=
          Int.emod_lt_of_pos _ (by positivity)
        have hdef : (3 : ℤ) ^ k % (2 : ℤ) ^ k =
            (3 : ℤ) ^ k - (2 : ℤ) ^ k * ((3 : ℤ) ^ k / (2 : ℤ) ^ k) := Int.emod_def _ _
        linarith
      have hltr : (3 : ℝ) ^ k < ((((3 : ℤ) ^ k / (2 : ℤ) ^ k : ℤ) : ℝ) + 1) * (2 : ℝ) ^ k := by
        exact_mod_cast hlt
      rw [div_pow]
      exact (div_lt_iff₀ h2).mpr hltr
  rw [hfloor]
  have hdef : (3 : ℤ) ^ k % (2 : ℤ) ^ k =
      (3 : ℤ) ^ k - (2 : ℤ) ^ k * ((3 : ℤ) ^ k / (2 : ℤ) ^ k) := Int.emod_def _ _
  rw [← hdef]
