import OMAStatements.S_mo_437898

theorem OMA.solution : type_of% @OMA.S_mo_437898.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n m
    unfold OMA.S_mo_437898.rsDegree
    exact Nat.mul_comm n m
  · intro n
    unfold OMA.S_mo_437898.rsDegree OMA.S_mo_437898.standardDegree
    exact Nat.mul_one n
  · intro n hn
    unfold OMA.S_mo_437898.sym2Degree OMA.S_mo_437898.ext2Degree OMA.S_mo_437898.rsDegree
    have hpar : n % 2 = 0 ∨ n % 2 = 1 := by omega
    have hev1 : 2 ∣ n * (n + 1) := by
      rcases hpar with h | h
      · refine ⟨(n / 2) * (n + 1), ?_⟩
        rw [← Nat.mul_assoc]
        have : 2 * (n / 2) = n := by omega
        rw [this]
      · refine ⟨n * ((n + 1) / 2), ?_⟩
        rw [Nat.mul_left_comm]
        have : 2 * ((n + 1) / 2) = n + 1 := by omega
        rw [this]
    have hev2 : 2 ∣ n * (n - 1) := by
      rcases hpar with h | h
      · refine ⟨(n / 2) * (n - 1), ?_⟩
        rw [← Nat.mul_assoc]
        have : 2 * (n / 2) = n := by omega
        rw [this]
      · refine ⟨n * ((n - 1) / 2), ?_⟩
        rw [Nat.mul_left_comm]
        have : 2 * ((n - 1) / 2) = n - 1 := by omega
        rw [this]
    have hsum : n * (n + 1) + n * (n - 1) = 2 * (n * n) := by
      rw [← Nat.mul_add]
      have h : n + 1 + (n - 1) = 2 * n := by omega
      rw [h, Nat.mul_left_comm]
    omega
  · intro n m ⟨hn, hm⟩
    unfold OMA.S_mo_437898.rsDegree
    exact Nat.mul_pos hn hm
