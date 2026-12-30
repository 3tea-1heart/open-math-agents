import OMAReductions.R_Green60_green_60_R2_H2_R1

/-! Absorb a fixed fourth moment constant by a single exponent. -/
-- Credit: @artnoage
-- Source: Green's open problem 60.

theorem OMA.solution : OMA.R_Green60_green_60_R2_H2_R1.H1 := by
  intro C
  refine ⟨6+C^4,by omega,?_⟩
  intro n m hn hm bound
  have nm := Nat.pow_le_pow_left hm.le
  by_cases large : C^2 ≤ n
  · have key : n^7 ≤ m^6 := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < n by omega)
      calc
        n*n^7 = (n^4)^2 := by ring
        _ ≤ (C*m^3)^2 := Nat.pow_le_pow_left bound _
        _ = C^2 * m^6 := by ring
        _ ≤ n * m^6 := Nat.mul_le_mul_right _ large
    rw [show 6+C^4+1 = 7+C^4 by omega, pow_add, pow_add m]
    exact Nat.mul_le_mul key (nm _)
  · have step (i : ℕ) : i*n^i ≤ n*m^i := by
      induction i with
      | zero => simp
      | succ i ih =>
        calc
          _ = i*n^i*n + n*n^i := by ring
          _ ≤ n*m^i*n + n*m^i :=
            Nat.add_le_add (Nat.mul_le_mul_right _ ih) (Nat.mul_le_mul_left _ (nm _))
          _ = n*m^i*(n+1) := by ring
          _ ≤ n*m^i*m := Nat.mul_le_mul_left _ hm
          _ = _ := by ring
    have small : n*n ≤ 6+C^4 := by
      have hh := Nat.pow_le_pow_left (le_of_not_ge large) 2
      rw [← pow_mul, sq n] at hh
      norm_num at hh
      omega
    apply Nat.le_of_mul_le_mul_left _ (show 0 < n by omega)
    rw [pow_succ,← mul_assoc, mul_comm n (n ^ _), mul_assoc, mul_comm]
    exact (Nat.mul_le_mul_right _ small).trans (step _)
