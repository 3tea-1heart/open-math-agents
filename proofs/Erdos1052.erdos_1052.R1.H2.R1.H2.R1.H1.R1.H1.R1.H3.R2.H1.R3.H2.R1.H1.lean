import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R3_H2_R1

private theorem smallPrimeImpossible {r : ℕ} (hrLower : 128 ≤ r) (hrUpper : r ≤ 300)
    (hCandidates : r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 19 ∨ r = 31 ∨ r = 223 ∨
      r = 991 ∨ r = 1783) (hrMod : r % 32 = 1) : False := by
  -- 列挙された素因数のうち、128以上300以下は223だけ。
  have hrEq : r = 223 := by omega
  rw [hrEq] at hrMod
  exact (by decide : ¬ (223 : ℕ) % 32 = 1) hrMod

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R3_H2_R1.H1 := by
  intro r hr _
  refine ⟨0, ?_⟩
  intro n _ _ S hS hBound
  intro _ _ _ _ _ _ _ _ _ _ hSmall
  intro _ _ _ _ _ _ hrS _ hrMod
  obtain ⟨hrPrime, _, hrSquareDvd⟩ := (hS r).mp hrS
  rw [pow_two] at hrSquareDvd
  have hrDvd : r ∣ n := (dvd_mul_right r r).trans hrSquareDvd
  have hrLt : r < 1899 := Nat.lt_of_le_of_lt hr (by decide)
  exact (smallPrimeImpossible (hBound r hrS).1 hr (hSmall r hrPrime hrDvd hrLt) hrMod).elim
