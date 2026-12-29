import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1
import Mathlib

-- 3^4 * 5 * 7 = 2835 is already abundant (sigma 1 2835 = 5808 > 5670), contradicting primitive abundance.

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1.H1 := by
  intro b q exp3 h5b h7b hb hq _hq3 _hcop largest _n _bound _odd _abundant primitive _three _many _E _P _R _G _gap _dvd _pos _cover
  have bp : b ≠ 0 := by omega
  have h81b : 81 ∣ b := by
    have hpow : 3 ^ (b.factorization 3) ∣ b := Nat.ordProj_dvd b 3
    rw [exp3] at hpow
    simpa using hpow
  have h405b : 405 ∣ b := by
    have hcop1 : Nat.Coprime 81 5 := by decide
    simpa using hcop1.mul_dvd_of_dvd_of_dvd h81b h5b
  have h2835b : 2835 ∣ b := by
    have hcop2 : Nat.Coprime 405 7 := by decide
    simpa using hcop2.mul_dvd_of_dvd_of_dvd h405b h7b
  have h2835n : 2835 ∣ b * q := dvd_mul_of_dvd_left h2835b q
  have h2835le : 2835 ≤ b := Nat.le_of_dvd (by omega) h2835b
  have hqgt1 : 1 < q := hq.one_lt
  have h2835lt : 2835 < b * q := lt_of_le_of_lt h2835le (lt_mul_of_one_lt_right (by omega) hqgt1)
  have hdef : Nat.Deficient 2835 := primitive 2835 (Nat.mem_properDivisors.mpr ⟨h2835n, h2835lt⟩)
  have hnot : ¬ Nat.Deficient 2835 := by decide +kernel
  exact absurd hdef hnot
