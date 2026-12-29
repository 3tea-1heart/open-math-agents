import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
import Mathlib

-- 3^3 * 5 * 7 = 945 is already abundant (sigma 1 945 = 1920 > 1890), contradicting primitive abundance.

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro b q exp3 h5b h7b hb hq _hq3 _hcop largest _n _bound _odd _abundant primitive _three _many _E _P _R _G _gap _dvd _pos _cover
  have h27b : 27 ∣ b := by
    have hpow : 3 ^ (b.factorization 3) ∣ b := Nat.ordProj_dvd b 3
    rw [exp3] at hpow
    simpa using hpow
  have h135b : 135 ∣ b := by
    have hcop1 : Nat.Coprime 27 5 := by decide
    simpa using hcop1.mul_dvd_of_dvd_of_dvd h27b h5b
  have h945b : 945 ∣ b := by
    have hcop2 : Nat.Coprime 135 7 := by decide
    simpa using hcop2.mul_dvd_of_dvd_of_dvd h135b h7b
  have h945n : 945 ∣ b * q := dvd_mul_of_dvd_left h945b q
  have h945le : 945 ≤ b := Nat.le_of_dvd (by omega) h945b
  have hqgt1 : 1 < q := hq.one_lt
  have h945lt : 945 < b * q := lt_of_le_of_lt h945le (lt_mul_of_one_lt_right (by omega) hqgt1)
  have hdef : Nat.Deficient 945 := primitive 945 (Nat.mem_properDivisors.mpr ⟨h945n, h945lt⟩)
  have hnot : ¬ Nat.Deficient 945 := by decide +kernel
  exact absurd hdef hnot
