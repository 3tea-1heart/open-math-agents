import OMAReductions.R_mse_1697145_c2_R1

-- Credit: @GusEllerm

namespace OMA.P_mse_1697145_c2_R1_H2

private lemma finite_mod_three (a : ℕ) (ha : 2 ≤ a) (_he : Even a) (ha3 : a % 3 = 1)
    (k : ℕ) (hk : Odd k) (hk3 : k % 3 = 2) :
    Set.Finite {n : ℕ | (k * a ^ n + 1).Prime} := by
  have hemp : {n : ℕ | (k * a ^ n + 1).Prime} = ∅ := by
    ext n
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hp
    have hapow : a ^ n % 3 = 1 := by
      rw [Nat.pow_mod, ha3, one_pow]
      rfl
    have h3dvd : 3 ∣ k * a ^ n + 1 := by
      rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod, hk3, hapow]
    have hk5 : 5 ≤ k := by
      obtain ⟨m, rfl⟩ := hk
      omega
    have hapos : 1 ≤ a ^ n := Nat.one_le_pow n a (by omega)
    have hgt : 3 < k * a ^ n + 1 := by
      have : 5 ≤ k * a ^ n := by
        calc 5 = 5 * 1 := by omega
          _ ≤ k * a ^ n := Nat.mul_le_mul hk5 hapos
      omega
    have heq : 3 = k * a ^ n + 1 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3dvd
    omega
  rw [hemp]
  exact Set.finite_empty

end OMA.P_mse_1697145_c2_R1_H2

theorem OMA.solution : OMA.R_mse_1697145_c2_R1.H2 :=
  OMA.P_mse_1697145_c2_R1_H2.finite_mod_three
