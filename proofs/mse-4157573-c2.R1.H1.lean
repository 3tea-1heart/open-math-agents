import OMAReductions.R_mse_4157573_c2_R1

-- Credit: @GusEllerm

namespace OMA.P_mse_4157573_c2_R1_H1

private lemma ne_six (p k m : ℕ) (_hp : p.Prime) (hp4 : p % 4 = 1) (_hk4 : k % 4 = 1)
    (_hcop : Nat.Coprime p m) (hodd : Odd (p ^ k * m ^ 2)) (_hperf : Nat.Perfect (p ^ k * m ^ 2)) :
    m ^ 2 - p ^ k ≠ 6 := by
  intro heq
  have hm_odd : Odd m := by
    have hm2 : Odd (m ^ 2) := (Nat.odd_mul.mp hodd).2
    by_contra hnot
    have hev : Even m := Nat.not_odd_iff_even.mp hnot
    have hev2 : Even (m ^ 2) := hev.pow_of_ne_zero (by decide)
    exact (Nat.not_even_iff_odd.mpr hm2) hev2
  have hm2_mod : m ^ 2 % 4 = 1 := by
    obtain ⟨t, rfl⟩ := hm_odd
    have hcalc : (2 * t + 1) ^ 2 = 4 * (t * t + t) + 1 := by ring
    rw [hcalc]
    omega
  have hpk_mod : p ^ k % 4 = 1 := by
    rw [Nat.pow_mod, hp4, one_pow]
    rfl
  have hadd : m ^ 2 = p ^ k + 6 := by omega
  have hmod : m ^ 2 % 4 = (p ^ k + 6) % 4 := congrArg (· % 4) hadd
  omega

end OMA.P_mse_4157573_c2_R1_H1

theorem OMA.solution : OMA.R_mse_4157573_c2_R1.H1 :=
  OMA.P_mse_4157573_c2_R1_H1.ne_six
