import OMAReductions.R_mo_491563_c2_R1

-- Credit: @GusEllerm

namespace OMA.P_mo_491563_c2_R1_H2

open OMA.S_mo_491563_c2

private lemma even_exp_mod_four (n b e : ℕ) (_hn : 14 < n) (_he : 1 < e)
    (heven : e % 2 = 0) (hmod : centralTrinomial n % 4 = 3) :
    centralTrinomial n ≠ b ^ e := by
  intro heq
  have he2 : e = (e / 2) * 2 := by omega
  have hpow : b ^ e = (b ^ (e / 2)) ^ 2 := by
    conv_lhs => rw [he2]
    rw [pow_mul]
  set x := b ^ (e / 2)
  have hx : x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := by
    have h4 : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
    rw [Nat.pow_two, Nat.mul_mod]
    rcases h4 with h | h | h | h <;> rw [h] <;> decide
  rw [heq, hpow] at hmod
  omega

end OMA.P_mo_491563_c2_R1_H2

theorem OMA.solution : OMA.R_mo_491563_c2_R1.H2 :=
  OMA.P_mo_491563_c2_R1_H2.even_exp_mod_four
