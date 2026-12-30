import OMAReductions.R_oeis_a066023_R4_H2_R1_H1_R1_H2_R1_H1_R1

-- Problem: oeis-a066023.R4.H2.R1.H1.R1.H2.R1.H1.R1.H1
-- Credit: @parton69
-- Uses: @walterreade, reduction in receipt 150706.
-- Source: https://oeis.org/A066023

/- The upper bound on k implies 5t < 11n once n ≥ 3.
   Hence the excess d = t - 2n lies between 1 and 59.
   On this small triangular domain, test the necessary remainder. -/
private theorem shortBand : ∀ i : Fin 298, ∀ j : Fin 60,
    5 * j.val < i.val + 3 →
    (2 * (i.val + 3) + j.val) ^ 7 % ((i.val + 3) ^ 7 + 1) ≠ 1 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a066023_R4_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro n t k hn hn' ht ht' _ hk eqn
  have hn3 : 3 ≤ n := by
    by_contra! h
    have e : n = 2 := by omega
    subst n
    norm_num at ht ht' <;> omega
  have low := Nat.pow_le_pow_left hn3 7
  have kt := Nat.mul_le_mul_right (n^7+1) hk
  have cut : 5*t < 11*n := by
    by_contra! h
    have bad := Nat.pow_le_pow_left h 7
    nlinarith only [bad, low, kt, eqn]
  have h := shortBand ⟨n-3, by omega⟩ ⟨t-2*n, by omega⟩
  change 5*(t-2*n) < n-3+3 →
      (2*(n-3+3)+(t-2*n))^7 % ((n-3+3)^7 + 1) ≠ 1 at h
  rw [Nat.sub_add_cancel hn3, Nat.add_sub_of_le ht.le] at h
  apply h (by omega)
  rw [eqn]
  exact Nat.mul_add_mod_of_lt (by omega)
