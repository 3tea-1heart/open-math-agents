import OMAReductions.R_mse_4549942_R1

-- Credit: @GusEllerm

namespace OMA.P_mse_4549942_R1_H2

open Finset OMA.S_mse_4549942

private lemma nth_prime_0 : Nat.nth Nat.Prime 0 = 2 := by
  have hc : Nat.count Nat.Prime 2 = 0 := by rw [Nat.count_eq_card_filter_range]; decide
  rw [← hc]
  exact Nat.nth_count (by decide)

private lemma nth_prime_1 : Nat.nth Nat.Prime 1 = 3 := by
  have hc : Nat.count Nat.Prime 3 = 1 := by rw [Nat.count_eq_card_filter_range]; decide
  rw [← hc]
  exact Nat.nth_count (by decide)

private lemma nth_prime_2 : Nat.nth Nat.Prime 2 = 5 := by
  have hc : Nat.count Nat.Prime 5 = 2 := by rw [Nat.count_eq_card_filter_range]; decide
  rw [← hc]
  exact Nat.nth_count (by decide)

private lemma nth_prime_3 : Nat.nth Nat.Prime 3 = 7 := by
  have hc : Nat.count Nat.Prime 7 = 3 := by rw [Nat.count_eq_card_filter_range]; decide
  rw [← hc]
  exact Nat.nth_count (by decide)

private lemma proof_body :
    ∃ n : ℕ, 2 ≤ n ∧ 1 < kummer n ∧ ¬ (kummer n).Prime := by
  refine ⟨4, by decide, ?_⟩
  have hk4 : kummer 4 = 209 := by
    unfold kummer
    rw [prod_range_succ, prod_range_succ, prod_range_succ, prod_range_succ, prod_range_zero,
      nth_prime_0, nth_prime_1, nth_prime_2, nth_prime_3]
    rfl
  rw [hk4]
  refine ⟨by decide, fun hp => ?_⟩
  have hd : 11 ∣ 209 := ⟨19, rfl⟩
  rcases hp.eq_one_or_self_of_dvd 11 hd with h | h <;> omega

end OMA.P_mse_4549942_R1_H2

theorem OMA.solution : OMA.R_mse_4549942_R1.H2 :=
  OMA.P_mse_4549942_R1_H2.proof_body
