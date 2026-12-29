import OMAReductions.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R1_H2_R1

/-!
Split H2 at n = 303.
-/

namespace OMA.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R1_H2_R1_H2_R1

open OMA.S_opg_limiting_subsequence_sums_in_z_n_x_z_n

def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → n ≤ 303 → ∀ a : Fin (n - 1 + 2) → ZMod n × ZMod n,
    0 ∉ subseqSums a → n * 3 - 1 ≤ (subseqSums a).card

def H2 : Prop :=
  ∀ n : ℕ, 303 < n → ∀ a : Fin (n - 1 + 2) → ZMod n × ZMod n,
    0 ∉ subseqSums a → n * 3 - 1 ≤ (subseqSums a).card

theorem main : H1 → H2 → OMA.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R1_H2_R1.H2 := by
  intro h1 h2 n hn
  by_cases h : n ≤ 303
  · exact h1 n hn h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R1_H2_R1_H2_R1
