import OMAReductions.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R1_H4_R1

/-!
Refine H2 at n = 600.
-/

namespace OMA.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R1_H4_R1_H2_R1

open OMA.S_opg_limiting_subsequence_sums_in_z_n_x_z_n
open OMA.S_opg_limiting_subsequence_sums_in_z_n_x_z_n
open OMA.S_opg_limiting_subsequence_sums_in_z_n_x_z_n

def H1 : Prop :=
  ∀ n t : ℕ, 300 < n → n ≤ 600 → ¬ n.Prime → 5 ≤ t → t + 3 ≤ n → ∀ a : Fin (n - 1 + t) → ZMod n × ZMod n,
    0 ∉ OMA.S_opg_limiting_subsequence_sums_in_z_n_x_z_n.subseqSums a →
    n * (t + 1) - 1 ≤ (OMA.S_opg_limiting_subsequence_sums_in_z_n_x_z_n.subseqSums a).card

open OMA.S_opg_limiting_subsequence_sums_in_z_n_x_z_n

def H2 : Prop :=
  ∀ n t : ℕ, 600 < n → ¬ n.Prime → 5 ≤ t → t + 3 ≤ n → ∀ a : Fin (n - 1 + t) → ZMod n × ZMod n,
    0 ∉ OMA.S_opg_limiting_subsequence_sums_in_z_n_x_z_n.subseqSums a →
    n * (t + 1) - 1 ≤ (OMA.S_opg_limiting_subsequence_sums_in_z_n_x_z_n.subseqSums a).card

open OMA.S_opg_limiting_subsequence_sums_in_z_n_x_z_n

theorem main : H1 → H2 → OMA.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R1_H4_R1.H2 := by
  intro h1 h2 n t hlo
  by_cases h : n ≤ 600
  · exact h1 n t hlo h
  · exact h2 n t (Nat.lt_of_not_ge h)

end OMA.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R1_H4_R1_H2_R1
