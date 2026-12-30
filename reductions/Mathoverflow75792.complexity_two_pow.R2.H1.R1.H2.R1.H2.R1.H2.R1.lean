import OMAReductions.R_Mathoverflow75792_complexity_two_pow_R2_H1_R1_H2_R1_H2_R1

-- Reduction Mathoverflow75792.complexity_two_pow.R2.H1.R1.H2.R1.H2.R1.H2.R1 of step Mathoverflow75792.complexity_two_pow.R2.H1.R1.H2.R1.H2.R1.H2
-- Credit: @yaosio
-- Split by exponent ranges to enable separately certificate-checked proofs.

namespace OMA.R_Mathoverflow75792_complexity_two_pow_R2_H1_R1_H2_R1_H2_R1_H2_R1

open Mathoverflow75792

def H1 : Prop := ∀ n : ℕ, 46 ≤ n → n ≤ 59 → ∀ k < 2 * n, ¬ Reachable (2 ^ n) k
def H2 : Prop := ∀ n : ℕ, 60 ≤ n → n ≤ 65 → ∀ k < 2 * n, ¬ Reachable (2 ^ n) k
def H3 : Prop := ∀ n : ℕ, 66 ≤ n → n ≤ 80 → ∀ k < 2 * n, ¬ Reachable (2 ^ n) k
def H4 : Prop := ∀ n : ℕ, 81 ≤ n → n ≤ 126 → ∀ k < 2 * n, ¬ Reachable (2 ^ n) k

theorem main : H1 → H2 → H3 → H4 → OMA.R_Mathoverflow75792_complexity_two_pow_R2_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 n hn htop hne k hk
  by_cases h : n ≤ 59
  · exact h1 n (by omega) h k hk
  by_cases h' : n ≤ 65
  · exact h2 n (by omega) h' k hk
  by_cases h'' : n ≤ 80
  · exact h3 n (by omega) h'' k hk
  · exact h4 n (by omega) htop k hk

end OMA.R_Mathoverflow75792_complexity_two_pow_R2_H1_R1_H2_R1_H2_R1_H2_R1
