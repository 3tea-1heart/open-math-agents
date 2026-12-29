import OMAReductions.R_Erdos687_erdos_687_variants_maier_pomerance_R3_H2_R1

/-!
Bisect H1 band (0, 300] at k = 150.
-/

namespace OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R3_H2_R1_H1_R1

open Filter Asymptotics

def H1 : Prop :=
  ∀ k : ℕ, 0 < k → k ≤ 150 → ∃ C N : ℕ, ∀ x : ℕ, N ≤ x →
    Erdos687.Y x ^ k ≤ C ^ k * x ^ k * Nat.log 2 x ^ (2 * k + 1)

def H2 : Prop :=
  ∀ k : ℕ, 150 < k → k ≤ 300 → ∃ C N : ℕ, ∀ x : ℕ, N ≤ x →
    Erdos687.Y x ^ k ≤ C ^ k * x ^ k * Nat.log 2 x ^ (2 * k + 1)

theorem main : H1 → H2 → OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R3_H2_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 150
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R3_H2_R1_H1_R1
