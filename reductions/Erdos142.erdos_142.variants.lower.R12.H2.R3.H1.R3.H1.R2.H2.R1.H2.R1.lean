import OMAReductions.R_Erdos142_erdos_142_variants_lower_R12_H2_R3_H1_R3_H1_R2_H2_R1

/-!
Refine H2 at k = 608.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R12_H2_R3_H1_R3_H1_R2_H2_R1_H2_R1

open Erdos142

def H1 : Prop :=
  ∀ k : ℕ, 304 < k → k ≤ 608 → ¬ Nat.Prime k →
    Summable (fun m : ℕ ↦ (2 : ℝ) ^ (3 * m) *
      ((r k (2 ^ (2 ^ m + 1)) : ℝ) / 2 ^ (2 ^ m : ℕ)))

def H2 : Prop :=
  ∀ k : ℕ, 608 < k → ¬ Nat.Prime k →
    Summable (fun m : ℕ ↦ (2 : ℝ) ^ (3 * m) *
      ((r k (2 ^ (2 ^ m + 1)) : ℝ) / 2 ^ (2 ^ m : ℕ)))

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R12_H2_R3_H1_R3_H1_R2_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 608
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos142_erdos_142_variants_lower_R12_H2_R3_H1_R3_H1_R2_H2_R1_H2_R1
