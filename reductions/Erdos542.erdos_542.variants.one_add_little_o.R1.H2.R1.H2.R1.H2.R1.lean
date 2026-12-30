import OMAReductions.R_Erdos542_erdos_542_variants_one_add_little_o_R1_H2_R1_H2_R1

/-!
Split H2 at s = 309.
-/

namespace OMA.R_Erdos542_erdos_542_variants_one_add_little_o_R1_H2_R1_H2_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ s : ℕ, 9 ≤ s → s ≤ 309 → ¬ s.Prime → ∃ o : ℕ → ℝ, Filter.Tendsto o Filter.atTop (nhds 0) ∧
    ∀ (n : ℕ) (A : Finset ℕ), Erdos542.IsLcmFree n A → s ∈ A →
      ∑ a ∈ A, (1 : ℝ) / a ≤ 1 + o n

def H2 : Prop :=
  ∀ s : ℕ, 309 < s → ¬ s.Prime → ∃ o : ℕ → ℝ, Filter.Tendsto o Filter.atTop (nhds 0) ∧
    ∀ (n : ℕ) (A : Finset ℕ), Erdos542.IsLcmFree n A → s ∈ A →
      ∑ a ∈ A, (1 : ℝ) / a ≤ 1 + o n

theorem main : H1 → H2 → OMA.R_Erdos542_erdos_542_variants_one_add_little_o_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 s hn
  by_cases h : s ≤ 309
  · exact h1 s hn h
  · exact h2 s (Nat.lt_of_not_ge h)

end OMA.R_Erdos542_erdos_542_variants_one_add_little_o_R1_H2_R1_H2_R1_H2_R1
