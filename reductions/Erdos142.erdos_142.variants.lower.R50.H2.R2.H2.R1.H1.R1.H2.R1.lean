import OMAReductions.R_Erdos142_erdos_142_variants_lower_R50_H2_R2_H2_R1_H1_R1

/-!
Refine H2 at k = 606.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R50_H2_R2_H2_R1_H1_R1_H2_R1

open Filter Real Finset

def H1 : Prop :=
  ∀ k : ℕ, 303 < k → k ≤ 606 → ∃ C c e : ℝ, 0 < C ∧ 0 < c ∧ 0 < e ∧
    ∀ᶠ N : ℕ in atTop, ∀ S : Finset ℕ, S ⊆ Icc 1 N →
      C * exp (-c * (log N) ^ e) * N < S.card →
      ∃ a d : ℕ, 0 < d ∧ ∀ j < k, a + j * d ∈ S

def H2 : Prop :=
  ∀ k : ℕ, 606 < k → ∃ C c e : ℝ, 0 < C ∧ 0 < c ∧ 0 < e ∧
    ∀ᶠ N : ℕ in atTop, ∀ S : Finset ℕ, S ⊆ Icc 1 N →
      C * exp (-c * (log N) ^ e) * N < S.card →
      ∃ a d : ℕ, 0 < d ∧ ∀ j < k, a + j * d ∈ S

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R50_H2_R2_H2_R1_H1_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 606
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos142_erdos_142_variants_lower_R50_H2_R2_H2_R1_H1_R1_H2_R1
