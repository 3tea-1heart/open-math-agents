import OMAReductions.R_wp_catalan_dickson_conjecture_on_aliquot_sequences_R1_H2_R3

/-!
Split H2 at n = 300.
-/

namespace OMA.R_wp_catalan_dickson_conjecture_on_aliquot_sequences_R1_H2_R3_H2_R1

open OMA.S_wp_catalan_dickson_conjecture_on_aliquot_sequences Filter Finset

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → (∀ t : ℕ, 6 ≤ aliquot^[t] n ∧ ¬ (aliquot^[t] n).Prime) →
    Tendsto (fun t : ℕ => aliquot^[t] n) atTop atTop →
    (∀ T : ℕ, ∃ t : ℕ, T ≤ t ∧ aliquot^[t + 1] n < aliquot^[t] n ∧ ¬ (6 ∣ aliquot^[t] n)) →
    (∀ T : ℕ, ∃ t : ℕ, T ≤ t ∧ aliquot^[t] n < aliquot^[t + 1] n) →
    False

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → (∀ t : ℕ, 6 ≤ aliquot^[t] n ∧ ¬ (aliquot^[t] n).Prime) →
    Tendsto (fun t : ℕ => aliquot^[t] n) atTop atTop →
    (∀ T : ℕ, ∃ t : ℕ, T ≤ t ∧ aliquot^[t + 1] n < aliquot^[t] n ∧ ¬ (6 ∣ aliquot^[t] n)) →
    (∀ T : ℕ, ∃ t : ℕ, T ≤ t ∧ aliquot^[t] n < aliquot^[t + 1] n) →
    False

theorem main : H1 → H2 → OMA.R_wp_catalan_dickson_conjecture_on_aliquot_sequences_R1_H2_R3.H2 := by
  intro h1 h2 n
  by_cases h : n ≤ 300
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_wp_catalan_dickson_conjecture_on_aliquot_sequences_R1_H2_R3_H2_R1
