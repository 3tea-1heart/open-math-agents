import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1

/-!
Split H2 by S.card ≤ 10 vs 10 < S.card.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1

def H1 : Prop :=
  ∀ (S : Finset ℕ), S.card ≤ 10 → (∀ r ∈ S, r.Prime ∧ 283 ≤ r ∧ r ∉ ({257, 331, 661} : Finset ℕ)) →
    283 ∈ S →
    (∀ r ∈ S, ∀ l : ℕ, l.Prime → l ∣ r + 1 →
      l ∈ ({2, 3, 31, 47, 71, 73, 127} : Finset ℕ) ∨ l ∈ S) →
    (∀ l ∈ S, ¬ l ^ 2 ∣ ∏ r ∈ S, (r + 1)) →
    (∀ l ∈ ({31, 47, 71, 73, 127} : Finset ℕ),
      l ∣ ∏ r ∈ S, (r + 1) ∧ ¬ l ^ 2 ∣ ∏ r ∈ S, (r + 1)) →
    (∑ r ∈ S, (r + 1).factorization 3) = 2 →
    (∃ q ∈ S, 127 ∣ q + 1 ∧ (q = 7873 ∨ q = 18541)) →
    257 * 8631514233 * (∏ r ∈ S, r) * 2 ^ 424 ≤ 2 ^ 41 * (∏ r ∈ S, (r + 1)) * (2 ^ 424 + 1) →
    2 ^ 41 * (∏ r ∈ S, (r + 1)) < 257 * 8631514233 * (∏ r ∈ S, r) → False

def H2 : Prop :=
  ∀ (S : Finset ℕ), 10 < S.card → (∀ r ∈ S, r.Prime ∧ 283 ≤ r ∧ r ∉ ({257, 331, 661} : Finset ℕ)) →
    283 ∈ S →
    (∀ r ∈ S, ∀ l : ℕ, l.Prime → l ∣ r + 1 →
      l ∈ ({2, 3, 31, 47, 71, 73, 127} : Finset ℕ) ∨ l ∈ S) →
    (∀ l ∈ S, ¬ l ^ 2 ∣ ∏ r ∈ S, (r + 1)) →
    (∀ l ∈ ({31, 47, 71, 73, 127} : Finset ℕ),
      l ∣ ∏ r ∈ S, (r + 1) ∧ ¬ l ^ 2 ∣ ∏ r ∈ S, (r + 1)) →
    (∑ r ∈ S, (r + 1).factorization 3) = 2 →
    (∃ q ∈ S, 127 ∣ q + 1 ∧ (q = 7873 ∨ q = 18541)) →
    257 * 8631514233 * (∏ r ∈ S, r) * 2 ^ 424 ≤ 2 ^ 41 * (∏ r ∈ S, (r + 1)) * (2 ^ 424 + 1) →
    2 ^ 41 * (∏ r ∈ S, (r + 1)) < 257 * 8631514233 * (∏ r ∈ S, r) → False

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1.H2 := by
  intro h1 h2 S
  by_cases h : S.card ≤ 10
  · exact h1 S h
  · exact h2 S (Nat.lt_of_not_ge h)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1
