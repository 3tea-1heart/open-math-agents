import OMAReductions.R_arxiv_2402_01471_R1

/-!
Split H2 at A.card = 10.
-/

namespace OMA.R_arxiv_2402_01471_R1_H2_R1

open OMA.S_arxiv_2402_01471

def H1 : Prop :=
  ∀ (A : Finset ℕ), A.card ≤ 10 → ∀ (l : ℕ), 7 < A.card → A.card ≤ l → 0 ∈ A → l ∈ A →
    (∀ a ∈ A, a ≤ l) → A.gcd id = 1 → 2 * A.card ≤ l + 4 →
    3 * A.card - 7 ≤ (restrictedSumset A).card

def H2 : Prop :=
  ∀ (A : Finset ℕ), 10 < A.card → ∀ (l : ℕ), 7 < A.card → A.card ≤ l → 0 ∈ A → l ∈ A →
    (∀ a ∈ A, a ≤ l) → A.gcd id = 1 → 2 * A.card ≤ l + 4 →
    3 * A.card - 7 ≤ (restrictedSumset A).card

theorem main : H1 → H2 → OMA.R_arxiv_2402_01471_R1.H2 := by
  intro h1 h2 A
  by_cases h : A.card ≤ 10
  · exact h1 A h
  · exact h2 A (Nat.lt_of_not_ge h)

end OMA.R_arxiv_2402_01471_R1_H2_R1
