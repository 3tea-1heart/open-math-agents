import OMAReductions.R_Erdos141_erdos_141_R1_H2_R1_H1_R1

/-!
Split H2 at k = 300.
-/

namespace OMA.R_Erdos141_erdos_141_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ (k : ℕ), k ≤ 300 → ∀ (L : List (ℕ × ℕ)) (q j : ℕ),
    11 ≤ k → q.Prime → j < q →
    (∀ c ∈ L, c.1.Prime ∧ c.1 < q) →
    (∀ i < k, ¬ q ∣ (q - j + i * k.factorial)) →
    (∀ B : ℕ, ∃ p : ℕ, B < p ∧
      (∀ c ∈ L, c.1 ∣ (p + c.2)) ∧
      (∀ i < k, (p + i * k.factorial).Prime)) →
    ∀ B : ℕ, ∃ p : ℕ, B < p ∧
      (∀ c ∈ L, c.1 ∣ (p + c.2)) ∧
      q ∣ (p + j) ∧ (∀ i < k, (p + i * k.factorial).Prime)

def H2 : Prop :=
  ∀ (k : ℕ), 300 < k → ∀ (L : List (ℕ × ℕ)) (q j : ℕ),
    11 ≤ k → q.Prime → j < q →
    (∀ c ∈ L, c.1.Prime ∧ c.1 < q) →
    (∀ i < k, ¬ q ∣ (q - j + i * k.factorial)) →
    (∀ B : ℕ, ∃ p : ℕ, B < p ∧
      (∀ c ∈ L, c.1 ∣ (p + c.2)) ∧
      (∀ i < k, (p + i * k.factorial).Prime)) →
    ∀ B : ℕ, ∃ p : ℕ, B < p ∧
      (∀ c ∈ L, c.1 ∣ (p + c.2)) ∧
      q ∣ (p + j) ∧ (∀ i < k, (p + i * k.factorial).Prime)

theorem main : H1 → H2 → OMA.R_Erdos141_erdos_141_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 k
  by_cases h : k ≤ 300
  · exact h1 k h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos141_erdos_141_R1_H2_R1_H1_R1_H2_R1
