import OMAReductions.R_Erdos839_erdos_839_parts_ii_R1

/-!
Split H2 at S 0 = 300.
-/

namespace OMA.R_Erdos839_erdos_839_parts_ii_R1_H2_R1

def H1 : Prop :=
  ∀ S : ℕ → ℕ, S 0 ≤ 300 → S 0 = 0 → (∀ n, S n < S (n + 1)) →
    (∀ n, S (n + 1) - S n < S (n + 2) - S (n + 1)) →
    (∀ i j k : ℕ, j < k → k ≤ i → S (i + 1) + S j ≠ S i + S k) →
    ∀ m : ℕ, 1 ≤ m → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (m : ℚ) * (∑ i ∈ (Finset.range (N + 1)).filter (fun i => S (i + 1) - S i ≤ N),
        (1 : ℚ) / ((S (i + 1) - S i : ℕ) : ℚ)) ≤ (Nat.log 2 N : ℚ)

def H2 : Prop :=
  ∀ S : ℕ → ℕ, 300 < S 0 → S 0 = 0 → (∀ n, S n < S (n + 1)) →
    (∀ n, S (n + 1) - S n < S (n + 2) - S (n + 1)) →
    (∀ i j k : ℕ, j < k → k ≤ i → S (i + 1) + S j ≠ S i + S k) →
    ∀ m : ℕ, 1 ≤ m → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (m : ℚ) * (∑ i ∈ (Finset.range (N + 1)).filter (fun i => S (i + 1) - S i ≤ N),
        (1 : ℚ) / ((S (i + 1) - S i : ℕ) : ℚ)) ≤ (Nat.log 2 N : ℚ)

theorem main : H1 → H2 → OMA.R_Erdos839_erdos_839_parts_ii_R1.H2 := by
  intro h1 h2 S
  by_cases h : S 0 ≤ 300
  · exact h1 S h
  · exact h2 S (Nat.lt_of_not_ge h)

end OMA.R_Erdos839_erdos_839_parts_ii_R1_H2_R1
