import OMAReductions.R_oeis_a354717_R1_H2_R3

/-!
Split H1 at a 0 = 300.
-/

namespace OMA.R_oeis_a354717_R1_H2_R3_H1_R1

open OMA.S_oeis_a354717 Finset

def H1 : Prop :=
  ∀ a : ℕ → ℕ, a 0 ≤ 300 → LexLeast a → ∀ b : ℕ, 1 < b →
    (∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ j, 4*k < j ∧ j < 4*k+4 ∧ ¬ (a j).Coprime b) →
    ∀ m : ℕ, 0 < m → ∀ A D K : ℕ, ∃ R L : ℕ, ∀ N ≥ L,
      (m = 1 ∨ ∃ F : Finset ℕ, N ≤ A * F.card ∧
        ∀ i ∈ F, i < N ∧ i%4 = 0 ∧ (a i).Coprime m) →
      ∃ W : ℕ → Finset ℕ, D*N < ∑ r ∈ range R, (W r).card ∧
        ∀ r < R, ∀ i ∈ W r, K ≤ i ∧ i < N ∧ m ∣ a i ∧
          ∀ d : ℕ, 1 < d → d ≤ K + 2^r → d ∣ a i → ¬ d.Coprime m

def H2 : Prop :=
  ∀ a : ℕ → ℕ, 300 < a 0 → LexLeast a → ∀ b : ℕ, 1 < b →
    (∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ j, 4*k < j ∧ j < 4*k+4 ∧ ¬ (a j).Coprime b) →
    ∀ m : ℕ, 0 < m → ∀ A D K : ℕ, ∃ R L : ℕ, ∀ N ≥ L,
      (m = 1 ∨ ∃ F : Finset ℕ, N ≤ A * F.card ∧
        ∀ i ∈ F, i < N ∧ i%4 = 0 ∧ (a i).Coprime m) →
      ∃ W : ℕ → Finset ℕ, D*N < ∑ r ∈ range R, (W r).card ∧
        ∀ r < R, ∀ i ∈ W r, K ≤ i ∧ i < N ∧ m ∣ a i ∧
          ∀ d : ℕ, 1 < d → d ≤ K + 2^r → d ∣ a i → ¬ d.Coprime m

theorem main : H1 → H2 → OMA.R_oeis_a354717_R1_H2_R3.H1 := by
  intro h1 h2 a
  by_cases h : a 0 ≤ 300
  · exact h1 a h
  · exact h2 a (Nat.lt_of_not_ge h)

end OMA.R_oeis_a354717_R1_H2_R3_H1_R1
