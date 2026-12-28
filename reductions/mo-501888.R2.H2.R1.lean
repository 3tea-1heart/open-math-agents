import OMAReductions.R_mo_501888_R2

/-!
Split H2 at N = 300.
-/

namespace OMA.R_mo_501888_R2_H2_R1

def H1 : Prop :=
  ∀ (N n : ℕ), N ≤ 300 → ∀ (a : ℕ → ℕ), 0 < N → 0 < n →
    (∀ i ∈ Finset.Icc 1 N, a i = 0 ∨ a i = 4) →
    (n % 5 = 1 ∨ n % 5 = 4) → (n % 2 = 1 ∨ N % 4 = 0) →
    5 ^ N - 1 = n ^ 2 * ∑ i ∈ Finset.Icc 1 N, a i * 5 ^ (N - i) → n = 1

def H2 : Prop :=
  ∀ (N n : ℕ), 300 < N → ∀ (a : ℕ → ℕ), 0 < N → 0 < n →
    (∀ i ∈ Finset.Icc 1 N, a i = 0 ∨ a i = 4) →
    (n % 5 = 1 ∨ n % 5 = 4) → (n % 2 = 1 ∨ N % 4 = 0) →
    5 ^ N - 1 = n ^ 2 * ∑ i ∈ Finset.Icc 1 N, a i * 5 ^ (N - i) → n = 1

theorem main : H1 → H2 → OMA.R_mo_501888_R2.H2 := by
  intro h1 h2 N n
  by_cases h : N ≤ 300
  · exact h1 N n h
  · exact h2 N n (Nat.lt_of_not_ge h)

end OMA.R_mo_501888_R2_H2_R1
