import OMAReductions.R_mo_306499_R1_H4_R1_H4_R1

/-!
Split H4 at f 0 = 300.
-/

namespace OMA.R_mo_306499_R1_H4_R1_H4_R1_H4_R1

def H1 : Prop :=
  ∀ f : ℕ → ℕ, f 0 ≤ 300 → (∀ a g : ℕ, (∀ b k : ℕ, b ^ k = a → k = 1) →
      f (a ^ g) = ∏ x ∈ g.divisors ∪ g.properDivisors.image (fun e => a ^ e), x) →
    ∀ n : ℕ, 1 < n →
      (∀ K g : ℕ, ∃ k : ℕ, K ≤ k ∧
        ∀ a : ℕ, (∀ b j : ℕ, b ^ j = a → j = 1) → f^[k] n ≠ a ^ g) →
      (∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧
        ∀ a g : ℕ, (∀ b j : ℕ, b ^ j = a → j = 1) → f^[k] n = a ^ g →
          18 ≤ g ∧ (g % 2 = 1 ∧ 3 * g < 5 * ∑ e ∈ g.properDivisors, e ∨
            g % 2 = 0 ∧ 9 * g < 10 * ∑ e ∈ g.properDivisors, e)) →
      (∀ (K r : ℕ) (g : ℕ → ℕ), 0 < r → (∀ k : ℕ, g (k + r) = g k) →
        (∀ k : ℕ, K ≤ k → ∃ a : ℕ, (∀ b j : ℕ, b ^ j = a → j = 1) ∧ f^[k] n = a ^ g k) →
        (∏ i ∈ Finset.range r, g i) ∣ ∏ i ∈ Finset.range r, ∑ e ∈ (g i).properDivisors, e) →
      (∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧
        ∀ a g : ℕ, (∀ b j : ℕ, b ^ j = a → j = 1) → f^[k] n = a ^ g →
          ∀ q : ℕ, q.Prime → q ∣ g → q ∣ a) →
      (∀ K B : ℕ, ∃ k : ℕ, K ≤ k ∧
        ∀ a g : ℕ, (∀ b j : ℕ, b ^ j = a → j = 1) → f^[k] n = a ^ g →
          ∃ p : ℕ, B < a.factorization p) →
      (∀ k a h a' h' : ℕ, (∀ b j : ℕ, b ^ j = a → j = 1) → (∀ b j : ℕ, b ^ j = a' → j = 1) →
        f^[k] n = a ^ (a ^ h) → f^[k + 1] n ≠ a' ^ (a' ^ h')) →
      (∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧
        ∀ a g : ℕ, (∀ b j : ℕ, b ^ j = a → j = 1) → f^[k] n = a ^ g →
          (∀ j : ℕ, g ≠ 2 ^ j) ∧ g ≠ 12 ∧
            (g % 2 = 1 → 3 * g < 5 * ∑ e ∈ g.properDivisors, e) ∧
            (g % 2 = 0 → 9 * g < 10 * ∑ e ∈ g.properDivisors, e)) →
      ∃ k p : ℕ, 0 < p ∧ f^[k + p] n = f^[k] n

def H2 : Prop :=
  ∀ f : ℕ → ℕ, 300 < f 0 → (∀ a g : ℕ, (∀ b k : ℕ, b ^ k = a → k = 1) →
      f (a ^ g) = ∏ x ∈ g.divisors ∪ g.properDivisors.image (fun e => a ^ e), x) →
    ∀ n : ℕ, 1 < n →
      (∀ K g : ℕ, ∃ k : ℕ, K ≤ k ∧
        ∀ a : ℕ, (∀ b j : ℕ, b ^ j = a → j = 1) → f^[k] n ≠ a ^ g) →
      (∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧
        ∀ a g : ℕ, (∀ b j : ℕ, b ^ j = a → j = 1) → f^[k] n = a ^ g →
          18 ≤ g ∧ (g % 2 = 1 ∧ 3 * g < 5 * ∑ e ∈ g.properDivisors, e ∨
            g % 2 = 0 ∧ 9 * g < 10 * ∑ e ∈ g.properDivisors, e)) →
      (∀ (K r : ℕ) (g : ℕ → ℕ), 0 < r → (∀ k : ℕ, g (k + r) = g k) →
        (∀ k : ℕ, K ≤ k → ∃ a : ℕ, (∀ b j : ℕ, b ^ j = a → j = 1) ∧ f^[k] n = a ^ g k) →
        (∏ i ∈ Finset.range r, g i) ∣ ∏ i ∈ Finset.range r, ∑ e ∈ (g i).properDivisors, e) →
      (∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧
        ∀ a g : ℕ, (∀ b j : ℕ, b ^ j = a → j = 1) → f^[k] n = a ^ g →
          ∀ q : ℕ, q.Prime → q ∣ g → q ∣ a) →
      (∀ K B : ℕ, ∃ k : ℕ, K ≤ k ∧
        ∀ a g : ℕ, (∀ b j : ℕ, b ^ j = a → j = 1) → f^[k] n = a ^ g →
          ∃ p : ℕ, B < a.factorization p) →
      (∀ k a h a' h' : ℕ, (∀ b j : ℕ, b ^ j = a → j = 1) → (∀ b j : ℕ, b ^ j = a' → j = 1) →
        f^[k] n = a ^ (a ^ h) → f^[k + 1] n ≠ a' ^ (a' ^ h')) →
      (∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧
        ∀ a g : ℕ, (∀ b j : ℕ, b ^ j = a → j = 1) → f^[k] n = a ^ g →
          (∀ j : ℕ, g ≠ 2 ^ j) ∧ g ≠ 12 ∧
            (g % 2 = 1 → 3 * g < 5 * ∑ e ∈ g.properDivisors, e) ∧
            (g % 2 = 0 → 9 * g < 10 * ∑ e ∈ g.properDivisors, e)) →
      ∃ k p : ℕ, 0 < p ∧ f^[k + p] n = f^[k] n

theorem main : H1 → H2 → OMA.R_mo_306499_R1_H4_R1_H4_R1.H4 := by
  intro h1 h2 f
  by_cases h : f 0 ≤ 300
  · exact h1 f h
  · exact h2 f (Nat.lt_of_not_ge h)

end OMA.R_mo_306499_R1_H4_R1_H4_R1_H4_R1
