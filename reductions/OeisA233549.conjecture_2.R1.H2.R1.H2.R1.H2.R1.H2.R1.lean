import OMAReductions.R_OeisA233549_conjecture_2_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 600.
-/

namespace OMA.R_OeisA233549_conjecture_2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n p r q s : ℕ, 300 < n → n ≤ 600 → 10000 < n → p < n → p.Prime → n < r → 4 * r ≤ n ^ 2 →
    (n % 2 = 1 → 8 * r ≤ n ^ 2) → r.Prime → r % 4 = 1 → q.Prime → q % 4 = 1 → s.Prime → s % 4 = 1 →
    r ≤ q → q ≤ s → r * q * s % 16 = 1 → (p.totient * (n - p).totient) ^ 2 + 1 = r * q * s →
    ∃ a < n, a.Prime ∧ ∀ d ≤ r, d.Prime → d ≤ a.totient * (n - a).totient →
      ¬ d ∣ (a.totient * (n - a).totient) ^ 2 + 1

def H2 : Prop :=
  ∀ n p r q s : ℕ, 600 < n → 10000 < n → p < n → p.Prime → n < r → 4 * r ≤ n ^ 2 →
    (n % 2 = 1 → 8 * r ≤ n ^ 2) → r.Prime → r % 4 = 1 → q.Prime → q % 4 = 1 → s.Prime → s % 4 = 1 →
    r ≤ q → q ≤ s → r * q * s % 16 = 1 → (p.totient * (n - p).totient) ^ 2 + 1 = r * q * s →
    ∃ a < n, a.Prime ∧ ∀ d ≤ r, d.Prime → d ≤ a.totient * (n - a).totient →
      ¬ d ∣ (a.totient * (n - a).totient) ^ 2 + 1

theorem main : H1 → H2 → OMA.R_OeisA233549_conjecture_2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n p r q s hlo
  by_cases h : n ≤ 600
  · exact h1 n p r q s hlo h
  · exact h2 n p r q s (Nat.lt_of_not_ge h)

end OMA.R_OeisA233549_conjecture_2_R1_H2_R1_H2_R1_H2_R1_H2_R1
