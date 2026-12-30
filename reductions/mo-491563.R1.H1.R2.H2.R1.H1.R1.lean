import OMAReductions.R_mo_491563_R1_H1_R2_H2_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_mo_491563_R1_H1_R2_H2_R1_H1_R1

open OMA.S_mo_491563 Polynomial Finset
open scoped BigOperators

def H1 : Prop :=
  ∀ n b e : ℕ, n ≤ 150 → 2187 < n → 3 ≤ b → ¬ 2 ∣ b → ¬ 5 ∣ b →
    3 ≤ e → e.Prime → e < n →
    (∀ p k a r : ℕ, p.Prime → p ≤ n → 0 < k → 0 < a → r < p^k → n = a*p^k+r →
      p ∣ a * centralTrinomial a → p ∣ a * centralTrinomial (a-1) →
      p ∣ centralTrinomial a * centralTrinomial r → p^2 ∣ centralTrinomial a * centralTrinomial r) →
    centralTrinomial n ≠ b^e

def H2 : Prop :=
  ∀ n b e : ℕ, 150 < n → n ≤ 300 → 2187 < n → 3 ≤ b → ¬ 2 ∣ b → ¬ 5 ∣ b →
    3 ≤ e → e.Prime → e < n →
    (∀ p k a r : ℕ, p.Prime → p ≤ n → 0 < k → 0 < a → r < p^k → n = a*p^k+r →
      p ∣ a * centralTrinomial a → p ∣ a * centralTrinomial (a-1) →
      p ∣ centralTrinomial a * centralTrinomial r → p^2 ∣ centralTrinomial a * centralTrinomial r) →
    centralTrinomial n ≠ b^e

theorem main : H1 → H2 → OMA.R_mo_491563_R1_H1_R2_H2_R1.H1 := by
  intro h1 h2 n b e hhi
  by_cases h : n ≤ 150
  · exact h1 n b e h
  · exact h2 n b e (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_491563_R1_H1_R2_H2_R1_H1_R1
