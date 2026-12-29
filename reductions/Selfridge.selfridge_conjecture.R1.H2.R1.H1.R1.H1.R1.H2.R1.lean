import OMAReductions.R_Selfridge_selfridge_conjecture_R1_H2_R1_H1_R1_H1_R1

/-!
Refine H2 at k = 600.
-/

namespace OMA.R_Selfridge_selfridge_conjecture_R1_H2_R1_H1_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ k p : ℕ, 300 < k → k ≤ 600 → 1024 < k → Squarefree k → p.Prime → p.Coprime k →
    10000 < p * k → Odd (p * k) → (p * k ≡ 2 [MOD 5] ∨ p * k ≡ 3 [MOD 5]) →
    2 ^ (k - 1) ≡ 1 [MOD p] →
    p ∣ (p - 1).fib.gcd (k + 1).fib →
    2 ^ (p * k - 1) ≡ 1 [MOD k] → ¬ k ∣ (p * k + 1).fib

def H2 : Prop :=
  ∀ k p : ℕ, 600 < k → 1024 < k → Squarefree k → p.Prime → p.Coprime k →
    10000 < p * k → Odd (p * k) → (p * k ≡ 2 [MOD 5] ∨ p * k ≡ 3 [MOD 5]) →
    2 ^ (k - 1) ≡ 1 [MOD p] →
    p ∣ (p - 1).fib.gcd (k + 1).fib →
    2 ^ (p * k - 1) ≡ 1 [MOD k] → ¬ k ∣ (p * k + 1).fib

theorem main : H1 → H2 → OMA.R_Selfridge_selfridge_conjecture_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 k p hlo
  by_cases h : k ≤ 600
  · exact h1 k p hlo h
  · exact h2 k p (Nat.lt_of_not_ge h)

end OMA.R_Selfridge_selfridge_conjecture_R1_H2_R1_H1_R1_H1_R1_H2_R1
