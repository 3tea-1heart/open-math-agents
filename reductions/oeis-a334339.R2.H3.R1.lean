import OMAReductions.R_oeis_a334339_R2

/-!
Split H3 at f 0 = 300.
-/

namespace OMA.R_oeis_a334339_R2_H3_R1

open ArithmeticFunction

def H1 : Prop :=
  ∀ f : ℕ → ℕ, f 0 ≤ 300 → (∀ i, 0 < f i) → ∃ i j A : ℕ, i < j ∧
    ∀ R a : ℕ, (a = f i ∨ a = f j) →
      ∃ p q r t : ℕ, R < p ∧ p < q ∧ q < r ∧ p.Prime ∧ q.Prime ∧ r.Prime ∧
        (p+1)*(q+1)*(r+1) = a*A*t^3

def H2 : Prop :=
  ∀ f : ℕ → ℕ, 300 < f 0 → (∀ i, 0 < f i) → ∃ i j A : ℕ, i < j ∧
    ∀ R a : ℕ, (a = f i ∨ a = f j) →
      ∃ p q r t : ℕ, R < p ∧ p < q ∧ q < r ∧ p.Prime ∧ q.Prime ∧ r.Prime ∧
        (p+1)*(q+1)*(r+1) = a*A*t^3

theorem main : H1 → H2 → OMA.R_oeis_a334339_R2.H3 := by
  intro h1 h2 f
  by_cases h : f 0 ≤ 300
  · exact h1 f h
  · exact h2 f (Nat.lt_of_not_ge h)

end OMA.R_oeis_a334339_R2_H3_R1
