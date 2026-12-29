import OMAReductions.R_OeisA135508_conjecture_R1_H2_R2_H1_R1

/-!
Split H2 at p = 300.
-/

namespace OMA.R_OeisA135508_conjecture_R1_H2_R2_H1_R1_H2_R1

open OeisA135508 (a x)
open OMA.R_OeisA135508_conjecture_R1 (prime_mod_three_two x_dvd_succ)
open OMA.R_OeisA135508_conjecture_R1_H2_R2 (dvd_x_of_value value_of_noncoprime)

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime → 5 ≤ p → p % 3 = 1 → ¬ (p - 2).Prime →
    (∃ u v : ℕ, u.Prime ∧ v.Prime ∧ p - 2 = u * v) →
    (¬ ∃ d : ℕ, 2 ≤ d ∧ d < p - 2 ∧ (∀ q : ℕ, q.Prime → q ∣ d → q ∣ p - 2) ∧
      1 < Nat.gcd (d + 2) (p - 2)) →
    (¬ ∃ q : ℕ, 47 ≤ q ∧ q < p - 2 ∧ q ∣ p - 2 ∧ q ∣ x (11 * q - 2)) →
    ¬ Nat.Coprime (x (p - 3)) (p - 2)

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime → 5 ≤ p → p % 3 = 1 → ¬ (p - 2).Prime →
    (∃ u v : ℕ, u.Prime ∧ v.Prime ∧ p - 2 = u * v) →
    (¬ ∃ d : ℕ, 2 ≤ d ∧ d < p - 2 ∧ (∀ q : ℕ, q.Prime → q ∣ d → q ∣ p - 2) ∧
      1 < Nat.gcd (d + 2) (p - 2)) →
    (¬ ∃ q : ℕ, 47 ≤ q ∧ q < p - 2 ∧ q ∣ p - 2 ∧ q ∣ x (11 * q - 2)) →
    ¬ Nat.Coprime (x (p - 3)) (p - 2)

theorem main : H1 → H2 → OMA.R_OeisA135508_conjecture_R1_H2_R2_H1_R1.H2 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_OeisA135508_conjecture_R1_H2_R2_H1_R1_H2_R1
