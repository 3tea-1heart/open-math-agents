import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2_H1_R1_H2_R2

/-!
Split H1 at D = 925.
-/

namespace OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2_H1_R1_H2_R2_H1_R1

open Finset ArithmeticFunction

def H1 : Prop :=
  ∀ D : ℕ, 625 ≤ D → D ≤ 925 → Odd D → ¬3 ∣ D →
    (∀ r : ℕ, r.Prime → r ∣ D → r^4 ∣ D) →
    ∀ Y : ℕ, Y ∣ sigma 1 D →
    Odd Y → D.Coprime Y →
    (∀ r : ℕ, r.Prime → r ∣ Y → r % 3 = 2 ∧ r^2 ∣ Y ∧ ¬r^3 ∣ Y) →
    D*Y ≤ 2*D^2 → sigma 1 D * sigma 1 Y ≠ 2*D*Y

def H2 : Prop :=
  ∀ D : ℕ, 925 < D → Odd D → ¬3 ∣ D →
    (∀ r : ℕ, r.Prime → r ∣ D → r^4 ∣ D) →
    ∀ Y : ℕ, Y ∣ sigma 1 D →
    Odd Y → D.Coprime Y →
    (∀ r : ℕ, r.Prime → r ∣ Y → r % 3 = 2 ∧ r^2 ∣ Y ∧ ¬r^3 ∣ Y) →
    D*Y ≤ 2*D^2 → sigma 1 D * sigma 1 Y ≠ 2*D*Y

theorem main : H1 → H2 → OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2_H1_R1_H2_R2.H1 := by
  intro h1 h2 D hn
  by_cases h : D ≤ 925
  · exact h1 D hn h
  · exact h2 D (Nat.lt_of_not_ge h)

end OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2_H1_R1_H2_R2_H1_R1
