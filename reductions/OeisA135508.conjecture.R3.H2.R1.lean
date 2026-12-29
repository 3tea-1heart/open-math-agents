import OMAReductions.R_OeisA135508_conjecture_R3

/-!
Split H2 at m = 305.
-/

namespace OMA.R_OeisA135508_conjecture_R3_H2_R1

open OeisA135508

def H1 : Prop :=
  ∀ m : ℕ, 5 ≤ m → m ≤ 305 → ¬ m.Prime → (m + 2).Prime →
    m.primeFactorsList.length ≤ 2 → m < m.minFac^4 →
    ∃ q s : ℕ, q.Prime ∧ q ∣ m ∧ s.Prime ∧ s < m ∧ ¬ (s - 2).Prime ∧ q ∣ s + 2

def H2 : Prop :=
  ∀ m : ℕ, 305 < m → ¬ m.Prime → (m + 2).Prime →
    m.primeFactorsList.length ≤ 2 → m < m.minFac^4 →
    ∃ q s : ℕ, q.Prime ∧ q ∣ m ∧ s.Prime ∧ s < m ∧ ¬ (s - 2).Prime ∧ q ∣ s + 2

theorem main : H1 → H2 → OMA.R_OeisA135508_conjecture_R3.H2 := by
  intro h1 h2 m hn
  by_cases h : m ≤ 305
  · exact h1 m hn h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_OeisA135508_conjecture_R3_H2_R1
