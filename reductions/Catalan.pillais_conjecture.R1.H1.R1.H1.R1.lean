import OMAReductions.R_Catalan_pillais_conjecture_R1_H1_R1

/-!
Split H1 at A = 300.
-/

namespace OMA.R_Catalan_pillais_conjecture_R1_H1_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ (A B : ℕ), A ≤ 300 → ∀ (C : ℤ), 0 < A → 0 < B → A.Coprime B → C ≠ 0 →
    ∃ P : ℕ, ∀ u v p : ℕ, 1 < u → 1 < v → p.Prime → 3 ≤ p →
      (u.gcd v) ^ 2 ∣ C.natAbs →
      (A : ℤ) * (u : ℤ) ^ 2 + C = (B : ℤ) * (v : ℤ) ^ p →
      p ≤ P

def H2 : Prop :=
  ∀ (A B : ℕ), 300 < A → ∀ (C : ℤ), 0 < A → 0 < B → A.Coprime B → C ≠ 0 →
    ∃ P : ℕ, ∀ u v p : ℕ, 1 < u → 1 < v → p.Prime → 3 ≤ p →
      (u.gcd v) ^ 2 ∣ C.natAbs →
      (A : ℤ) * (u : ℤ) ^ 2 + C = (B : ℤ) * (v : ℤ) ^ p →
      p ≤ P

theorem main : H1 → H2 → OMA.R_Catalan_pillais_conjecture_R1_H1_R1.H1 := by
  intro h1 h2 A B
  by_cases h : A ≤ 300
  · exact h1 A B h
  · exact h2 A B (Nat.lt_of_not_ge h)

end OMA.R_Catalan_pillais_conjecture_R1_H1_R1_H1_R1
