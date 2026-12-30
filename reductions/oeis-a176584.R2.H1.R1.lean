import OMAReductions.R_oeis_a176584_R2

/-!
Split H1 by f.natDegree ≤ 3 vs 3 < f.natDegree.
-/

namespace OMA.R_oeis_a176584_R2_H1_R1

open Polynomial
open scoped Classical in

def H1 : Prop :=
  ∀ (f : ℤ[X]), f.natDegree ≤ 3 → Irreducible f → f.natDegree = 6 →
    (∀ p : ℕ, p.Prime → ∃ x : ℕ, x%5=2 ∧ ¬ p ∣ (f.eval (x : ℤ)).natAbs) →
    ∀ B : ℕ, ∃ x : ℕ, B < x ∧ x%5=2 ∧
      ∀ p : ℕ, p.Prime → p ∣ (f.eval (x : ℤ)).natAbs → 7*x^2 < p

def H2 : Prop :=
  ∀ (f : ℤ[X]), 3 < f.natDegree → Irreducible f → f.natDegree = 6 →
    (∀ p : ℕ, p.Prime → ∃ x : ℕ, x%5=2 ∧ ¬ p ∣ (f.eval (x : ℤ)).natAbs) →
    ∀ B : ℕ, ∃ x : ℕ, B < x ∧ x%5=2 ∧
      ∀ p : ℕ, p.Prime → p ∣ (f.eval (x : ℤ)).natAbs → 7*x^2 < p

theorem main : H1 → H2 → OMA.R_oeis_a176584_R2.H1 := by
  intro h1 h2 f
  by_cases h : f.natDegree ≤ 3
  · exact h1 f h
  · exact h2 f (Nat.lt_of_not_ge h)

end OMA.R_oeis_a176584_R2_H1_R1
