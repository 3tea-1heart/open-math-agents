import OMAReductions.R_oeis_a171749_R1

/-!
Split H1 by f.natDegree ≤ 3 vs 3 < f.natDegree.
-/

namespace OMA.R_oeis_a171749_R1_H1_R1

open Polynomial

def H1 : Prop :=
  ∀ (f : ℤ[X]), f.natDegree ≤ 3 → 1 ≤ f.degree → Irreducible f → 0 < f.leadingCoeff →
    (∀ p : ℕ, p.Prime → ∃ n : ℕ, ¬(p : ℤ) ∣ f.eval (n : ℤ)) →
    Infinite {n : ℕ | (f.eval (n : ℤ)).natAbs.Prime}

def H2 : Prop :=
  ∀ (f : ℤ[X]), 3 < f.natDegree → 1 ≤ f.degree → Irreducible f → 0 < f.leadingCoeff →
    (∀ p : ℕ, p.Prime → ∃ n : ℕ, ¬(p : ℤ) ∣ f.eval (n : ℤ)) →
    Infinite {n : ℕ | (f.eval (n : ℤ)).natAbs.Prime}

theorem main : H1 → H2 → OMA.R_oeis_a171749_R1.H1 := by
  intro h1 h2 f
  by_cases h : f.natDegree ≤ 3
  · exact h1 f h
  · exact h2 f (Nat.lt_of_not_ge h)

end OMA.R_oeis_a171749_R1_H1_R1
