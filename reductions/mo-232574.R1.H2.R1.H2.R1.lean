import OMAReductions.R_mo_232574_R1_H2_R1

/-!
Split H2 at f.natDegree = 10.
-/

namespace OMA.R_mo_232574_R1_H2_R1_H2_R1

open Zsqrtd
open Polynomial Finset

def H1 : Prop :=
  ∀ f : Polynomial ℤ, f.natDegree ≤ 10 → 5 ≤ f.natDegree → Odd f.natDegree →
    (¬ ∃ r s : ℚ, ∀ x : ℚ, Polynomial.aeval (r - x) f + Polynomial.aeval x f = s) →
    (∀ g h : Polynomial ℤ, 1 < g.natDegree → 1 < h.natDegree → f ≠ g.comp h) →
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
      (∀ x y : ℂ, Polynomial.aeval x f + Polynomial.aeval y f = (n : ℂ) →
        Polynomial.aeval x f.derivative ≠ 0 ∨ Polynomial.aeval y f.derivative ≠ 0) →
      (({p : ℤ × ℤ | f.eval p.1 + f.eval p.2 = (n : ℤ)}).ncard : ℝ) ≤ C * (n : ℝ) ^ ε

def H2 : Prop :=
  ∀ f : Polynomial ℤ, 10 < f.natDegree → 5 ≤ f.natDegree → Odd f.natDegree →
    (¬ ∃ r s : ℚ, ∀ x : ℚ, Polynomial.aeval (r - x) f + Polynomial.aeval x f = s) →
    (∀ g h : Polynomial ℤ, 1 < g.natDegree → 1 < h.natDegree → f ≠ g.comp h) →
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
      (∀ x y : ℂ, Polynomial.aeval x f + Polynomial.aeval y f = (n : ℂ) →
        Polynomial.aeval x f.derivative ≠ 0 ∨ Polynomial.aeval y f.derivative ≠ 0) →
      (({p : ℤ × ℤ | f.eval p.1 + f.eval p.2 = (n : ℤ)}).ncard : ℝ) ≤ C * (n : ℝ) ^ ε

theorem main : H1 → H2 → OMA.R_mo_232574_R1_H2_R1.H2 := by
  intro h1 h2 f
  by_cases h : f.natDegree ≤ 10
  · exact h1 f h
  · exact h2 f (Nat.lt_of_not_ge h)

end OMA.R_mo_232574_R1_H2_R1_H2_R1
