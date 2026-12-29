import OMAReductions.R_oeis_a158361_R1_H1_R1_H2_R1

/-!
Split H2 by fs.card ≤ 2 vs 2 < fs.card.
-/

namespace OMA.R_oeis_a158361_R1_H1_R1_H2_R1_H2_R1

open scoped BigOperators Polynomial
open Filter Polynomial

def H1 : Prop :=
  ∀ (fs : Finset ℤ[X]), fs.card ≤ 2 → 2 ≤ fs.card →
    (∃ f ∈ fs, 2 ≤ f.natDegree) →
    (∀ f ∈ fs, 1 ≤ f.degree ∧ Irreducible f ∧ 0 < f.leadingCoeff) →
    (∀ q : ℕ, q.Prime → ∃ n : ℕ, ∀ f ∈ fs, ¬ (q : ℤ) ∣ f.eval (n : ℤ)) →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in Filter.atTop,
      c * (N : ℝ) / (Real.log (N : ℝ)) ^ fs.card ≤
        (((Finset.Icc 1 N).filter fun n : ℕ =>
          ∀ f ∈ fs, (f.eval (n : ℤ)).natAbs.Prime).card : ℝ)

def H2 : Prop :=
  ∀ (fs : Finset ℤ[X]), 2 < fs.card → 2 ≤ fs.card →
    (∃ f ∈ fs, 2 ≤ f.natDegree) →
    (∀ f ∈ fs, 1 ≤ f.degree ∧ Irreducible f ∧ 0 < f.leadingCoeff) →
    (∀ q : ℕ, q.Prime → ∃ n : ℕ, ∀ f ∈ fs, ¬ (q : ℤ) ∣ f.eval (n : ℤ)) →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in Filter.atTop,
      c * (N : ℝ) / (Real.log (N : ℝ)) ^ fs.card ≤
        (((Finset.Icc 1 N).filter fun n : ℕ =>
          ∀ f ∈ fs, (f.eval (n : ℤ)).natAbs.Prime).card : ℝ)

theorem main : H1 → H2 → OMA.R_oeis_a158361_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 fs
  by_cases h : fs.card ≤ 2
  · exact h1 fs h
  · exact h2 fs (Nat.lt_of_not_ge h)

end OMA.R_oeis_a158361_R1_H1_R1_H2_R1_H2_R1
