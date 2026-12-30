import OMAReductions.R_oeis_a158361_R1_H1_R1

/-!
Split H1 by fs.card ≤ 2 vs 2 < fs.card.
-/

namespace OMA.R_oeis_a158361_R1_H1_R1_H1_R1

open scoped BigOperators Polynomial
open Polynomial
open scoped Polynomial
open Polynomial
open Polynomial
open Polynomial SchinzelWheel
open Polynomial SchinzelWheel
open OMA.R_oeis_a158361_R1 (quartic_degree quartic_irreducible quartic_leadingCoeff)

def H1 : Prop :=
  ∀ (fs : Finset ℤ[X]), fs.card ≤ 2 → 2 ≤ fs.card →
    (∀ f ∈ fs, f.natDegree = 1 ∧ Irreducible f ∧ 0 < f.leadingCoeff) →
    (∀ q : ℕ, q.Prime → q ≤ ∑ f ∈ fs, f.natDegree →
      ∀ f ∈ fs, ¬ (q : ℤ) ∣ f.eval 0) →
    ∃ n : ℕ, ∀ f ∈ fs, (f.eval (n : ℤ)).natAbs.Prime

def H2 : Prop :=
  ∀ (fs : Finset ℤ[X]), 2 < fs.card → 2 ≤ fs.card →
    (∀ f ∈ fs, f.natDegree = 1 ∧ Irreducible f ∧ 0 < f.leadingCoeff) →
    (∀ q : ℕ, q.Prime → q ≤ ∑ f ∈ fs, f.natDegree →
      ∀ f ∈ fs, ¬ (q : ℤ) ∣ f.eval 0) →
    ∃ n : ℕ, ∀ f ∈ fs, (f.eval (n : ℤ)).natAbs.Prime

theorem main : H1 → H2 → OMA.R_oeis_a158361_R1_H1_R1.H1 := by
  intro h1 h2 fs
  by_cases h : fs.card ≤ 2
  · exact h1 fs h
  · exact h2 fs (Nat.lt_of_not_ge h)

end OMA.R_oeis_a158361_R1_H1_R1_H1_R1
