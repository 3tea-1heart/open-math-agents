import OMAReductions.R_wp_for_which_number_fields_does_hilbert_s_tenth_problem_hold_R1_H2_R1_H2_R1

/-!
Split H1 at Module.finrank ℚ K = 2.
-/

namespace OMA.R_wp_for_which_number_fields_does_hilbert_s_tenth_problem_hold_R1_H2_R1_H2_R1_H1_R1

open OMA.S_wp_for_which_number_fields_does_hilbert_s_tenth_problem_hold
open scoped BigOperators NumberField

def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (degree : ℕ), Module.finrank ℚ K ≤ 2 → 3 ≤ degree → degree ≤ 4 →
    ∀ (basis : Module.Basis (Fin degree) ℤ (𝓞 K)),
      ∃ φ : PolynomialInput 1 → PolynomialInput degree,
        Computable φ ∧
        ∀ input : PolynomialInput 1,
          ((∀ monomial ∈ input.2, monomial.1.length = input.1) ∧
            ∃ x : Fin input.1 → ℤ,
              (input.2.map (fun monomial =>
                monomial.2 0 * ∏ i : Fin input.1, x i ^ monomial.1.getD i.val 0)).sum = 0) ↔
          HasIntegralSolution basis (φ input)

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (degree : ℕ), 2 < Module.finrank ℚ K → 3 ≤ degree → degree ≤ 4 →
    ∀ (basis : Module.Basis (Fin degree) ℤ (𝓞 K)),
      ∃ φ : PolynomialInput 1 → PolynomialInput degree,
        Computable φ ∧
        ∀ input : PolynomialInput 1,
          ((∀ monomial ∈ input.2, monomial.1.length = input.1) ∧
            ∃ x : Fin input.1 → ℤ,
              (input.2.map (fun monomial =>
                monomial.2 0 * ∏ i : Fin input.1, x i ^ monomial.1.getD i.val 0)).sum = 0) ↔
          HasIntegralSolution basis (φ input)

theorem main : H1 → H2 → OMA.R_wp_for_which_number_fields_does_hilbert_s_tenth_problem_hold_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 K _ _ degree
  by_cases h : Module.finrank ℚ K ≤ 2
  · exact h1 K degree h
  · exact h2 K degree (Nat.lt_of_not_ge h)

end OMA.R_wp_for_which_number_fields_does_hilbert_s_tenth_problem_hold_R1_H2_R1_H2_R1_H1_R1
