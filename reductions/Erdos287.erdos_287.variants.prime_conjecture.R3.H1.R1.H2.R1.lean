import OMAReductions.R_Erdos287_erdos_287_variants_prime_conjecture_R3_H1_R1

/-!
Split H2 at θ = 0.
-/

namespace OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R3_H1_R1_H2_R1

open Filter Finset
open scoped BigOperators Classical

def H1 : Prop :=
  ∀ θ : ℝ, θ ≤ 0 → θ < 1/2 → ∀ A : ℝ, 0 < A → ∃ C > (0:ℝ), ∀ x : ℕ, 2 < x →
    ∑ d ∈ Icc 1 ⌊(x:ℝ)^θ⌋₊, (⨆ u : (ZMod d)ˣ, |(((range (x+1)).filter (fun p : ℕ =>
          p.Prime ∧ (p : ZMod d) = (u : ZMod d))).card : ℝ) -
          (x.primeCounting : ℝ)/(d.totient : ℝ)|)
      ≤ C*x/(Real.log x)^A

def H2 : Prop :=
  ∀ θ : ℝ, 0 < θ → θ < 1/2 → ∀ A : ℝ, 0 < A → ∃ C > (0:ℝ), ∀ x : ℕ, 2 < x →
    ∑ d ∈ Icc 1 ⌊(x:ℝ)^θ⌋₊, (⨆ u : (ZMod d)ˣ, |(((range (x+1)).filter (fun p : ℕ =>
          p.Prime ∧ (p : ZMod d) = (u : ZMod d))).card : ℝ) -
          (x.primeCounting : ℝ)/(d.totient : ℝ)|)
      ≤ C*x/(Real.log x)^A

theorem main : H1 → H2 → OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R3_H1_R1.H2 := by
  intro h1 h2 θ
  rcases le_or_gt θ 0 with hle | hgt
  · exact h1 θ hle
  · exact h2 θ hgt

end OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R3_H1_R1_H2_R1
