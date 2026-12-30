import OMAReductions.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R1_H2_R3

/-!
Split H3 by x 1 ≤ 1 vs 1 < x 1.
-/

namespace OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R1_H2_R3_H3_R1

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

def H1 : Prop :=
  ∀ (x c p e : ℕ → ℕ), x 1 ≤ 1 → StrictMono x →
    (∀ i, x (i+1)+1 = σ 1 (x i)) →
    (∀ i, Odd (c i) ∧ IsSquare (c i) ∧ (p i).Prime ∧ p i % 12 = 1 ∧
      (c i).Coprime (p i) ∧ (e i % 12 = 1 ∨ e i % 12 = 9) ∧ (e i = 1 → 1 < c i) ∧
      x i = c i*p i^e i) →
    ∃ l : ℕ, ∀ i ≤ 11733, (e (l+i) = 1 → c (l+i) ≤ 528) ∧
      (e (l+i) ≠ 1 → c (l+i)^128 ≤ x (l+i))

def H2 : Prop :=
  ∀ (x c p e : ℕ → ℕ), 1 < x 1 → StrictMono x →
    (∀ i, x (i+1)+1 = σ 1 (x i)) →
    (∀ i, Odd (c i) ∧ IsSquare (c i) ∧ (p i).Prime ∧ p i % 12 = 1 ∧
      (c i).Coprime (p i) ∧ (e i % 12 = 1 ∨ e i % 12 = 9) ∧ (e i = 1 → 1 < c i) ∧
      x i = c i*p i^e i) →
    ∃ l : ℕ, ∀ i ≤ 11733, (e (l+i) = 1 → c (l+i) ≤ 528) ∧
      (e (l+i) ≠ 1 → c (l+i)^128 ≤ x (l+i))

theorem main : H1 → H2 → OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R1_H2_R3.H3 := by
  intro h1 h2 x c p e
  by_cases h : x 1 ≤ 1
  · exact h1 x c p e h
  · exact h2 x c p e (Nat.lt_of_not_ge h)

end OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R1_H2_R3_H3_R1
