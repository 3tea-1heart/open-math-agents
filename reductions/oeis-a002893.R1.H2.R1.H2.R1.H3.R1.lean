import OMAReductions.R_oeis_a002893_R1_H2_R1_H2_R1

/-!
Split H3 at n = 900.
-/

namespace OMA.R_oeis_a002893_R1_H2_R1_H2_R1_H3_R1

open Polynomial Finset
open Polynomial Finset
open QuadraticAlgebra
open Polynomial
open OMA.S_oeis_a002893 OMA.R_oeis_a002893_R1_H2_R1_H2_R1.SunPrimeLift
open OMA.S_oeis_a002893
open OMA.S_oeis_a002893

def H1 : Prop :=
  ∀ n : ℕ, 600 < n → n ≤ 900 → n ≤ 1000 → (∀ p r : ℕ, p.Prime → n ≠ p ^ (r + 1)) →
    (∀ p r : ℕ, p.Prime → 5 ≤ p → ¬ IsSquare (10 : ZMod p) → ¬ 6 ^ (p - 1) ≡ 1 [MOD p ^ 2] →
      n ≠ 2 * p ^ (r + 1)) →
    n ∉ [633, 681, 771, 831, 939, 951] →
    Irreducible (g n)

def H2 : Prop :=
  ∀ n : ℕ, 900 < n → n ≤ 1000 → (∀ p r : ℕ, p.Prime → n ≠ p ^ (r + 1)) →
    (∀ p r : ℕ, p.Prime → 5 ≤ p → ¬ IsSquare (10 : ZMod p) → ¬ 6 ^ (p - 1) ≡ 1 [MOD p ^ 2] →
      n ≠ 2 * p ^ (r + 1)) →
    n ∉ [633, 681, 771, 831, 939, 951] →
    Irreducible (g n)

theorem main : H1 → H2 → OMA.R_oeis_a002893_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2 n hn
  by_cases h : n ≤ 900
  · exact h1 n hn h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a002893_R1_H2_R1_H2_R1_H3_R1
