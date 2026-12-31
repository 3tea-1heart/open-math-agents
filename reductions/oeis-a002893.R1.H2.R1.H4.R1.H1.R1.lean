import OMAReductions.R_oeis_a002893_R1_H2_R1_H4_R1

/-!
Split H1 at n = 10300.
-/

namespace OMA.R_oeis_a002893_R1_H2_R1_H4_R1_H1_R1

open Polynomial Finset
open Polynomial Finset
open QuadraticAlgebra
open Polynomial
open OMA.S_oeis_a002893 OMA.R_oeis_a002893_R1_H2_R1_H4_R1.SunPrimeLift
open OMA.S_oeis_a002893
open Polynomial
open Finset Polynomial
open OMA.S_oeis_a002893

def H1 : Prop :=
  ∀ n : ℕ, 10000 < n → n ≤ 10300 → Odd n → (∀ p r : ℕ, p.Prime → n ≠ p ^ (r + 1)) →
    (∀ r : ℕ, n ≠ 2 ^ r + 1) →
    (∀ p ∈ ([11, 37, 41, 67, 71, 73, 79, 103, 131, 137, 139, 149, 157, 167, 179, 193] : List ℕ), ∀ r : ℕ, n ≠ 3 * p ^ (r + 1)) →
    Irreducible (g n)

def H2 : Prop :=
  ∀ n : ℕ, 10300 < n → Odd n → (∀ p r : ℕ, p.Prime → n ≠ p ^ (r + 1)) →
    (∀ r : ℕ, n ≠ 2 ^ r + 1) →
    (∀ p ∈ ([11, 37, 41, 67, 71, 73, 79, 103, 131, 137, 139, 149, 157, 167, 179, 193] : List ℕ), ∀ r : ℕ, n ≠ 3 * p ^ (r + 1)) →
    Irreducible (g n)

theorem main : H1 → H2 → OMA.R_oeis_a002893_R1_H2_R1_H4_R1.H1 := by
  intro h1 h2 n hn
  by_cases h : n ≤ 10300
  · exact h1 n hn h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a002893_R1_H2_R1_H4_R1_H1_R1
