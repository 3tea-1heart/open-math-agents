import OMAReductions.R_mo_262380_R1

/-!
Split H3 by P.natDegree ≤ 3 vs 3 < P.natDegree.
-/

namespace OMA.R_mo_262380_R1_H3_R1

open Finset Polynomial
open Polynomial
open Finset Polynomial
open Finset Polynomial
open Finset Polynomial
open Finset Polynomial
open Finset Polynomial
open Finset Polynomial
open Finset Polynomial
open Finset Polynomial
open Finset Polynomial
open Finset Polynomial
open Finset Polynomial
open Finset Polynomial
open Finset Polynomial
open Finset Filter Polynomial
open Finset Polynomial
open scoped IntermediateField
open Finset Polynomial
open Finset Polynomial
open Finset Polynomial
open Finset Polynomial
open Finset Polynomial OMA.MockTheta

def H1 : Prop :=
  ∀ (P : ℤ[X]), P.natDegree ≤ 3 → P.Monic → Irreducible P → 7 ≤ P.natDegree →
    (∀ m : ℕ, 0 < m → ¬P ∣ X^m-1) →
    ∀ N : ℕ, (∀ k ≥ N, ¬P ∣ ∑ n ∈ range k, ∏ j ∈ Icc 1 n,(X:ℤ[X])*(1+X^j)^2) →
    ∀ k : ℕ, 5 ≤ k → k < N → ∀ G : ℤ[X], G.Monic → 7 ≤ G.natDegree →
      Odd (G.coeff 1) → (∑ n ∈ range k, ∏ j ∈ Icc 1 n,(X:ℤ[X])*(1+X^j)^2) ≠ P^2*G

def H2 : Prop :=
  ∀ (P : ℤ[X]), 3 < P.natDegree → P.Monic → Irreducible P → 7 ≤ P.natDegree →
    (∀ m : ℕ, 0 < m → ¬P ∣ X^m-1) →
    ∀ N : ℕ, (∀ k ≥ N, ¬P ∣ ∑ n ∈ range k, ∏ j ∈ Icc 1 n,(X:ℤ[X])*(1+X^j)^2) →
    ∀ k : ℕ, 5 ≤ k → k < N → ∀ G : ℤ[X], G.Monic → 7 ≤ G.natDegree →
      Odd (G.coeff 1) → (∑ n ∈ range k, ∏ j ∈ Icc 1 n,(X:ℤ[X])*(1+X^j)^2) ≠ P^2*G

theorem main : H1 → H2 → OMA.R_mo_262380_R1.H3 := by
  intro h1 h2 P
  by_cases h : P.natDegree ≤ 3
  · exact h1 P h
  · exact h2 P (Nat.lt_of_not_ge h)

end OMA.R_mo_262380_R1_H3_R1
