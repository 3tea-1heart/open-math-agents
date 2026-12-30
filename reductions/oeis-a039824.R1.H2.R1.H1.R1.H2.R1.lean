import OMAReductions.R_oeis_a039824_R1_H2_R1_H1_R1

/-!
Refine H2 at n = 600.
-/

namespace OMA.R_oeis_a039824_R1_H2_R1_H1_R1_H2_R1

open Finset Polynomial OMA.S_oeis_a039824
open Finset Polynomial OMA.S_oeis_a039824 Filter
open Finset Filter
open Finset Polynomial OMA.S_oeis_a039824 Filter
open Finset Polynomial OMA.S_oeis_a039824 Filter
open Finset Polynomial OMA.S_oeis_a039824 Filter
open Finset Polynomial OMA.S_oeis_a039824 Filter
open Finset
open Finset Polynomial OMA.S_oeis_a039824
open Finset Polynomial OMA.S_oeis_a039824
open Finset Polynomial OMA.S_oeis_a039824

def H1 : Prop :=
  ∀ n i m j : ℕ, 300 < n → n ≤ 600 → 65 ≤ n → 13 ≤ i → 25 ≤ n^2-j → i < m → m < j → j ≤ n^2-5 →
    (∀ t, t ≤ n^2-5 → (P n).coeff t ≤ (P n).coeff m) →
    ((n^2+n+9)/3+1 < n^2-j ∨ 2*((n^2+n+9)/3)+1 < i+(n^2-j)) →
    (∀ s, s ≤ i → (n/2).choose s ≤ (n-1+(n^2-j)).choose (n^2-j)) →
    (∀ s, 2*s ≤ n^2-j → (n/2).choose s ≤ (n-1+i).choose i) →
    (P n).coeff i ≠ (P n).coeff j

def H2 : Prop :=
  ∀ n i m j : ℕ, 600 < n → 65 ≤ n → 13 ≤ i → 25 ≤ n^2-j → i < m → m < j → j ≤ n^2-5 →
    (∀ t, t ≤ n^2-5 → (P n).coeff t ≤ (P n).coeff m) →
    ((n^2+n+9)/3+1 < n^2-j ∨ 2*((n^2+n+9)/3)+1 < i+(n^2-j)) →
    (∀ s, s ≤ i → (n/2).choose s ≤ (n-1+(n^2-j)).choose (n^2-j)) →
    (∀ s, 2*s ≤ n^2-j → (n/2).choose s ≤ (n-1+i).choose i) →
    (P n).coeff i ≠ (P n).coeff j

theorem main : H1 → H2 → OMA.R_oeis_a039824_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 n i m j hlo
  by_cases h : n ≤ 600
  · exact h1 n i m j hlo h
  · exact h2 n i m j (Nat.lt_of_not_ge h)

end OMA.R_oeis_a039824_R1_H2_R1_H1_R1_H2_R1
