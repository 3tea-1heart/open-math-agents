import OMAReductions.R_oeis_a344146_R1_H1_R2

/-!
Split H3 by n ≤ 10 vs 10 < n.
-/

namespace OMA.R_oeis_a344146_R1_H1_R2_H3_R1

open Polynomial
open Polynomial
open Polynomial
open OMAPentanomialCertificate

def H1 : Prop :=
  ∀ (n : Nat), n ≤ 10 → 3567 ≤ n → n < 4347 → 4 ≤ n → n ≤ 5000 → 
    ∃ a b c : Nat, 0 < c ∧ c < b ∧ b < a ∧ a < n ∧ 
    Irreducible (Polynomial.X ^ n + Polynomial.X ^ a + Polynomial.X ^ b + Polynomial.X ^ c + 1 : Polynomial (ZMod 2))

def H2 : Prop :=
  ∀ (n : Nat), 10 < n → 3567 ≤ n → n < 4347 → 4 ≤ n → n ≤ 5000 → 
    ∃ a b c : Nat, 0 < c ∧ c < b ∧ b < a ∧ a < n ∧ 
    Irreducible (Polynomial.X ^ n + Polynomial.X ^ a + Polynomial.X ^ b + Polynomial.X ^ c + 1 : Polynomial (ZMod 2))

theorem main : H1 → H2 → OMA.R_oeis_a344146_R1_H1_R2.H3 := by
  intro h1 h2 n
  by_cases h : n ≤ 10
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a344146_R1_H1_R2_H3_R1
