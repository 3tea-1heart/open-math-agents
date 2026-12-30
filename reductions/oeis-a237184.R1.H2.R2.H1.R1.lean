import OMAReductions.R_oeis_a237184_R1_H2_R2

/-!
Refine H1 at n = 524286.
-/

namespace OMA.R_oeis_a237184_R1_H2_R2_H1_R1

open Finset

def H1 : Prop :=
  ∀ n : ℕ, 262143 < n → n ≤ 524286 → let q := fun p : ℕ => n - (1+n%2)*p
    let cols := fun p : ℕ => [p,q p,Nat.totient (p+1)-1,Nat.totient (q p-1)+1]
    let S := (Icc 7 n).filter fun p => 3 ≤ q p ∧ ∀ x ∈ cols p,
      2 ≤ x ∧ ∀ d ∈ range x, 2 ≤ d → d ≤ 3 → ¬ d ∣ x
    let R := (Icc 7 n).filter fun p => 3 ≤ q p ∧ ∀ x ∈ cols p,
      2 ≤ x ∧ ∀ d ∈ range x, 2 ≤ d → d^11 ≤ n^5 → ¬ d ∣ x
    S.card ≤ (n.log2+1)^4 * R.card

def H2 : Prop :=
  ∀ n : ℕ, 524286 < n → let q := fun p : ℕ => n - (1+n%2)*p
    let cols := fun p : ℕ => [p,q p,Nat.totient (p+1)-1,Nat.totient (q p-1)+1]
    let S := (Icc 7 n).filter fun p => 3 ≤ q p ∧ ∀ x ∈ cols p,
      2 ≤ x ∧ ∀ d ∈ range x, 2 ≤ d → d ≤ 3 → ¬ d ∣ x
    let R := (Icc 7 n).filter fun p => 3 ≤ q p ∧ ∀ x ∈ cols p,
      2 ≤ x ∧ ∀ d ∈ range x, 2 ≤ d → d^11 ≤ n^5 → ¬ d ∣ x
    S.card ≤ (n.log2+1)^4 * R.card

theorem main : H1 → H2 → OMA.R_oeis_a237184_R1_H2_R2.H1 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 524286
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a237184_R1_H2_R2_H1_R1
