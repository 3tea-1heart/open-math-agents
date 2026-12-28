import OMAReductions.R_oeis_a062730_R3

/-!
Split H1 at r = 300.
-/

namespace OMA.R_oeis_a062730_R3_H1_R1

open OMA.S_oeis_a062730 Finset
open Nat

def H1 : Prop :=
  ∀ r i j k : ℕ, r ≤ 300 → 24 ≤ r → i < j → j < k → 2*k ≤ r →
    4 ≤ k-j → j-i = k-j → (k-j)*(r-j-k) < k →
    (r-2*k+2)^2 ≤ r+2 → r+2 ≤ (r-2*i-2)^2 →
    k-j < 2*Nat.primeCounting (r-i-j-1) →
    (k-j)*k.choose (k-j) ∣ (r-i-j-1).lcmUpto * (k-i-1).choose (j-i) →
    (∀ p : ℕ, r-j < p → p ≤ r-i → ¬ p.Prime) →
    2*r.choose j = r.choose i + r.choose k →
    IsSquare (r+2) ∨ IsSquare (r+4)

def H2 : Prop :=
  ∀ r i j k : ℕ, 300 < r → 24 ≤ r → i < j → j < k → 2*k ≤ r →
    4 ≤ k-j → j-i = k-j → (k-j)*(r-j-k) < k →
    (r-2*k+2)^2 ≤ r+2 → r+2 ≤ (r-2*i-2)^2 →
    k-j < 2*Nat.primeCounting (r-i-j-1) →
    (k-j)*k.choose (k-j) ∣ (r-i-j-1).lcmUpto * (k-i-1).choose (j-i) →
    (∀ p : ℕ, r-j < p → p ≤ r-i → ¬ p.Prime) →
    2*r.choose j = r.choose i + r.choose k →
    IsSquare (r+2) ∨ IsSquare (r+4)

theorem main : H1 → H2 → OMA.R_oeis_a062730_R3.H1 := by
  intro h1 h2 r i j k
  by_cases h : r ≤ 300
  · exact h1 r i j k h
  · exact h2 r i j k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a062730_R3_H1_R1
