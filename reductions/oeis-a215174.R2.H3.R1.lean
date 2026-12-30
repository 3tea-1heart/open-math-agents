import OMAReductions.R_oeis_a215174_R2

/-!
Split H3 at R 0 = 300.
-/

namespace OMA.R_oeis_a215174_R2_H3_R1

open Finset OMA.S_oeis_a215174

def H1 : Prop :=
  ∀ R : ℕ → ℕ, R 0 ≤ 300 → (∀ m : ℕ, R m = (((range (m + 1)) ×ˢ (range (m + 1))).filter
      (fun pq : ℕ × ℕ => pq.1 ≤ pq.2 ∧ Nat.Prime pq.1 ∧ Nat.Prime pq.2 ∧
        pq.1 ^ 2 + pq.2 ^ 2 = m)).card) →
    ∀ w : ℕ, w ≠ 0 → (∀ p ∈ w.primeFactors, p % 4 = 1) →
    ∃ B : ℕ, ∀ X : ℕ, B ≤ X →
      (∑ l ∈ (range X).filter (fun l => Nat.Prime l ∧ ¬ l ∣ 2*w),
        R (2*w*l) * (R (2*w*l)-1)) * (Nat.log 2 X)^4 ≤ X

def H2 : Prop :=
  ∀ R : ℕ → ℕ, 300 < R 0 → (∀ m : ℕ, R m = (((range (m + 1)) ×ˢ (range (m + 1))).filter
      (fun pq : ℕ × ℕ => pq.1 ≤ pq.2 ∧ Nat.Prime pq.1 ∧ Nat.Prime pq.2 ∧
        pq.1 ^ 2 + pq.2 ^ 2 = m)).card) →
    ∀ w : ℕ, w ≠ 0 → (∀ p ∈ w.primeFactors, p % 4 = 1) →
    ∃ B : ℕ, ∀ X : ℕ, B ≤ X →
      (∑ l ∈ (range X).filter (fun l => Nat.Prime l ∧ ¬ l ∣ 2*w),
        R (2*w*l) * (R (2*w*l)-1)) * (Nat.log 2 X)^4 ≤ X

theorem main : H1 → H2 → OMA.R_oeis_a215174_R2.H3 := by
  intro h1 h2 R
  by_cases h : R 0 ≤ 300
  · exact h1 R h
  · exact h2 R (Nat.lt_of_not_ge h)

end OMA.R_oeis_a215174_R2_H3_R1
