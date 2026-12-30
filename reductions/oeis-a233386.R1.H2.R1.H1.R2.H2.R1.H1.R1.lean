import OMAReductions.R_oeis_a233386_R1_H2_R1_H1_R2_H2_R1

/-!
Bisect H1 at k = 150.
-/

namespace OMA.R_oeis_a233386_R1_H2_R1_H1_R2_H2_R1_H1_R1

open OMA.R_oeis_a233386_R1_H2_R1

def H1 : Prop :=
  ∀ k p m : ℕ, k ≤ 150 → 3 ≤ k → p.Prime → 0 < m → m+1 < p+k →
    2*k ≤ m → m < 3*k → 100*k < p*m →
    (700 ≤ k → ∀ q : ℕ, q ∣ p*m → 6*k < q → 2^(k/3) < q) →
    (160 ≤ k → 2^(3*(k-3*Nat.log 2 k-9)) < p*m) →
    ∃ x : Fin k → ℕ, (∀ i, 0 < x i) ∧ ∑ i, x i = p*m ∧ (∃ i j, x i ≠ x j) ∧ ∃ t : ℕ, ∏ i, (x i).totient = t^k

def H2 : Prop :=
  ∀ k p m : ℕ, 150 < k → k ≤ 300 → 3 ≤ k → p.Prime → 0 < m → m+1 < p+k →
    2*k ≤ m → m < 3*k → 100*k < p*m →
    (700 ≤ k → ∀ q : ℕ, q ∣ p*m → 6*k < q → 2^(k/3) < q) →
    (160 ≤ k → 2^(3*(k-3*Nat.log 2 k-9)) < p*m) →
    ∃ x : Fin k → ℕ, (∀ i, 0 < x i) ∧ ∑ i, x i = p*m ∧ (∃ i j, x i ≠ x j) ∧ ∃ t : ℕ, ∏ i, (x i).totient = t^k

theorem main : H1 → H2 → OMA.R_oeis_a233386_R1_H2_R1_H1_R2_H2_R1.H1 := by
  intro h1 h2 k p m hhi
  by_cases h : k ≤ 150
  · exact h1 k p m h
  · exact h2 k p m (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a233386_R1_H2_R1_H1_R2_H2_R1_H1_R1
