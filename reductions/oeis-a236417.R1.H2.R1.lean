import OMAReductions.R_oeis_a236417_R1

/-!
Split H2 at n = 498.
-/

namespace OMA.R_oeis_a236417_R1_H2_R1

open OMA.S_oeis_a236417

def H1 : Prop :=
  ∀ n : ℕ, 198 < n → n ≤ 498 → n%2=0 →
      ∃ (a b : ℕ) (S T : Finset ℕ) (e f : ℕ → ℕ),
        (∀ q ∈ S, q.Prime) ∧ (∀ q ∈ T, q.Prime) ∧
        (∏ q ∈ S, q^(e q)*(q-1))=4*a ∧ (∏ q ∈ T, q^(f q)*(q-1))=24*b ∧
        (∏ q ∈ S, q^(e q+1))+(∏ q ∈ T, q^(f q+1))=n ∧
        (2*(a+b)+1).Prime ∧ (r (2*(a+b)+1)).Prime

def H2 : Prop :=
  ∀ n : ℕ, 498 < n → n%2=0 →
      ∃ (a b : ℕ) (S T : Finset ℕ) (e f : ℕ → ℕ),
        (∀ q ∈ S, q.Prime) ∧ (∀ q ∈ T, q.Prime) ∧
        (∏ q ∈ S, q^(e q)*(q-1))=4*a ∧ (∏ q ∈ T, q^(f q)*(q-1))=24*b ∧
        (∏ q ∈ S, q^(e q+1))+(∏ q ∈ T, q^(f q+1))=n ∧
        (2*(a+b)+1).Prime ∧ (r (2*(a+b)+1)).Prime

theorem main : H1 → H2 → OMA.R_oeis_a236417_R1.H2 := by
  intro h1 h2 n hn
  by_cases h : n ≤ 498
  · exact h1 n hn h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a236417_R1_H2_R1
