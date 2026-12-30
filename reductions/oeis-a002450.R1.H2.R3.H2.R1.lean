import OMAReductions.R_oeis_a002450_R1_H2_R3

/-!
Split H2 by x 1 ≤ 1 vs 1 < x 1.
-/

namespace OMA.R_oeis_a002450_R1_H2_R3_H2_R1

open OMA.S_oeis_a002450 Function Finset

def H1 : Prop :=
  ∀ (x a : ℕ → ℕ), x 1 ≤ 1 → Injective x → (∀ i, 3 ≤ x i) → a 0 = 1 →
    (∀ i, if x i % 2 = 0 then 2*x (i+1) = x i ∧ a (i+1) = a i
      else 2*x (i+1) = 3*x i+1 ∧ a (i+1) = 3*a i) →
    ∃ N : ℕ, N < 2 * ((range N).filter (fun i =>
      (2*x 0)^6*(a i)^6 ≤ N^5*(2^i)^6)).card

def H2 : Prop :=
  ∀ (x a : ℕ → ℕ), 1 < x 1 → Injective x → (∀ i, 3 ≤ x i) → a 0 = 1 →
    (∀ i, if x i % 2 = 0 then 2*x (i+1) = x i ∧ a (i+1) = a i
      else 2*x (i+1) = 3*x i+1 ∧ a (i+1) = 3*a i) →
    ∃ N : ℕ, N < 2 * ((range N).filter (fun i =>
      (2*x 0)^6*(a i)^6 ≤ N^5*(2^i)^6)).card

theorem main : H1 → H2 → OMA.R_oeis_a002450_R1_H2_R3.H2 := by
  intro h1 h2 x a
  by_cases h : x 1 ≤ 1
  · exact h1 x a h
  · exact h2 x a (Nat.lt_of_not_ge h)

end OMA.R_oeis_a002450_R1_H2_R3_H2_R1
