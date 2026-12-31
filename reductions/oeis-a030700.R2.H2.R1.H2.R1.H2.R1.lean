import OMAReductions.R_oeis_a030700_R2_H2_R1_H2_R1

/-!
Refine H2 at X = 200000.
-/

namespace OMA.R_oeis_a030700_R2_H2_R1_H2_R1_H2_R1

open Finset
open scoped ComplexConjugate BigOperators Real

def H1 : Prop :=
  ∀ X : ℕ, 100000 < X → X ≤ 200000 → ∀ A : Finset ℕ,
    (∀ n : ℕ, n ∈ A ↔ X ≤ n ∧ n < X+X ∧
      ∀ i : Fin (n / 3), 3 ^ n / 10 ^ i.val % 10 ≠ 0) →
    (∀ K H a d : ℕ, 1 ≤ H → Nat.Coprime d 10 →
      ((Ico K (K+H)).filter (fun i => a+d*i ∈ A)).card^16 ≤ (10^11:ℕ)^16 * H^15) →
    ∀ n ∈ A, ∃ j : ℕ, n/3 ≤ j ∧ 10^j ≤ 3^n ∧ 3^n / 10^j % 10 = 0

def H2 : Prop :=
  ∀ X : ℕ, 200000 < X → ∀ A : Finset ℕ,
    (∀ n : ℕ, n ∈ A ↔ X ≤ n ∧ n < X+X ∧
      ∀ i : Fin (n / 3), 3 ^ n / 10 ^ i.val % 10 ≠ 0) →
    (∀ K H a d : ℕ, 1 ≤ H → Nat.Coprime d 10 →
      ((Ico K (K+H)).filter (fun i => a+d*i ∈ A)).card^16 ≤ (10^11:ℕ)^16 * H^15) →
    ∀ n ∈ A, ∃ j : ℕ, n/3 ≤ j ∧ 10^j ≤ 3^n ∧ 3^n / 10^j % 10 = 0

theorem main : H1 → H2 → OMA.R_oeis_a030700_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 X hlo
  by_cases h : X ≤ 200000
  · exact h1 X hlo h
  · exact h2 X (Nat.lt_of_not_ge h)

end OMA.R_oeis_a030700_R2_H2_R1_H2_R1_H2_R1
