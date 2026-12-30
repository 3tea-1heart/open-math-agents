import OMAReductions.R_oeis_a007377_R1_H2_R3

/-!
Refine H2 at X = 11.
-/

namespace OMA.R_oeis_a007377_R1_H2_R3_H2_R1

open Finset
open scoped ComplexConjugate BigOperators Real

def H1 : Prop :=
  ∀ X Y : ℕ, 1 < X → X ≤ 11 → 1 < Y → ∀ A : Finset (ℕ × ℕ),
    (∀ d t : ℕ, (d,t) ∈ A ↔ X ≤ d ∧ d < X+X ∧ Y ≤ t ∧ t < Y+Y ∧ 10^9 < d*t ∧
      ∀ j < d*t/4, 2^(d*t) / 10^j % 10 ≠ 0) →
    (∀ d : ℕ, X ≤ d → d < X+X →
      ((Ico Y (Y+Y)).filter (fun t => (d,t) ∈ A)).card ^ 40 ≤ (10^27:ℕ)^40 * Y ^ 37) →
    (∀ t : ℕ, Y ≤ t → t < Y+Y →
      ((Ico X (X+X)).filter (fun d => (d,t) ∈ A)).card ^ 40 ≤ (10^27:ℕ)^40 * X ^ 37) →
    ∀ d t : ℕ, (d,t) ∈ A →
      ∃ j : ℕ, d*t/4 ≤ j ∧ 10^j ≤ 2^(d*t) ∧ 2^(d*t) / 10^j % 10 = 0

def H2 : Prop :=
  ∀ X Y : ℕ, 11 < X → 1 < Y → ∀ A : Finset (ℕ × ℕ),
    (∀ d t : ℕ, (d,t) ∈ A ↔ X ≤ d ∧ d < X+X ∧ Y ≤ t ∧ t < Y+Y ∧ 10^9 < d*t ∧
      ∀ j < d*t/4, 2^(d*t) / 10^j % 10 ≠ 0) →
    (∀ d : ℕ, X ≤ d → d < X+X →
      ((Ico Y (Y+Y)).filter (fun t => (d,t) ∈ A)).card ^ 40 ≤ (10^27:ℕ)^40 * Y ^ 37) →
    (∀ t : ℕ, Y ≤ t → t < Y+Y →
      ((Ico X (X+X)).filter (fun d => (d,t) ∈ A)).card ^ 40 ≤ (10^27:ℕ)^40 * X ^ 37) →
    ∀ d t : ℕ, (d,t) ∈ A →
      ∃ j : ℕ, d*t/4 ≤ j ∧ 10^j ≤ 2^(d*t) ∧ 2^(d*t) / 10^j % 10 = 0

theorem main : H1 → H2 → OMA.R_oeis_a007377_R1_H2_R3.H2 := by
  intro h1 h2 X Y hlo
  by_cases h : X ≤ 11
  · exact h1 X Y hlo h
  · exact h2 X Y (Nat.lt_of_not_ge h)

end OMA.R_oeis_a007377_R1_H2_R3_H2_R1
