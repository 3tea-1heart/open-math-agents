import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1

/-!
Split H4 at n = 303.
-/

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R1

open Polynomial MeasureTheory Set

def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → n ≤ 303 → n ≤ 27 →
    ∀ q : ℂ[X], q.Monic → q.natDegree = n →
      (∀ x : ℂ, q.derivative.IsRoot x → ‖q.eval x‖ = 1) →
      (∃ x y : ℂ, q.derivative.IsRoot x ∧ q.derivative.IsRoot y ∧ q.eval x ≠ q.eval y) →
      Erdos114.lemniscateLength q ≤ Erdos114.lemniscateLength (X ^ n - 1)

def H2 : Prop :=
  ∀ n : ℕ, 303 < n → n ≤ 27 →
    ∀ q : ℂ[X], q.Monic → q.natDegree = n →
      (∀ x : ℂ, q.derivative.IsRoot x → ‖q.eval x‖ = 1) →
      (∃ x y : ℂ, q.derivative.IsRoot x ∧ q.derivative.IsRoot y ∧ q.eval x ≠ q.eval y) →
      Erdos114.lemniscateLength q ≤ Erdos114.lemniscateLength (X ^ n - 1)

theorem main : H1 → H2 → OMA.R_Erdos114_erdos_114_R1_H2_R1.H4 := by
  intro h1 h2 n hn
  by_cases h : n ≤ 303
  · exact h1 n hn h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R1
