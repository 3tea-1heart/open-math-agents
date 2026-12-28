import OMAReductions.R_oeis_a393029_R1_H2_R1_H2_R1_H1_R1

/-!
Split H2 at t = 1300.
-/

namespace OMA.R_oeis_a393029_R1_H2_R1_H2_R1_H1_R1_H2_R1

open OMA.S_oeis_a393029

def H1 : Prop :=
  ∀ t : ℕ, 1000 ≤ t → t ≤ 1300 → Set.ncard {r : ℕ | t^3 ≤ 4*r ∧ (¬ ∃ L, Rep r L ∧ ∀ a ∈ L, 4 ≤ a.2) ∧
      ∃ c : ℕ, t ≤ 2*c ∧ c < t ∧ 8*(r + 3*c*(c+1)+1) ≤ 7*t^3 ∧
        ¬ ∃ L, Rep (r + 3*c*(c+1)+1) L ∧ ∀ a ∈ L, 4 ≤ a.2} < 3*t/8

def H2 : Prop :=
  ∀ t : ℕ, 1300 < t → Set.ncard {r : ℕ | t^3 ≤ 4*r ∧ (¬ ∃ L, Rep r L ∧ ∀ a ∈ L, 4 ≤ a.2) ∧
      ∃ c : ℕ, t ≤ 2*c ∧ c < t ∧ 8*(r + 3*c*(c+1)+1) ≤ 7*t^3 ∧
        ¬ ∃ L, Rep (r + 3*c*(c+1)+1) L ∧ ∀ a ∈ L, 4 ≤ a.2} < 3*t/8

theorem main : H1 → H2 → OMA.R_oeis_a393029_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 t hn
  by_cases h : t ≤ 1300
  · exact h1 t hn h
  · exact h2 t (Nat.lt_of_not_ge h)

end OMA.R_oeis_a393029_R1_H2_R1_H2_R1_H1_R1_H2_R1
