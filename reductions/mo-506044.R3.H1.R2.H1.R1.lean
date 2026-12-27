import OMAReductions.R_mo_506044_R3_H1_R2

/-!
Split H1 at v = 306.
-/

namespace OMA.R_mo_506044_R3_H1_R2_H1_R1

open OMA.S_mo_506044 Finset

def H1 : Prop :=
  ∀ v : ℕ, 6 ≤ v → v ≤ 306 → v ≤ 14 →
    ∃ (A : Finset (Fin v)) (a b : ℝ), 0 < moment 3 2 (twoClass A a b) ∧
      ∀ w : Finset (Fin v) → ℝ, moment 3 4 w * moment 3 2 (twoClass A a b)^2 ≤
        moment 3 4 (twoClass A a b) * moment 3 2 w ^ 2

def H2 : Prop :=
  ∀ v : ℕ, 306 < v → v ≤ 14 →
    ∃ (A : Finset (Fin v)) (a b : ℝ), 0 < moment 3 2 (twoClass A a b) ∧
      ∀ w : Finset (Fin v) → ℝ, moment 3 4 w * moment 3 2 (twoClass A a b)^2 ≤
        moment 3 4 (twoClass A a b) * moment 3 2 w ^ 2

theorem main : H1 → H2 → OMA.R_mo_506044_R3_H1_R2.H1 := by
  intro h1 h2 v hn
  by_cases h : v ≤ 306
  · exact h1 v hn h
  · exact h2 v (Nat.lt_of_not_ge h)

end OMA.R_mo_506044_R3_H1_R2_H1_R1
