import OMAReductions.R_mo_199861_R1_H1_R1_H1_R1

/-!
Refine H2 at t = 600.
-/

namespace OMA.R_mo_199861_R1_H1_R1_H1_R1_H2_R1

open OMA.S_mo_199861

def H1 : Prop :=
  ∀ t : ℕ, 300 < t → t ≤ 600 → (∀ q, (st 0 (1, 0) t).black ((-1, 0) - q) = (st 0 (1, 0) t).black q) →
    ∀ q, (st 0 (1, 0) t).black q = false

def H2 : Prop :=
  ∀ t : ℕ, 600 < t → (∀ q, (st 0 (1, 0) t).black ((-1, 0) - q) = (st 0 (1, 0) t).black q) →
    ∀ q, (st 0 (1, 0) t).black q = false

theorem main : H1 → H2 → OMA.R_mo_199861_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 t hlo
  by_cases h : t ≤ 600
  · exact h1 t hlo h
  · exact h2 t (Nat.lt_of_not_ge h)

end OMA.R_mo_199861_R1_H1_R1_H1_R1_H2_R1
