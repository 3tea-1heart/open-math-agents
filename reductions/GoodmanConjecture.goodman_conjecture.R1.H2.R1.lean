import OMAReductions.R_GoodmanConjecture_goodman_conjecture_R1

/-!
Split H2 by ‖f 0‖ ≤ 1 vs 1 < ‖f 0‖.
-/

namespace OMA.R_GoodmanConjecture_goodman_conjecture_R1_H2_R1

open GoodmanConjecture

def H1 : Prop :=
  ∀ (f : ℂ → ℂ), ‖f 0‖ ≤ 1 → ∀ p n : ℕ, 2 ≤ p → IsPValent f p → IsNormalized f → p < n →
    ‖coeff f n‖ ≤ goodmanBound f p n

def H2 : Prop :=
  ∀ (f : ℂ → ℂ), 1 < ‖f 0‖ → ∀ p n : ℕ, 2 ≤ p → IsPValent f p → IsNormalized f → p < n →
    ‖coeff f n‖ ≤ goodmanBound f p n

theorem main : H1 → H2 → OMA.R_GoodmanConjecture_goodman_conjecture_R1.H2 := by
  intro h1 h2 f
  by_cases h : ‖f 0‖ ≤ 1
  · exact h1 f h
  · exact h2 f (lt_of_not_ge h)

end OMA.R_GoodmanConjecture_goodman_conjecture_R1_H2_R1
