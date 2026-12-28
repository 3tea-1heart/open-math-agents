import OMAReductions.R_Irrational_irrational_pi_to_e_R1

/-!
# Split of `Irrational.irrational_pi_to_e.R1.H3` (`n = 4` Schanuel) into Real vs Non-Real 4-Tuples

Separates `4`-variable Schanuel (`Fin 4 → ℂ`) into purely real 4-tuples (`∀ i, (z i).im = 0`)
and 4-tuples containing at least one non-real entry (`∃ i, (z i).im ≠ 0`).
-/

open IntermediateField

namespace OMA.R_Irrational_irrational_pi_to_e_R1_H3_R1

/-- Real `4`-variable Schanuel conjecture (`∀ i, (z i).im = 0`). -/
def H1 : Prop :=
  ∀ z : Fin 4 → ℂ, LinearIndependent ℚ z → (∀ i : Fin 4, (z i).im = 0) →
    ((4 : ℕ) : Cardinal) ≤
      Algebra.trdeg ℚ (adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z)))

/-- Non-real `4`-variable Schanuel conjecture (`∃ i, (z i).im ≠ 0`). -/
def H2 : Prop :=
  ∀ z : Fin 4 → ℂ, LinearIndependent ℚ z → (∃ i : Fin 4, (z i).im ≠ 0) →
    ((4 : ℕ) : Cardinal) ≤
      Algebra.trdeg ℚ (adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z)))

theorem main : H1 → H2 → OMA.R_Irrational_irrational_pi_to_e_R1.H3 := by
  intro h1 h2 z hlin
  by_cases hreal : ∀ i : Fin 4, (z i).im = 0
  · exact h1 z hlin hreal
  · push Not at hreal
    exact h2 z hlin hreal

end OMA.R_Irrational_irrational_pi_to_e_R1_H3_R1
