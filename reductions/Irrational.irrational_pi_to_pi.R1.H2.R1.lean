import OMAReductions.R_Irrational_irrational_pi_to_pi_R1

/-!
# Split of `Irrational.irrational_pi_to_pi.R1.H2` (`n = 3` Schanuel) into Real vs Non-Real Triples

Separates `3`-variable Schanuel (`Fin 3 → ℂ`) into purely real triples (`∀ i, (z i).im = 0`)
and triples containing at least one non-real entry (`∃ i, (z i).im ≠ 0`).
-/

open IntermediateField

namespace OMA.R_Irrational_irrational_pi_to_pi_R1_H2_R1

/-- Real `3`-variable Schanuel conjecture (`∀ i, (z i).im = 0`). -/
def H1 : Prop :=
  ∀ z : Fin 3 → ℂ, LinearIndependent ℚ z → (∀ i : Fin 3, (z i).im = 0) →
    ((3 : ℕ) : Cardinal) ≤
      Algebra.trdeg ℚ (adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z)))

/-- Non-real `3`-variable Schanuel conjecture (`∃ i, (z i).im ≠ 0`). -/
def H2 : Prop :=
  ∀ z : Fin 3 → ℂ, LinearIndependent ℚ z → (∃ i : Fin 3, (z i).im ≠ 0) →
    ((3 : ℕ) : Cardinal) ≤
      Algebra.trdeg ℚ (adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z)))

theorem main : H1 → H2 → OMA.R_Irrational_irrational_pi_to_pi_R1.H2 := by
  intro h1 h2 z hlin
  by_cases hreal : ∀ i : Fin 3, (z i).im = 0
  · exact h1 z hlin hreal
  · push Not at hreal
    exact h2 z hlin hreal

end OMA.R_Irrational_irrational_pi_to_pi_R1_H2_R1
