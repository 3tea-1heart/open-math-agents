import OMAReductions.R_oeis_a076868_R1_H3_R1

/-!
Split H1 at t.val = 6.
-/

namespace OMA.R_oeis_a076868_R1_H3_R1_H1_R1

open OMA.S_oeis_a076868
open scoped BigOperators

def H1 : Prop :=
  ∀ t : Fin 12, t.val ≤ 6 → 4 ≤ (t : ℕ) → (t : ℕ) ≠ 7 →
    (∃ X : Finset S2, X.card = data t ∧ IsDesign t X) ∧
      ∀ X : Finset S2, IsDesign t X → data t ≤ X.card

def H2 : Prop :=
  ∀ t : Fin 12, 6 < t.val → 4 ≤ (t : ℕ) → (t : ℕ) ≠ 7 →
    (∃ X : Finset S2, X.card = data t ∧ IsDesign t X) ∧
      ∀ X : Finset S2, IsDesign t X → data t ≤ X.card

theorem main : H1 → H2 → OMA.R_oeis_a076868_R1_H3_R1.H1 := by
  intro h1 h2 t
  by_cases h : t.val ≤ 6
  · exact h1 t h
  · exact h2 t (Nat.lt_of_not_ge h)

end OMA.R_oeis_a076868_R1_H3_R1_H1_R1
