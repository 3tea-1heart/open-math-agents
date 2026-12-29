import OMAReductions.R_oeis_a338441_R2

/-!
Split H1 at f 0 = 300.
-/

namespace OMA.R_oeis_a338441_R2_H1_R1

open OMA.S_oeis_a338441

def H1 : Prop :=
  ∀ f : ℕ → ℕ, f 0 ≤ 300 → IsLexMin f → ∀ i p v : ℕ, p.Prime →
    p ∣ f i → f (i+1) = p*v → p ∣ f (i+2) →
    (¬v ∣ f i ∨ p*f (i+1) ≤ f i) →
    ∃ j, v ∣ f j ∧ f j < f (i+1)

def H2 : Prop :=
  ∀ f : ℕ → ℕ, 300 < f 0 → IsLexMin f → ∀ i p v : ℕ, p.Prime →
    p ∣ f i → f (i+1) = p*v → p ∣ f (i+2) →
    (¬v ∣ f i ∨ p*f (i+1) ≤ f i) →
    ∃ j, v ∣ f j ∧ f j < f (i+1)

theorem main : H1 → H2 → OMA.R_oeis_a338441_R2.H1 := by
  intro h1 h2 f
  by_cases h : f 0 ≤ 300
  · exact h1 f h
  · exact h2 f (Nat.lt_of_not_ge h)

end OMA.R_oeis_a338441_R2_H1_R1
