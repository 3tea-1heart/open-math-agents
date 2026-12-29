import OMAReductions.R_oeis_a338441_R1

/-!
Split H3 at f 0 = 300.
-/

namespace OMA.R_oeis_a338441_R1_H3_R1

open OMA.S_oeis_a338441

def H1 : Prop :=
  ∀ f : ℕ → ℕ, f 0 ≤ 300 → IsLexMin f → ∀ N : ℕ, ∃ i : ℕ, N < i ∧
    (f i).Coprime (f (i+1)) ∧ ∀ p : ℕ, p.Prime → p ∣ f i → N < p

def H2 : Prop :=
  ∀ f : ℕ → ℕ, 300 < f 0 → IsLexMin f → ∀ N : ℕ, ∃ i : ℕ, N < i ∧
    (f i).Coprime (f (i+1)) ∧ ∀ p : ℕ, p.Prime → p ∣ f i → N < p

theorem main : H1 → H2 → OMA.R_oeis_a338441_R1.H3 := by
  intro h1 h2 f
  by_cases h : f 0 ≤ 300
  · exact h1 f h
  · exact h2 f (Nat.lt_of_not_ge h)

end OMA.R_oeis_a338441_R1_H3_R1
