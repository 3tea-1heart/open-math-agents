import OMAReductions.R_oeis_a270592_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_oeis_a270592_R1_H2_R1

open OMA.S_oeis_a270592

def H1 : Prop :=
  ∀ n p q : ℕ, n ≤ 300 → Good n p q → (∀ p' q' : ℕ, Good n p' q' → p ≤ p') → prim n ∣ p + 1

def H2 : Prop :=
  ∀ n p q : ℕ, 300 < n → Good n p q → (∀ p' q' : ℕ, Good n p' q' → p ≤ p') → prim n ∣ p + 1

theorem main : H1 → H2 → OMA.R_oeis_a270592_R1.H2 := by
  intro h1 h2 n p q
  by_cases h : n ≤ 300
  · exact h1 n p q h
  · exact h2 n p q (Nat.lt_of_not_ge h)

end OMA.R_oeis_a270592_R1_H2_R1
