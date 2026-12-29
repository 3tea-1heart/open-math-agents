import OMAReductions.R_oeis_a066426_R1

/-!
Split H1 at k = 300.
-/

namespace OMA.R_oeis_a066426_R1_H1_R1

def H1 : Prop :=
  ∀ k p a : ℕ, k ≤ 300 → 3 ≤ k → p.Prime → p % 4 = 3 →
    (k = p ^ a ∨ k = 2 * p ^ a ∨ 3 + k = p ^ a ∨ 3 + k = 2 * p ^ a) →
      Nat.totient (3 + k) ≠ Nat.totient 3 + Nat.totient k

def H2 : Prop :=
  ∀ k p a : ℕ, 300 < k → 3 ≤ k → p.Prime → p % 4 = 3 →
    (k = p ^ a ∨ k = 2 * p ^ a ∨ 3 + k = p ^ a ∨ 3 + k = 2 * p ^ a) →
      Nat.totient (3 + k) ≠ Nat.totient 3 + Nat.totient k

theorem main : H1 → H2 → OMA.R_oeis_a066426_R1.H1 := by
  intro h1 h2 k p a
  by_cases h : k ≤ 300
  · exact h1 k p a h
  · exact h2 k p a (Nat.lt_of_not_ge h)

end OMA.R_oeis_a066426_R1_H1_R1
