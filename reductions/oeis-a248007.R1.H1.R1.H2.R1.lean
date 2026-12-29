import OMAReductions.R_oeis_a248007_R1_H1_R1

/-!
Refine H2 at n = 1180.
-/

namespace OMA.R_oeis_a248007_R1_H1_R1_H2_R1

open UniqueFactorizationMonoid

def H1 : Prop :=
  ∀ n : ℕ, 590 < n → n ≤ 1180 → Squarefree n → 2 * n.totient ≤ n + 2 →
    (∀ t : ℕ, t ∣ (n.gcd n.totient).totient → n < t * n.totient → 2 * n < t * n.totient) →
    ∃ m : ℕ, 0 < m ∧ m + n ∣ m.totient * n.totient

def H2 : Prop :=
  ∀ n : ℕ, 1180 < n → Squarefree n → 2 * n.totient ≤ n + 2 →
    (∀ t : ℕ, t ∣ (n.gcd n.totient).totient → n < t * n.totient → 2 * n < t * n.totient) →
    ∃ m : ℕ, 0 < m ∧ m + n ∣ m.totient * n.totient

theorem main : H1 → H2 → OMA.R_oeis_a248007_R1_H1_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1180
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a248007_R1_H1_R1_H2_R1
