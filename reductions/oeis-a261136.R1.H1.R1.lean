import OMAReductions.R_oeis_a261136_R1

/-!
Split H1 at s = 0.
-/

namespace OMA.R_oeis_a261136_R1_H1_R1

def H1 : Prop :=
  ∀ s t : ℤ, s ≤ 0 → (s = 1 ∨ s = -1) → (t = 1 ∨ t = -1) → ∀ r : ℚ, 0 < r →
    ∃ m : ℕ, (0 < m ∧ ∃ p : ℕ, p.Prime ∧
        ((Nat.nth Nat.Prime (Nat.nth Nat.Prime (m - 1) - 1) : ℤ) + s * (Nat.nth Nat.Prime (m - 1) : ℤ) + t
          = (Nat.nth Nat.Prime (p - 1) : ℤ))) ∧
      ∃ n : ℕ, (0 < n ∧ ∃ p : ℕ, p.Prime ∧
        ((Nat.nth Nat.Prime (Nat.nth Nat.Prime (n - 1) - 1) : ℤ) + s * (Nat.nth Nat.Prime (n - 1) : ℤ) + t
          = (Nat.nth Nat.Prime (p - 1) : ℤ))) ∧ r = (m : ℚ) / n

def H2 : Prop :=
  ∀ s t : ℤ, 0 < s → (s = 1 ∨ s = -1) → (t = 1 ∨ t = -1) → ∀ r : ℚ, 0 < r →
    ∃ m : ℕ, (0 < m ∧ ∃ p : ℕ, p.Prime ∧
        ((Nat.nth Nat.Prime (Nat.nth Nat.Prime (m - 1) - 1) : ℤ) + s * (Nat.nth Nat.Prime (m - 1) : ℤ) + t
          = (Nat.nth Nat.Prime (p - 1) : ℤ))) ∧
      ∃ n : ℕ, (0 < n ∧ ∃ p : ℕ, p.Prime ∧
        ((Nat.nth Nat.Prime (Nat.nth Nat.Prime (n - 1) - 1) : ℤ) + s * (Nat.nth Nat.Prime (n - 1) : ℤ) + t
          = (Nat.nth Nat.Prime (p - 1) : ℤ))) ∧ r = (m : ℚ) / n

theorem main : H1 → H2 → OMA.R_oeis_a261136_R1.H1 := by
  intro h1 h2 s t
  rcases le_or_gt s 0 with hle | hgt
  · exact h1 s t hle
  · exact h2 s t hgt

end OMA.R_oeis_a261136_R1_H1_R1
