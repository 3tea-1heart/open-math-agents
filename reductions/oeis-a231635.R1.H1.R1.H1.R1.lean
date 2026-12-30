import OMAReductions.R_oeis_a231635_R1_H1_R1

/-!
Bisect H1 band (100, 400] at n = 250.
-/

namespace OMA.R_oeis_a231635_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, 100 < n → n ≤ 250 → (∀ d : ℕ, d ∣ n → d < n → ¬ Nat.Prime ((n - d) + 1)) →
    ∃ m : ℕ, m ∣ n ∧ ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ m ∧ k.Coprime m ∧
      Nat.Prime (n / m * k * (m - k) + 1)

def H2 : Prop :=
  ∀ n : ℕ, 250 < n → n ≤ 400 → (∀ d : ℕ, d ∣ n → d < n → ¬ Nat.Prime ((n - d) + 1)) →
    ∃ m : ℕ, m ∣ n ∧ ∃ k : ℕ, 2 ≤ k ∧ 2 * k ≤ m ∧ k.Coprime m ∧
      Nat.Prime (n / m * k * (m - k) + 1)

theorem main : H1 → H2 → OMA.R_oeis_a231635_R1_H1_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 250
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a231635_R1_H1_R1_H1_R1
