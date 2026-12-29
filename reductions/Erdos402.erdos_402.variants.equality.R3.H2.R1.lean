import OMAReductions.R_Erdos402_erdos_402_variants_equality_R3

/-!
Split H2 at A.card = 10.
-/

namespace OMA.R_Erdos402_erdos_402_variants_equality_R3_H2_R1

def H1 : Prop :=
  ∀ (A : Finset ℕ), A.card ≤ 10 → 0 ∉ A → A.Nonempty → A.gcd id = 1 →
    (∀ a ∈ A, ∀ b ∈ A, (a / A.card : ℚ) ≤ a.gcd b) →
    (¬ ∃ b ∈ A, ∀ a ∈ A, Nat.Coprime a b) →
    A = (Finset.Icc 1 A.card).image ((Finset.Icc 1 A.card).lcm id / ·) ∨
    A = {2, 3, 4, 6}

def H2 : Prop :=
  ∀ (A : Finset ℕ), 10 < A.card → 0 ∉ A → A.Nonempty → A.gcd id = 1 →
    (∀ a ∈ A, ∀ b ∈ A, (a / A.card : ℚ) ≤ a.gcd b) →
    (¬ ∃ b ∈ A, ∀ a ∈ A, Nat.Coprime a b) →
    A = (Finset.Icc 1 A.card).image ((Finset.Icc 1 A.card).lcm id / ·) ∨
    A = {2, 3, 4, 6}

theorem main : H1 → H2 → OMA.R_Erdos402_erdos_402_variants_equality_R3.H2 := by
  intro h1 h2 A
  by_cases h : A.card ≤ 10
  · exact h1 A h
  · exact h2 A (Nat.lt_of_not_ge h)

end OMA.R_Erdos402_erdos_402_variants_equality_R3_H2_R1
