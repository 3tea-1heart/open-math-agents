import OMAReductions.R_mo_195995_R1_H2_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_mo_195995_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (n M : ℕ), n ≤ 300 → ∀ (c : Fin n → ℕ), 0 < M →
    (∀ p : ℕ, p.Prime → ∃ t : ℕ, ∀ i, ¬ p ∣ M * t + c i) →
    Set.Infinite {t : ℕ | ∀ i, (M * t + c i).Prime}

def H2 : Prop :=
  ∀ (n M : ℕ), 300 < n → ∀ (c : Fin n → ℕ), 0 < M →
    (∀ p : ℕ, p.Prime → ∃ t : ℕ, ∀ i, ¬ p ∣ M * t + c i) →
    Set.Infinite {t : ℕ | ∀ i, (M * t + c i).Prime}

theorem main : H1 → H2 → OMA.R_mo_195995_R1_H2_R1.H2 := by
  intro h1 h2 n M
  by_cases h : n ≤ 300
  · exact h1 n M h
  · exact h2 n M (Nat.lt_of_not_ge h)

end OMA.R_mo_195995_R1_H2_R1_H2_R1
