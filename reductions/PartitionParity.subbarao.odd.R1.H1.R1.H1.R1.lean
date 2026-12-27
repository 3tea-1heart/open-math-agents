import OMAReductions.R_PartitionParity_subbarao_odd_R1_H1_R1

/-!
Split H1 at A = 300.
-/

namespace OMA.R_PartitionParity_subbarao_odd_R1_H1_R1_H1_R1

open Filter Asymptotics Real
open scoped Classical BigOperators

def H1 : Prop :=
  ∀ (A B u r₀ : ℕ), A ≤ 300 → 3 ≤ A → 1 ≤ B → u.Coprime 6 →
    r₀ < 2 ^ A * 3 ^ B * u →
    ∃ n : ℕ, n ≡ r₀ [MOD 2 ^ A * 3 ^ B * u] ∧ Odd (Nat.partitionNumber n)

def H2 : Prop :=
  ∀ (A B u r₀ : ℕ), 300 < A → 3 ≤ A → 1 ≤ B → u.Coprime 6 →
    r₀ < 2 ^ A * 3 ^ B * u →
    ∃ n : ℕ, n ≡ r₀ [MOD 2 ^ A * 3 ^ B * u] ∧ Odd (Nat.partitionNumber n)

theorem main : H1 → H2 → OMA.R_PartitionParity_subbarao_odd_R1_H1_R1.H1 := by
  intro h1 h2 A B u r₀
  by_cases h : A ≤ 300
  · exact h1 A B u r₀ h
  · exact h2 A B u r₀ (Nat.lt_of_not_ge h)

end OMA.R_PartitionParity_subbarao_odd_R1_H1_R1_H1_R1
