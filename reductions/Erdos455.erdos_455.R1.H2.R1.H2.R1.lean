import OMAReductions.R_Erdos455_erdos_455_R1_H2_R1

/-!
Split H2 at q 0 = 300.
-/

namespace OMA.R_Erdos455_erdos_455_R1_H2_R1_H2_R1

open Filter

def H1 : Prop :=
  ∀ q : ℕ → ℕ, q 0 ≤ 300 → StrictMono q → (∀ n, (q n).Prime ∧ q (n + 2) - q (n + 1) ≥ q (n + 1) - q n) →
    ∀ m : ℕ, 1 ≤ m → ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D → ∀ M : ℕ,
      m * ((Finset.range M).filter (fun n => q (n + 1) - q n ≤ D ∧ 3 ∣ q (n + 1) - q n)).card ≤ D

def H2 : Prop :=
  ∀ q : ℕ → ℕ, 300 < q 0 → StrictMono q → (∀ n, (q n).Prime ∧ q (n + 2) - q (n + 1) ≥ q (n + 1) - q n) →
    ∀ m : ℕ, 1 ≤ m → ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D → ∀ M : ℕ,
      m * ((Finset.range M).filter (fun n => q (n + 1) - q n ≤ D ∧ 3 ∣ q (n + 1) - q n)).card ≤ D

theorem main : H1 → H2 → OMA.R_Erdos455_erdos_455_R1_H2_R1.H2 := by
  intro h1 h2 q
  by_cases h : q 0 ≤ 300
  · exact h1 q h
  · exact h2 q (Nat.lt_of_not_ge h)

end OMA.R_Erdos455_erdos_455_R1_H2_R1_H2_R1
