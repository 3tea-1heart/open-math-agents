import OMAReductions.R_oeis_a377027_R2_H2_R1

/-!
Split H2 at a 0 = 300.
-/

namespace OMA.R_oeis_a377027_R2_H2_R1_H2_R1

open OMA.S_oeis_a377027 OMA.R_oeis_a377027_R2

def H1 : Prop :=
  ∀ a : ℕ → ℕ, a 0 ≤ 300 → IsA377027 a → ∃ C₂ : ℕ, ∀ M : ℕ,
    M ≤ 6 * ((Finset.Ioc M (2 * M)).filter (fun j => a j = 1)).card + C₂

def H2 : Prop :=
  ∀ a : ℕ → ℕ, 300 < a 0 → IsA377027 a → ∃ C₂ : ℕ, ∀ M : ℕ,
    M ≤ 6 * ((Finset.Ioc M (2 * M)).filter (fun j => a j = 1)).card + C₂

theorem main : H1 → H2 → OMA.R_oeis_a377027_R2_H2_R1.H2 := by
  intro h1 h2 a
  by_cases h : a 0 ≤ 300
  · exact h1 a h
  · exact h2 a (Nat.lt_of_not_ge h)

end OMA.R_oeis_a377027_R2_H2_R1_H2_R1
