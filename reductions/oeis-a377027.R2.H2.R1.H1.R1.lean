import OMAReductions.R_oeis_a377027_R2_H2_R1

/-!
Split H1 at a 0 = 300.
-/

namespace OMA.R_oeis_a377027_R2_H2_R1_H1_R1

open OMA.S_oeis_a377027 OMA.R_oeis_a377027_R2

def H1 : Prop :=
  ∀ a : ℕ → ℕ, a 0 ≤ 300 → IsA377027 a → ∃ C₁ : ℕ, ∀ M : ℕ,
    12 * ((Finset.Ioc M (2 * M)).filter (fun j => 0 < count a (2 * M) j)).card ≤ M + C₁

def H2 : Prop :=
  ∀ a : ℕ → ℕ, 300 < a 0 → IsA377027 a → ∃ C₁ : ℕ, ∀ M : ℕ,
    12 * ((Finset.Ioc M (2 * M)).filter (fun j => 0 < count a (2 * M) j)).card ≤ M + C₁

theorem main : H1 → H2 → OMA.R_oeis_a377027_R2_H2_R1.H1 := by
  intro h1 h2 a
  by_cases h : a 0 ≤ 300
  · exact h1 a h
  · exact h2 a (Nat.lt_of_not_ge h)

end OMA.R_oeis_a377027_R2_H2_R1_H1_R1
