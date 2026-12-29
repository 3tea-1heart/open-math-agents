import OMAReductions.R_oeis_a141399_R1_H2_R1

/-!
Bisect H1 at D = 150.
-/

namespace OMA.R_oeis_a141399_R1_H2_R1_H1_R1

open OMA.S_oeis_a141399
open Pell

def H1 : Prop :=
  ∀ D : ℕ, D ≤ 150 → D ∣ 6*(S_oeis_a141399.primorial 29)^2 →
    ∀ u : Solution₁ (D : ℤ), IsFundamental u → Odd u.x →
      (∀ p : ℕ, p.Prime → (p : ℤ) ∣ u.y → (p : ℤ) ∣ D) →
      u.x < 572990042167693644135641

def H2 : Prop :=
  ∀ D : ℕ, 150 < D → D ≤ 300 → D ∣ 6*(S_oeis_a141399.primorial 29)^2 →
    ∀ u : Solution₁ (D : ℤ), IsFundamental u → Odd u.x →
      (∀ p : ℕ, p.Prime → (p : ℤ) ∣ u.y → (p : ℤ) ∣ D) →
      u.x < 572990042167693644135641

theorem main : H1 → H2 → OMA.R_oeis_a141399_R1_H2_R1.H1 := by
  intro h1 h2 D hhi
  by_cases h : D ≤ 150
  · exact h1 D h
  · exact h2 D (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a141399_R1_H2_R1_H1_R1
