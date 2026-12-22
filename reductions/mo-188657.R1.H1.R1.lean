import OMAReductions.R_mo_188657_R1

namespace OMA.R_mo_188657_R1_H1_R1

open OMA.S_mo_188657

/-- Trivial isometry `f = id`: every point of the nonempty space `X` is fixed. -/
def H1 : Prop :=
  ∀ (X : Type) [MetricSpace X] [CompleteSpace X] [Nonempty X],
    UniquelyGeodesic X → ∀ f : X → X, f = id → Isometry f → ∀ p : ℕ, p.Prime → Odd p →
      f^[p] = id → ∃ x, f x = x

/-- Non-identity odd-prime-order isometries `f ≠ id`. -/
def H2 : Prop :=
  ∀ (X : Type) [MetricSpace X] [CompleteSpace X] [Nonempty X],
    UniquelyGeodesic X → ∀ f : X → X, f ≠ id → Isometry f → ∀ p : ℕ, p.Prime → Odd p →
      f^[p] = id → ∃ x, f x = x

theorem main : H1 → H2 → OMA.R_mo_188657_R1.H1 := by
  classical
  intro h1 h2 X _ _ _ hug f hiso p hp hodd hfp
  by_cases hid : f = id
  · exact h1 X hug f hid hiso p hp hodd hfp
  · exact h2 X hug f hid hiso p hp hodd hfp

end OMA.R_mo_188657_R1_H1_R1
