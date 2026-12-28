import FormalConjectures.ErdosProblems.«562»

-- Reduction Erdos562.erdos_562.R2 of Erdős Problem 562
-- Credit: @adavidzh

namespace OMA.R_Erdos562_erdos_562_R2

open Combinatorics Filter Real
open scoped Asymptotics

/-- Even uniformity orders. -/
def H1 : Prop :=
  ∀ r : ℕ, Even r → 3 ≤ r →
    (fun n ↦ log^[r - 1] (hypergraphRamsey r n)) =Θ[atTop] (fun n ↦ (n : ℝ))

/-- Odd uniformity orders. -/
def H2 : Prop :=
  ∀ r : ℕ, Odd r → 3 ≤ r →
    (fun n ↦ log^[r - 1] (hypergraphRamsey r n)) =Θ[atTop] (fun n ↦ (n : ℝ))

theorem main : H1 → H2 → type_of% @Erdos562.erdos_562 := by
  intro h1 h2 r hr
  rcases Nat.even_or_odd r with he | ho
  · exact h1 r he hr
  · exact h2 r ho hr

end OMA.R_Erdos562_erdos_562_R2
