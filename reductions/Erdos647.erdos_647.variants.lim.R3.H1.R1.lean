import OMAReductions.R_Erdos647_erdos_647_variants_lim_R3

/-!
Split H1 at B = 300.
-/

namespace OMA.R_Erdos647_erdos_647_variants_lim_R3_H1_R1

open ArithmeticFunction.sigma Filter

def H1 : Prop :=
  ∀ B : ℕ, B ≤ 300 → ∃ R : ℕ, ∀ r ≥ R,
    (∀ j < r, j + j.divisors.card < r + r.divisors.card) → B ≤ r.divisors.card

def H2 : Prop :=
  ∀ B : ℕ, 300 < B → ∃ R : ℕ, ∀ r ≥ R,
    (∀ j < r, j + j.divisors.card < r + r.divisors.card) → B ≤ r.divisors.card

theorem main : H1 → H2 → OMA.R_Erdos647_erdos_647_variants_lim_R3.H1 := by
  intro h1 h2 B
  by_cases hle : B ≤ 300
  · exact h1 B hle
  · exact h2 B (by omega)

end OMA.R_Erdos647_erdos_647_variants_lim_R3_H1_R1
