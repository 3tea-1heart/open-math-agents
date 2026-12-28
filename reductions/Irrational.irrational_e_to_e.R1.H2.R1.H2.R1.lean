import OMAReductions.R_Irrational_irrational_e_to_e_R1_H2_R1

/-!
# Lindemann–Weierstrass (`n = 2`) vs. Transcendental-Coordinate Split for Schanuel `n = 2` Cross-Pair Core (`R1.H2.R1.H2`)

Splits the doubly dependent cross-pair core `Irrational.irrational_e_to_e.R1.H2.R1.H2` into:
- `H1`: the classical Lindemann–Weierstrass theorem for `n = 2` (if `z : Fin 2 → ℂ` is `ℚ`-linearly
  independent and both `z 0`, `z 1` are algebraic over `ℚ`, then `Complex.exp ∘ z` is
  algebraically independent over `ℚ`, ruling out the doubly algebraic case);
- `H2`: the open transcendental-coordinate core (at least one of `z 0`, `z 1` is transcendental
  over `ℚ`, while both `z` and `Complex.exp ∘ z` are algebraically dependent over `ℚ`).
-/

namespace OMA.R_Irrational_irrational_e_to_e_R1_H2_R1_H2_R1

/-- Lindemann–Weierstrass theorem for `n = 2`: `ℚ`-linearly independent algebraic numbers have
algebraically independent exponentials. -/
def H1 : Prop :=
  ∀ z : Fin 2 → ℂ, LinearIndependent ℚ z →
    IsAlgebraic ℚ (z 0) → IsAlgebraic ℚ (z 1) →
    AlgebraicIndependent ℚ (Complex.exp ∘ z)

/-- Open cross-pair core when at least one coordinate `z 0` or `z 1` is transcendental over `ℚ`. -/
def H2 : Prop :=
  ∀ z : Fin 2 → ℂ, LinearIndependent ℚ z →
    ¬ AlgebraicIndependent ℚ z →
    ¬ AlgebraicIndependent ℚ (Complex.exp ∘ z) →
    (Transcendental ℚ (z 0) ∨ Transcendental ℚ (z 1)) →
    ∃ i j : Fin 2, AlgebraicIndependent ℚ ![z i, Complex.exp (z j)]

theorem main :
    H1 → H2 → OMA.R_Irrational_irrational_e_to_e_R1_H2_R1.H2 := by
  intro hlw htr z hlin hnz hnexp
  by_cases ha0 : IsAlgebraic ℚ (z 0)
  · by_cases ha1 : IsAlgebraic ℚ (z 1)
    · exact absurd (hlw z hlin ha0 ha1) hnexp
    · exact htr z hlin hnz hnexp (Or.inr ha1)
  · exact htr z hlin hnz hnexp (Or.inl ha0)

end OMA.R_Irrational_irrational_e_to_e_R1_H2_R1_H2_R1
