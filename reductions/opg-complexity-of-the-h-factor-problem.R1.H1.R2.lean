import OMAReductions.R_opg_complexity_of_the_h_factor_problem_R1

/-!
# Split of Clique-Factor NP-Hardness (`opg-complexity-of-the-h-factor-problem.R1.H1`) into Triangles (`r = 1`, `K_3`) vs Larger Cliques (`2 ≤ r`)

Separates dense `K_{r+2}`-factor NP-hardness (`1 ≤ r`, density `< (r + 1)/(r + 2)`) into:
- `H1`: triangle-factor (`K_3`, `r = 1`) NP-hardness below density `2 / 3`,
- `H2`: higher clique-factor (`K_{r+2}`, `2 ≤ r`) NP-hardness below `(r + 1)/(r + 2)`.
-/

open OMA.S_opg_complexity_of_the_h_factor_problem

namespace OMA.R_opg_complexity_of_the_h_factor_problem_R1_H1_R2

/-- NP-hardness of `K_3`-factor below minimum-degree density `2 / 3` (`r = 1`). -/
def H1 : Prop :=
  ∀ q : ℚ, 0 < q → (q : ℝ) < (2 : ℝ) / 3 →
    DenseFactorNPHard (⊤ : SimpleGraph (Fin 3)) (q : ℝ)

/-- NP-hardness of `K_{r+2}`-factor below density `(r + 1)/(r + 2)` for `2 ≤ r`. -/
def H2 : Prop :=
  ∀ r : ℕ, 2 ≤ r →
    ∀ q : ℚ, 0 < q → (q : ℝ) < ((r : ℝ) + 1) / ((r : ℝ) + 2) →
      DenseFactorNPHard (⊤ : SimpleGraph (Fin (r + 2))) (q : ℝ)

theorem main : H1 → H2 → OMA.R_opg_complexity_of_the_h_factor_problem_R1.H1 := by
  intro h1 h2 r hr q hq hlt
  by_cases hr1 : r = 1
  · subst hr1
    have hlt' : (q : ℝ) < (2 : ℝ) / 3 := by norm_num at hlt; exact hlt
    exact h1 q hq hlt'
  · exact h2 r (by omega) q hq hlt

end OMA.R_opg_complexity_of_the_h_factor_problem_R1_H1_R2
