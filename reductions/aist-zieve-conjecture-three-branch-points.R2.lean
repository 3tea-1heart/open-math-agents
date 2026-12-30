import OMAStatements.S_aist_zieve_conjecture_three_branch_points

-- Reduction aist-zieve-conjecture-three-branch-points.R2 of Zieve's realizability conjecture for branched covers of the sphere: three branch points
-- Credit: @adavidzh

namespace OMA.R_aist_zieve_conjecture_three_branch_points_R2
open OMA.S_aist_zieve_conjecture_three_branch_points

/-- Even residues. -/
def H1 : Prop :=
  ∀ (d : ℕ), d % 2 = 0 → 2 ≤ d → ∀ a b c : Multiset ℕ,
    Branch d a → Branch d b → Branch d c →
    (∃ h : ℕ, (d - a.card) + (d - b.card) + (d - c.card) = 2 * (d + h - 1)) →
    ((1 - 1 / (a.lcm : ℚ)) + (1 - 1 / (b.lcm : ℚ)) + (1 - 1 / (c.lcm : ℚ)) ≠ 2) →
    ∃ x y z : Equiv.Perm (Fin d), fullCycleType x = a ∧ fullCycleType y = b ∧
      fullCycleType z = c ∧ x * y * z = 1 ∧ Transitive x y z

/-- Odd residues. -/
def H2 : Prop :=
  ∀ (d : ℕ), d % 2 ≠ 0 → 2 ≤ d → ∀ a b c : Multiset ℕ,
    Branch d a → Branch d b → Branch d c →
    (∃ h : ℕ, (d - a.card) + (d - b.card) + (d - c.card) = 2 * (d + h - 1)) →
    ((1 - 1 / (a.lcm : ℚ)) + (1 - 1 / (b.lcm : ℚ)) + (1 - 1 / (c.lcm : ℚ)) ≠ 2) →
    ∃ x y z : Equiv.Perm (Fin d), fullCycleType x = a ∧ fullCycleType y = b ∧
      fullCycleType z = c ∧ x * y * z = 1 ∧ Transitive x y z

theorem main : H1 → H2 →
    type_of% @OMA.S_aist_zieve_conjecture_three_branch_points.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro d
  by_cases hc : d % 2 = 0
  · exact @h1 d hc
  · exact @h2 d hc

end OMA.R_aist_zieve_conjecture_three_branch_points_R2
