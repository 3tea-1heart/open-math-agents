import OMAReductions.R_wp_is_every_finitely_presented_periodic_group_finite_R1_H2_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_wp_is_every_finitely_presented_periodic_group_finite_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 300 → ∀ (R : Finset (FreeGroup (Fin n))), 2 ≤ n → R.Nonempty →
    IsMulTorsion (PresentedGroup (R : Set (FreeGroup (Fin n)))) →
    ∃ N : Subgroup (PresentedGroup (R : Set (FreeGroup (Fin n)))),
      N.FiniteIndex ∧ Group.IsSolvable N

def H2 : Prop :=
  ∀ (n : ℕ), 300 < n → ∀ (R : Finset (FreeGroup (Fin n))), 2 ≤ n → R.Nonempty →
    IsMulTorsion (PresentedGroup (R : Set (FreeGroup (Fin n)))) →
    ∃ N : Subgroup (PresentedGroup (R : Set (FreeGroup (Fin n)))),
      N.FiniteIndex ∧ Group.IsSolvable N

theorem main : H1 → H2 → OMA.R_wp_is_every_finitely_presented_periodic_group_finite_R1_H2_R1.H2 := by
  intro h1 h2 n
  by_cases h : n ≤ 300
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_wp_is_every_finitely_presented_periodic_group_finite_R1_H2_R1_H2_R1
