import OMAReductions.R_mo_479178_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_479178_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  let Conditions (G : Type) [Group G] [Fintype G] (x : G) : Prop :=
    10 < Fintype.card G ∧ (OMA.S_mo_479178.nonRealClasses G).ncard = 2 ∧
    orderOf x = 4 ∧ ¬ IsConj x x⁻¹ ∧ Abelianization.of x = 1 ∧
    x ^ 2 ∉ Subgroup.center G ∧ Even ({y : G | IsConj y x} : Set G).ncard

  let Counts (G : Type) [Group G] (x : G) : Prop :=
    ({g : G | IsConj (g * x * g⁻¹ * x) x} : Set G).ncard =
    ({g : G | IsConj (g * x * g⁻¹ * x) x⁻¹} : Set G).ncard

  let HasOddNormal (G : Type) [Group G] : Prop :=
    ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ Odd (Nat.card N)
  ∀ n : ℕ, (∀ (G : Type) [Group G] [Fintype G], Fintype.card G < n →
    ∀ x : G, Conditions G x → Counts G x) →
    ∀ (G : Type) [Group G] [Fintype G], Fintype.card G = n →
      ∀ x : G, Conditions G x → HasOddNormal G → Counts G x

-- The remaining groups have trivial odd core. The quotient argument in H1
-- removes all extensions by odd-order normal subgroups, multiplying both counts by the same factor.
def H2 : Prop :=
  let Conditions (G : Type) [Group G] [Fintype G] (x : G) : Prop :=
    10 < Fintype.card G ∧ (OMA.S_mo_479178.nonRealClasses G).ncard = 2 ∧
    orderOf x = 4 ∧ ¬ IsConj x x⁻¹ ∧ Abelianization.of x = 1 ∧
    x ^ 2 ∉ Subgroup.center G ∧ Even ({y : G | IsConj y x} : Set G).ncard

  let Counts (G : Type) [Group G] (x : G) : Prop :=
    ({g : G | IsConj (g * x * g⁻¹ * x) x} : Set G).ncard =
    ({g : G | IsConj (g * x * g⁻¹ * x) x⁻¹} : Set G).ncard

  let HasOddNormal (G : Type) [Group G] : Prop :=
    ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ Odd (Nat.card N)
  ∀ (G : Type) [Group G] [Fintype G], ¬ HasOddNormal G →
    ∀ x : G, Conditions G x → Counts G x

theorem main : H1 → H2 → OMA.R_mo_479178_R1_H2_R1_H2_R1.H2 := by
  classical
  intro h₁ h₂
  let Conditions (G : Type) [Group G] [Fintype G] (x : G) : Prop :=
    10 < Fintype.card G ∧ (OMA.S_mo_479178.nonRealClasses G).ncard = 2 ∧
    orderOf x = 4 ∧ ¬ IsConj x x⁻¹ ∧ Abelianization.of x = 1 ∧
    x ^ 2 ∉ Subgroup.center G ∧ Even ({y : G | IsConj y x} : Set G).ncard

  let Counts (G : Type) [Group G] (x : G) : Prop :=
    ({g : G | IsConj (g * x * g⁻¹ * x) x} : Set G).ncard =
    ({g : G | IsConj (g * x * g⁻¹ * x) x⁻¹} : Set G).ncard

  let HasOddNormal (G : Type) [Group G] : Prop :=
    ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ Odd (Nat.card N)
  have aux (n : ℕ) : ∀ (G : Type) [Group G] [Fintype G], Fintype.card G = n →
      ∀ x : G, Conditions G x → Counts G x := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro G _ _ hc x hx
      by_cases ho : HasOddNormal G
      · apply h₁ n (fun K _ _ hk => ih (Fintype.card K) hk K rfl) G hc x hx ho
      · exact h₂ G ho x hx
  intro G _ _ hsize hclasses x hx hnr hab hsq heven
  exact aux (Fintype.card G) G rfl x ⟨hsize, hclasses, hx, hnr, hab, hsq, heven⟩

end OMA.R_mo_479178_R1_H2_R1_H2_R1_H2_R1
