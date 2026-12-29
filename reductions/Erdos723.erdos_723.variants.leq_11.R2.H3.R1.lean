import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R2

/-!
Split H3 by Fintype.card P ≤ 10 vs 10 < Fintype.card P.
-/

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R2_H3_R1

open Configuration

def H1 : Prop :=
  ∀ {P L : Type} [Membership P L] [Fintype P] [Fintype L], Fintype.card P ≤ 10 → ∀ pp : ProjectivePlane P L, pp.order = 10 → False

def H2 : Prop :=
  ∀ {P L : Type} [Membership P L] [Fintype P] [Fintype L], 10 < Fintype.card P → ∀ pp : ProjectivePlane P L, pp.order = 10 → False

theorem main : H1 → H2 → OMA.R_Erdos723_erdos_723_variants_leq_11_R2.H3 := by
  intro h1 h2 P L _ _ _
  by_cases h : Fintype.card P ≤ 10
  · exact h1  h
  · exact h2  (Nat.lt_of_not_ge h)

end OMA.R_Erdos723_erdos_723_variants_leq_11_R2_H3_R1
