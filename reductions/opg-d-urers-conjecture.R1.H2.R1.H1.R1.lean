import OMAReductions.R_opg_d_urers_conjecture_R1_H2_R1

/-!
Split H1 at S.card = 10.
-/

namespace OMA.R_opg_d_urers_conjecture_R1_H2_R1_H1_R1

open OMA.S_opg_d_urers_conjecture Set

def H1 : Prop :=
  ∀ S : Finset E3, S.card ≤ 10 → 6 ≤ S.card → S.card ≤ 7 →
    (0 : E3) ∈ interior (convexHull ℝ (S : Set E3)) →
    (∀ x ∈ S, x ∉ convexHull ℝ ((S : Set E3) \ {x})) →
    HasNonOverlappingEdgeUnfolding (convexHull ℝ (S : Set E3))

def H2 : Prop :=
  ∀ S : Finset E3, 10 < S.card → 6 ≤ S.card → S.card ≤ 7 →
    (0 : E3) ∈ interior (convexHull ℝ (S : Set E3)) →
    (∀ x ∈ S, x ∉ convexHull ℝ ((S : Set E3) \ {x})) →
    HasNonOverlappingEdgeUnfolding (convexHull ℝ (S : Set E3))

theorem main : H1 → H2 → OMA.R_opg_d_urers_conjecture_R1_H2_R1.H1 := by
  intro h1 h2 S
  by_cases h : S.card ≤ 10
  · exact h1 S h
  · exact h2 S (Nat.lt_of_not_ge h)

end OMA.R_opg_d_urers_conjecture_R1_H2_R1_H1_R1
