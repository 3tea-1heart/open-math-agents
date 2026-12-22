import OMAReductions.R_mo_104812_R1

namespace OMA.R_mo_104812_R1_H2_R1

open OMA.S_mo_104812

/-- Improper ideal case `I = ⊤ ∨ J = ⊤`: `I ⊔ J = ⊤ = sInf ∅` is the empty intersection of maximal ideals. -/
def H1 : Prop :=
  ∀ (X : Type) [TopologicalSpace X], ¬ CompactSpace X → ∀ I J : Ideal C(X, ℝ),
    (I = ⊤ ∨ J = ⊤) → IsInfOfMaximal I → IsInfOfMaximal J → IsInfOfMaximal (I ⊔ J)

/-- Proper strongly `z`-ideal pairs `I ≠ ⊤ ∧ J ≠ ⊤` on noncompact spaces. -/
def H2 : Prop :=
  ∀ (X : Type) [TopologicalSpace X], ¬ CompactSpace X → ∀ I J : Ideal C(X, ℝ),
    (I ≠ ⊤ ∧ J ≠ ⊤) → IsInfOfMaximal I → IsInfOfMaximal J → IsInfOfMaximal (I ⊔ J)

theorem main : H1 → H2 → OMA.R_mo_104812_R1.H2 := by
  classical
  intro h1 h2 X _ hnc I J hI hJ
  by_cases htop : I = ⊤ ∨ J = ⊤
  · exact h1 X hnc I J htop hI hJ
  · exact h2 X hnc I J (not_or.mp htop) hI hJ

end OMA.R_mo_104812_R1_H2_R1
