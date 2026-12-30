import OMAReductions.R_mo_50661_R1

/-!
Split H2 by 0 < W.Δ vs W.Δ ≤ 0.
-/

namespace OMA.R_mo_50661_R1_H2_R1

def H1 : Prop :=
  ∀ (W : WeierstrassCurve ℚ), 0 < W.Δ → OMA.S_mo_50661.IsGlobalMinimal W →
    4 ≤ (OMA.S_mo_50661.integralPoints W).ncard →
    (OMA.S_mo_50661.integralPoints W).Finite →
    ∃ W' : WeierstrassCurve ℚ, OMA.S_mo_50661.IsGlobalMinimal W' ∧
      (OMA.S_mo_50661.integralPoints W).ncard < (OMA.S_mo_50661.integralPoints W').ncard ∧
      (OMA.S_mo_50661.integralPoints W').Finite

def H2 : Prop :=
  ∀ (W : WeierstrassCurve ℚ), W.Δ ≤ 0 → OMA.S_mo_50661.IsGlobalMinimal W →
    4 ≤ (OMA.S_mo_50661.integralPoints W).ncard →
    (OMA.S_mo_50661.integralPoints W).Finite →
    ∃ W' : WeierstrassCurve ℚ, OMA.S_mo_50661.IsGlobalMinimal W' ∧
      (OMA.S_mo_50661.integralPoints W).ncard < (OMA.S_mo_50661.integralPoints W').ncard ∧
      (OMA.S_mo_50661.integralPoints W').Finite

theorem main : H1 → H2 → OMA.R_mo_50661_R1.H2 := by
  intro h1 h2 W
  by_cases h : 0 < W.Δ
  · exact h1 W h
  · exact h2 W (not_lt.mp h)

end OMA.R_mo_50661_R1_H2_R1
