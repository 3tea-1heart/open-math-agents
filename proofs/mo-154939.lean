import OMAStatements.S_mo_154939

open Equiv Equiv.Perm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_154939.main := by
  constructor
  · intro k hk σ c₁ c₂ hσ h₁ h₂ he
    have h := congrArg sign he
    rw [map_mul, sign_of_cycleType' c₁, sign_of_cycleType' c₂,
      sign_of_cycleType' σ, h₁, h₂, hσ] at h
    simp [pow_mul, hk.neg_one_pow] at h
  · decide
