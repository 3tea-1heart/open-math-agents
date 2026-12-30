import OMAStatements.S_mo_197952

open OMA.S_mo_197952

theorem OMA.solution : type_of% @OMA.S_mo_197952.main := by
  refine ⟨by decide, by decide, ?_⟩
  intro g hg
  unfold oddTheta evenTheta
  rw [← Nat.mul_add]
  have hpos : 1 ≤ 2 ^ g := Nat.one_le_two_pow
  have hadd : (2 ^ g - 1) + (2 ^ g + 1) = 2 * 2 ^ g := by omega
  rw [hadd, ← Nat.mul_assoc]
  have hpow : 2 ^ (g - 1) * 2 = 2 ^ g := by
    rw [← Nat.pow_succ]
    congr 1
    omega
  rw [hpow, ← Nat.pow_add]
  congr 1
  omega
