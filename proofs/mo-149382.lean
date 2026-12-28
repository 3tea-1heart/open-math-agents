import OMAStatements.S_mo_149382

open OMA.S_mo_149382

theorem OMA.solution : type_of% @OMA.S_mo_149382.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro d hd
    have h6 : d ^ 6 = d ^ 4 * d ^ 2 := by rw [← Nat.pow_add]
    rw [h6]
    have h2 : 1 ≤ d ^ 2 := Nat.one_le_pow 2 d hd
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (d ^ 4) h2
  · intro d L
    unfold factoringBound
    exact Nat.le_add_left _ _
  · intro d1 d2 L1 L2 hd hL
    unfold factoringBound
    have h6 : d1 ^ 6 ≤ d2 ^ 6 := Nat.pow_le_pow_left hd 6
    have h4 : d1 ^ 4 ≤ d2 ^ 4 := Nat.pow_le_pow_left hd 4
    have h2 : L1 ^ 2 ≤ L2 ^ 2 := Nat.pow_le_pow_left hL 2
    have hmul : d1 ^ 4 * L1 ^ 2 ≤ d2 ^ 4 * L2 ^ 2 := Nat.mul_le_mul h4 h2
    omega
