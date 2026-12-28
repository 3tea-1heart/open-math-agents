import OMAStatements.S_mo_118028

open OMA.S_mo_118028

private theorem nat_sq_mod_two (a : Nat) : (a * a) % 2 = a % 2 := by
  rw [Nat.mul_mod]
  have h : a % 2 = 0 ∨ a % 2 = 1 := by omega
  rcases h with h0 | h1
  · simp [h0]
  · simp [h1]

private theorem sum_sq_parity (l : List Nat) : sumSqNat l % 2 = sumNat l % 2 := by
  induction l with
  | nil => simp [sumSqNat, sumNat]
  | cons a t ih =>
    simp only [sumSqNat, sumNat]
    have ha := nat_sq_mod_two a
    omega

private theorem sol_mo_118028 : NilpotentOrbitCodimEven := by
  intro l
  dsimp only
  have h1 := sum_sq_parity l
  have h2 := nat_sq_mod_two (sumNat l)
  exact ⟨h1, by omega⟩

theorem OMA.solution : type_of% @OMA.S_mo_118028.main := by
  exact sol_mo_118028
