import OMAStatements.S_oeis_a007857

-- Credit: @ivillar (original proof).
open OMA.S_oeis_a007857 in
theorem OMA.solution : type_of% @OMA.S_oeis_a007857.main := by
  intro n hn
  obtain ⟨k,rfl⟩ : ∃ k, n=k+4 := ⟨n-4,by omega⟩
  simp only [a, show ∀ k : ℕ, k+4-1=k+3 by omega,
    show ∀ k : ℕ, k+4-2=k+2 by omega, show ∀ k : ℕ, k+4-3=k+1 by omega,
    show ∀ k : ℕ, k+3-1=k+2 by omega, show ∀ k : ℕ, k+2-1=k+1 by omega,
    Nat.add_sub_cancel]
  simp (disch := omega) only [Nat.cast_choose]
  simp only [show ∀ m : ℕ, 3*m-m=2*m by omega, show ∀ m : ℕ, 2*m-m=m by omega]
  simp only [Nat.mul_add,Nat.reduceMul,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
  field_simp
  ring
