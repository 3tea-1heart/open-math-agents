import OMAStatements.S_oeis_a004395

-- Credit: @ivillar (original proof).
open OMA.S_oeis_a004395 in
theorem OMA.solution : type_of% @OMA.S_oeis_a004395.main := by
  intro n hn
  obtain ⟨k,rfl|rfl|rfl⟩ : ∃ k, n=3*k+4 ∨ n=3*k+5 ∨ n=3*k+6 := ⟨(n-4)/3,by omega⟩ <;>
    simp (disch := decide) only [Nat.add_sub_assoc,Nat.reduceSub,a,
      show ∀ k i : ℕ, (2*(3*k+i)+3)/3=2*k+(2*i+3)/3 by omega,
      show ∀ k : ℕ, (2*(3*k)+3)/3=2*k+1 by omega,Nat.reduceDiv,Nat.cast_add,Nat.cast_mul] <;> ring
