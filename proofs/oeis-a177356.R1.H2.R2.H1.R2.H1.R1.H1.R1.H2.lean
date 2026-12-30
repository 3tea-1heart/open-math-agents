import OMAReductions.R_oeis_a177356_R1_H2_R2_H1_R2_H1_R1_H1_R1

/-!
Take the first power whose square reaches 4m. Its index is at most m,
and the preceding power bounds the possible overshoot without real logarithms.
-/

-- Credit: @qwe75983 with OpenAI Codex

theorem OMA.solution : OMA.R_oeis_a177356_R1_H2_R2_H1_R2_H1_R1_H1_R1.H2 := by
  intro b m x hb hm hx
  have growth (n : ℕ) : 2*n + 1 ≤ b^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      nlinarith [Nat.mul_le_mul ih hb]
  have bound : 4*m ≤ (b^m)^2 := by
    have h := growth m
    nlinarith [Nat.mul_le_mul h h]
  have ex : ∃ j : ℕ, 4*m ≤ (b^j)^2 := ⟨m, bound⟩
  let L := Nat.find ex
  have hL : 4*m ≤ (b^L)^2 := Nat.find_spec ex
  have hLm : L ≤ m := Nat.find_min' ex bound
  refine ⟨L, ?_, ?_⟩
  · calc
      (m+L)^2 ≤ (m+m)^2 := by gcongr
      _ = m*(4*m) := by ring
      _ ≤ m*(b^L)^2 := Nat.mul_le_mul_left _ hL
  · have hpos : 0 < L := by
      by_contra! hz
      rw [show L = 0 by omega, pow_zero, one_pow] at hL
      omega
    have prev : (b^(L-1))^2 < 4*m := lt_of_not_ge (Nat.find_min ex
      (show L-1 < L by omega))
    have hsq : (x*b^L)^2 < m^2 := by
      apply Nat.lt_of_mul_lt_mul_left (a := 4)
      calc
        4*(x*b^L)^2 = (2*b*x)^2*(b^(L-1))^2 := by
          conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ b]
          ring
        _ < m*(4*m) := Nat.mul_lt_mul_of_lt_of_lt hx prev
        _ = 4*m^2 := by ring
    nlinarith
