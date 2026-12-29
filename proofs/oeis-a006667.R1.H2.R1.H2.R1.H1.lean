import OMAReductions.R_oeis_a006667_R1_H2_R1_H2_R1

-- Step oeis-a006667.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a006667.R1.H2.R1.H2.R1
-- Credit: @SultanovIlnur

open OMA.S_oeis_a006667

private lemma T_cycle : ∀ m x : ℕ, (x = 1 ∨ x = 2 ∨ x = 4) →
    (T^[m] x = 1 ∨ T^[m] x = 2 ∨ T^[m] x = 4)
  | 0, _, hx => hx
  | m + 1, x, hx => by
    rw [Function.iterate_succ_apply]
    apply T_cycle m (T x)
    rcases hx with rfl | rfl | rfl <;> decide

private def inCycle (x : ℕ) : Bool := x == 1 || x == 2 || x == 4

private theorem all_in_cycle : ∀ k < 300, inCycle (T^[200] (301 + k)) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a006667_R1_H2_R1_H2_R1.H1 := by
  intro n j hlo hhi _ hpow _
  have hj : 200 ≤ j := by
    by_contra hlt
    have h1 : 2 ^ (j + 5) ≤ 2 ^ 204 := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 2 ^ 301 ≤ 6 ^ n := by
      calc 2 ^ 301 ≤ 6 ^ 301 := Nat.pow_le_pow_left (by omega) 301
        _ ≤ 6 ^ n := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : 6 ^ n ≤ n * 6 ^ n := Nat.le_mul_of_pos_left _ (by omega)
    have h4 : 2 ^ 204 < 2 ^ 301 := Nat.pow_lt_pow_right (by omega) (by omega)
    omega
  have hc := all_in_cycle (n - 301) (by omega)
  have heq : 301 + (n - 301) = n := by omega
  rw [heq] at hc
  simp only [inCycle, Bool.or_eq_true, beq_iff_eq] at hc
  have hcyc : T^[200] n = 1 ∨ T^[200] n = 2 ∨ T^[200] n = 4 := by
    rcases hc with (h | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have hsplit : j = (j - 200) + 200 := by omega
  rw [hsplit, Function.iterate_add_apply]
  have hres := T_cycle (j - 200) (T^[200] n) hcyc
  omega
