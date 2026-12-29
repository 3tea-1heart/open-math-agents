import OMAReductions.R_oeis_a006667_R1_H1_R1_H2_R1

-- Step oeis-a006667.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a006667.R1.H1.R1.H2.R1
-- Credit: @koganei
-- H1 := ∀ n j : ℕ, 300 < n → n ≤ 600 → 2 ≤ n → n * 6^n ≤ 2^(j+5) →     (2^(j+5))^4 ≤ (n * 6^n)^4 * (n+1) → OMA.S_oeis_a006667.T^[j] n ≠ 5

def OMA_c (x : ℕ) : Bool := x == 1 || x == 2 || x == 4

theorem OMA_cyc : ∀ m x, OMA_c x = true → OMA_c (OMA.S_oeis_a006667.T^[m] x) = true
  | 0, _, h => h
  | m + 1, x, h => by
    rw [Function.iterate_succ_apply]
    apply OMA_cyc m
    simp only [OMA_c, Bool.or_eq_true, beq_iff_eq] at h ⊢
    rcases h with (rfl | rfl) | rfl <;> decide

theorem OMA_all : (List.range' 301 300).all (fun n => OMA_c (OMA.S_oeis_a006667.T^[200] n)) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a006667_R1_H1_R1_H2_R1.H1 := by
  intro n j h1 h2 _ hj _
  have hj200 : 200 ≤ j := by
    by_contra hlt
    have h3 : 2 ^ (j + 5) ≤ 2 ^ 204 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h6 : 6 ^ 301 ≤ 6 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h7 : 6 ^ n ≤ n * 6 ^ n := Nat.le_mul_of_pos_left _ (by omega)
    have h8 : (2:ℕ) ^ 204 < 6 ^ 301 := by decide +kernel
    exact absurd (h8.trans_le (h6.trans (h7.trans (hj.trans h3)))) (lt_irrefl _)
  have hc := List.all_eq_true.mp OMA_all n (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  rw [← Nat.sub_add_cancel hj200, Function.iterate_add_apply]
  intro h5
  have h := OMA_cyc (j - 200) _ hc
  rw [h5] at h
  exact absurd h (by decide)

