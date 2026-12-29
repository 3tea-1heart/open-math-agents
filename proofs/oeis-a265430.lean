import OMAStatements.S_oeis_a265430

namespace OMA.S_oeis_a265430




/-- The row structure. -/
def P (t : ℕ) (j : ℤ) : Prop := 0 ≤ j ∧ j ≤ t ∧ ¬ (1 ≤ j ∧ (j + t) % 4 = 3)

lemma pattern (t : ℕ) (i : ℤ) : state t i = true ↔ P t i := by
  have step : ∀ l c r, rule l c r = true ↔
      l = true ∧ (c ≠ true ∨ r = true) ∨ l ≠ true ∧ c = true := by decide
  induction t generalizing i with
  | zero => simp [state, P]; omega
  | succ t ih =>
    rw [state, step]
    simp only [ne_eq, ih, P, Nat.cast_succ]
    omega

lemma values : a 0 = 0 ∧ a 1 = 1 ∧ a 2 = 3 ∧ a 3 = 3 ∧ a 4 = 5 := by
  decide

/-- The OFF cells of row `n` inside `-n..n`. -/
noncomputable def S (n : ℕ) : Finset ℤ :=
  (Finset.Icc (-(n : ℤ)) n).filter (fun i => i < 0 ∨ (1 ≤ i ∧ (i + n) % 4 = 3))

lemma a_eq_S (n : ℕ) : a n = (S n).card := by
  unfold a S
  congr 1
  refine Finset.filter_congr fun i hi => ?_
  rw [← Bool.not_eq_true, pattern]
  simp only [Finset.mem_Icc] at hi
  unfold P
  omega

lemma S_succ4 (n : ℕ) : S (n + 4) = S n ∪ (Finset.Icc (-((n : ℤ) + 4)) (-((n : ℤ) + 1)) ∪
    {if n % 2 = 0 then (n : ℤ) + 3 else (n : ℤ) + 1}) := by
  ext i
  simp only [S, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
  push_cast
  split_ifs with h <;> omega

lemma a_succ4 (n : ℕ) : a (n + 4) = a n + 5 := by
  rw [a_eq_S, a_eq_S, S_succ4, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
    Int.card_Icc, Finset.card_singleton]
  · omega
  · rw [Finset.disjoint_singleton_right]
    simp only [Finset.mem_Icc]
    split_ifs <;> omega
  · rw [Finset.disjoint_left]
    intro i hi hi'
    simp only [S, Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton] at hi hi'
    split_ifs at hi' <;> omega

/-- Barker's recurrence, for every `n > 4`. -/
theorem recurrence (n : ℕ) (hn : 4 < n) : (a n : ℤ) = a (n - 1) + a (n - 4) - a (n - 5) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  change (a (m+5) : ℤ) = a (m+4) + a (m+1) - a m
  rw [show m + 5 = m + 1 + 4 by omega, a_succ4, a_succ4]
  omega

/-- Barker's closed form `a(n) = (10n + 3(-1)^n - (1-i)(-i)^n - (1+i)i^n - 1)/8`, in `ℂ`. -/
theorem closed_form (n : ℕ) :
    (a n : ℂ) = (10 * n + 3 * (-1) ^ n - (1 - Complex.I) * (-Complex.I) ^ n
      - (1 + Complex.I) * Complex.I ^ n - 1) / 8 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < 4
    · interval_cases n <;> simp [values, Complex.ext_iff, pow_succ] <;> ring
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.mp h)
    rw [a_succ4, Nat.cast_add, ih m (by omega)]
    rw [pow_add, pow_add, pow_add, show (-Complex.I) ^ 4 = 1 by
          rw [neg_pow, Complex.I_pow_four]; norm_num, Complex.I_pow_four]
    push_cast
    ring

end OMA.S_oeis_a265430

open OMA.S_oeis_a265430 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a265430.main := by
  refine ⟨closed_form, recurrence, ?_⟩
  rw [eq_mul_inv_iff_mul_eq (by simp), show ((1 - X) ^ 2 * (1 + X) * (1 + X ^ 2) : ℚ⟦X⟧) = 1 - X ^ 1 - X ^ 4 + X ^ 5 by ring,
    show (X * (1 + 2 * X + 2 * X ^ 3) : ℚ⟦X⟧) = X ^ 1 + 2 * X ^ 2 + 2 * X ^ 4 by ring]
  ext n
  simp only [mul_sub, mul_add, mul_one, ← map_ofNat (C (R := ℚ)), map_add, map_sub, coeff_C_mul,
    mul_left_comm _ (C _), coeff_mul_X_pow', coeff_X_pow, coeff_C, coeff_mk]
  rcases n with _ | _ | _ | _ | _ | m
  all_goals try solve | norm_num [values]
  have h := recurrence (m + 5) (by omega)
  simp only [Nat.reduceSubDiff, Nat.reduceLeDiff, Nat.reduceEqDiff, ↓reduceIte] at h ⊢
  qify at h
  linear_combination h
