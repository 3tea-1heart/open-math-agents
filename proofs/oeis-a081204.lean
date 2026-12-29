import OMAStatements.S_oeis_a081204

open OMA.S_oeis_a081204 in
theorem OMA.solution : type_of% @OMA.S_oeis_a081204.main := by
  have odd (s : ℕ) : (a (2*s+1) : ℚ) =
      (3*s+1)*(3*s+2)*a (2*s)/((2*s+1)*(s+1)) := by
    have p := Nat.add_one_mul_choose_eq (3*s) (2*s)
    have g := Nat.choose_mul_succ_eq (3*s+1) (2*s+1)
    rw [show 3*s+1+1-(2*s+1) = s+1 by omega] at g
    qify at p g
    rw [a, a, show (2*s+1+1)/2+(2*s+1) = 3*s+2 by omega,
      show (2*s+1)/2+2*s = 3*s by omega, eq_div_iff (by positivity)]
    linear_combination -(3*s+2 : ℚ) * p - (2*s+1 : ℚ) * g
  have even (s : ℕ) : (a (2*s+2) : ℚ) = 3 * a (2*s+1) / 2 := by
    rw [a, a, show (2*s+2+1)/2+(2*s+2) = 3*s+3 by omega,
      show (2*s+1+1)/2+(2*s+1) = 3*s+2 by omega]
    have h := Nat.add_one_mul_choose_eq (3*s+2) (2*s+1)
    qify at h
    apply mul_left_cancel₀ (by positivity : (s:ℚ)+1 ≠ 0)
    linear_combination -h / 2
  constructor <;> intro n hn <;> obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn <;>
    obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' k <;> qify <;>
    simp only [add_assoc, Nat.reduceAdd, Nat.reduceSubDiff] <;>
    simp only [show 2*i+4 = 2*(i+1)+2 by omega, show 2*i+3 = 2*(i+1)+1 by omega, even, odd] <;>
    (try simp only [show 2*(i+1) = 2*i+2 by omega, even, odd]) <;>
    push_cast <;> field_simp <;> ring
