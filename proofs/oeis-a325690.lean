import OMAStatements.S_oeis_a325690

open Finset

namespace OMA.TRI

def P3 (m : ℕ) : ℕ := ∑ j ∈ Icc 1 (m / 3), ((m - j) / 2 + 1 - j)


-- Subtract one from each part. The partitions with smallest part one
-- supply the boundary term, which has constant second-step difference.
lemma shift (m : ℕ) : P3 (m+3) = P3 m + (m+2)/2 := by
  simp only [P3, ← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  rw [show (m+3)/3 = m/3+1 by omega, sum_range_succ']
  congr 1
  · apply sum_congr rfl
    intro i hi
    simp at hi
    omega

def Ex (n : ℕ) : ℕ := if n % 2 = 0 then n / 4 else 0

theorem cnt1 (n : ℕ) :
    ∑ z ∈ Icc 1 (n / 3), ∑ _ ∈ Icc z ((n - z) / 2), (1 : ℕ) = P3 n := by
  unfold P3
  refine Finset.sum_congr rfl (fun z _ => ?_)
  simp only [Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one]

theorem ex_sum (n : ℕ) :
    ∑ z ∈ Icc 1 (n / 3), ∑ y ∈ Icc z ((n - z) / 2), (if n = 2 * (y + z) then 1 else 0) = Ex n := by
  unfold Ex
  by_cases h : n % 2 = 0
  · rw [if_pos h]
    have h1 : ∀ z ∈ Icc 1 (n / 3),
        ∑ y ∈ Icc z ((n - z) / 2), (if n = 2 * (y + z) then 1 else 0) = if z ≤ n / 4 then 1 else 0 := by
      intro z hz
      rw [Finset.mem_Icc] at hz
      rw [Finset.sum_congr rfl (fun y _ => show (if n = 2 * (y + z) then 1 else 0)
          = (if y = n / 2 - z then 1 else 0) by split_ifs <;> omega)]
      rw [Finset.sum_ite_eq']
      simp only [Finset.mem_Icc]
      split_ifs <;> omega
    rw [Finset.sum_congr rfl h1, Finset.sum_boole]
    have : (Icc 1 (n / 3)).filter (fun z => z ≤ n / 4) = Icc 1 (n / 4) := by
      ext z; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [this]; simp
  · rw [if_neg h]
    refine Finset.sum_eq_zero (fun z _ => Finset.sum_eq_zero (fun y _ => ?_))
    rw [if_neg (by omega)]

open OMA.S_oeis_a325690

theorem a_sum (n : ℕ) : a n = ∑ z ∈ Icc 1 (n / 3), ∑ y ∈ Icc z ((n - z) / 2),
    (if n ≠ 2 * (y + z) then 1 else 0) := by
  unfold a
  rw [Finset.sum_sigma', Finset.sum_boole]
  simp only [Nat.cast_id]
  refine Finset.card_bij' (fun t _ => (⟨t.2.2, t.2.1⟩ : (_ : ℕ) × ℕ))
    (fun p _ => (n - p.2 - p.1, p.2, p.1)) ?_ ?_ ?_ ?_
  · rintro ⟨x, y, z⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_sigma] at hp ⊢
    omega
  · rintro ⟨z, y⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_sigma] at hp ⊢
    omega
  · rintro ⟨x, y, z⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    show (n - y - z, y, z) = (x, y, z)
    have hx : n - y - z = x := by omega
    rw [hx]
  · exact fun _ _ => rfl

theorem a_eq (n : ℕ) : a n + Ex n = P3 n := by
  rw [a_sum, ← ex_sum, ← cnt1, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  split_ifs <;> omega


-- The three factors of the denominator are 1-X², 1-X³, 1-X⁴.
-- The excluded partitions have period two after a fourth-step difference.
lemma delta (n : ℕ) : (a (n+3) : ℤ) - a n =
    ((n:ℤ)+2)/2 + Ex n - Ex (n+3) := by
  have := shift n
  have := a_eq n
  have := a_eq (n+3)
  omega

lemma rec_all (n : ℕ) (hn : 8 < n) :
    (a n : ℤ) = a (n-2) + a (n-3) + a (n-4) - a (n-5) - a (n-6) - a (n-7) + a (n-9) := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m+9 := ⟨n-9, by omega⟩
  have := delta m
  have := delta (m+2)
  have := delta (m+4)
  have := delta (m+6)
  grind [Ex]

end OMA.TRI

open PowerSeries OMA.S_oeis_a325690 OMA.TRI in
theorem OMA.solution : type_of% @OMA.S_oeis_a325690.main := by
  refine ⟨rec_all, ?_⟩
  rw [show ((1-X)^3 * (1+X)^2 * (1+X^2) * (1+X+X^2) : ℤ⟦X⟧) =
    1 - X^2 - X^3 - X^4 + X^5 + X^6 + X^7 - X^9 by ring,
    show (X^3 * (1+X^2+X^3+X^4) : ℤ⟦X⟧) = X^3 + X^5 + X^6 + X^7 by ring]
  ext n
  simp only [mul_add, mul_sub, mul_one, map_add, map_sub, coeff_mul_X_pow', coeff_mk, coeff_X_pow]
  by_cases h : 8 < n
  · simp (disch := omega) only [if_pos, if_neg]
    linarith [rec_all n h]
  · interval_cases n <;> decide +kernel
