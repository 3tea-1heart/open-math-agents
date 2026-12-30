import OMAStatements.S_mo_378708_c2

namespace OMA.P_mo_378708_c2
open OMA.S_mo_378708_c2

lemma pointwise {p q r s t u : ℝ} (h : q ^ 2 - 4 * p * r < 0) (α β : ℕ) {v : ℤ × ℤ}
    (hv : v ∈ Z p q r s t u) :
    |((α : ℝ) * (v.1 : ℝ) + (β : ℝ) * (v.2 : ℝ)) - centre p q r s t α β|
      ≤ radius p q r s t u α β := by
  have hD : 0 < D p q r := by unfold D; linarith
  have hv' : p * (v.1 : ℝ) ^ 2 + q * v.1 * v.2 + r * (v.2 : ℝ) ^ 2 + s * v.1 + t * v.2 + u = 0 := hv
  generalize (v.1 : ℝ) = X at *
  generalize (v.2 : ℝ) = Y at *
  unfold radius centre
  generalize (α : ℝ) = a at *
  generalize (β : ℝ) = b at *
  set A := D p q r * X - (q * t - 2 * r * s) with hA
  set B := D p q r * Y - (q * s - 2 * p * t) with hB
  have e : (a * X + b * Y) - (a * ((q * t - 2 * r * s) / D p q r) +
      b * ((q * s - 2 * p * t) / D p q r)) = (a * A + b * B) / D p q r := by
    rw [hA, hB]; field_simp; ring
  rw [e, abs_div, abs_of_pos hD]
  refine div_le_div_of_nonneg_right ?_ hD.le
  apply Real.abs_le_sqrt
  have k : p * A ^ 2 + q * A * B + r * B ^ 2 = D p q r * (N p q r s t - u * D p q r) := by
    have hu : u = -(p * X ^ 2 + q * X * Y + r * Y ^ 2 + s * X + t * Y) := by linarith
    rw [hA, hB, hu]; unfold N D; ring
  have k2 : D p q r * (4 * N p q r a b * (N p q r s t - u * D p q r)
      - (a * A + b * B) ^ 2) = (a * (q * A + 2 * r * B) - b * (2 * p * A + q * B)) ^ 2 := by
    have : D p q r * (4 * N p q r a b * (N p q r s t - u * D p q r)
      - (a * A + b * B) ^ 2) = 4 * N p q r a b * (p * A ^ 2 + q * A * B + r * B ^ 2)
        - D p q r * (a * A + b * B) ^ 2 := by rw [k]; ring
    rw [this]; clear_value A B; unfold N D; ring
  have : 0 ≤ D p q r * (4 * N p q r a b * (N p q r s t - u * D p q r) - (a * A + b * B) ^ 2) := by
    rw [k2]; positivity
  linarith [nonneg_of_mul_nonneg_right this hD]

lemma int_finite (c R : ℝ) : {n : ℤ | |(n : ℝ) - c| ≤ R}.Finite := by
  refine (Set.finite_Icc ⌈c - R⌉ ⌊c + R⌋).subset fun n hn => ?_
  have := abs_le.1 (show |(n : ℝ) - c| ≤ R from hn)
  exact ⟨Int.ceil_le.2 (by linarith), Int.le_floor.2 (by linarith)⟩

lemma fin {p q r s t u : ℝ} (h : q ^ 2 - 4 * p * r < 0) : (Z p q r s t u).Finite := by
  refine ((int_finite (centre p q r s t 1 0) (radius p q r s t u 1 0)).prod
    (int_finite (centre p q r s t 0 1) (radius p q r s t u 0 1))).subset fun v hv => ⟨?_, ?_⟩
  · simpa using pointwise h 1 0 hv
  · simpa using pointwise h 0 1 hv

lemma ex : Z ((3 : ℤ) : ℝ) ((0 : ℤ) : ℝ) ((3 : ℤ) : ℝ) ((-2 : ℤ) : ℝ) ((0 : ℤ) : ℝ) ((-1 : ℤ) : ℝ)
    = {((1 : ℤ), (0 : ℤ))} := by
  ext ⟨x, y⟩
  simp only [Z, Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · intro h
    have h' : 3 * x ^ 2 + 3 * y ^ 2 - 2 * x - 1 = 0 := by
      have : ((3 * x ^ 2 + 3 * y ^ 2 - 2 * x - 1 : ℤ) : ℝ) = 0 := by push_cast at h ⊢; linarith
      exact_mod_cast this
    have hx1 : x ≤ 1 := by nlinarith [sq_nonneg y]
    have hx0 : 0 ≤ x := by nlinarith [sq_nonneg y]
    interval_cases x
    · omega
    · exact ⟨rfl, by nlinarith⟩
  · rintro ⟨rfl, rfl⟩; norm_num

end OMA.P_mo_378708_c2

open OMA.S_mo_378708_c2 OMA.P_mo_378708_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_378708_c2.main := by
  refine ⟨fun p q r s t u h α β => ⟨fin h, ?_⟩, 3, 0, 3, -2, 0, -1, 1, 0, by norm_num, ?_, ?_, ?_⟩
  · have hf := fin (s := s) (t := t) (u := u) h
    unfold M
    rw [finsum_mem_eq_finite_toFinset_sum _ hf, Set.ncard_eq_toFinset_card _ hf,
      ← nsmul_eq_mul, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_sub_distrib,
      ← Finset.sum_const]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun v hv => pointwise h α β (hf.mem_toFinset.1 hv))
  · rw [ex]; simp
  · unfold radius N D; norm_num
  · have h24 : √(576 : ℝ) = 24 := by
      rw [show (576 : ℝ) = 24 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
    unfold M
    rw [ex, finsum_mem_singleton]
    unfold radius centre N D
    norm_num [h24]
    try rw [abs_of_pos (by norm_num)]
    try norm_num
