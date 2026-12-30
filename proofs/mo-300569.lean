import OMAStatements.S_mo_300569
import Mathlib

namespace P300569

open Real

/-- Dirichlet kernel, multiplied out. -/
lemma dir (M : ℕ) (t : ℝ) :
    sin (t / 2) * ∑ j ∈ Finset.Icc (-(M : ℤ)) M, cos ((j : ℝ) * t) =
      sin (((M : ℝ) + 1 / 2) * t) := by
  induction M with
  | zero => simp; ring_nf
  | succ M ih =>
    rw [Nat.cast_add_one, Finset.sum_Icc_succ_eq_add_endpoints, mul_add, ih, ← eq_sub_iff_add_eq,
      sin_sub_sin]
    push_cast
    rw [neg_mul, cos_neg]
    ring_nf

lemma sin_close (y : ℝ) (hy : |y| ≤ 1) : |sin y - y| ≤ |y| ^ 3 / 4 := by
  have h := abs_le.mp (sin_bound hy)
  have h5 : |y| ^ 5 ≤ |y| ^ 3 := pow_le_pow_of_le_one (abs_nonneg _) hy (by norm_num)
  have h3 := abs_le.mp (abs_pow y 3).le
  rw [abs_le]
  constructor <;> linarith [h.1, h.2, h3.1, h3.2, pow_nonneg (abs_nonneg y) 3]

lemma ratio_close (u δ : ℝ) (hu0 : u ≠ 0) (hu : |u| ≤ 1 / 2) (hδ : |δ| ≤ 1 / 2) :
    sin u ≠ 0 ∧ |sin (2 * δ * u) / sin u - 2 * δ| ≤ u ^ 2 := by
  have hd : |2 * δ| ≤ 1 := by rw [abs_mul, abs_two]; linarith
  have h2 : |2 * δ * u| ≤ |u| := by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hd
  have e1 := sin_close (2 * δ * u) (by linarith)
  have e2 := sin_close u (by linarith)
  have hc := pow_le_pow_left₀ (abs_nonneg _) h2 3
  have hm : |2 * δ * (sin u - u)| ≤ |u| ^ 3 / 4 := by
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hd).trans e2
  have hsu : |u| / 2 ≤ |sin u| := by
    have h := abs_sub_abs_le_abs_sub u (sin u)
    rw [abs_sub_comm] at h
    linarith [abs_nonneg u,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg u) hu 2) (abs_nonneg u)]
  have hs0 : sin u ≠ 0 := abs_pos.mp ((half_pos (abs_pos.mpr hu0)).trans_le hsu)
  refine ⟨hs0, ?_⟩
  rw [div_sub' hs0, abs_div, div_le_iff₀ (abs_pos.mpr hs0), ← sq_abs u,
    show sin (2 * δ * u) - sin u * (2 * δ) =
      sin (2 * δ * u) - 2 * δ * u - 2 * δ * (sin u - u) by ring]
  linarith [abs_sub (sin (2 * δ * u) - 2 * δ * u) (2 * δ * (sin u - u)),
    mul_le_mul_of_nonneg_left hsu (sq_nonneg |u|)]

lemma D_eq (M n N : ℕ) (hn : 0 < n) (δ : ℝ) (hδ : (M : ℝ) + 1 / 2 = π * n + δ)
    (hδ1 : |δ| ≤ 1 / 2) (hNn : N ≤ n) (m m' : ℕ) (hm : m ≤ N) (hm' : m' ≤ N) :
    |∑ j ∈ Finset.Icc (-(M : ℤ)) M, cos (((m : ℝ) - m') * ((j : ℝ) / n)) -
      (if m = m' then 2 * π * n else 0) - (-1) ^ (m + m') * (2 * δ)| ≤ ((N : ℝ) / n) ^ 2 := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  split_ifs with hmm
  · subst hmm
    have hc : (Finset.Icc (-(M : ℤ)) M).card = 2 * M + 1 := by simp; omega
    refine (abs_eq_zero.mpr ?_).trans_le (sq_nonneg _)
    simp only [sub_self, zero_mul, cos_zero, Finset.sum_const, hc, Even.neg_one_pow ⟨m, rfl⟩,
      nsmul_one]
    push_cast; linarith
  · have hmm' : (m : ℝ) - m' ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hmm)
    obtain ⟨u, hu⟩ : ∃ u, u = ((m : ℝ) - m') / n / 2 := ⟨_, rfl⟩
    have hu0 : u ≠ 0 := hu ▸ div_ne_zero (div_ne_zero hmm' hn'.ne') two_ne_zero
    have hub : |u| ≤ (N : ℝ) / n / 2 := by
      rw [hu, abs_div, abs_div, Nat.abs_cast, abs_two]
      gcongr
      exact abs_sub_le_of_nonneg_of_le (Nat.cast_nonneg _) (Nat.cast_le.mpr hm) (Nat.cast_nonneg _)
        (Nat.cast_le.mpr hm')
    have hN0 : (0 : ℝ) ≤ N / n := by positivity
    have hN1 : (N : ℝ) / n ≤ 1 := div_le_one_of_le₀ (Nat.cast_le.mpr hNn) hn'.le
    obtain ⟨hs0, hr⟩ := ratio_close u δ hu0 (by linarith) hδ1
    have e : ∀ x : ℝ, ((m : ℝ) - m') * (x / n) = x * (2 * u) := fun x => by rw [hu]; ring
    have hD := dir M (2 * u)
    rw [show ((M : ℝ) + 1 / 2) * (2 * u) = 2 * δ * u + (m + m' : ℕ) * π - m' * (2 * π) by
        rw [hδ, hu]; push_cast; field_simp; ring,
      sin_sub_nat_mul_two_pi, sin_add_nat_mul_pi, mul_div_cancel_left₀ u two_ne_zero] at hD
    simp only [e, sub_zero]
    rw [show ∑ j ∈ Finset.Icc (-(M : ℤ)) M, cos ((j : ℝ) * (2 * u)) =
        (-1) ^ (m + m') * (sin (2 * δ * u) / sin u) by
      rw [← mul_div_assoc, eq_div_iff hs0, mul_comm]; exact hD,
      ← mul_sub, abs_mul, abs_neg_one_pow, one_mul]
    refine hr.trans (sq_le_sq.mpr (le_trans ?_ (le_abs_self _)))
    linarith

lemma fejer_double (N : ℕ) (t : ℝ) (ht : |t| ≤ π) :
    OMA.S_mo_300569.fejer N t =
      (∑ m ∈ Finset.range (N + 1), ∑ m' ∈ Finset.range (N + 1), cos (((m : ℝ) - m') * t)) /
        ((N : ℝ) + 1) := by
  unfold OMA.S_mo_300569.fejer
  split_ifs with h0
  · simp [h0]; field_simp
  · have hs : sin (t / 2) ≠ 0 := by
      obtain ⟨_, _⟩ := abs_le.mp ht
      rw [Ne, sin_eq_zero_iff_of_lt_of_lt (by linarith [pi_pos]) (by linarith [pi_pos])]
      exact fun _ => h0 (by linarith)
    have h : Complex.exp (Complex.I * t) ≠ 1 := fun h => hs (by
      simpa [h] using (Complex.norm_exp_I_mul_ofReal_sub_one t).symm)
    rw [show ∑ m ∈ Finset.range (N + 1), ∑ m' ∈ Finset.range (N + 1), cos (((m : ℝ) - m') * t) =
          ‖∑ i ∈ Finset.range (N + 1), Complex.exp (Complex.I * t) ^ i‖ ^ 2 by
        simp [Complex.sq_norm, Complex.normSq_apply, ← Complex.exp_nat_mul, Complex.exp_re,
          Complex.exp_im, sub_mul, cos_sub, Finset.sum_mul_sum, Finset.sum_add_distrib],
      geom_sum_eq h, ← Complex.exp_nat_mul, mul_left_comm, ← Complex.ofReal_natCast,
      ← Complex.ofReal_mul, norm_div, Complex.norm_exp_I_mul_ofReal_sub_one,
      Complex.norm_exp_I_mul_ofReal_sub_one]
    simp [div_pow, mul_pow]
    field_simp

lemma rem_bound (N n : ℕ) (hn : 0 < n) (hNn : N ≤ n) :
    |OMA.S_mo_300569.remainder N n| ≤
      (1 + (((N : ℝ) + 1) * (N / n)) ^ 2) / (n * ((N : ℝ) + 1)) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h0 : 0 ≤ π * (n : ℝ) := by positivity
  have h1 := Nat.floor_le h0
  have h2 := Nat.lt_floor_add_one (π * (n : ℝ))
  set M := ⌊π * (n : ℝ)⌋₊ with hM
  have hδ : |(M : ℝ) + 1 / 2 - π * n| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith
  have hb : ∀ j ∈ Finset.Icc (-(M : ℤ)) M, |(j : ℝ) / n| ≤ π := fun j hj => by
    rw [abs_div, Nat.abs_cast]
    refine div_le_of_le_mul₀ hn'.le pi_pos.le (le_trans ?_ h1)
    exact_mod_cast abs_le.mpr (Finset.mem_Icc.mp hj)
  unfold OMA.S_mo_300569.remainder
  simp only []
  rw [Finset.sum_congr (s₂ := Finset.Icc (-(M : ℤ)) M) ?idx fun j hj => fejer_double N _ (hb j hj),
    ← Finset.sum_div, Finset.sum_comm]
  case idx =>
    have key : ∀ j : ℤ, (j : ℝ) < π * n ↔ j ≤ M := fun j => by
      rw [← ((irrational_pi.mul_natCast hn.ne').ne_int j).symm.le_iff_lt, hM,
        Int.natCast_floor_eq_floor h0, Int.le_floor]
    have hc : (M : ℤ) ≤ ⌈π * (n : ℝ)⌉ := by exact_mod_cast h1.trans (Int.le_ceil _)
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc]
    rw [neg_lt, ← Int.cast_neg, key, key]
    omega
  simp_rw [Finset.sum_comm (s := Finset.Icc (-(M : ℤ)) M)]
  have hY := (Finset.abs_sum_le_sum_abs _ _).trans <|
    Finset.sum_le_card_nsmul (Finset.range (N + 1)) _ _ fun m hm =>
      (Finset.abs_sum_le_sum_abs _ _).trans <|
        Finset.sum_le_card_nsmul (Finset.range (N + 1)) _ _ fun m' hm' =>
          D_eq M n N hn _ (add_sub_cancel _ _).symm hδ hNn m m'
            (Finset.mem_range_succ_iff.mp hm) (Finset.mem_range_succ_iff.mp hm')
  simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_mem, Finset.inter_self,
    Finset.sum_const, Finset.card_range] at hY
  simp only [pow_add, ← Finset.sum_mul, ← Finset.mul_sum, nsmul_eq_mul, Nat.cast_add_one] at hY
  have hS : |∑ m ∈ Finset.range (N + 1), (-1 : ℝ) ^ m| ≤ 1 := by
    rw [neg_one_geom_sum]; split_ifs <;> norm_num
  have hX := mul_le_one₀ (mul_le_one₀ hS (abs_nonneg _) hS)
    (abs_nonneg (2 * ((M : ℝ) + 1 / 2 - π * n))) (by rw [abs_mul, abs_two]; linarith)
  rw [← abs_mul, ← abs_mul] at hX
  obtain ⟨_, _⟩ := abs_le.mp hX
  obtain ⟨_, _⟩ := abs_le.mp hY
  have hc : (0 : ℝ) < n * ((N : ℝ) + 1) := by positivity
  rw [div_div, mul_comm ((N : ℝ) + 1), sub_div' hc.ne', abs_div, abs_of_pos hc]
  gcongr
  rw [abs_le]
  constructor <;> linarith

end P300569

open P300569 Filter in
theorem OMA.solution : type_of% @OMA.S_mo_300569.main := by
  intro K hK
  refine ⟨0, fun n hn => squeeze_zero_norm' ?_
    (tendsto_const_div_atTop_nhds_zero_nat ((1 + (4 / K) ^ 2) * (2 / K)))⟩
  filter_upwards [hn.eventually_const_lt (half_lt_self hK),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 / K), eventually_ge_atTop 1] with N h hNK h1
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr h1
  have hN : (0 : ℝ) < N := by positivity
  rw [lt_div_iff₀ (by positivity)] at h
  rw [div_le_iff₀ hK] at hNK
  have hK2 := mul_le_mul_of_nonneg_right hNK hN.le
  have hNn : (N : ℝ) ≤ n N := by linarith
  have hm : (0 : ℝ) < n N := by linarith
  have hb := rem_bound N (n N) (Nat.cast_pos.mp hm) (Nat.cast_le.mp hNn)
  have hq : ((N : ℝ) + 1) * (N / n N) ≤ 4 / K := by
    rw [mul_div_assoc', div_le_div_iff₀ hm hK]
    nlinarith [mul_le_mul_of_nonneg_left hN1 (mul_pos hN hK).le]
  have hm' : 1 / (n N : ℝ) ≤ 2 / K / N := by
    rw [div_div, div_le_div_iff₀ hm (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hN1 (mul_pos hN hK).le]
  rw [Real.norm_eq_abs, abs_mul, Nat.abs_cast, mul_div_assoc]
  have hr : |OMA.S_mo_300569.remainder N (n N)| ≤ (1 + (4 / K) ^ 2) / (n N * ((N : ℝ) + 1)) := by
    refine hb.trans ?_; gcongr
  calc _ ≤ (N : ℝ) * ((1 + (4 / K) ^ 2) / (n N * ((N : ℝ) + 1))) := by gcongr
    _ ≤ (1 + (4 / K) ^ 2) * (1 / n N) := by
        rw [mul_one_div, mul_div_assoc', div_le_div_iff₀ (by positivity) hm]
        nlinarith [mul_pos (show (0 : ℝ) < 1 + (4 / K) ^ 2 by positivity) hm]
    _ ≤ _ := mul_le_mul_of_nonneg_left hm' (by positivity)
