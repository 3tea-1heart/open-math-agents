import OMAStatements.S_mse_1482881_c2
open Filter Finset
namespace OMA.P_mse_1482881_c2

/-- sum of divisors, as a real number -/
noncomputable def sg (n : ℕ) : ℝ := ∑ d ∈ n.divisors, (d : ℝ)

lemma sg_nonneg (n : ℕ) : 0 ≤ sg n := by unfold sg; positivity

lemma delta_eq (n : ℕ) :
    ((∑ k ∈ (Finset.Icc 1 n).filter (fun k => ¬ k ∣ n), k : ℕ) : ℝ)
      = (n : ℝ) * (n + 1) / 2 - sg n := by
  have h1 : n.divisors = (Finset.Icc 1 n).filter (fun k => k ∣ n) := by
    ext k; simp only [Nat.mem_divisors, mem_filter, mem_Icc]
    constructor
    · rintro ⟨h, h0⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos h (by omega), Nat.le_of_dvd (by omega) h⟩, h⟩
    · rintro ⟨⟨h, h0⟩, h2⟩
      exact ⟨h2, by omega⟩
  have h2 := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 n) (fun k => k ∣ n)
    (fun k => (k : ℝ))
  have h3 : ∑ k ∈ Finset.Icc 1 n, (k : ℝ) = (n : ℝ) * (n + 1) / 2 := by
    clear h1 h2
    induction n with
    | zero => simp
    | succ m ih => rw [Finset.sum_Icc_succ_top (by omega), ih]; push_cast; ring
  unfold sg
  rw [h1]; push_cast; linarith

lemma sg_eq (n : ℕ) : sg n = ∑ d ∈ n.divisors, (n : ℝ) / d := by
  unfold sg
  rw [← Nat.sum_div_divisors n (fun d => (d : ℝ))]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd' := Nat.dvd_of_mem_divisors hd
  have : (d : ℝ) ≠ 0 := by
    have := Nat.pos_of_mem_divisors hd
    positivity
  rw [Nat.cast_div hd' this]

lemma sg_le (n : ℕ) : sg n ≤ n * (1 + Real.log n) := by
  rw [sg_eq]
  have h := harmonic_le_one_add_log n
  have h1 : ∑ d ∈ n.divisors, (n : ℝ) / d ≤ ∑ d ∈ Finset.Icc 1 n, (n : ℝ) / d := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro k hk
      have := Nat.mem_divisors.1 hk
      exact mem_Icc.2 ⟨Nat.pos_of_mem_divisors hk, Nat.le_of_dvd (by omega) this.1⟩
    · intros; positivity
  refine h1.trans ?_
  have h2 : ((harmonic n : ℚ) : ℝ) = ∑ d ∈ Finset.Icc 1 n, (1 : ℝ) / d := by
    rw [harmonic_eq_sum_Icc]; push_cast; simp
  rw [h2] at h
  calc _ = (n : ℝ) * ∑ d ∈ Finset.Icc 1 n, (1 : ℝ) / d := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ _ := by gcongr

/-! ### limits -/

lemma tendsto_sg : Tendsto (fun n : ℕ => sg n / (n : ℝ) ^ 2) atTop (nhds 0) := by
  have h1 : Tendsto (fun x : ℝ => (1 + Real.log x) / x) atTop (nhds 0) := by
    have a := tendsto_inv_atTop_zero (𝕜 := ℝ)
    have b : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    have := a.add b
    simp only [add_zero] at this
    refine this.congr fun x => ?_
    ring
  have h2 := h1.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
    (Eventually.of_forall fun n => by have := sg_nonneg n; positivity) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [Function.comp]
  rw [div_le_div_iff₀ (by positivity) hn']
  have := sg_le n
  nlinarith

lemma tendsto_ratio : Tendsto (fun n : ℕ => ((n : ℝ) * (n + 1) / 2 - sg n) / (n : ℝ) ^ 2)
    atTop (nhds (1 / 2)) := by
  have a := (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have h := ((a.div_const 2).const_add (1 / 2)).sub tendsto_sg
  simp only [zero_div, add_zero, sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := by positivity
  simp only [Function.comp]
  field_simp

lemma ll_top : Tendsto (fun x : ℝ => Real.log (Real.log x)) atTop atTop :=
  Real.tendsto_log_atTop.comp Real.tendsto_log_atTop

lemma ll_div (r s : ℝ) (hs : 0 < s) :
    Tendsto (fun x : ℝ => Real.log (Real.log x) ^ r / x ^ s) atTop (nhds 0) := by
  have h1 := (isLittleO_log_rpow_rpow_atTop r one_pos).comp_tendsto Real.tendsto_log_atTop
  have h2 := isLittleO_log_rpow_rpow_atTop 1 hs
  exact (h1.trans h2).tendsto_div_nhds_zero

/-- the scaling factor -/
noncomputable def W (a b x : ℝ) : ℝ := x ^ a * Real.log (Real.log x) ^ b

lemma ev_pos : ∀ᶠ x : ℝ in atTop, 0 < x ∧ 0 < Real.log (Real.log x) :=
  (eventually_gt_atTop 0).and (ll_top.eventually_gt_atTop 0)

lemma W_top (a b : ℝ) (h : 0 < a ∨ (a = 0 ∧ 0 < b)) : Tendsto (W a b) atTop atTop := by
  rcases h with h | ⟨rfl, hb⟩
  · have h1 := ll_div (-b) a h
    have h2 : Tendsto (fun x : ℝ => Real.log (Real.log x) ^ (-b) / x ^ a) atTop
        (nhdsWithin 0 (Set.Ioi 0)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨h1, ?_⟩
      filter_upwards [ev_pos] with x hx
      exact div_pos (Real.rpow_pos_of_pos hx.2 _) (Real.rpow_pos_of_pos hx.1 _)
    refine (h2.inv_tendsto_nhdsGT_zero).congr' ?_
    filter_upwards [ev_pos] with x hx
    simp only [W, Pi.inv_apply]
    rw [Real.rpow_neg hx.2.le, inv_div, div_inv_eq_mul]
  · refine ((tendsto_rpow_atTop hb).comp ll_top).congr fun x => ?_
    simp [W]

lemma W_zero (a b : ℝ) (h : a < 0 ∨ (a = 0 ∧ b < 0)) : Tendsto (W a b) atTop (nhds 0) := by
  have h1 : Tendsto (W (-a) (-b)) atTop atTop := by
    apply W_top
    rcases h with h | h
    · left; linarith
    · right; constructor <;> linarith [h.1, h.2]
  refine h1.inv_tendsto_atTop.congr' ?_
  filter_upwards [ev_pos] with x hx
  simp only [W, Pi.inv_apply]
  rw [Real.rpow_neg hx.2.le, Real.rpow_neg hx.1.le, mul_inv, inv_inv, inv_inv]

lemma quot_eq (α β : ℝ) : (fun n : ℕ => ((n : ℝ) * (n + 1) / 2 - sg n) / (n : ℝ) ^ 2 *
      W (2 - α) (-β) n) =ᶠ[atTop]
    (fun n : ℕ => ((n : ℝ) * (n + 1) / 2 - sg n) /
      ((n : ℝ) ^ α * Real.log (Real.log (n : ℝ)) ^ β)) := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually ev_pos] with n hx
  have h1 := Real.rpow_pos_of_pos hx.1 α
  have h2 := Real.rpow_pos_of_pos hx.2 β
  simp only [W]
  rw [Real.rpow_sub hx.1, Real.rpow_neg hx.2.le, Real.rpow_two]
  have := hx.1
  field_simp

lemma lim_top (α β : ℝ) (h : α < 2 ∨ (α = 2 ∧ β < 0)) :
    Tendsto (fun n : ℕ => ((n : ℝ) * (n + 1) / 2 - sg n) /
      ((n : ℝ) ^ α * Real.log (Real.log (n : ℝ)) ^ β)) atTop atTop := by
  refine Tendsto.congr' (quot_eq α β) ?_
  refine tendsto_ratio.pos_mul_atTop (by norm_num) ((W_top _ _ ?_).comp tendsto_natCast_atTop_atTop)
  rcases h with h | h
  · left; linarith
  · right; constructor <;> linarith [h.1, h.2]

lemma lim_zero (α β : ℝ) (h : 2 < α ∨ (α = 2 ∧ 0 < β)) :
    Tendsto (fun n : ℕ => ((n : ℝ) * (n + 1) / 2 - sg n) /
      ((n : ℝ) ^ α * Real.log (Real.log (n : ℝ)) ^ β)) atTop (nhds 0) := by
  refine Tendsto.congr' (quot_eq α β) ?_
  have : Tendsto (W (2 - α) (-β)) atTop (nhds 0) := by
    apply W_zero
    rcases h with h | h
    · left; linarith
    · right; constructor <;> linarith [h.1, h.2]
  simpa using tendsto_ratio.mul (this.comp (tendsto_natCast_atTop_atTop (R := ℝ)))

lemma lim_half : Tendsto (fun n : ℕ => ((n : ℝ) * (n + 1) / 2 - sg n) /
      ((n : ℝ) ^ (2 : ℝ) * Real.log (Real.log (n : ℝ)) ^ (0 : ℝ))) atTop (nhds (1 / 2)) := by
  simpa using tendsto_ratio

/-! ### elementary sums -/

lemma sum_cubes (x : ℝ) (hx : 0 < x) (k : ℕ) :
    ∑ i ∈ range (k + 1), 1 / (x + i) ^ 3 ≤
      1 / x ^ 3 + 1 / (2 * x ^ 2) - 1 / (2 * (x + k) ^ 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]
    have hy : 0 < x + k := by positivity
    have : 1 / (x + (k + 1 : ℕ)) ^ 3 ≤ 1 / (2 * (x + k) ^ 2) - 1 / (2 * (x + (k + 1 : ℕ)) ^ 2) := by
      push_cast
      rw [← add_assoc]
      generalize x + (k : ℝ) = y at hy
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      have : 0 ≤ (y + 1) ^ 2 * y ^ 2 * (3 * y + 1) := by positivity
      nlinarith
    linarith

lemma sum_inv_sq (M : ℕ) : ∑ d ∈ Finset.Icc 1 M, 1 / (d : ℝ) ^ 2 ≤ 2 := by
  have : ∀ M : ℕ, ∑ d ∈ Finset.Icc 1 (M + 1), 1 / (d : ℝ) ^ 2 ≤ 2 - 1 / ((M : ℝ) + 1) := by
    intro M
    induction M with
    | zero => norm_num
    | succ k ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      have : 1 / ((k + 1 + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 1 + 1) := by
        push_cast
        rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [show (0 : ℝ) ≤ k by positivity]
      push_cast at *
      linarith
  rcases M with _ | M
  · simp
  · have h := this M
    have : (0 : ℝ) ≤ 1 / ((M : ℝ) + 1) := by positivity
    linarith

lemma sum_inv_sq_tail (K M : ℕ) (hK : 0 < K) :
    ∑ d ∈ Finset.Icc 1 M, (if K < d then 1 / (d : ℝ) ^ 2 else 0) ≤ (1 : ℝ) / K := by
  have key : ∀ M : ℕ, K ≤ M →
      ∑ d ∈ Finset.Icc 1 M, (if K < d then 1 / (d : ℝ) ^ 2 else 0) ≤ (1 : ℝ) / K - 1 / M := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base =>
      rw [Finset.sum_eq_zero]
      · simp
      · intro d hd; rw [if_neg]; have := mem_Icc.1 hd; omega
    | succ k hk ih =>
      rw [Finset.sum_Icc_succ_top (by omega), if_pos (by omega)]
      have hk' : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      have : 1 / ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) := by
        push_cast
        rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
  rcases le_total K M with h | h
  · have := key M h
    have : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
    linarith
  · rw [Finset.sum_eq_zero]
    · positivity
    · intro d hd; rw [if_neg]; have := mem_Icc.1 hd; omega

/-- multiples of `d` in `[N, M)` -/
lemma inner (N M d : ℕ) (hN : 0 < N) (hd : 0 < d) :
    ∑ n ∈ (Finset.Ico N M).filter (fun n => d ∣ n), 1 / (n : ℝ) ^ 3 ≤
      1 / ((max N d : ℕ) : ℝ) ^ 3 + 1 / (2 * d * ((max N d : ℕ) : ℝ) ^ 2) := by
  obtain ⟨m, hm1, hm2, hm3⟩ : ∃ m : ℕ, 0 < m ∧ max N d ≤ d * m ∧ ∀ j, N ≤ d * j → m ≤ j := by
    refine ⟨(N + d - 1) / d, Nat.div_pos (by omega) hd, ?_, ?_⟩
    · have h1 : 0 < (N + d - 1) / d := Nat.div_pos (by omega) hd
      have h2 := Nat.lt_div_mul_add (a := N + d - 1) hd
      have h3 : d * 1 ≤ d * ((N + d - 1) / d) := Nat.mul_le_mul_left _ h1
      rw [mul_comm] at h2
      omega
    · intro j hj
      rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hd, Nat.succ_mul, mul_comm]
      omega
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm1
  have hK : (0 : ℝ) < ((max N d : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < max N d)
  have hKm : ((max N d : ℕ) : ℝ) ≤ d * m := by exact_mod_cast hm2
  calc _ ≤ ∑ n ∈ (range (M + 1)).image (fun i => d * (m + i)), 1 / (n : ℝ) ^ 3 := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro n hn
          simp only [mem_filter, mem_Ico, mem_image, mem_range] at *
          obtain ⟨⟨h1, h2⟩, j, rfl⟩ := hn
          have := hm3 j h1
          refine ⟨j - m, ?_, by congr 1; omega⟩
          have : j ≤ d * j := Nat.le_mul_of_pos_left _ hd
          omega
        · intros; positivity
    _ = ∑ i ∈ range (M + 1), 1 / (d : ℝ) ^ 3 * (1 / ((m : ℝ) + i) ^ 3) := by
        rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun i _ => ?_
          push_cast; rw [mul_pow, one_div_mul_one_div]
        · intro a _ b _ hab
          have := Nat.eq_of_mul_eq_mul_left hd hab
          omega
    _ ≤ 1 / (d : ℝ) ^ 3 * (1 / (m : ℝ) ^ 3 + 1 / (2 * (m : ℝ) ^ 2)) := by
        rw [← Finset.mul_sum]
        gcongr
        have := sum_cubes m hm' M
        have h0 : 0 ≤ 1 / (2 * ((m : ℝ) + M) ^ 2) := by positivity
        linarith
    _ = 1 / ((d : ℝ) * m) ^ 3 + 1 / (2 * d * ((d : ℝ) * m) ^ 2) := by field_simp
    _ ≤ _ := by gcongr

lemma sum_sg (N M : ℕ) (hN : N = 5041) :
    ∑ n ∈ Finset.Ico N M, sg n / (n : ℝ) ^ 4 ≤ 1.202 / (N : ℝ) ^ 2 := by
  have hNR : (N : ℝ) = 5041 := by rw [hN]; norm_num
  have e1 : ∀ n ∈ Finset.Ico N M, sg n / (n : ℝ) ^ 4 =
      ∑ d ∈ Finset.Icc 1 M, if d ∣ n then 1 / (d : ℝ) * (1 / (n : ℝ) ^ 3) else 0 := by
    intro n hn
    have hn := mem_Ico.1 hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    rw [sg_eq, ← Finset.sum_filter, Finset.sum_div]
    have : (Finset.Icc 1 M).filter (fun d => d ∣ n) = n.divisors := by
      ext k; simp only [Nat.mem_divisors, mem_filter, mem_Icc]
      constructor
      · rintro ⟨_, h⟩; exact ⟨h, by omega⟩
      · rintro ⟨h, h0⟩
        have := Nat.le_of_dvd (by omega) h
        exact ⟨⟨Nat.pos_of_dvd_of_pos h (by omega), by omega⟩, h⟩
    rw [this]
    refine Finset.sum_congr rfl fun d hd => ?_
    have : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_mem_divisors hd
    field_simp
  rw [Finset.sum_congr rfl e1, Finset.sum_comm]
  have e2 : ∀ d ∈ Finset.Icc 1 M,
      (∑ n ∈ Finset.Ico N M, if d ∣ n then 1 / (d : ℝ) * (1 / (n : ℝ) ^ 3) else 0) ≤
      1 / (N : ℝ) ^ 2 * (0.6 * (1 / (d : ℝ) ^ 2) + if 500 < d then 1 / (d : ℝ) ^ 2 else 0) := by
    intro d hd
    have hd1 := (mem_Icc.1 hd).1
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
    rw [← Finset.sum_filter, ← Finset.mul_sum]
    have h := inner N M d (by omega) hd1
    have hKN : (N : ℝ) ≤ ((max N d : ℕ) : ℝ) := by exact_mod_cast le_max_left _ _
    have hKd : (d : ℝ) ≤ ((max N d : ℕ) : ℝ) := by exact_mod_cast le_max_right _ _
    have hN0 : (0 : ℝ) < N := by rw [hNR]; norm_num
    generalize ((max N d : ℕ) : ℝ) = K at *
    have hK0 : 0 < K := by linarith
    have a1 : 1 / (d : ℝ) * (1 / (2 * d * K ^ 2)) ≤ 1 / (N : ℝ) ^ 2 * (0.5 * (1 / (d : ℝ) ^ 2)) := by
      calc _ = 1 / K ^ 2 * (0.5 * (1 / (d : ℝ) ^ 2)) := by field_simp; norm_num
        _ ≤ _ := by gcongr
    have a2 : 1 / (d : ℝ) * (1 / K ^ 3) ≤ 1 / (N : ℝ) ^ 2 *
        (0.1 * (1 / (d : ℝ) ^ 2) + if 500 < d then 1 / (d : ℝ) ^ 2 else 0) := by
      have b1 : 1 / (d : ℝ) * (1 / K ^ 3) = 1 / K ^ 2 * (1 / (d * K)) := by field_simp
      rw [b1]
      have b2 : 1 / ((d : ℝ) * K) ≤
          0.1 * (1 / (d : ℝ) ^ 2) + if 500 < d then 1 / (d : ℝ) ^ 2 else 0 := by
        split_ifs with h5
        · have : 1 / ((d : ℝ) * K) ≤ 1 / (d : ℝ) ^ 2 := by
            rw [sq]; gcongr
          have : 0 ≤ 1 / (d : ℝ) ^ 2 := by positivity
          linarith
        · have h6 : (d : ℝ) ≤ 500 := by exact_mod_cast (by omega : d ≤ 500)
          rw [add_zero, ← div_eq_mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
      gcongr
    have a3 := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 1 / (d : ℝ))
    refine a3.trans ?_
    rw [mul_add]
    refine (add_le_add a2 a1).trans (le_of_eq ?_)
    ring
  refine (Finset.sum_le_sum e2).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 := sum_inv_sq M
  have h2 := sum_inv_sq_tail 500 M (by norm_num)
  have h3 : 0.6 * ∑ d ∈ Finset.Icc 1 M, 1 / (d : ℝ) ^ 2 +
      ∑ d ∈ Finset.Icc 1 M, (if 500 < d then 1 / (d : ℝ) ^ 2 else 0) ≤ 1.202 := by
    have h4 : (1 : ℝ) / ((500 : ℕ) : ℝ) = 0.002 := by norm_num
    rw [h4] at h2
    linarith
  refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans (le_of_eq ?_)
  ring

end OMA.P_mse_1482881_c2

namespace OMA.P_mse_1482881_c2

/-! ### the series -/

/-- the term of the series in terms of the sum of divisors -/
noncomputable def T (n : ℕ) : ℝ :=
  1 / ((n : ℝ) * (n + 1) / 2 - sg n +
    Real.exp Real.eulerMascheroniConstant * (n : ℝ) * Real.log (Real.log (n : ℝ)))

lemma e_lo : (2.718 : ℝ) < Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
lemma e_hi : Real.exp 1 < (2.7183 : ℝ) := by have := Real.exp_one_lt_d9; linarith

lemma exp_nat (k : ℕ) : Real.exp (k : ℝ) = Real.exp 1 ^ k := by
  rw [← Real.exp_nat_mul]; simp

lemma exp2_lo : (7.387 : ℝ) < Real.exp 2 := by
  have h := exp_nat 2
  push_cast at h
  rw [h]
  calc (7.387 : ℝ) < 2.718 ^ 2 := by norm_num
    _ < _ := by gcongr; exact e_lo

lemma exp2_hi : Real.exp 2 < (7.4 : ℝ) := by
  have h := exp_nat 2
  push_cast at h
  rw [h]
  calc _ < (2.7183 : ℝ) ^ 2 := by gcongr; exact e_hi
    _ < _ := by norm_num

lemma exp8_hi : Real.exp 8 < (5041 : ℝ) := by
  have h := exp_nat 8
  push_cast at h
  rw [h]
  calc _ < (2.7183 : ℝ) ^ 8 := by gcongr; exact e_hi
    _ < _ := by norm_num

lemma exp9_lo : (8000 : ℝ) < Real.exp 9 := by
  have h := exp_nat 9
  push_cast at h
  rw [h]
  calc (8000 : ℝ) < 2.718 ^ 9 := by norm_num
    _ < _ := by gcongr; exact e_lo

lemma log_up (x : ℝ) (hx : 0 < x) : Real.log x ≤ 8 + x / 8000 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx (Real.exp_pos 9))
  rw [Real.log_div hx.ne' (Real.exp_pos 9).ne', Real.log_exp] at h
  have : x / Real.exp 9 ≤ x / 8000 := by gcongr; exact exp9_lo.le
  linarith

lemma log_lo (x : ℝ) (hx : 5041 ≤ x) : 8 ≤ Real.log x := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  linarith [exp8_hi]

lemma ll_lo (x : ℝ) (hx : 5041 ≤ x) : 2 ≤ Real.log (Real.log x) := by
  have := log_lo x hx
  rw [Real.le_log_iff_exp_le (by linarith)]
  linarith [exp2_hi]

lemma ll_up (x : ℝ) (hx : 5041 ≤ x) : Real.log (Real.log x) ≤ 2.09 + x / 50000 := by
  have h1 := log_lo x hx
  have h2 := log_up x (by linarith)
  have hy : 0 < Real.log x := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos hy (Real.exp_pos 2))
  rw [Real.log_div hy.ne' (Real.exp_pos 2).ne', Real.log_exp] at h
  have h3 : Real.log x / Real.exp 2 ≤ Real.log x / 7.387 := by gcongr; exact exp2_lo.le
  have h4 : Real.log x / 7.387 ≤ (8 + x / 8000) / 7.387 := by gcongr
  have h5 : (8 + x / 8000) / 7.387 ≤ 1.09 + x / 50000 := by
    rw [div_le_iff₀ (by norm_num)]; linarith
  linarith

lemma eg_lo : (1.5 : ℝ) ≤ Real.exp Real.eulerMascheroniConstant := by
  have h1 := Real.one_half_lt_eulerMascheroniConstant
  have h2 := Real.add_one_le_exp Real.eulerMascheroniConstant
  linarith

lemma eg_hi : Real.exp Real.eulerMascheroniConstant ≤ (1.95 : ℝ) := by
  have h1 := Real.eulerMascheroniConstant_lt_two_thirds
  refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by norm_num) ?_
  rw [← Real.exp_nat_mul]
  have : Real.exp ((3 : ℕ) * Real.eulerMascheroniConstant) ≤ Real.exp 2 := by
    apply Real.exp_le_exp.2; push_cast; linarith
  have h3 := exp2_hi
  have h4 : (7.4 : ℝ) ≤ 1.95 ^ 3 := by norm_num
  exact this.trans (h3.le.trans h4)

lemma g_lo (x : ℝ) (hx : 5041 ≤ x) :
    3 * x ≤ Real.exp Real.eulerMascheroniConstant * x * Real.log (Real.log x) := by
  have h1 := ll_lo x hx
  have h2 := eg_lo
  calc 3 * x = 1.5 * x * 2 := by ring
    _ ≤ _ := by gcongr

lemma g_hi (x : ℝ) (hx : 5041 ≤ x) :
    Real.exp Real.eulerMascheroniConstant * x * Real.log (Real.log x) ≤
      1.95 * x * (2.09 + x / 50000) := by
  have h1 := ll_up x hx
  have h0 := ll_lo x hx
  have h2 := eg_hi
  gcongr

lemma sg_up (n : ℕ) (hn : 5041 ≤ n) : sg n ≤ 10 * (n : ℝ) ^ 2 / 5041 := by
  have hx : (5041 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 := sg_le n
  have h2 := log_up n (by linarith)
  have h3 : (1 + Real.log n) ≤ 10 * n / 5041 := by
    rw [le_div_iff₀ (by norm_num)]; linarith
  calc _ ≤ _ := h1
    _ ≤ (n : ℝ) * (10 * n / 5041) := by gcongr
    _ = _ := by ring

lemma up_alg (x s g : ℝ) (hx : 5041 ≤ x) (hs0 : 0 ≤ s) (hs : s ≤ 10 * x ^ 2 / 5041)
    (hg : 3 * x ≤ g) :
    0 < x * (x + 1) / 2 - s + g ∧
    1 / (x * (x + 1) / 2 - s + g) ≤ (2 / x - 2 / (x + 1)) - 5.9 * (1 / x ^ 2 - 1 / (x + 1) ^ 2)
      + 4.02 * (s / x ^ 4) := by
  have hx0 : 0 < x := by linarith
  have hB : 0 < x * (x + 1) / 2 + (3 * x - s) := by
    have : 10 * x ^ 2 / 5041 ≤ x ^ 2 / 2 := by
      rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; nlinarith
    nlinarith
  refine ⟨by linarith, ?_⟩
  have h0 : 1 / (x * (x + 1) / 2 - s + g) ≤ 1 / (x * (x + 1) / 2 + (3 * x - s)) := by
    apply one_div_le_one_div_of_le hB; linarith
  have hA : 0 < x * (x + 1) / 2 := by positivity
  have h1 : 1 / (x * (x + 1) / 2 + (3 * x - s)) ≤
      1 / (x * (x + 1) / 2) - (2.99 * x - 1.005 * s) / (x * (x + 1) / 2) ^ 2 := by
    have key : (2.99 * x - 1.005 * s) * (3 * x - s) ≤
        (0.01 * x + 0.005 * s) * (x * (x + 1) / 2) := by
      have a1 : s * s ≤ s * (10 * x ^ 2 / 5041) := by gcongr
      have a2 : 0 ≤ x * s := by positivity
      have a3 : 0 ≤ s * x ^ 2 := by positivity
      have a4 : 5041 * x ^ 2 ≤ x * x ^ 2 := by gcongr
      nlinarith
    generalize x * (x + 1) / 2 = A at *
    have e : 1 / A - (2.99 * x - 1.005 * s) / A ^ 2 = (A - (2.99 * x - 1.005 * s)) / A ^ 2 := by
      field_simp
    rw [e, div_le_div_iff₀ hB (by positivity)]
    nlinarith
  have h2 : 1 / (x * (x + 1) / 2) = 2 / x - 2 / (x + 1) := by field_simp; ring
  have h3 : s / (x * (x + 1) / 2) ^ 2 ≤ 4 * (s / x ^ 4) := by
    calc _ ≤ s / (x * x / 2) ^ 2 := by gcongr; linarith
      _ = _ := by field_simp; norm_num
  have h4 : 5.9 * (1 / x ^ 2 - 1 / (x + 1) ^ 2) ≤ 2.99 * x / (x * (x + 1) / 2) ^ 2 := by
    have e1 : 5.9 * (1 / x ^ 2 - 1 / (x + 1) ^ 2) = 5.9 * (2 * x + 1) / (x ^ 2 * (x + 1) ^ 2) := by
      field_simp; ring
    have e2 : 2.99 * x / (x * (x + 1) / 2) ^ 2 = 11.96 * x / (x ^ 2 * (x + 1) ^ 2) := by
      field_simp; norm_num
    rw [e1, e2]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have h5 : (2.99 * x - 1.005 * s) / (x * (x + 1) / 2) ^ 2 =
      2.99 * x / (x * (x + 1) / 2) ^ 2 - 1.005 * (s / (x * (x + 1) / 2) ^ 2) := by ring
  linarith

lemma lo_alg (x s g : ℝ) (hx : 5041 ≤ x) (hs0 : 0 ≤ s)
    (hg0 : 0 ≤ g) (hg : g ≤ 1.95 * x * (2.09 + x / 50000)) (hp : 0 < x * (x + 1) / 2 - s + g) :
    (2 / x - 2 / (x + 1)) - 8.16 * (1 / (x - 1) ^ 2 - 1 / x ^ 2)
      - 0.00016 * (1 / (x - 1) - 1 / x) ≤ 1 / (x * (x + 1) / 2 - s + g) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < x - 1 := by linarith
  have hA : 0 < x * (x + 1) / 2 := by positivity
  have h0 : 1 / (x * (x + 1) / 2 + g) ≤ 1 / (x * (x + 1) / 2 - s + g) := by
    apply one_div_le_one_div_of_le hp; linarith
  have h1 : 1 / (x * (x + 1) / 2) - g / (x * (x + 1) / 2) ^ 2 ≤ 1 / (x * (x + 1) / 2 + g) := by
    generalize x * (x + 1) / 2 = A at *
    have e : 1 / A - g / A ^ 2 = (A - g) / A ^ 2 := by field_simp
    rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h2 : 1 / (x * (x + 1) / 2) = 2 / x - 2 / (x + 1) := by field_simp; ring
  have h3 : g / (x * (x + 1) / 2) ^ 2 ≤ 16.32 * (1 / x ^ 3) + 0.00016 * (1 / x ^ 2) := by
    calc _ ≤ (1.95 * x * (2.09 + x / 50000)) / (x * x / 2) ^ 2 := by gcongr; linarith
      _ = 16.302 * (1 / x ^ 3) + 0.000156 * (1 / x ^ 2) := by field_simp; ring
      _ ≤ _ := by gcongr <;> norm_num
  have h4 : 1 / x ^ 3 ≤ (1 / (x - 1) ^ 2 - 1 / x ^ 2) / 2 := by
    have e : (1 / (x - 1) ^ 2 - 1 / x ^ 2) / 2 = (2 * x - 1) / (2 * (x - 1) ^ 2 * x ^ 2) := by
      field_simp; ring
    rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 ≤ x ^ 2 * (3 * x - 2) := by
      have : 0 ≤ 3 * x - 2 := by linarith
      positivity
    nlinarith
  have h5 : 1 / x ^ 2 ≤ 1 / (x - 1) - 1 / x := by
    have e : 1 / (x - 1) - 1 / x = 1 / ((x - 1) * x) := by field_simp; ring
    rw [e]
    apply one_div_le_one_div_of_le (by positivity); nlinarith
  linarith

lemma cast5 (i : ℕ) : ((i + 5041 : ℕ) : ℝ) = (i : ℝ) + 5041 := by push_cast; ring

lemma T_up (n : ℕ) (hn : 5041 ≤ n) : 0 < T n ∧
    T n ≤ (2 / (n : ℝ) - 2 / ((n : ℝ) + 1)) - 5.9 * (1 / (n : ℝ) ^ 2 - 1 / ((n : ℝ) + 1) ^ 2)
      + 4.02 * (sg n / (n : ℝ) ^ 4) := by
  have hx : (5041 : ℝ) ≤ n := by exact_mod_cast hn
  have h := up_alg n (sg n) _ hx (sg_nonneg n) (sg_up n hn) (g_lo n hx)
  exact ⟨one_div_pos.2 h.1, h.2⟩

lemma T_lo (n : ℕ) (hn : 5041 ≤ n) :
    (2 / (n : ℝ) - 2 / ((n : ℝ) + 1)) - 8.16 * (1 / ((n : ℝ) - 1) ^ 2 - 1 / (n : ℝ) ^ 2)
      - 0.00016 * (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) ≤ T n := by
  have hx : (5041 : ℝ) ≤ n := by exact_mod_cast hn
  have h := up_alg n (sg n) _ hx (sg_nonneg n) (sg_up n hn) (g_lo n hx)
  have g0 := g_lo n hx
  exact lo_alg n (sg n) _ hx (sg_nonneg n) (by linarith) (g_hi n hx) h.1

lemma sum_up (M : ℕ) : ∑ i ∈ range M, T (i + 5041) ≤ 2 / 5041 - 1 / 5041 ^ 2 := by
  have h1 : ∀ M : ℕ, ∑ i ∈ range M, T (i + 5041) ≤
      (2 / 5041 - 2 / ((M : ℝ) + 5041)) - 5.9 * (1 / 5041 ^ 2 - 1 / ((M : ℝ) + 5041) ^ 2) +
      4.02 * ∑ i ∈ range M, sg (i + 5041) / ((i + 5041 : ℕ) : ℝ) ^ 4 := by
    intro M
    induction M with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, sum_range_succ]
      have h := (T_up (k + 5041) (by omega)).2
      have e : ((k + 1 : ℕ) : ℝ) + 5041 = ((k + 5041 : ℕ) : ℝ) + 1 := by push_cast; ring
      have e' : (k : ℝ) + 5041 = ((k + 5041 : ℕ) : ℝ) := by push_cast; ring
      rw [e]
      rw [e'] at ih
      linarith
  have h2 : ∑ i ∈ range M, sg (i + 5041) / ((i + 5041 : ℕ) : ℝ) ^ 4 ≤ 1.202 / (5041 : ℝ) ^ 2 := by
    have h := sum_sg 5041 (5041 + M) rfl
    rw [Finset.sum_Ico_eq_sum_range] at h
    simp only [Nat.add_sub_cancel_left] at h
    push_cast at h ⊢
    refine le_trans (le_of_eq ?_) h
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [add_comm i 5041, add_comm (i : ℝ) 5041]
  have h3 := h1 M
  have hy : (0 : ℝ) < (M : ℝ) + 5041 := by positivity
  have h4 : 5.9 * (1 / ((M : ℝ) + 5041) ^ 2) ≤ 2 / ((M : ℝ) + 5041) := by
    rw [← div_eq_mul_one_div, div_le_div_iff₀ (by positivity) hy]
    have : (0 : ℝ) ≤ M := by positivity
    nlinarith
  norm_num at h2 h3 h4 ⊢
  linarith

lemma sum_lo (M : ℕ) : (2 / 5041 - 2 / ((M : ℝ) + 5041)) - 8.16 / 5040 ^ 2 - 0.00016 / 5040 ≤
    ∑ i ∈ range M, T (i + 5041) := by
  have h1 : (2 / 5041 - 2 / ((M : ℝ) + 5041)) - 8.16 * (1 / 5040 ^ 2 - 1 / ((M : ℝ) + 5040) ^ 2)
      - 0.00016 * (1 / 5040 - 1 / ((M : ℝ) + 5040)) ≤ ∑ i ∈ range M, T (i + 5041) := by
    induction M with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ]
      have h := T_lo (k + 5041) (by omega)
      have e : ((k + 1 : ℕ) : ℝ) + 5041 = ((k + 5041 : ℕ) : ℝ) + 1 := by push_cast; ring
      have e1 : ((k + 1 : ℕ) : ℝ) + 5040 = ((k + 5041 : ℕ) : ℝ) := by push_cast; ring
      have e' : (k : ℝ) + 5041 = ((k + 5041 : ℕ) : ℝ) := by push_cast; ring
      have e2 : (k : ℝ) + 5040 = ((k + 5041 : ℕ) : ℝ) - 1 := by push_cast; ring
      rw [e, e1]
      rw [e', e2] at ih
      linarith
  have h2 : (0 : ℝ) ≤ 1 / ((M : ℝ) + 5040) ^ 2 := by positivity
  have h3 : (0 : ℝ) ≤ 1 / ((M : ℝ) + 5040) := by positivity
  linarith

lemma T_nonneg (i : ℕ) : 0 ≤ T (i + 5041) := (T_up _ (by omega)).1.le

lemma T_summable : Summable (fun i : ℕ => T (i + 5041)) :=
  summable_of_sum_range_le T_nonneg sum_up

lemma T_tsum_up : ∑' i : ℕ, T (i + 5041) ≤ 2 / 5041 - 1 / 5041 ^ 2 :=
  Real.tsum_le_of_sum_range_le T_nonneg sum_up

lemma T_tsum_lo : 0.0003963 < ∑' i : ℕ, T (i + 5041) := by
  have h : ∀ M : ℕ, (2 / 5041 - 2 / ((M : ℝ) + 5041)) - 8.16 / 5040 ^ 2 - 0.00016 / 5040 ≤
      ∑' i : ℕ, T (i + 5041) := fun M =>
    (sum_lo M).trans (T_summable.sum_le_tsum _ fun i _ => T_nonneg i)
  have h1 := h (10 ^ 9)
  norm_num at h1 ⊢
  linarith

lemma tele : HasSum (fun i : ℕ => 1 / (((i + 5041 : ℕ) : ℝ) * (((i + 5041 : ℕ) : ℝ) + 1)))
    (1 / 5041) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun i => by positivity)]
  have h1 : ∀ M : ℕ, ∑ i ∈ range M, 1 / (((i + 5041 : ℕ) : ℝ) * (((i + 5041 : ℕ) : ℝ) + 1)) =
      1 / 5041 - ((M + 5041 : ℕ) : ℝ)⁻¹ := by
    intro M
    induction M with
    | zero => norm_num
    | succ k ih =>
      rw [sum_range_succ, ih]
      push_cast
      field_simp
      ring
  simp only [h1]
  have h2 : Tendsto (fun M : ℕ => ((M + 5041 : ℕ) : ℝ)⁻¹) atTop (nhds 0) :=
    (tendsto_add_atTop_iff_nat (f := fun M : ℕ => ((M : ℕ) : ℝ)⁻¹) 5041).2
      tendsto_inv_atTop_nhds_zero_nat
  simpa using h2.const_sub (1 / 5041 : ℝ)

end OMA.P_mse_1482881_c2

open OMA.S_mse_1482881_c2 OMA.P_mse_1482881_c2 in
theorem OMA.solution : type_of% @OMA.S_mse_1482881_c2.main := by
  have hd : ∀ n : ℕ, (delta n : ℝ) = (n : ℝ) * (n + 1) / 2 - sg n := fun n => delta_eq n
  have hT : ∀ n : ℕ, term n = T n := fun n => by unfold term T; rw [hd]
  have hlim : ∀ (f : ℕ → ℝ) (L : EReal), Tendsto (fun n => (f n : EReal)) atTop (nhds L) →
      limsup (fun n => (f n : EReal)) atTop = L ∧ liminf (fun n => (f n : EReal)) atTop = L :=
    fun f L h => ⟨h.limsup_eq, h.liminf_eq⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply hlim
    rw [EReal.tendsto_coe_nhds_top_iff]
    have h := lim_top 1 1 (Or.inl (by norm_num))
    simp only [Real.rpow_one] at h
    simpa only [hd] using h
  · intro α β
    apply hlim
    simp only [hd]
    unfold limitValue
    split_ifs with h1 h2
    · rw [EReal.tendsto_coe_nhds_top_iff]
      exact lim_top α β h1
    · obtain ⟨rfl, rfl⟩ := h2
      exact (continuous_coe_real_ereal.tendsto _).comp lim_half
    · have h3 : 2 < α ∨ (α = 2 ∧ 0 < β) := by
        push Not at h1 h2
        rcases lt_or_eq_of_le h1.1 with h | h
        · exact Or.inl h
        · exact Or.inr ⟨h.symm, lt_of_le_of_ne (h1.2 h.symm) (Ne.symm (h2 h.symm))⟩
      have := (continuous_coe_real_ereal.tendsto _).comp (lim_zero α β h3)
      simpa only [EReal.coe_zero, Function.comp_def] using this
  · simp only [hT]; exact T_summable
  · unfold C
    simp only [hT]
    rw [tele.tsum_eq]
    refine lt_of_le_of_lt T_tsum_up ?_
    norm_num
  · unfold C
    simp only [hT]
    exact T_tsum_lo
