import OMAStatements.S_mo_208877_c2

namespace OMA.P_mo_208877_c2

open Finset OMA.S_mo_208877_c2

/-- partial sums of the power series with sign coefficients `a` -/
noncomputable def S (a : ℕ → ℤˣ) (N : ℕ) (z : ℂ) : ℂ := ∑ t ∈ range N, z ^ t * ((a t : ℤ) : ℂ)

def glue (M : ℕ) (a b : ℕ → ℤˣ) (e : ℤˣ) (t : ℕ) : ℤˣ := if t < M then a t else e * b (t - M)

lemma S_glue_le {M N : ℕ} (h : N ≤ M) (a b : ℕ → ℤˣ) (e : ℤˣ) (z : ℂ) :
    S (glue M a b e) N z = S a N z := by
  refine sum_congr rfl fun t ht => ?_
  rw [glue, if_pos (lt_of_lt_of_le (mem_range.1 ht) h)]

lemma S_glue_add (M m : ℕ) (a b : ℕ → ℤˣ) (e : ℤˣ) (z : ℂ) :
    S (glue M a b e) (M + m) z = S a M z + z ^ M * ((e : ℤ) : ℂ) * S b m z := by
  have h := S_glue_le (le_refl M) a b e z
  unfold S at h ⊢
  rw [sum_range_add, h, mul_sum]
  congr 1
  refine sum_congr rfl fun t _ => ?_
  rw [glue, if_neg (by omega), Nat.add_sub_cancel_left]
  push_cast
  ring

lemma real_ineq (M m p q : ℝ) (hm : 0 ≤ m) (hmM : m ≤ M) (hM : 0 < M) (hp : p ≤ √2 * √M)
    (hq : q ≤ (2 + √2) * √m) : p + q ≤ (2 + √2) * √(M + m) := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2' : 0 ≤ √2 := Real.sqrt_nonneg _
  have hA : √M ^ 2 = M := Real.sq_sqrt hM.le
  have hA' : 0 < √M := Real.sqrt_pos.2 hM
  have hr : √m ^ 2 = m := Real.sq_sqrt hm
  have hr' : 0 ≤ √m := Real.sqrt_nonneg _
  have hs : √(M + m) ^ 2 = M + m := Real.sq_sqrt (by linarith)
  have hs' : 0 < √(M + m) := Real.sqrt_pos.2 (by linarith)
  have hrA : √m ≤ √M := Real.sqrt_le_sqrt hmM
  have hsA : √(M + m) ≤ √2 * √M := by
    rw [← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt (by linarith)
  generalize √M = A at *
  generalize √m = r at *
  generalize √(M + m) = s at *
  generalize √2 = w at *
  have key : w * A ≤ (2 + w) * (s - r) := by
    refine le_of_mul_le_mul_right ?_ (show 0 < s + r by linarith)
    have e1 : (2 + w) * (s - r) * (s + r) = (2 + w) * A ^ 2 := by
      have : (s - r) * (s + r) = A ^ 2 := by nlinarith
      rw [mul_assoc, this]
    have e2 : w * A * (s + r) ≤ w * A * (w * A + A) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e3 : w * A * (w * A + A) = (2 + w) * A ^ 2 := by
      linear_combination A ^ 2 * h2
    linarith
  linarith

lemma norm_sign (e : ℤˣ) : ‖((e : ℤ) : ℂ)‖ = 1 := by
  rcases Int.units_eq_one_or e with h | h <;> simp [h]

lemma rs (k : ℕ) : ∃ a b : ℕ → ℤˣ, ∀ z : ℂ, ‖z‖ = 1 →
    ‖S a (2 ^ k) z‖ ^ 2 + ‖S b (2 ^ k) z‖ ^ 2 = 2 ^ (k + 1) ∧
    ∀ N : ℕ, N ≤ 2 ^ k → ‖S a N z‖ ≤ (2 + √2) * √N ∧ ‖S b N z‖ ≤ (2 + √2) * √N := by
  induction k with
  | zero =>
    refine ⟨fun _ => 1, fun _ => 1, fun z _ => ⟨by norm_num [S], fun N hN => ?_⟩⟩
    have h2' : 0 ≤ √2 := Real.sqrt_nonneg _
    interval_cases N
    · simp [S]
    · simp [S]; linarith
  | succ k ih =>
    obtain ⟨a, b, h⟩ := ih
    refine ⟨glue (2 ^ k) a b 1, glue (2 ^ k) a b (-1), fun z hz => ?_⟩
    obtain ⟨h1, h3⟩ := h z hz
    constructor
    · rw [show 2 ^ (k + 1) = 2 ^ k + 2 ^ k by ring, S_glue_add, S_glue_add]
      have hp := parallelogram_law_with_norm ℝ (S a (2 ^ k) z) (z ^ 2 ^ k * S b (2 ^ k) z)
      have hn : ‖z ^ 2 ^ k * S b (2 ^ k) z‖ = ‖S b (2 ^ k) z‖ := by simp [hz]
      rw [hn] at hp
      have e1 : S a (2 ^ k) z + z ^ 2 ^ k * (((1 : ℤˣ) : ℤ) : ℂ) * S b (2 ^ k) z
        = S a (2 ^ k) z + z ^ 2 ^ k * S b (2 ^ k) z := by simp
      have e2 : S a (2 ^ k) z + z ^ 2 ^ k * (((-1 : ℤˣ) : ℤ) : ℂ) * S b (2 ^ k) z
        = S a (2 ^ k) z - z ^ 2 ^ k * S b (2 ^ k) z := by simp [sub_eq_add_neg]
      rw [e1, e2]
      have : (2 : ℝ) ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by ring
      rw [this, ← h1]
      nlinarith [hp]
    · have main : ∀ e : ℤˣ, ∀ N : ℕ, N ≤ 2 ^ (k + 1) →
          ‖S (glue (2 ^ k) a b e) N z‖ ≤ (2 + √2) * √N := by
        intro e N hN
        rcases le_total N (2 ^ k) with hle | hle
        · rw [S_glue_le hle]; exact (h3 N hle).1
        · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hle
          have hm : m ≤ 2 ^ k := by rw [pow_succ] at hN; omega
          rw [S_glue_add]
          refine (norm_add_le _ _).trans ?_
          have hn : ‖z ^ 2 ^ k * ((e : ℤ) : ℂ) * S b m z‖ = ‖S b m z‖ := by
            rw [norm_mul, norm_mul, norm_sign, norm_pow, hz]; simp
          rw [hn]
          push_cast
          refine real_ineq _ _ _ _ (by positivity) (by exact_mod_cast hm) (by positivity) ?_
            (h3 m hm).2
          rw [← Real.sqrt_mul (by norm_num)]
          refine Real.le_sqrt_of_sq_le ?_
          have : (2 : ℝ) ^ (k + 1) = 2 * 2 ^ k := by ring
          rw [← this, ← h1]
          nlinarith [sq_nonneg ‖S b (2 ^ k) z‖]
      exact fun N hN => ⟨main 1 N hN, main (-1) N hN⟩

lemma norm_w (n : ℕ) : ‖Complex.exp (-2 * Real.pi * Complex.I / n)‖ = 1 := by
  have : (-2 * Real.pi * Complex.I / n : ℂ) = ((-2 * Real.pi / n : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

lemma good (n : ℕ) : ∃ x : Fin n → ℤˣ, ∀ s, ‖dft n x s‖ ≤ (2 + √2) * √n := by
  obtain ⟨a, _, h⟩ := rs n
  refine ⟨fun t => a t, fun s => ?_⟩
  have := ((h (Complex.exp (-2 * Real.pi * Complex.I / n) ^ (s : ℕ))
    (by rw [norm_pow, norm_w, one_pow])).2 n Nat.lt_two_pow_self.le).1
  unfold S at this
  rw [← Fin.sum_univ_eq_sum_range (fun t => (Complex.exp (-2 * Real.pi * Complex.I / n) ^ (s : ℕ)) ^ t
    * ((a t : ℤ) : ℂ))] at this
  unfold dft
  simpa only [pow_mul] using this

def flip {n : ℕ} (x : Fin n → ℤˣ) (T : Finset (Fin n)) (t : Fin n) : ℤˣ :=
  if t ∈ T then -x t else x t

lemma flip_inj {n : ℕ} (x : Fin n → ℤˣ) : Function.Injective (flip x) := by
  intro T U h
  ext t
  have ht := congrFun h t
  unfold flip at ht
  have hne : -x t ≠ x t := by
    rcases Int.units_eq_one_or (x t) with h | h <;> rw [h] <;> decide
  split_ifs at ht with h1 h2 h2
  · simp [h1, h2]
  · exact absurd ht hne
  · exact absurd ht.symm hne
  · simp [h1, h2]

lemma flip_dft {n : ℕ} (x : Fin n → ℤˣ) (T : Finset (Fin n)) (s : Fin n) :
    ‖dft n (flip x T) s‖ ≤ ‖dft n x s‖ + 2 * #T := by
  have h : dft n (flip x T) s = dft n x s + ∑ t ∈ T,
      Complex.exp (-2 * Real.pi * Complex.I / n) ^ ((s : ℕ) * (t : ℕ)) * (-2 * ((x t : ℤ) : ℂ)) := by
    unfold dft
    rw [← Finset.sum_filter_add_sum_filter_not univ (· ∈ T),
      ← Finset.sum_filter_add_sum_filter_not univ (· ∈ T) (fun t => _ * ((x t : ℤ) : ℂ))]
    have hT : univ.filter (· ∈ T) = T := by ext; simp
    rw [hT, add_right_comm, ← sum_add_distrib]
    congr 1
    · refine sum_congr rfl fun t ht => ?_
      rw [flip, if_pos ht]; push_cast; ring
    · refine sum_congr rfl fun t ht => ?_
      rw [flip, if_neg (mem_filter.1 ht).2]
  rw [h]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_sum_le _ _).trans ?_))
  refine (sum_le_card_nsmul T _ 2 fun t _ => ?_).trans (by simp [mul_comm])
  rw [norm_mul, norm_mul, norm_pow, norm_w, norm_sign]
  simp

lemma count (n k : ℕ) (h : (2 + √2) * √n + 2 * k ≤ 5 * √n) :
    (n.choose k : ℝ) / 2 ^ n ≤ prob n 5 := by
  classical
  obtain ⟨x, hx⟩ := good n
  unfold prob
  gcongr
  have h1 : #((powersetCard k (univ : Finset (Fin n))).image (flip x)) = n.choose k := by
    rw [card_image_of_injective _ (flip_inj x), card_powersetCard, card_univ, Fintype.card_fin]
  rw [← h1]
  refine card_le_card fun y hy => ?_
  obtain ⟨T, hT, rfl⟩ := mem_image.1 hy
  rw [mem_filter]
  refine ⟨mem_univ _, fun s => (flip_dft x T s).trans ?_⟩
  rw [(mem_powersetCard.1 hT).2]
  linarith [hx s]

end OMA.P_mo_208877_c2

open OMA.P_mo_208877_c2 OMA.S_mo_208877_c2 Filter in
theorem OMA.solution : type_of% @OMA.S_mo_208877_c2.main := by
  intro c
  obtain ⟨k, hk⟩ := exists_nat_gt (max c 0)
  have hkc : c < k := (le_max_left _ _).trans_lt hk
  have hk0 : 0 < k := by exact_mod_cast (le_max_right c 0).trans_lt hk
  have hlim : Tendsto (fun n : ℕ => (1 / (2 ^ k * (k.factorial : ℝ))) * (n : ℝ) ^ ((k : ℝ) - c)) atTop atTop :=
    ((tendsto_rpow_atTop (sub_pos.2 hkc)).comp tendsto_natCast_atTop_atTop).const_mul_atTop
      (by positivity)
  refine tendsto_atTop_mono' _ ?_ hlim
  have hs : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hs.eventually_ge_atTop (4 * k : ℝ), eventually_ge_atTop (2 * k)] with n hn hkn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h2 : √2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hc := count n k (by nlinarith [Real.sqrt_nonneg (n : ℝ)])
  have hch : ((n : ℝ) / 2) ^ k / k.factorial ≤ n.choose k := by
    refine le_trans ?_ (Nat.pow_le_choose k n)
    have h3 : (n : ℝ) / 2 ≤ ((n + 1 - k : ℕ) : ℝ) := by
      have h4 : n ≤ 2 * (n + 1 - k) := by omega
      have h5 : (n : ℝ) ≤ 2 * ((n + 1 - k : ℕ) : ℝ) := by exact_mod_cast h4
      linarith
    gcongr
  have hnc : 0 < (n : ℝ) ^ c := Real.rpow_pos_of_pos hn0 c
  rw [le_div_iff₀ (by positivity)]
  calc 1 / (2 ^ k * (k.factorial : ℝ)) * (n : ℝ) ^ ((k : ℝ) - c) * ((n : ℝ) ^ c / 2 ^ n)
      = ((n : ℝ) / 2) ^ k / k.factorial / 2 ^ n := by
        rw [Real.rpow_sub hn0, Real.rpow_natCast, div_pow]; field_simp
    _ ≤ (n.choose k : ℝ) / 2 ^ n := by gcongr
    _ ≤ _ := hc
