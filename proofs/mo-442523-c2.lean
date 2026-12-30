import OMAStatements.S_mo_442523_c2

namespace OMA.P_mo_442523_c2
open Polynomial OMA.S_mo_442523_c2

lemma cs_of {p : ℝ[X]} {s : Finset ℕ} (h : p.support ⊆ s) : coeffSum p = ∑ i ∈ s, |p.coeff i| := by
  unfold coeffSum
  apply Finset.sum_subset h
  intro i _ hi
  simp [Polynomial.notMem_support_iff.mp hi]

lemma cs_nonneg (p : ℝ[X]) : 0 ≤ coeffSum p := Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma cs_add (p q : ℝ[X]) : coeffSum (p + q) ≤ coeffSum p + coeffSum q := by
  rw [cs_of (Polynomial.support_add : (p+q).support ⊆ _), cs_of (Finset.subset_union_left : p.support ⊆ p.support ∪ q.support),
    cs_of (Finset.subset_union_right : q.support ⊆ p.support ∪ q.support), ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by rw [coeff_add]; exact abs_add_le _ _

lemma cs_C_mul (c : ℝ) (p : ℝ[X]) : coeffSum (C c * p) = |c| * coeffSum p := by
  have h : (C c * p).support ⊆ p.support := by
    intro i hi
    rw [mem_support_iff, coeff_C_mul] at hi
    exact mem_support_iff.mpr (right_ne_zero_of_mul hi)
  rw [cs_of h, coeffSum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [coeff_C_mul, abs_mul]

lemma cs_X_mul (p : ℝ[X]) : coeffSum (X * p) = coeffSum p := by
  have h : ∀ q : ℝ[X], ∀ D, q.natDegree < D → coeffSum q = ∑ i ∈ Finset.range D, |q.coeff i| := by
    intro q D hD
    exact cs_of (supp_subset_range hD)
  rw [h (X * p) (p.natDegree + 2) (by have := natDegree_mul_le (p := X) (q := p); have := natDegree_X_le (R := ℝ); omega),
    h p (p.natDegree + 1) (by omega), Finset.sum_range_succ']
  simp [coeff_X_mul]

lemma cs_sum {ι : Type*} (s : Finset ι) (F : ι → ℝ[X]) :
    coeffSum (∑ i ∈ s, F i) ≤ ∑ i ∈ s, coeffSum (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeffSum]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (cs_add _ _).trans (by linarith)

lemma eval_le (p : ℝ[X]) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : |p.eval x| ≤ coeffSum p := by
  rw [eval_eq_sum, Polynomial.sum_def, coeffSum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_of_nonneg (pow_nonneg h0 i)]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ h0 h1)

lemma zeros (s : Finset ℝ) : ∀ p : ℝ[X], (∀ z ∈ s, 0 ≤ z ∧ z ≤ 1/4 ∧ p.eval z = 0) →
    ∀ x, 0 ≤ x → x ≤ 1/4 → |p.eval x| * 3 ^ s.card ≤ coeffSum p := by
  classical
  induction s using Finset.induction_on with
  | empty => intro p _ x h0 h1; simpa using eval_le p h0 (by linarith)
  | insert z s hz ih =>
    intro p hp x h0 h1
    obtain ⟨z0, z1, z2⟩ := hp z (Finset.mem_insert_self _ _)
    obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr (show p.IsRoot z from z2)
    have e : X * q = p + C z * q := by rw [hq]; ring
    have h2 := cs_add p (C z * q)
    rw [← e, cs_X_mul, cs_C_mul, abs_of_nonneg z0] at h2
    have h3 := ih q (by
      intro w hw
      obtain ⟨w0, w1, w2⟩ := hp w (Finset.mem_insert_of_mem hw)
      refine ⟨w0, w1, ?_⟩
      rw [hq, eval_mul, eval_sub, eval_X, eval_C] at w2
      rcases mul_eq_zero.mp w2 with h | h
      · exact absurd (by linarith : w = z) (fun h => hz (h ▸ hw))
      · exact h) x h0 h1
    have h4 := cs_nonneg q
    have h5 : |p.eval x| ≤ 1/4 * |q.eval x| := by
      rw [hq, eval_mul, eval_sub, eval_X, eval_C, abs_mul]
      gcongr
      rw [abs_le]; constructor <;> linarith
    rw [Finset.card_insert_of_notMem hz, pow_succ]
    have h6 : (0:ℝ) ≤ 3 ^ s.card := by positivity
    nlinarith [mul_le_mul_of_nonneg_right h5 h6]

lemma lower (p : ℝ[X]) (x : ℝ) (hx : 0 ≤ x) (n : ℝ) (hn : 0 < n)
    (h : ∀ y ∈ Set.Icc (0:ℝ) 1, |2 / n * Real.cos (x / 2 * y) - p.eval y| < 1 / n) :
    Real.exp (x / 26) / (3 * n) < coeffSum p := by
  have hpi := Real.pi_pos
  set K := ⌊x / (8 * Real.pi)⌋₊ with hK
  have hKx : (K : ℝ) * (8 * Real.pi) ≤ x := by
    rw [← le_div_iff₀ (by positivity)]; exact Nat.floor_le (by positivity)
  have hKx' : x / (8 * Real.pi) < K + 1 := Nat.lt_floor_add_one _
  have hp0 : 1 / n < |p.eval 0| := by
    have := h 0 (by simp)
    simp only [mul_zero, Real.cos_zero, mul_one] at this
    have h2 : 2 / n = 1 / n + 1 / n := by ring
    have := (abs_lt.mp this).2
    exact lt_of_lt_of_le (by linarith) (le_abs_self _)
  have key : |p.eval 0| * 3 ^ K ≤ coeffSum p := by
    rcases Nat.eq_zero_or_pos K with h0 | hpos
    · rw [h0]; simpa using eval_le p le_rfl zero_le_one
    have hK1 : (1:ℝ) ≤ K := by exact_mod_cast hpos
    have hx0 : 0 < x := by nlinarith
    let t : ℕ → ℝ := fun j => 2 * Real.pi * j / x
    have ht : ∀ j, j ≤ K → 0 ≤ t j ∧ t j ≤ 1/4 := by
      intro j hj
      have : (j:ℝ) ≤ K := by exact_mod_cast hj
      refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ hx0]; nlinarith
    have hsgn : ∀ j, j ≤ K → 0 < (-1:ℝ)^j * p.eval (t j) := by
      intro j hj
      have h1 := h (t j) ⟨(ht j hj).1, by linarith [(ht j hj).2]⟩
      have h2 : x / 2 * t j = j * Real.pi := by simp only [t]; field_simp
      rw [h2, Real.cos_nat_mul_pi] at h1
      have h3 : 2 / n = 1 / n + 1 / n := by ring
      have h4 : 0 < 1 / n := by positivity
      obtain ⟨h5, h6⟩ := abs_lt.mp h1
      rcases neg_one_pow_eq_or ℝ j with e | e <;> rw [e] at h5 h6 ⊢ <;> linarith
    have hmono : ∀ i j : ℕ, i ≤ j → t i ≤ t j := by
      intro i j hij
      have : (i:ℝ) ≤ j := by exact_mod_cast hij
      simp only [t]; gcongr
    have hz : ∀ j : ℕ, ∃ z, j < K → t j < z ∧ z < t (j+1) ∧ p.eval z = 0 := by
      intro j
      by_cases hj : j < K
      swap
      · exact ⟨0, fun h => absurd h hj⟩
      have a := hsgn j hj.le
      have b := hsgn (j+1) hj
      rw [pow_succ] at b
      have hc : ContinuousOn (fun y => (-1:ℝ)^j * p.eval y) (Set.Icc (t j) (t (j+1))) := by fun_prop
      have := intermediate_value_Ioo' (hmono j (j+1) (by omega)) hc
      obtain ⟨z, hz, hz0⟩ := this (show (0:ℝ) ∈ _ from ⟨by linarith, a⟩)
      refine ⟨z, fun _ => ⟨hz.1, hz.2, ?_⟩⟩
      simpa using hz0
    choose z hz using hz
    have hinj : Set.InjOn z (Finset.range K : Finset ℕ) := by
      have aux : ∀ i j : ℕ, i < j → j < K → z i < z j := fun i j hij hj =>
        ((hz i (by omega)).2.1.trans_le (hmono _ _ hij)).trans (hz j hj).1
      intro i hi j hj e
      simp only [Finset.coe_range, Set.mem_Iio] at hi hj
      rcases lt_trichotomy i j with h | h | h
      · exact absurd e (aux i j h hj).ne
      · exact h
      · exact absurd e (aux j i h hi).ne'
    have := zeros ((Finset.range K).image z) p (by
      intro w hw
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hw
      have hj := Finset.mem_range.mp hj
      obtain ⟨a, b, c⟩ := hz j hj
      exact ⟨(ht j hj.le).1.trans a.le, b.le.trans (ht (j+1) hj).2, c⟩) 0 le_rfl (by norm_num)
    rwa [Finset.card_image_of_injOn hinj, Finset.card_range] at this
  have hexp : Real.exp (x / 26) ≤ 3 ^ K * 3 := by
    have h3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    calc Real.exp (x / 26) ≤ Real.exp ((K+1 : ℕ) * 1) := by
          apply Real.exp_le_exp.mpr
          rw [div_lt_iff₀ (by positivity)] at hKx'
          push_cast
          have := Real.pi_lt_d2
          have : (0:ℝ) ≤ K := by positivity
          nlinarith
      _ = Real.exp 1 ^ (K+1) := by rw [Real.exp_nat_mul]
      _ ≤ 3 ^ (K+1) := by gcongr
      _ = _ := pow_succ _ _
  calc Real.exp (x / 26) / (3 * n) ≤ (3 ^ K * 3) / (3 * n) := by gcongr
    _ = 1 / n * 3 ^ K := by field_simp
    _ < |p.eval 0| * 3 ^ K := by gcongr
    _ ≤ _ := key

noncomputable def QQ (k : ℤ) : ℝ[X] := (Chebyshev.T ℝ k).comp (C 2 * X - C 1)

lemma QQ_eval (k : ℤ) (θ : ℝ) : (QQ k).eval ((1 + Real.cos θ) / 2) = Real.cos (k * θ) := by
  rw [QQ, eval_comp, ← Chebyshev.T_real_cos]
  congr 1
  simp only [eval_sub, eval_mul, eval_C, eval_X]; ring

lemma cs_QQ_nat (k : ℕ) : coeffSum (QQ (k:ℤ)) ≤ (31/5:ℝ) ^ k ∧
    coeffSum (QQ ((k+1:ℕ):ℤ)) ≤ (31/5:ℝ) ^ (k+1) := by
  have c1 : ∀ c : ℝ, coeffSum (C c) ≤ |c| := by
    intro c
    have := cs_C_mul c 1
    rw [mul_one] at this
    rw [this]
    have h1 : coeffSum (1:ℝ[X]) = 1 := by
      rw [cs_of (s := {0}) (by rw [← C_1]; exact support_C_subset 1)]; simp
    rw [h1, mul_one]
  have step : ∀ q : ℝ[X], coeffSum ((C 2 * X - C 1) * q) ≤ 3 * coeffSum q := by
    intro q
    have e : (C 2 * X - C 1) * q = C 2 * (X * q) + C (-1) * q := by
      rw [C_neg]; ring
    rw [e]
    refine (cs_add _ _).trans ?_
    rw [cs_C_mul, cs_C_mul, cs_X_mul]; norm_num; linarith
  induction k with
  | zero =>
    constructor
    · simpa [QQ] using c1 1
    · have h := step 1
      have h1 := c1 1
      simp only [C_1, abs_one] at h1
      have e : QQ ((0+1:ℕ):ℤ) = (C 2 * X - C 1) * 1 := by simp [QQ]
      rw [e]; norm_num; norm_num at h; linarith
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    have e : QQ ((k+1+1:ℕ):ℤ) = C 2 * ((C 2 * X - C 1) * QQ ((k+1:ℕ):ℤ)) + C (-1) * QQ (k:ℤ) := by
      have := Chebyshev.T_add_two ℝ (k:ℤ)
      simp only [QQ]
      push_cast
      rw [show (k:ℤ) + 1 + 1 = k + 2 by ring, this]
      simp only [sub_comp, mul_comp, X_comp, C_neg, C_1, C_ofNat, ofNat_comp]
      ring
    rw [e]
    refine (cs_add _ _).trans ?_
    rw [cs_C_mul, cs_C_mul]
    have h1 := step (QQ ((k+1:ℕ):ℤ))
    have h2 := ih.1
    have h3 := ih.2
    have h4 : (0:ℝ) ≤ (31/5)^k := by positivity
    rw [pow_succ] at h3 ⊢
    rw [pow_succ, abs_neg, abs_one, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith

lemma cs_QQ (k : ℤ) : coeffSum (QQ k) ≤ (31/5:ℝ) ^ k.natAbs := by
  rcases Int.natAbs_eq k with h | h
  · conv_lhs => rw [h]
    exact (cs_QQ_nat _).1
  · have : QQ k = QQ (k.natAbs:ℤ) := by
      conv_lhs => rw [h]
      simp only [QQ, Chebyshev.T_neg]
    rw [this]; exact (cs_QQ_nat _).1

lemma hsum (m : ℕ) : ∀ j ≤ m, ∑ l ∈ Finset.range (m+1), (31/5:ℝ) ^ ((j:ℤ)-l).natAbs ≤ 5/2 * (31/5)^m := by
  have geo : ∀ m : ℕ, ∑ l ∈ Finset.range (m+1), (31/5:ℝ) ^ l ≤ 5/2 * (31/5)^m := by
    intro m
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have : (0:ℝ) ≤ (31/5)^m := by positivity
      rw [pow_succ]; linarith
  induction m with
  | zero => intro j hj; interval_cases j; norm_num
  | succ m ih =>
    intro j hj
    rcases Nat.lt_or_ge m j with h | h
    · obtain rfl : j = m + 1 := by omega
      rw [← Finset.sum_range_reflect]
      refine le_trans (le_of_eq ?_) (geo (m+1))
      refine Finset.sum_congr rfl fun l hl => ?_
      have := Finset.mem_range.mp hl
      congr 1; omega
    · rw [Finset.sum_range_succ]
      have h1 := ih j h
      have h2 : (31/5:ℝ) ^ ((j:ℤ)-(m+1:ℕ)).natAbs ≤ (31/5)^(m+1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have : (0:ℝ) ≤ (31/5)^m := by positivity
      rw [pow_succ] at h2 ⊢; linarith

lemma avgcos (M : ℕ) (hM : 0 < M) (k : ℤ) (hk : k ≠ 0) (hkM : k.natAbs < M) (θ : ℝ) :
    ∑ i ∈ Finset.range M, Real.cos (k * (θ - 2 * Real.pi * i / M)) = 0 := by
  have hM' : (M:ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  set w : ℂ := Complex.exp (-(2 * Real.pi * k / M) * Complex.I) with hw
  have h1 : ∀ i : ℕ, Real.cos (k * (θ - 2 * Real.pi * i / M)) =
      (Complex.exp ((k * θ : ℝ) * Complex.I) * w ^ i).re := by
    intro i
    rw [hw, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_ofReal_mul_I_re]
    congr 2
    push_cast; ring
  have hwM : w ^ M = 1 := by
    rw [hw, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
    refine ⟨-k, ?_⟩
    push_cast; field_simp
  have hw1 : w ≠ 1 := by
    intro h
    rw [hw, Complex.exp_eq_one_iff] at h
    obtain ⟨n, hn⟩ := h
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
    have h2 : (2 * Real.pi * Complex.I : ℂ) * (-k) = (2 * Real.pi * Complex.I) * (n * M) := by
      field_simp at hn
      linear_combination (2 * Real.pi * Complex.I : ℂ) * hn
    have h3 := mul_left_cancel₀ hpi h2
    have h4 : -k = n * M := by exact_mod_cast h3
    have h5 : k.natAbs = n.natAbs * M := by
      rw [← Int.natAbs_neg, h4, Int.natAbs_mul, Int.natAbs_natCast]
    rcases Nat.eq_zero_or_pos n.natAbs with h6 | h6
    · rw [h6] at h5; omega
    · nlinarith
  rw [Finset.sum_congr rfl fun i _ => h1 i, ← Complex.re_sum, ← Finset.mul_sum,
    geom_sum_eq hw1, hwM]
  simp

lemma avgcos' (M : ℕ) (hM : 0 < M) (k : ℤ) (hkM : k.natAbs < M) (θ : ℝ) :
    ∑ i ∈ Finset.range M, Real.cos (k * (θ - 2 * Real.pi * i / M)) = M * (if k = 0 then 1 else 0) := by
  split_ifs with h
  · subst h; simp
  · rw [avgcos M hM k h hkM, mul_zero]

noncomputable def bb (m j : ℕ) : ℝ := Real.sin ((j+1) * (Real.pi / (m+2)))
noncomputable def KK (m : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (m+1), ∑ l ∈ Finset.range (m+1), bb m j * bb m l * Real.cos (((j:ℤ)-l:ℤ) * t)
noncomputable def BB (m : ℕ) : ℝ := ∑ j ∈ Finset.range (m+1), bb m j ^ 2

lemma KK_nonneg (m : ℕ) (t : ℝ) : 0 ≤ KK m t := by
  have : KK m t = (∑ j ∈ Finset.range (m+1), bb m j * Real.cos (j*t))^2 +
      (∑ j ∈ Finset.range (m+1), bb m j * Real.sin (j*t))^2 := by
    rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    push_cast
    rw [sub_mul, Real.cos_sub]; ring
  rw [this]; positivity

lemma BB_pos (m : ℕ) : 0 < BB m := by
  have h : 0 < bb m 0 := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · have := Real.pi_pos; positivity
    · rw [Nat.cast_zero, zero_add, one_mul]
      apply div_lt_self Real.pi_pos
      have : (0:ℝ) ≤ m := by positivity
      linarith
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨0, by simp, by positivity⟩

lemma KK_avg (m M : ℕ) (hM : m + 1 < M) (θ : ℝ) :
    ∑ i ∈ Finset.range M, KK m (θ - 2 * Real.pi * i / M) = M * BB m := by
  unfold KK BB
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj := Finset.mem_range.mp hj
  rw [Finset.sum_comm]
  have : ∀ l ∈ Finset.range (m+1), ∑ i ∈ Finset.range M,
      bb m j * bb m l * Real.cos (((j:ℤ)-l:ℤ) * (θ - 2 * Real.pi * i / M)) =
      if j = l then M * bb m j ^ 2 else 0 := by
    intro l hl
    have hl := Finset.mem_range.mp hl
    rw [← Finset.mul_sum, avgcos' M (by omega) _ (by omega)]
    by_cases h : j = l
    · subst h; simp; ring
    · have : (j:ℤ) - l ≠ 0 := by omega
      simp [h, this]
  rw [Finset.sum_congr rfl this, Finset.sum_ite_eq]
  simp [hj]

lemma bb_rec (m j : ℕ) (hj : j < m+1) :
    ∑ l ∈ Finset.range (m+1), bb m l * ((if j + 1 = l then 1 else 0) + (if j = l + 1 then 1 else 0)) =
      2 * Real.cos (Real.pi / (m+2)) * bb m j := by
  have h1 : ∑ l ∈ Finset.range (m+1), bb m l * (if j + 1 = l then 1 else 0) = bb m (j+1) := by
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range]
    split_ifs with h
    · rfl
    · obtain rfl : j = m := by omega
      unfold bb
      rw [show (((j+1:ℕ):ℝ)+1) * (Real.pi / (j+2)) = Real.pi by push_cast; field_simp; ring, Real.sin_pi]
  have h2 : ∑ l ∈ Finset.range (m+1), bb m l * (if j = l + 1 then 1 else 0) =
      Real.sin ((j:ℝ) * (Real.pi / (m+2))) := by
    rcases j with _ | j
    · simp
    · have : ∀ l, (j + 1 = l + 1) = (j = l) := fun l => by simp
      simp only [this, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range]
      rw [if_pos (by omega)]
      simp [bb]
  simp only [mul_add, Finset.sum_add_distrib]
  rw [h1, h2]
  unfold bb
  push_cast
  rw [show ((j:ℝ)+1+1) * (Real.pi / (m+2)) = (j+1) * (Real.pi / (m+2)) + Real.pi / (m+2) by ring,
    show (j:ℝ) * (Real.pi / (m+2)) = (j+1) * (Real.pi / (m+2)) - Real.pi / (m+2) by ring,
    Real.sin_add, Real.sin_sub]
  ring

lemma KK_avg_cos (m M : ℕ) (hM : m + 2 < M) (θ : ℝ) :
    ∑ i ∈ Finset.range M, KK m (θ - 2 * Real.pi * i / M) * Real.cos (θ - 2 * Real.pi * i / M) =
      M * BB m * Real.cos (Real.pi / (m+2)) := by
  unfold KK BB
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj := Finset.mem_range.mp hj
  rw [Finset.sum_comm]
  have : ∀ l ∈ Finset.range (m+1), ∑ i ∈ Finset.range M,
      bb m j * bb m l * Real.cos (((j:ℤ)-l:ℤ) * (θ - 2 * Real.pi * i / M)) * Real.cos (θ - 2 * Real.pi * i / M) =
      M * bb m j / 2 * (bb m l * ((if j + 1 = l then 1 else 0) + (if j = l + 1 then 1 else 0))) := by
    intro l hl
    have hl := Finset.mem_range.mp hl
    have e : ∀ i ∈ Finset.range M,
      bb m j * bb m l * Real.cos (((j:ℤ)-l:ℤ) * (θ - 2 * Real.pi * i / M)) * Real.cos (θ - 2 * Real.pi * i / M)
      = bb m j * bb m l / 2 * (Real.cos (((j:ℤ)-l+1:ℤ) * (θ - 2 * Real.pi * i / M)) +
        Real.cos (((j:ℤ)-l-1:ℤ) * (θ - 2 * Real.pi * i / M))) := by
      intro i _
      generalize θ - 2 * Real.pi * i / M = t
      push_cast
      rw [add_mul _ _ t, sub_mul _ 1 t, one_mul, Real.cos_add, Real.cos_sub (_ * t) t]; ring
    rw [Finset.sum_congr rfl e, ← Finset.mul_sum, Finset.sum_add_distrib,
      avgcos' M (by omega) _ (by omega), avgcos' M (by omega) _ (by omega)]
    have a : ((j:ℤ) - l + 1 = 0) = (j + 1 = l) := by apply propext; omega
    have b : ((j:ℤ) - l - 1 = 0) = (j = l + 1) := by apply propext; omega
    simp only [a, b]; ring
  rw [Finset.sum_congr rfl this, ← Finset.mul_sum, bb_rec m j hj]
  ring

lemma KK_avg_sin (m M : ℕ) (hM : m + 2 < M) (θ : ℝ) :
    ∑ i ∈ Finset.range M, KK m (θ - 2 * Real.pi * i / M) * |Real.sin ((θ - 2 * Real.pi * i / M)/2)| ≤
      M * BB m * (Real.pi / (2 * (m+2))) := by
  have hpi := Real.pi_pos
  set s := Real.sin (Real.pi / (2 * (m+2))) with hs
  have hm : (0:ℝ) ≤ m := by positivity
  have hs0 : 0 < s := by
    apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
    apply div_lt_self hpi; linarith
  have hs1 : s ≤ Real.pi / (2 * (m+2)) := Real.sin_le (by positivity)
  have hc : Real.cos (Real.pi / (m+2)) = 1 - 2 * s^2 := by
    rw [show Real.pi / (m+2) = 2 * (Real.pi / (2 * (m+2))) by field_simp, Real.cos_two_mul, hs]
    have := Real.sin_sq_add_cos_sq (Real.pi / (2 * (m+2))); linarith
  have hB := BB_pos m
  calc _ ≤ ∑ i ∈ Finset.range M, ((s/2 + 1/(4*s)) * KK m (θ - 2 * Real.pi * i / M) -
          1/(4*s) * (KK m (θ - 2 * Real.pi * i / M) * Real.cos (θ - 2 * Real.pi * i / M))) := by
        refine Finset.sum_le_sum fun i _ => ?_
        generalize θ - 2 * Real.pi * i / M = t
        have hK := KK_nonneg m t
        have h1 : Real.cos t = 1 - 2 * Real.sin (t/2) ^ 2 := by
          conv_lhs => rw [show t = 2 * (t/2) by ring, Real.cos_two_mul]
          have := Real.sin_sq_add_cos_sq (t/2); linarith
        have h2 : |Real.sin (t/2)| ≤ s/2 + 1/(4*s) - 1/(4*s) * Real.cos t := by
          rw [h1, ← sq_abs (Real.sin (t/2))]
          set y := |Real.sin (t/2)|
          have : s/2 + 1/(4*s) - 1/(4*s) * (1 - 2 * y^2) - y = (s - y)^2 / (2*s) := by field_simp; ring
          have h3 : 0 ≤ (s - y)^2 / (2*s) := by positivity
          linarith
        have := mul_le_mul_of_nonneg_left h2 hK
        linarith
    _ = M * BB m * s := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, KK_avg m M (by omega),
          KK_avg_cos m M hM, hc]
        field_simp; ring
    _ ≤ _ := by gcongr

lemma approx (f : ℝ → ℝ) (L N : ℝ) (hL : 0 ≤ L) (m : ℕ)
    (hf : ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1, |f x - f y| ≤ L * |x - y|)
    (hN : ∀ x ∈ Set.Icc (0:ℝ) 1, |f x| < N) :
    ∃ p : ℝ[X], (∀ x ∈ Set.Icc (0:ℝ) 1, |f x - p.eval x| ≤ L * (Real.pi / (2 * (m+2)))) ∧
      coeffSum p < 3 * N * (31/5)^m := by
  have hN0 : 0 < N := (abs_nonneg _).trans_lt (hN 0 (by simp))
  have hB := BB_pos m
  set M := m + 3 with hMdef
  have hM0 : (0:ℝ) < M := by rw [hMdef]; positivity
  let φ : ℕ → ℝ := fun i => 2 * Real.pi * i / M
  let u : ℝ → ℝ := fun θ => (1 + Real.cos θ) / 2
  have hu : ∀ θ, u θ ∈ Set.Icc (0:ℝ) 1 := fun θ => by
    constructor <;> simp only [u] <;> linarith [Real.neg_one_le_cos θ, Real.cos_le_one θ]
  let c : ℤ → ℝ := fun k => (∑ i ∈ Finset.range M, f (u (φ i)) * Real.cos (k * φ i)) / (M * BB m)
  have hc : ∀ k, |c k| ≤ N / BB m := by
    intro k
    simp only [c]
    rw [abs_div, abs_of_pos (by positivity : 0 < M * BB m), div_le_div_iff₀ (by positivity) hB]
    have : |∑ i ∈ Finset.range M, f (u (φ i)) * Real.cos (k * φ i)| ≤ ∑ i ∈ Finset.range M, N := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul]
      calc _ ≤ N * 1 := mul_le_mul (hN _ (hu _)).le (Real.abs_cos_le_one _) (abs_nonneg _) hN0.le
        _ = N := mul_one _
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
    calc _ ≤ (M * N) * BB m := by gcongr
      _ = _ := by ring
  refine ⟨∑ j ∈ Finset.range (m+1), ∑ l ∈ Finset.range (m+1),
    C (bb m j * bb m l * c ((j:ℤ)-l)) * QQ ((j:ℤ)-l), ?_, ?_⟩
  · intro x hx
    set θ := Real.arccos (2*x-1) with hθ
    have hxθ : x = u θ := by
      simp only [u]
      rw [hθ, Real.cos_arccos (by linarith [hx.1]) (by linarith [hx.2])]; ring
    rw [hxθ]
    have e1 : (∑ j ∈ Finset.range (m+1), ∑ l ∈ Finset.range (m+1),
        C (bb m j * bb m l * c ((j:ℤ)-l)) * QQ ((j:ℤ)-l)).eval (u θ) =
        (∑ i ∈ Finset.range M, f (u (φ i)) * ((KK m (θ - φ i) + KK m (-θ - φ i))/2)) / (M * BB m) := by
      simp only [eval_finsetSum, eval_mul, eval_C]
      rw [eq_div_iff (by positivity), Finset.sum_mul]
      simp only [KK, ← Finset.sum_add_distrib, Finset.sum_div, Finset.mul_sum]
      rw [Finset.sum_comm (s := Finset.range M)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm (s := Finset.range M), Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [show u θ = (1 + Real.cos θ)/2 from rfl, QQ_eval]
      simp only [c]
      generalize ((j:ℤ)-l) = k
      have : ∀ i ∈ Finset.range M, f (u (φ i)) * ((bb m j * bb m l * Real.cos (k * (θ - φ i)) +
          bb m j * bb m l * Real.cos (k * (-θ - φ i)))/2) =
          bb m j * bb m l * Real.cos (k * θ) * (f (u (φ i)) * Real.cos (k * φ i)) := by
        intro i _
        rw [mul_sub, mul_sub, mul_neg, Real.cos_sub, Real.cos_sub, Real.cos_neg, Real.sin_neg]; ring
      rw [Finset.sum_congr rfl this, ← Finset.mul_sum]
      field_simp
    have a1 := KK_avg m M (by omega) θ
    have a2 := KK_avg m M (by omega) (-θ)
    have s1 := KK_avg_sin m M (by omega) θ
    have s2 := KK_avg_sin m M (by omega) (-θ)
    have e2 : f (u θ) = (∑ i ∈ Finset.range M, f (u θ) * ((KK m (θ - φ i) + KK m (-θ - φ i))/2)) / (M * BB m) := by
      rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib]
      simp only [φ]
      rw [a1, a2]; field_simp; ring
    rw [e1]
    conv_lhs => rw [e2]
    rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos (by positivity : 0 < M * BB m),
      div_le_iff₀ (by positivity)]
    have g1 : ∀ i, |f (u θ) - f (u (φ i))| ≤ L * (|Real.sin ((θ + φ i)/2)| * |Real.sin ((θ - φ i)/2)|) := by
      intro i
      refine (hf _ (hu _) _ (hu _)).trans (le_of_eq ?_)
      congr 1
      simp only [u]
      rw [show (1 + Real.cos θ)/2 - (1 + Real.cos (φ i))/2 = (Real.cos θ - Real.cos (φ i))/2 by ring,
        Real.cos_sub_cos, ← abs_mul,
        show -2 * Real.sin ((θ + φ i)/2) * Real.sin ((θ - φ i)/2) / 2 = -(Real.sin ((θ + φ i)/2) * Real.sin ((θ - φ i)/2)) by ring, abs_neg]
    calc _ ≤ ∑ i ∈ Finset.range M, L/2 * (KK m (θ - φ i) * |Real.sin ((θ - φ i)/2)| +
            KK m (-θ - φ i) * |Real.sin ((-θ - φ i)/2)|) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          have k1 := KK_nonneg m (θ - φ i)
          have k2 := KK_nonneg m (-θ - φ i)
          rw [← sub_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (KK m (θ - φ i) + KK m (-θ - φ i))/2)]
          have n1 : |Real.sin ((-θ - φ i)/2)| = |Real.sin ((θ + φ i)/2)| := by
            rw [show (-θ - φ i)/2 = -((θ + φ i)/2) by ring, Real.sin_neg, abs_neg]
          rw [n1]
          have g := g1 i
          have p1 := Real.abs_sin_le_one ((θ + φ i)/2)
          have p2 := Real.abs_sin_le_one ((θ - φ i)/2)
          have q1 := abs_nonneg (Real.sin ((θ + φ i)/2))
          have q2 := abs_nonneg (Real.sin ((θ - φ i)/2))
          have r1 : |f (u θ) - f (u (φ i))| ≤ L * |Real.sin ((θ - φ i)/2)| :=
            g.trans (by gcongr; exact mul_le_of_le_one_left q2 p1)
          have r2 : |f (u θ) - f (u (φ i))| ≤ L * |Real.sin ((θ + φ i)/2)| :=
            g.trans (by gcongr; exact mul_le_of_le_one_right q1 p2)
          have := mul_le_mul_of_nonneg_right r1 k1
          have := mul_le_mul_of_nonneg_right r2 k2
          linarith
      _ ≤ _ := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
          have := mul_le_mul_of_nonneg_left (add_le_add s1 s2) (by positivity : 0 ≤ L/2)
          refine this.trans (le_of_eq ?_)
          ring
  · set R : ℝ := (31/5)^m with hR
    have hR0 : 0 < R := by positivity
    have t1 : ∑ j ∈ Finset.range (m+1), ∑ l ∈ Finset.range (m+1),
        bb m j ^ 2 * (31/5:ℝ) ^ ((j:ℤ)-l).natAbs ≤ BB m * (5/2 * R) := by
      rw [BB, Finset.sum_mul]
      refine Finset.sum_le_sum fun j hj => ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hsum m j (by have := Finset.mem_range.mp hj; omega)) (sq_nonneg _)
    have t2 : ∑ j ∈ Finset.range (m+1), ∑ l ∈ Finset.range (m+1),
        bb m l ^ 2 * (31/5:ℝ) ^ ((j:ℤ)-l).natAbs ≤ BB m * (5/2 * R) := by
      rw [Finset.sum_comm]
      refine le_trans (le_of_eq ?_) t1
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
      congr 2; omega
    calc _ ≤ ∑ j ∈ Finset.range (m+1), ∑ l ∈ Finset.range (m+1),
          (N / BB m / 2) * (bb m j ^ 2 * (31/5:ℝ) ^ ((j:ℤ)-l).natAbs + bb m l ^ 2 * (31/5:ℝ) ^ ((j:ℤ)-l).natAbs) := by
          refine (cs_sum _ _).trans (Finset.sum_le_sum fun j _ => (cs_sum _ _).trans (Finset.sum_le_sum fun l _ => ?_))
          rw [cs_C_mul, abs_mul]
          have h1 : |bb m j * bb m l| ≤ (bb m j ^ 2 + bb m l ^ 2)/2 := by
            rw [abs_le]; constructor <;> nlinarith [sq_nonneg (bb m j - bb m l), sq_nonneg (bb m j + bb m l)]
          calc _ ≤ ((bb m j ^ 2 + bb m l ^ 2)/2 * (N / BB m)) * (31/5:ℝ) ^ ((j:ℤ)-l).natAbs :=
                mul_le_mul (mul_le_mul h1 (hc _) (abs_nonneg _) (by positivity)) (cs_QQ _) (cs_nonneg _) (by positivity)
            _ = _ := by ring
      _ ≤ (N / BB m / 2) * (BB m * (5/2 * R) + BB m * (5/2 * R)) := by
          refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (add_le_add t1 t2) (by positivity))
          simp only [Finset.mul_sum, mul_add, Finset.sum_add_distrib]
      _ = 5/2 * N * R := by field_simp; ring
      _ < 3 * N * R := by nlinarith [mul_pos hN0 hR0]

lemma expo (x : ℝ) (hx : 0 ≤ x) (m : ℕ) (hm : (m:ℝ) ≤ Real.pi * x / 2) : (31/5:ℝ)^m ≤ Real.exp (3 * x) := by
  have h1 : (31/5:ℝ) ≤ Real.exp (19/10) := by
    have h := Real.exp_one_gt_d9
    have e : Real.exp (19/10) = Real.exp 1 ^ 2 * Real.exp (-(1/10)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
    have h2 := Real.add_one_le_exp (-(1/10):ℝ)
    rw [e]
    have : (7.38:ℝ) ≤ Real.exp 1 ^ 2 := by nlinarith
    nlinarith
  calc (31/5:ℝ)^m ≤ Real.exp (19/10) ^ m := by gcongr
    _ = Real.exp (m * (19/10)) := by rw [← Real.exp_nat_mul]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have := Real.pi_lt_d2
      nlinarith


end OMA.P_mo_442523_c2

open OMA.S_mo_442523_c2 OMA.P_mo_442523_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_442523_c2.main := by
  refine ⟨?_, ?_⟩
  · intro N L n hn f hf hN
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have hL : (0:ℝ) ≤ L := L.2
    have hpi := Real.pi_pos
    have hN0 : 0 < N := (abs_nonneg _).trans_lt (hN 0 (by simp))
    have hx : (0:ℝ) ≤ L * n := by positivity
    set m := ⌊Real.pi * ((L:ℝ) * n) / 2⌋₊ with hm
    have hm1 : (m:ℝ) ≤ Real.pi * ((L:ℝ) * n) / 2 := Nat.floor_le (by positivity)
    have hm2 : Real.pi * ((L:ℝ) * n) / 2 < m + 1 := Nat.lt_floor_add_one _
    obtain ⟨p, hp1, hp2⟩ := approx f L N hL m (fun x hx y hy => by
      have := hf.dist_le_mul x hx y hy
      rwa [Real.dist_eq, Real.dist_eq] at this) hN
    refine ⟨p, fun x hx => (hp1 x hx).trans_lt ?_, hp2.trans_le ?_⟩
    · have hm0 : (0:ℝ) ≤ m := by positivity
      rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity) hn']
      nlinarith
    · have := expo (L * n) hx m hm1
      rw [← mul_assoc] at this
      exact mul_le_mul_of_nonneg_left this (by positivity)
  · intro U hU N L n hn hN
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have hL : (0:ℝ) ≤ L := L.2
    obtain ⟨p, hp1, hp2⟩ := hU N L n hn (fun y => 2 / (n:ℝ) * Real.cos ((L:ℝ) * n / 2 * y)) (by
      apply LipschitzOnWith.of_dist_le_mul
      intro x _ y _
      rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 2 / (n:ℝ))]
      have h := Real.abs_cos_sub_cos_le ((L:ℝ) * n / 2 * x) ((L:ℝ) * n / 2 * y)
      rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (L:ℝ) * n / 2)] at h
      calc _ ≤ 2 / (n:ℝ) * ((L:ℝ) * n / 2 * |x - y|) := by gcongr
        _ = _ := by field_simp) (by
      intro x _
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 / (n:ℝ))]
      exact (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans_lt hN)
    exact (lower p (L * n) (by positivity) n hn' hp1).trans hp2
