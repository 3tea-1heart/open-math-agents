import OMAStatements.S_mo_314219_c2

namespace OMA.P_mo_314219_c2
open Filter Asymptotics OMA.S_mo_314219_c2 Finset

noncomputable def e (j : ℕ) : ℝ := (euler j : ℝ)

noncomputable def P (n : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ range (n + 1), ((2 * n).choose (2 * j) : ℝ) * e j * x ^ (2 * (n - j))

noncomputable def A (d N n : ℕ) : ℝ :=
  ∑ j ∈ Icc 1 N, (-1 : ℝ) ^ j * ((d : ℝ) * j - 1) ^ (2 * n)

lemma e_zero : e 0 = 1 := by simp [e, euler]

lemma e_rec (n : ℕ) (hn : 1 ≤ n) :
    ∑ j ∈ range (n + 1), ((2 * n).choose (2 * j) : ℝ) * e j = 0 := by
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [sum_range_succ]
  have h : e (n + 1) = -∑ j ∈ range (n + 1), ((2 * (n + 1)).choose (2 * j) : ℝ) * e j := by
    unfold e
    rw [euler, Finset.sum_range]
    push_cast
    rfl
  rw [h]; simp

lemma split (f : ℕ → ℝ) (n : ℕ) : ∑ k ∈ range (2 * n + 1), f k =
    ∑ i ∈ range (n + 1), f (2 * i) + ∑ i ∈ range n, f (2 * i + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ (fun i => f (2 * i)) (n + 1),
      sum_range_succ (fun i => f (2 * i + 1)) n]
    ring_nf

lemma bin (x : ℝ) (n : ℕ) : (x + 1) ^ (2 * n) + (x - 1) ^ (2 * n) =
    2 * ∑ i ∈ range (n + 1), ((2 * n).choose (2 * i) : ℝ) * x ^ (2 * (n - i)) := by
  rw [show x + 1 = 1 + x by ring, show x - 1 = -1 + x by ring, add_pow, add_pow,
    ← sum_add_distrib, split, mul_sum]
  have h2 : ∑ i ∈ range n, ((1:ℝ) ^ (2 * i + 1) * x ^ (2 * n - (2 * i + 1)) *
      ((2 * n).choose (2 * i + 1) : ℝ) +
      (-1) ^ (2 * i + 1) * x ^ (2 * n - (2 * i + 1)) * ((2 * n).choose (2 * i + 1) : ℝ)) = 0 := by
    apply sum_eq_zero
    intro i _
    simp [pow_succ, pow_mul]
  rw [h2, add_zero]
  apply sum_congr rfl
  intro i _
  rw [show 2 * n - 2 * i = 2 * (n - i) by omega]
  simp [pow_mul]
  ring

lemma key (n : ℕ) (x : ℝ) : P n (x + 1) + P n (x - 1) = 2 * x ^ (2 * n) := by
  unfold P
  rw [← sum_add_distrib]
  have h1 : ∀ j ∈ range (n + 1), ((2 * n).choose (2 * j) : ℝ) * e j * (x + 1) ^ (2 * (n - j)) +
      ((2 * n).choose (2 * j) : ℝ) * e j * (x - 1) ^ (2 * (n - j)) =
      ∑ l ∈ Ico j (n + 1), 2 * (((2 * n).choose (2 * l) : ℝ) * x ^ (2 * (n - l))) *
        (((2 * l).choose (2 * j) : ℝ) * e j) := by
    intro j hj
    rw [mem_range] at hj
    rw [← mul_add, bin, sum_Ico_eq_sum_range, mul_sum, mul_sum,
      show n + 1 - j = n - j + 1 by omega]
    apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    have hc := Nat.choose_mul (n := 2 * n) (k := 2 * (j + i)) (s := 2 * j) (by omega)
    rw [show 2 * n - 2 * j = 2 * (n - j) by omega, show 2 * (j + i) - 2 * j = 2 * i by omega] at hc
    have hc' : ((2 * n).choose (2 * (j + i)) : ℝ) * ((2 * (j + i)).choose (2 * j) : ℝ) =
      ((2 * n).choose (2 * j) : ℝ) * ((2 * (n - j)).choose (2 * i) : ℝ) := by exact_mod_cast hc
    rw [show n - (j + i) = n - j - i by omega]
    linear_combination (-2 * e j * x ^ (2 * (n - j - i))) * hc'
  rw [sum_congr rfl h1, sum_comm' (t' := range (n + 1)) (s' := fun l => range (l + 1))
    (by intro a b; simp only [mem_range, mem_Ico]; omega)]
  simp_rw [← mul_sum]
  rw [sum_range_succ', sum_eq_zero]
  · simp [e_zero]
  · intro l _
    rw [e_rec (l + 1) (by omega), mul_zero]

lemma P_zero (n : ℕ) : P n 0 = e n := by
  unfold P
  rw [sum_range_succ, sum_eq_zero]
  · simp
  · intro j hj
    rw [mem_range] at hj
    rw [zero_pow (by omega), mul_zero]

lemma P_one (n : ℕ) (hn : 1 ≤ n) : P n 1 = 0 := by
  unfold P; simpa using e_rec n hn

lemma A_succ (d N n : ℕ) : A d (N + 1) n = A d N n +
    (-1) ^ (N + 1) * ((d : ℝ) * (N + 1) - 1) ^ (2 * n) := by
  unfold A; rw [sum_Icc_succ_top (by omega)]; push_cast; ring

lemma P_even (n N : ℕ) : P n (2 * N) = (-1) ^ N * (2 * A 2 N n + e n) := by
  induction N with
  | zero => simp [P_zero, A]
  | succ N ih =>
    have h := key n (2 * N + 1)
    rw [show (2 * (N:ℝ) + 1 - 1) = 2 * N by ring, ih] at h
    rw [A_succ]
    push_cast
    rw [show 2 * ((N:ℝ) + 1) = 2 * N + 1 + 1 by ring,
      show (2 * (N:ℝ) + 1 + 1 - 1) = 2 * N + 1 by ring]
    have hs : ((-1:ℝ) ^ N) * (-1) ^ N = 1 := by rw [← mul_pow]; simp
    rw [pow_succ]
    linear_combination h - 2 * (2 * (N:ℝ) + 1) ^ (2 * n) * hs

lemma P_odd (n N : ℕ) (hn : 1 ≤ n) : |P n (2 * N + 1)| ≤ 2 * N * (2 * N + 1 : ℝ) ^ (2 * n) := by
  induction N with
  | zero => simp [P_one n hn]
  | succ N ih =>
    have h := key n (2 * N + 1 + 1)
    rw [show (2 * (N:ℝ) + 1 + 1 - 1) = 2 * N + 1 by ring] at h
    push_cast
    rw [show 2 * ((N:ℝ) + 1) + 1 = 2 * N + 1 + 1 + 1 by ring]
    have e1 : P n (2 * N + 1 + 1 + 1) = 2 * (2 * (N:ℝ) + 1 + 1) ^ (2 * n) - P n (2 * N + 1) := by
      linarith
    rw [e1]
    have b1 : (2 * (N:ℝ) + 1 + 1) ^ (2 * n) ≤ (2 * N + 1 + 1 + 1) ^ (2 * n) := by gcongr; linarith
    have b2 : (2 * (N:ℝ) + 1) ^ (2 * n) ≤ (2 * N + 1 + 1 + 1) ^ (2 * n) := by gcongr; linarith
    have b3 := mul_le_mul_of_nonneg_left b2 (by positivity : (0:ℝ) ≤ 2 * N)
    have b0 : (0:ℝ) ≤ (2 * (N:ℝ) + 1 + 1) ^ (2 * n) := by positivity
    rw [abs_le] at ih ⊢
    constructor <;> nlinarith [ih.1, ih.2]

lemma lhs_eq (r m n : ℕ) : (lhs r m n : ℝ) = P n ((r : ℝ) ^ m) - e n := by
  unfold lhs P
  rw [sum_range_succ]
  push_cast
  simp only [Nat.sub_self, mul_zero, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, one_mul,
    add_sub_cancel_right]
  apply sum_congr rfl
  intro j _
  rw [← pow_mul, show m * (2 * (n - j)) = 2 * m * (n - j) by ring]
  unfold e; ring

lemma rhs_eq (r m n : ℕ) : (rhs r m n : ℝ) = 2 * (-1) ^ r * A r (r ^ (m - 1)) n := by
  unfold rhs A; push_cast; rfl

lemma lhs_even (r m n : ℕ) (hm : 2 ≤ m) (hr : Even r) :
    ∃ N, 2 * N = r ^ m ∧ Even N ∧ (lhs r m n : ℝ) = 2 * A 2 N n := by
  obtain ⟨s, rfl⟩ := hr
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  refine ⟨2 * (s ^ 2 * (s + s) ^ k), by ring, even_two_mul _, ?_⟩
  have h := P_even n (2 * (s ^ 2 * (s + s) ^ k))
  rw [Even.neg_one_pow (even_two_mul _)] at h
  rw [lhs_eq, show (((s + s : ℕ) : ℝ)) ^ (k + 2) = 2 * ((2 * (s ^ 2 * (s + s) ^ k) : ℕ) : ℝ) by
    push_cast; ring, h]
  ring

lemma part1 (m n : ℕ) (hm : 2 ≤ m) :
    lhs 2 m n = 2 * ∑ j ∈ Finset.Icc (1 : ℕ) (2 ^ (m - 1)), (-1) ^ j * (2 * (j : ℤ) - 1) ^ (2 * n) := by
  obtain ⟨N, h1, -, h⟩ := lhs_even 2 m n hm even_two
  have hN : N = 2 ^ (m - 1) := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [pow_succ] at h1; simp; omega
  subst hN
  unfold A at h
  exact_mod_cast h

lemma growth (c : ℝ) (h : e =O[atTop] fun n : ℕ => (c ^ (2 * n) : ℝ)) : False := by
  set y : ℝ := Real.pi / 2 with hy
  set f : ℕ → ℝ := fun n => (-1) ^ n * e n * y ^ (2 * n) / (2 * n).factorial with hf
  set g : ℕ → ℝ := fun n => (-1) ^ n * y ^ (2 * n) / (2 * n).factorial with hg
  have inj : Function.Injective (fun n : ℕ => 2 * n) := fun a b hab => by simpa using hab
  have hs : ∀ x : ℝ, Summable (fun n : ℕ => x ^ (2 * n) / (2 * n).factorial) := fun x =>
    (Real.summable_pow_div_factorial x).comp_injective inj
  have sg : Summable (fun n => ‖g n‖) := by
    refine (hs y).congr fun n => ?_
    have : 0 ≤ y := by positivity
    simp only [hg, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Real.norm_natCast, Real.norm_of_nonneg this]
  have sf : Summable (fun n => ‖f n‖) := by
    refine summable_of_isBigO_nat (hs (c * y)) ?_
    have h2 : (fun n => ‖f n‖) = fun n => ‖e n * (y ^ (2 * n) / (2 * n).factorial)‖ := by
      funext n
      simp only [hf, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      ring
    rw [h2]
    have h3 := (h.mul (isBigO_refl (fun n : ℕ => y ^ (2 * n) / ((2 * n).factorial : ℝ)) atTop)).norm_left
    refine h3.congr_right fun n => ?_
    rw [mul_pow]; ring
  have hm := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm sf sg
  have hc : ∑' n, g n = 0 := by
    have := (Real.hasSum_cos y).tsum_eq
    rw [hy, Real.cos_pi_div_two] at this
    exact this
  have ha : ∀ n, ∑ kl ∈ antidiagonal n, f kl.1 * g kl.2 = if n = 0 then 1 else 0 := by
    intro n
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have h4 : ∀ k ∈ range n.succ, f k * g (n - k) =
        (-1) ^ n * y ^ (2 * n) / (2 * n).factorial * (((2 * n).choose (2 * k) : ℝ) * e k) := by
      intro k hk
      rw [mem_range] at hk
      have h5 := Nat.choose_mul_factorial_mul_factorial (show 2 * k ≤ 2 * n by omega)
      rw [show 2 * n - 2 * k = 2 * (n - k) by omega] at h5
      have h6 : ((2 * n).choose (2 * k) : ℝ) * (2 * k).factorial * (2 * (n - k)).factorial =
        (2 * n).factorial := by exact_mod_cast h5
      have h7 : (-1 : ℝ) ^ n = (-1) ^ k * (-1) ^ (n - k) := by
        rw [← pow_add]; congr 1; omega
      have h8 : y ^ (2 * n) = y ^ (2 * k) * y ^ (2 * (n - k)) := by
        rw [← pow_add]; congr 1; omega
      have n1 : ((2 * k).factorial : ℝ) ≠ 0 := by positivity
      have n2 : ((2 * (n - k)).factorial : ℝ) ≠ 0 := by positivity
      have n3 : ((2 * n).choose (2 * k) : ℝ) ≠ 0 := by
        have := Nat.choose_pos (show 2 * k ≤ 2 * n by omega)
        positivity
      simp only [hf, hg]
      rw [← h6, h7, h8]
      field_simp
    rw [sum_congr rfl h4, ← mul_sum]
    split_ifs with h0
    · subst h0; simp [e_zero]
    · rw [Nat.succ_eq_add_one, e_rec n (by omega), mul_zero]
  simp_rw [ha] at hm
  rw [hc, mul_zero, tsum_ite_eq] at hm
  exact zero_ne_one hm

/-- for fixed `d, N` the last term dominates -/
lemma A_equiv (d N : ℕ) (hd : 1 ≤ d) (hN : 1 ≤ N) (h2 : 2 ≤ d * N) :
    (fun n => A d N n) ~[atTop] fun n => (-1) ^ N * ((d : ℝ) * N - 1) ^ (2 * n) := by
  have hpos : (0:ℝ) < (d : ℝ) * N - 1 := by
    have : (2:ℝ) ≤ d * N := by exact_mod_cast h2
    linarith
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have h0 : (fun n => A d M n) =o[atTop]
      fun n => (-1) ^ (M + 1) * ((d : ℝ) * (M + 1 : ℕ) - 1) ^ (2 * n) := by
    unfold A
    refine IsLittleO.fun_sum fun j hj => ?_
    rw [mem_Icc] at hj
    refine IsLittleO.const_mul_left ?_ _
    refine IsLittleO.const_mul_right (by simp) ?_
    simp_rw [pow_mul]
    have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
    have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj.1
    have hj2 : (j:ℝ) ≤ M := by exact_mod_cast hj.2
    have hdj : (1:ℝ) ≤ d * j := by nlinarith
    apply isLittleO_pow_pow_of_lt_left (by positivity)
    apply pow_lt_pow_left₀ _ (by linarith) (by norm_num)
    push_cast
    nlinarith
  have h1 : (fun n => A d (M + 1) n) = fun n =>
      (-1) ^ (M + 1) * ((d : ℝ) * (M + 1 : ℕ) - 1) ^ (2 * n) + A d M n := by
    funext n; rw [A_succ]; push_cast; ring
  rw [h1]
  exact IsEquivalent.refl.add_isLittleO h0

lemma sign (r m : ℕ) (hm : 2 ≤ m) : (-1 : ℝ) ^ r * (-1) ^ (r ^ (m - 1)) = 1 := by
  rw [← pow_add]
  apply Even.neg_one_pow
  rw [Nat.even_add, Nat.even_pow' (by omega)]

lemma rhs_equiv (r m : ℕ) (hm : 2 ≤ m) (hr : 2 ≤ r) :
    (fun n : ℕ => (rhs r m n : ℝ)) ~[atTop] fun n => 2 * ((r : ℝ) ^ m - 1) ^ (2 * n) := by
  have hp : r * r ^ (m - 1) = r ^ m := by
    rw [← pow_succ']; congr 1; omega
  have h := A_equiv r (r ^ (m - 1)) (by omega) (Nat.one_le_pow _ _ (by omega))
    (by rw [hp]; exact hr.trans (Nat.le_self_pow (by omega) r))
  have h2 := (IsEquivalent.refl (u := fun _ : ℕ => 2 * (-1 : ℝ) ^ r) (l := atTop)).mul h
  have hp' : (r : ℝ) * ((r ^ (m - 1) : ℕ) : ℝ) = (r : ℝ) ^ m := by exact_mod_cast hp
  refine (h2.congr_left ?_).congr_right ?_
  · exact Eventually.of_forall fun n => (rhs_eq r m n).symm
  · refine Eventually.of_forall fun n => ?_
    simp only [Pi.mul_apply]
    rw [hp']
    linear_combination 2 * ((r : ℝ) ^ m - 1) ^ (2 * n) * sign r m hm

lemma part2 (m r : ℕ) (hm : 2 ≤ m) (hr : 2 ≤ r) :
    ((fun n : ℕ => (lhs r m n : ℝ)) ~[atTop] (fun n : ℕ => (rhs r m n : ℝ)) ↔ Even r) := by
  have hR := rhs_equiv r m hm hr
  constructor
  · intro h
    by_contra ho
    rw [Nat.not_even_iff_odd] at ho
    obtain ⟨N, hN⟩ := ho.pow (n := m)
    have hN' : (r : ℝ) ^ m = 2 * N + 1 := by exact_mod_cast hN
    apply growth (2 * N + 1)
    have h1 : (fun n : ℕ => (lhs r m n : ℝ)) =O[atTop] fun n => ((2 * N + 1 : ℝ)) ^ (2 * n) := by
      refine (h.trans hR).isBigO.trans ?_
      refine IsBigO.const_mul_left ?_ _
      refine IsBigO.of_bound 1 (Eventually.of_forall fun n => ?_)
      rw [hN', one_mul, norm_pow, norm_pow]
      have : (0:ℝ) ≤ N := by positivity
      gcongr
      rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by linarith)]
      linarith
    have h2 : (fun n : ℕ => P n (2 * N + 1)) =O[atTop] fun n => ((2 * N + 1 : ℝ)) ^ (2 * n) := by
      refine IsBigO.of_bound (2 * N) ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
      exact P_odd n N hn
    refine (h2.sub h1).congr_left fun n => ?_
    rw [lhs_eq, hN']; ring
  · intro he
    refine IsEquivalent.trans ?_ hR.symm
    obtain ⟨N, h2N, hNe, -⟩ := lhs_even r m 0 hm he
    have h4 : 2 ≤ r ^ m := hr.trans (Nat.le_self_pow (by omega) r)
    have h := A_equiv 2 N (by omega) (by omega) (by omega)
    have h2 := (IsEquivalent.refl (u := fun _ : ℕ => (2 : ℝ)) (l := atTop)).mul h
    refine (h2.congr_left ?_).congr_right ?_
    · refine Eventually.of_forall fun n => ?_
      obtain ⟨N', h2N', -, h'⟩ := lhs_even r m n hm he
      have : N' = N := by omega
      subst this
      exact h'.symm
    · refine Eventually.of_forall fun n => ?_
      have : (r : ℝ) ^ m = ((2 : ℕ) : ℝ) * N := by exact_mod_cast h2N.symm
      simp only [Pi.mul_apply]
      rw [this, hNe.neg_one_pow, one_mul]

lemma lhs_fix (n : ℕ) (hn : 1 ≤ n) (R : ℕ → ℝ) (hR : Tendsto R atTop atTop) :
    (fun i => P n (R i) - e n) ~[atTop] fun i => R i ^ (2 * n) := by
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have h1 : (fun i => P (n + 1) (R i) - e (n + 1)) = fun i => R i ^ (2 * (n + 1)) +
      ∑ j ∈ range n, ((2 * (n + 1)).choose (2 * (j + 1)) : ℝ) * e (j + 1) *
        R i ^ (2 * (n + 1 - (j + 1))) := by
    funext i
    unfold P
    rw [sum_range_succ, sum_range_succ']
    simp [e_zero]
    ring
  rw [h1]
  refine IsEquivalent.refl.add_isLittleO (IsLittleO.fun_sum fun j hj => ?_)
  rw [mem_range] at hj
  refine IsLittleO.const_mul_left ?_ _
  exact (isLittleO_pow_pow_atTop_of_lt (𝕜 := ℝ) (by omega)).comp_tendsto hR

lemma conv (n : ℕ) (x d : ℝ) :
    2 * x ^ (2 * n) ≤ (x + d) ^ (2 * n) + (x - d) ^ (2 * n) := by
  have h := (Even.convexOn_pow (𝕜 := ℝ) (even_two_mul n)).2 (Set.mem_univ (x + d))
    (Set.mem_univ (x - d)) (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num : (0:ℝ) ≤ 1 / 2)
    (by norm_num)
  simp only [smul_eq_mul] at h
  rw [show 1 / 2 * (x + d) + 1 / 2 * (x - d) = x by ring] at h
  linarith

lemma A_bound' (d n N : ℕ) :
    -1 ≤ 2 * ((-1) ^ (N + 1) * A d (N + 1) n) - ((d : ℝ) * (N + 1) - 1) ^ (2 * n) ∧
    2 * ((-1) ^ (N + 1) * A d (N + 1) n) - ((d : ℝ) * (N + 1) - 1) ^ (2 * n) ≤
      ((d : ℝ) * (N + 1) - 1) ^ (2 * n) - ((d : ℝ) * N - 1) ^ (2 * n) + 1 := by
  induction N with
  | zero =>
    have : A d 1 n = -((d : ℝ) - 1) ^ (2 * n) := by simp [A]
    have h0 : (0:ℝ) ≤ ((d : ℝ) - 1) ^ (2 * n) := by rw [pow_mul]; positivity
    simp only [Nat.cast_zero, zero_add, this, mul_one, mul_zero, zero_sub, pow_one]
    rw [(even_two_mul n).neg_one_pow]
    constructor <;> linarith
  | succ N ih =>
    rw [A_succ]
    have hc := conv n ((d : ℝ) * (N + 1) - 1) d
    rw [show (d : ℝ) * (N + 1) - 1 + d = d * ((N + 1 : ℕ) + 1) - 1 by push_cast; ring,
      show (d : ℝ) * (N + 1) - 1 - d = d * N - 1 by ring] at hc
    have hs : ((-1:ℝ) ^ (N + 1)) * (-1) ^ (N + 1) = 1 := by rw [← mul_pow]; simp
    have e1 : (-1 : ℝ) ^ (N + 1 + 1) * (A d (N + 1) n + (-1) ^ (N + 1 + 1) *
        ((d : ℝ) * ((N + 1 : ℕ) + 1) - 1) ^ (2 * n)) =
        ((d : ℝ) * ((N + 1 : ℕ) + 1) - 1) ^ (2 * n) - (-1) ^ (N + 1) * A d (N + 1) n := by
      rw [pow_succ _ (N + 1)]
      linear_combination ((d : ℝ) * ((N + 1 : ℕ) + 1) - 1) ^ (2 * n) * hs
    rw [e1]
    push_cast at hc ⊢
    constructor <;> linarith [ih.1, ih.2]

lemma A_bound (d n N : ℕ) :
    |2 * ((-1) ^ (N + 1) * A d (N + 1) n) - ((d : ℝ) * (N + 1) - 1) ^ (2 * n)| ≤
      ((d : ℝ) * (N + 1) - 1) ^ (2 * n) - ((d : ℝ) * N - 1) ^ (2 * n) + 3 := by
  have h := A_bound' d n N
  rw [abs_le]
  constructor <;> linarith [h.1, h.2]

/-- the right side for a fixed exponent -/
lemma rhs_fix (n : ℕ) (hn : 1 ≤ n) (r m : ℕ → ℕ) (hr : ∀ᶠ i in atTop, 2 ≤ r i)
    (hm : ∀ᶠ i in atTop, 2 ≤ m i)
    (hN : Tendsto (fun i => r i ^ (m i - 1)) atTop atTop) :
    (fun i => (rhs (r i) (m i) n : ℝ)) ~[atTop] fun i => ((r i : ℝ) ^ m i) ^ (2 * n) := by
  have hN' : Tendsto (fun i => ((r i ^ (m i - 1) : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hN
  have hu : Tendsto (fun i => (((r i ^ (m i - 1) : ℕ) : ℝ))⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hN'
  have hfac : ∀ᶠ i in atTop, (r i : ℝ) ^ m i = r i * ((r i ^ (m i - 1) : ℕ) : ℝ) := by
    filter_upwards [hm] with i hi
    push_cast
    rw [← pow_succ']; congr 1; omega
  have hv : Tendsto (fun i => ((r i : ℝ) ^ m i)⁻¹) atTop (nhds 0) := by
    refine squeeze_zero' (Eventually.of_forall fun i => by positivity) ?_ hu
    filter_upwards [hr, hfac] with i h1 h2
    have h1' : (1:ℝ) ≤ r i := by exact_mod_cast (by omega : 1 ≤ r i)
    have h3 : (0:ℝ) < ((r i ^ (m i - 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_pos (by omega : 0 < r i)
    rw [h2]
    apply inv_anti₀ h3
    nlinarith
  have t1 : Tendsto (fun i => (1 - ((r i : ℝ) ^ m i)⁻¹) ^ (2 * n)) atTop (nhds 1) := by
    simpa using (hv.const_sub 1).pow (2 * n)
  have t2 : Tendsto (fun i => (1 - (((r i ^ (m i - 1) : ℕ) : ℝ))⁻¹ - ((r i : ℝ) ^ m i)⁻¹) ^ (2 * n))
      atTop (nhds 1) := by
    simpa using ((hu.const_sub 1).sub hv).pow (2 * n)
  have t3 : Tendsto (fun i => (((r i : ℝ) ^ m i)⁻¹) ^ (2 * n)) atTop (nhds 0) := by
    have := hv.pow (2 * n)
    rwa [zero_pow (by omega)] at this
  have t4 := (t1.sub t2).add (t3.const_mul 3)
  rw [sub_self, zero_add, mul_zero] at t4
  apply isEquivalent_of_tendsto_one
  have hD : Tendsto (fun i => (rhs (r i) (m i) n : ℝ) / ((r i : ℝ) ^ m i) ^ (2 * n) -
      (1 - ((r i : ℝ) ^ m i)⁻¹) ^ (2 * n)) atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ t4
    filter_upwards [hr, hm, hfac] with i h1 h2 h3
    have hr0 : (0:ℝ) < r i := by exact_mod_cast (by omega : 0 < r i)
    have hRp : (0:ℝ) < (r i : ℝ) ^ m i := by positivity
    have hNp : 0 < r i ^ (m i - 1) := Nat.pow_pos (by omega)
    obtain ⟨M, hM⟩ : ∃ M, r i ^ (m i - 1) = M + 1 := ⟨r i ^ (m i - 1) - 1, by omega⟩
    have hb := A_bound (r i) n M
    have hsg := sign (r i) (m i) h2
    have hs2 : ((-1:ℝ) ^ (r i ^ (m i - 1))) * (-1) ^ (r i ^ (m i - 1)) = 1 := by
      rw [← mul_pow]; simp
    have e1 : (rhs (r i) (m i) n : ℝ) = 2 * ((-1) ^ (M + 1) * A (r i) (M + 1) n) := by
      rw [rhs_eq, ← hM]
      linear_combination (2 * (-1:ℝ) ^ (r i ^ (m i - 1)) * A (r i) (r i ^ (m i - 1)) n) * hsg -
        (2 * (-1:ℝ) ^ (r i) * A (r i) (r i ^ (m i - 1)) n) * hs2
    rw [← e1] at hb
    rw [hM] at h3 ⊢
    push_cast at h3 ⊢
    have hM0 : (0:ℝ) < (M:ℝ) + 1 := by positivity
    have q1 : (1 - ((r i : ℝ) ^ m i)⁻¹) ^ (2 * n) =
        ((r i : ℝ) * (M + 1) - 1) ^ (2 * n) / ((r i : ℝ) ^ m i) ^ (2 * n) := by
      rw [← div_pow, ← h3]; congr 1; field_simp
    have q2 : (1 - ((M : ℝ) + 1)⁻¹ - ((r i : ℝ) ^ m i)⁻¹) ^ (2 * n) =
        ((r i : ℝ) * M - 1) ^ (2 * n) / ((r i : ℝ) ^ m i) ^ (2 * n) := by
      rw [← div_pow, h3]; congr 1; field_simp; ring
    have q3 : 3 * (((r i : ℝ) ^ m i)⁻¹) ^ (2 * n) = 3 / ((r i : ℝ) ^ m i) ^ (2 * n) := by
      rw [inv_pow, div_eq_mul_inv]
    rw [q1, q2, q3, ← sub_div, ← sub_div, ← add_div, norm_div,
      Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ ((r i : ℝ) ^ m i) ^ (2 * n)), Real.norm_eq_abs]
    gcongr
  have := hD.add t1
  rw [zero_add] at this
  refine this.congr fun i => ?_
  simp

lemma fix (n : ℕ) (hn : 1 ≤ n) (r m : ℕ → ℕ) (hr : ∀ᶠ i in atTop, 2 ≤ r i)
    (hm : ∀ᶠ i in atTop, 2 ≤ m i)
    (hN : Tendsto (fun i => r i ^ (m i - 1)) atTop atTop) :
    (fun i => (lhs (r i) (m i) n : ℝ)) ~[atTop] fun i => (rhs (r i) (m i) n : ℝ) := by
  refine IsEquivalent.trans ?_ (rhs_fix n hn r m hr hm hN).symm
  simp_rw [lhs_eq]
  apply lhs_fix n hn (fun i => (r i : ℝ) ^ m i)
  refine tendsto_atTop_mono' _ ?_ (tendsto_natCast_atTop_atTop.comp hN)
  filter_upwards [hr] with i hi
  simp only [Function.comp]
  push_cast
  apply pow_le_pow_right₀ _ (by omega)
  exact_mod_cast (by omega : 1 ≤ r i)

lemma part3 (r n : ℕ) (hr : 2 ≤ r) (hn : 1 ≤ n) :
    (fun m : ℕ => (lhs r m n : ℝ)) ~[atTop] (fun m : ℕ => (rhs r m n : ℝ)) := by
  refine fix n hn (fun _ => r) (fun m => m) (Eventually.of_forall fun _ => hr)
    (eventually_ge_atTop 2) ?_
  exact (tendsto_pow_atTop_atTop_of_one_lt (by omega : 1 < r)).comp (tendsto_sub_atTop_nat 1)

lemma part4 (m n : ℕ) (hm : 2 ≤ m) (hn : 1 ≤ n) :
    (fun r : ℕ => (lhs r m n : ℝ)) ~[atTop] (fun r : ℕ => (rhs r m n : ℝ)) := by
  refine fix n hn (fun r => r) (fun _ => m) (eventually_ge_atTop 2)
    (Eventually.of_forall fun _ => hm) ?_
  exact tendsto_pow_atTop (by omega)

end OMA.P_mo_314219_c2

theorem OMA.solution : type_of% @OMA.S_mo_314219_c2.main :=
  ⟨fun m n hm => OMA.P_mo_314219_c2.part1 m n hm,
    fun m r hm hr => OMA.P_mo_314219_c2.part2 m r hm hr,
    fun r n hr hn => OMA.P_mo_314219_c2.part3 r n hr hn,
    fun m n hm hn => OMA.P_mo_314219_c2.part4 m n hm hn⟩
