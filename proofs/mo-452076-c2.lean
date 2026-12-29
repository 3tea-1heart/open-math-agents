import OMAStatements.S_mo_452076_c2

namespace OMA.P_mo_452076_c2
open OMA.S_mo_452076_c2 Finset

noncomputable def U (n m : ℕ) : ℝ := ∑ j ∈ Icc 1 m, (-1 : ℝ) ^ (n * j) / j
noncomputable def A (m : ℕ) : ℝ := ∑ j ∈ Icc 1 m, (-1 : ℝ) ^ (j + 1) / j
noncomputable def H (m : ℕ) : ℝ := ∑ j ∈ Icc 1 m, (1 : ℝ) / j
noncomputable def o (n : ℕ) : ℝ := if Odd n then 1 else 0
noncomputable def g (n : ℕ) : ℝ := (-1 : ℝ) ^ n * A n

lemma sign_eq {n d : ℕ} (hd : d ∣ n) (j : ℕ) : (-1 : ℝ) ^ (n * (d * j)) = (-1) ^ (n * j) := by
  rcases Nat.even_or_odd n with h | h
  · rw [(h.mul_right _).neg_one_pow, (h.mul_right _).neg_one_pow]
  · have h2 : Odd d := Odd.of_dvd_nat h hd
    rw [show n * (d * j) = d * (n * j) by ring, pow_mul, h2.neg_one_pow]

lemma inner {n d : ℕ} (hn : 1 ≤ n) (hd : d ∣ n) :
    ∑ k ∈ (Icc 1 n).filter (fun k => d ∣ k), (-1 : ℝ) ^ (n * k) * d / k = U n (n / d) := by
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd hn
  unfold U
  symm
  refine Finset.sum_nbij (fun j => d * j) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [mem_Icc, mem_filter] at hj ⊢
    refine ⟨⟨Nat.mul_pos hd0 hj.1, ?_⟩, Dvd.intro _ rfl⟩
    calc d * j ≤ d * (n / d) := Nat.mul_le_mul_left _ hj.2
      _ = n := Nat.mul_div_cancel' hd
  · intro x _ y _ h
    exact Nat.eq_of_mul_eq_mul_left hd0 h
  · intro k hk
    simp only [coe_filter, mem_Icc, Set.mem_ofPred_eq] at hk
    obtain ⟨⟨h1, h2⟩, j, rfl⟩ := hk
    refine ⟨j, ?_, rfl⟩
    simp only [coe_Icc, Set.mem_Icc]
    exact ⟨Nat.pos_of_mul_pos_left h1 |> fun h => by rcases Nat.eq_zero_or_pos j with h | h; · subst h; simp at h1
                                                     exact h, (Nat.le_div_iff_mul_le hd0).2 (by rwa [mul_comm])⟩
  · intro j hj
    simp only [mem_Icc] at hj
    have h1 : (d : ℝ) ≠ 0 := by positivity
    have h2 : (j : ℝ) ≠ 0 := by have := hj.1; positivity
    rw [sign_eq hd]
    push_cast
    field_simp

lemma rowSum_eq {n : ℕ} (hn : 1 ≤ n) :
    rowSum n = ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) * U n (n / d) := by
  unfold rowSum
  have h1 : ∀ k ∈ Icc 1 n, (-1 : ℝ) ^ (n * k) * (a (Nat.gcd n k) : ℝ) / (k : ℝ) =
      ∑ d ∈ n.divisors, if d ∣ k then (ArithmeticFunction.moebius d : ℝ) *
        ((-1 : ℝ) ^ (n * k) * d / k) else 0 := by
    intro k hk
    have : (Nat.gcd n k).divisors = n.divisors.filter (fun d => d ∣ k) := by
      ext d
      simp only [Nat.mem_divisors, mem_filter, Nat.dvd_gcd_iff]
      have : Nat.gcd n k ≠ 0 := by
        intro h; have := Nat.eq_zero_of_gcd_eq_zero_left h; omega
      have : n ≠ 0 := by omega
      tauto
    rw [a, this, ← Finset.sum_filter]
    push_cast
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun d _ => by ring
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [← Finset.sum_filter, ← Finset.mul_sum, inner hn (Nat.dvd_of_mem_divisors hd)]

lemma inv (X : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ∑ d ∈ n.divisors, ∑ e ∈ d.divisors, (ArithmeticFunction.moebius e : ℝ) * X (d / e) = X n := by
  have := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℝ)
    (f := fun d => ∑ e ∈ d.divisors, (ArithmeticFunction.moebius e : ℝ) * X (d / e)) (g := X)).2 ?_ n hn
  · exact this
  · intro m _
    exact Nat.sum_divisorsAntidiagonal (fun x y => (ArithmeticFunction.moebius x : ℝ) * X y)

lemma U_even {n : ℕ} (hn : Even n) (m : ℕ) : U n m = H m := by
  unfold U H
  exact Finset.sum_congr rfl fun j _ => by rw [(hn.mul_right _).neg_one_pow]

lemma U_odd {n : ℕ} (hn : Odd n) (m : ℕ) : U n m = - A m := by
  unfold U A
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [pow_mul, hn.neg_one_pow, pow_succ]; ring

lemma H_two_mul (m : ℕ) : H (2 * m) - H m = A (2 * m) := by
  induction m with
  | zero => simp [H, A]
  | succ m ih =>
    unfold H A at *
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring]
    simp only [Finset.sum_Icc_succ_top (Nat.le_add_left 1 _)]
    rw [← ih, show (-1 : ℝ) ^ (2 * m + 1 + 1) = 1 from Even.neg_one_pow ⟨m + 1, by ring⟩,
      show (-1 : ℝ) ^ (2 * m + 1 + 1 + 1) = -1 from Odd.neg_one_pow ⟨m + 1, by ring⟩]
    push_cast
    field_simp
    ring

lemma key {n : ℕ} (hn : 1 ≤ n) :
    ∑ p ∈ n.divisorsAntidiagonal, o p.1 * rowSum p.2 = g n := by
  rw [Nat.sum_divisorsAntidiagonal' (fun x y => o x * rowSum y)]
  rcases Nat.even_or_odd n with h | h
  · obtain ⟨m, hm⟩ := h
    have hm' : n = 2 * m := by omega
    have hm1 : 1 ≤ m := by omega
    let F : ℕ → ℝ := fun d => ∑ e ∈ d.divisors, (ArithmeticFunction.moebius e : ℝ) * H (d / e)
    have h1 : ∀ d ∈ n.divisors, o (n / d) * rowSum d = F d - if d ∣ m then F d else 0 := by
      intro d hd
      have hdn := Nat.dvd_of_mem_divisors hd
      have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
      obtain ⟨c, hc⟩ := hdn
      have hq : n / d = c := by rw [hc]; exact Nat.mul_div_cancel_left _ hd1
      rw [hq]
      by_cases hco : Odd c
      · have hde : Even d := by
          have : Even (d * c) := by rw [← hc]; exact ⟨m, hm⟩
          rcases Nat.even_mul.1 this with h | h
          · exact h
          · exact absurd h (Nat.not_even_iff_odd.2 hco)
        have : ¬ d ∣ m := by
          rintro ⟨e, he⟩
          have : d * c = d * (2 * e) := by rw [← hc, hm', he]; ring
          have := Nat.eq_of_mul_eq_mul_left hd1 this
          rw [this] at hco
          exact (Nat.not_odd_iff_even.2 (even_two_mul e)) hco
        rw [if_neg this, o, if_pos hco, rowSum_eq hd1, one_mul, sub_zero]
        exact Finset.sum_congr rfl fun e _ => by rw [U_even hde]
      · have : d ∣ m := by
          obtain ⟨e, he⟩ := Nat.not_odd_iff_even.1 hco
          refine ⟨e, ?_⟩
          have : 2 * m = 2 * (d * e) := by rw [← hm', hc, he]; ring
          omega
        rw [if_pos this, o, if_neg hco]; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.sum_filter]
    have h2 : n.divisors.filter (fun d => d ∣ m) = m.divisors := by
      ext d
      simp only [mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨_, h⟩; exact ⟨h, by omega⟩
      · rintro ⟨h, _⟩; exact ⟨⟨hm' ▸ h.mul_left 2, by omega⟩, h⟩
    rw [h2, inv H hn, inv H hm1, g, Even.neg_one_pow ⟨m, hm⟩, hm', H_two_mul, one_mul]
  · have h1 : ∀ d ∈ n.divisors, o (n / d) * rowSum d =
        ∑ e ∈ d.divisors, (ArithmeticFunction.moebius e : ℝ) * (fun m => - A m) (d / e) := by
      intro d hd
      have hdn := Nat.dvd_of_mem_divisors hd
      have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
      rw [o, if_pos (Odd.of_dvd_nat h (Nat.div_dvd_of_dvd hdn)), rowSum_eq hd1, one_mul]
      exact Finset.sum_congr rfl fun e _ => by rw [U_odd (Odd.of_dvd_nat h hdn)]
    rw [Finset.sum_congr rfl h1, inv (fun m => - A m) hn, g, h.neg_one_pow]; ring

lemma sum_g (N : ℕ) : ∑ n ∈ Icc 1 N, g n = ((-1 : ℝ) ^ N * A N - H N) / 2 := by
  induction N with
  | zero => simp [H, A]
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 _), ih, g]
    unfold A H
    simp only [Finset.sum_Icc_succ_top (Nat.le_add_left 1 _)]
    have h : (-1 : ℝ) ^ N * (-1) ^ N = 1 := by rw [← mul_pow]; simp
    simp only [pow_succ]
    push_cast
    have h3 : (N : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    linear_combination (-1 : ℝ) * h

lemma A_even (N : ℕ) : 0 ≤ A (2 * N) ∧ A (2 * N) ≤ 1 - 1 / (2 * N + 1) := by
  induction N with
  | zero => simp [A]
  | succ N ih =>
    have h : A (2 * (N + 1)) = A (2 * N) + 1 / (2 * N + 1) - 1 / (2 * N + 2) := by
      unfold A
      rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring]
      simp only [Finset.sum_Icc_succ_top (Nat.le_add_left 1 _)]
      rw [show (-1 : ℝ) ^ (2 * N + 1 + 1) = 1 from Even.neg_one_pow ⟨N + 1, by ring⟩,
        show (-1 : ℝ) ^ (2 * N + 1 + 1 + 1) = -1 from Odd.neg_one_pow ⟨N + 1, by ring⟩]
      push_cast
      ring
    have h1 : (1 : ℝ) / (2 * N + 2) ≤ 1 / (2 * N + 1) := by gcongr; norm_num
    have h2 : (1 : ℝ) / (2 * (N + 1) + 1) ≤ 1 / (2 * N + 2) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    push_cast
    rw [h]
    constructor <;> linarith [ih.1, ih.2]

lemma A_abs (N : ℕ) : |A N| ≤ 1 := by
  rcases Nat.even_or_odd' N with ⟨k, rfl | rfl⟩
  · have h := A_even k
    have : (0 : ℝ) ≤ 1 / (2 * k + 1) := by positivity
    rw [abs_of_nonneg h.1]; linarith [h.2]
  · have h := A_even k
    have h0 : (0 : ℝ) ≤ 1 / (2 * k + 1) := by positivity
    have h1 : A (2 * k + 1) = A (2 * k) + 1 / (2 * k + 1) := by
      unfold A
      rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 _),
        show (-1 : ℝ) ^ (2 * k + 1 + 1) = 1 from Even.neg_one_pow ⟨k + 1, by ring⟩]
      push_cast; ring
    rw [h1, abs_of_nonneg (by linarith [h.1])]; linarith [h.2]

lemma H_eq (N : ℕ) : H N = harmonic N := by
  rw [harmonic_eq_sum_Icc]; push_cast; simp [H]

end OMA.P_mo_452076_c2

namespace OMA.P_mo_452076_c2
open MeasureTheory Set Filter Topology

/-- `int_1^infty X(floor t) t^(-(s+1)) dt` -/
noncomputable def J (X : ℕ → ℝ) (s : ℂ) : ℂ :=
  ∫ t in Ioi (1:ℝ), (X ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1))

lemma meas_floor (X : ℕ → ℝ) : Measurable (fun t : ℝ => X ⌊t⌋₊) :=
  (measurable_from_nat (f := X)).comp Nat.measurable_floor

lemma J_eq_mellin (X : ℕ → ℝ) (h0 : X 0 = 0) (s : ℂ) :
    J X s = mellin (fun t : ℝ => (X ⌊t⌋₊ : ℂ)) (-s) := by
  unfold J mellin
  rw [← integral_Ici_eq_integral_Ioi]
  symm
  have : ∀ t ∈ Ioi (0:ℝ) \ Ici 1, (t : ℂ) ^ (-s - 1) • (X ⌊t⌋₊ : ℂ) = 0 := by
    intro t ht
    have : t < 1 := by simpa using ht.2
    rw [Nat.floor_eq_zero.2 this, h0]; simp
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (fun t (ht : (1:ℝ) ≤ t) => lt_of_lt_of_le one_pos ht) this]
  refine setIntegral_congr_fun measurableSet_Ici fun t _ => ?_
  simp only [smul_eq_mul]
  rw [mul_comm, neg_add']

lemma bdd_on (X : ℕ → ℝ) (T : ℝ) : ∃ C, 0 ≤ C ∧ ∀ t ≤ T, |X ⌊t⌋₊| ≤ C := by
  refine ⟨∑ n ∈ Finset.range (⌊T⌋₊ + 1), |X n|, by positivity, fun t ht => ?_⟩
  exact Finset.single_le_sum (f := fun n => |X n|) (fun _ _ => abs_nonneg _)
    (Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.floor_mono ht)))

lemma J_diff (X : ℕ → ℝ) (h0 : X 0 = 0)
    (hX : ∀ r : ℝ, 0 < r → (fun t : ℝ => X ⌊t⌋₊) =O[atTop] fun t : ℝ => t ^ r) :
    DifferentiableOn ℂ (J X) {s | 0 < s.re} := by
  have hfun : J X = fun s => mellin (fun t : ℝ => (X ⌊t⌋₊ : ℂ)) (-s) :=
    funext fun s => J_eq_mellin X h0 s
  intro s (hs : 0 < s.re)
  rw [hfun]
  refine DifferentiableAt.differentiableWithinAt ?_
  have hd : DifferentiableAt ℂ (mellin (fun t : ℝ => (X ⌊t⌋₊ : ℂ))) (-s) := by
    refine mellin_differentiableAt_of_isBigO_rpow (a := -(s.re / 2)) (b := -s.re - 1) ?_ ?_ ?_ ?_ ?_
    · refine LocallyIntegrable.locallyIntegrableOn ?_ _
      intro x
      obtain ⟨C, hC, hb⟩ := bdd_on X (x + 1)
      refine ⟨Iio (x+1) ∩ Ioi (x-1), (inter_mem (Iio_mem_nhds (by linarith)) (Ioi_mem_nhds (by linarith))), ?_⟩
      refine Measure.integrableOn_of_bounded (M := C) ?_ ?_ ?_
      · have : Iio (x+1) ∩ Ioi (x-1) = Ioo (x-1) (x+1) := by ext; simp [and_comm]
        rw [this]; simp
      · exact (Complex.measurable_ofReal.comp (meas_floor X)).aestronglyMeasurable
      · refine (ae_restrict_iff' (measurableSet_Iio.inter measurableSet_Ioi)).2 (ae_of_all _ fun t ht => ?_)
        simpa using hb t (le_of_lt ht.1)
    · rw [neg_neg]
      exact (Complex.isBigO_ofReal_left.2 (hX (s.re/2) (by linarith)))
    · simp; linarith
    · refine (EventuallyEq.isBigO (?_ : _ =ᶠ[_] fun _ => (0:ℂ))).trans (Asymptotics.isBigO_zero _ _)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (zero_lt_one' ℝ))] with t ht
      rw [Nat.floor_eq_zero.2 ht, h0]; simp
    · simp
  exact hd.comp s (differentiableAt_id.neg)

/-- Real form of `J`. -/
noncomputable def K (u : ℝ → ℝ) (s : ℝ) : ℝ := ∫ t in Ioi (1:ℝ), u t * t ^ (-(s + 1))

lemma J_real (X : ℕ → ℝ) (s : ℝ) : J X s = (K (fun t => X ⌊t⌋₊) s : ℂ) := by
  unfold J K
  rw [← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 1 < t) => ?_
  simp only
  push_cast [Complex.ofReal_cpow (by linarith : (0:ℝ) ≤ t)]
  rfl

lemma m0 {s : ℝ} (hs : 0 < s) : IntegrableOn (fun t : ℝ => t ^ (-(s+1))) (Ioi 1) ∧
    ∫ t in Ioi (1:ℝ), t ^ (-(s+1)) = 1 / s := by
  refine ⟨integrableOn_Ioi_rpow_of_lt (by linarith) one_pos, ?_⟩
  rw [integral_Ioi_rpow_of_lt (by linarith) one_pos, Real.one_rpow, show -(s + 1) + 1 = -s by ring, neg_div_neg_eq]

lemma tz {s : ℝ} (hs : 0 < s) (k : ℕ) :
    Tendsto (fun t : ℝ => Real.log t ^ k * t ^ (-s)) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop (k:ℝ) hs).tendsto_div_nhds_zero
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with t ht
  rw [Real.rpow_natCast, Real.rpow_neg (by linarith), div_eq_mul_inv]

lemma m1 {s : ℝ} (hs : 0 < s) : IntegrableOn (fun t : ℝ => Real.log t * t ^ (-(s+1))) (Ioi 1) ∧
    ∫ t in Ioi (1:ℝ), Real.log t * t ^ (-(s+1)) = 1 / s ^ 2 := by
  have hd : ∀ t ∈ Ici (1:ℝ), HasDerivAt
      (fun t : ℝ => -(Real.log t ^ 1 * t ^ (-s) / s + Real.log t ^ 0 * t ^ (-s) / s ^ 2))
      (Real.log t * t ^ (-(s+1))) t := by
    intro t (ht : 1 ≤ t)
    have ht0 : 0 < t := by linarith
    have h1 := Real.hasDerivAt_log ht0.ne'
    have h2 := Real.hasDerivAt_rpow_const (x := t) (p := -s) (Or.inl ht0.ne')
    have h3 : t ^ (-s) = t * t ^ (-(s+1)) := by
      rw [← Real.rpow_one_add' ht0.le (by linarith)]; congr 1; ring
    have := ((((h1.pow 1).mul h2).div_const s).add (((h1.pow 0).mul h2).div_const (s^2))).neg
    refine HasDerivAt.congr_deriv this ?_
    rw [show -s - 1 = -(s+1) by ring]
    simp only [h3]
    field_simp
    simp
    try ring
  have hp : ∀ t ∈ Ioi (1:ℝ), 0 ≤ Real.log t * t ^ (-(s+1)) := by
    intro t (ht : 1 < t)
    have := Real.log_nonneg ht.le
    positivity
  have ht : Tendsto (fun t : ℝ => -(Real.log t ^ 1 * t ^ (-s) / s + Real.log t ^ 0 * t ^ (-s) / s ^ 2))
      atTop (𝓝 0) := by
    simpa using (((tz hs 1).div_const s).add ((tz hs 0).div_const (s^2))).neg
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hp ht, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hp ht]
  simp

lemma m2 {s : ℝ} (hs : 0 < s) : IntegrableOn (fun t : ℝ => Real.log t ^ 2 * t ^ (-(s+1))) (Ioi 1) ∧
    ∫ t in Ioi (1:ℝ), Real.log t ^ 2 * t ^ (-(s+1)) = 2 / s ^ 3 := by
  have hd : ∀ t ∈ Ici (1:ℝ), HasDerivAt
      (fun t : ℝ => -(Real.log t ^ 2 * t ^ (-s) / s + Real.log t ^ 1 * t ^ (-s) / (s ^ 2 / 2)
        + Real.log t ^ 0 * t ^ (-s) / (s ^ 3 / 2)))
      (Real.log t ^ 2 * t ^ (-(s+1))) t := by
    intro t (ht : 1 ≤ t)
    have ht0 : 0 < t := by linarith
    have h1 := Real.hasDerivAt_log ht0.ne'
    have h2 := Real.hasDerivAt_rpow_const (x := t) (p := -s) (Or.inl ht0.ne')
    have h3 : t ^ (-s) = t * t ^ (-(s+1)) := by
      rw [← Real.rpow_one_add' ht0.le (by linarith)]; congr 1; ring
    have := ((((h1.pow 2).mul h2).div_const s).add (((h1.pow 1).mul h2).div_const (s^2/2))
      |>.add (((h1.pow 0).mul h2).div_const (s^3/2))).neg
    refine HasDerivAt.congr_deriv this ?_
    rw [show -s - 1 = -(s+1) by ring]
    simp only [h3]
    field_simp
    simp
    try ring
  have hp : ∀ t ∈ Ioi (1:ℝ), 0 ≤ Real.log t ^ 2 * t ^ (-(s+1)) := by
    intro t (ht : 1 < t)
    have := Real.log_nonneg ht.le
    positivity
  have ht : Tendsto (fun t : ℝ => -(Real.log t ^ 2 * t ^ (-s) / s + Real.log t ^ 1 * t ^ (-s) / (s ^ 2 / 2)
        + Real.log t ^ 0 * t ^ (-s) / (s ^ 3 / 2)))
      atTop (𝓝 0) := by
    simpa using ((((tz hs 2).div_const s).add ((tz hs 1).div_const (s^2/2))).add
      ((tz hs 0).div_const (s^3/2))).neg
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hp ht, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hp ht]
  simp

/-- Comparison: `u` close to `L`. -/
lemma K_close {u L M : ℝ → ℝ} {s I0 : ℝ} (hu : Measurable u)
    (hL : IntegrableOn (fun t => L t * t ^ (-(s+1))) (Ioi 1))
    (hM : IntegrableOn (fun t => M t * t ^ (-(s+1))) (Ioi 1))
    (h : ∀ t, 1 < t → |u t - L t| ≤ M t)
    (hI : ∫ t in Ioi (1:ℝ), L t * t ^ (-(s+1)) = I0) :
    |K u s - I0| ≤ ∫ t in Ioi (1:ℝ), M t * t ^ (-(s+1)) := by
  have hpt : ∀ t ∈ Ioi (1:ℝ), ‖(u t * t ^ (-(s+1)) - L t * t ^ (-(s+1)))‖ ≤ M t * t ^ (-(s+1)) := by
    intro t (ht : 1 < t)
    have h1 : 0 < t ^ (-(s+1)) := Real.rpow_pos_of_pos (by linarith) _
    rw [← sub_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos h1]
    exact mul_le_mul_of_nonneg_right (h t ht) h1.le
  have hmu : AEStronglyMeasurable (fun t : ℝ => u t * t ^ (-(s+1))) (volume.restrict (Ioi 1)) :=
    (hu.mul (measurable_id.pow_const _)).aestronglyMeasurable
  have hdiff : IntegrableOn (fun t => u t * t ^ (-(s+1)) - L t * t ^ (-(s+1))) (Ioi 1) :=
    Integrable.mono' hM (hmu.sub hL.aestronglyMeasurable)
      ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ hpt))
  have hui : IntegrableOn (fun t => u t * t ^ (-(s+1))) (Ioi 1) := by
    have := hdiff.add hL
    refine this.congr (ae_of_all _ fun t => ?_)
    simp
  rw [← hI, K, ← integral_sub hui hL, ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le hM ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ hpt))

lemma abel1 {u : ℝ → ℝ} (hu : Measurable u) {c C : ℝ}
    (h : ∀ t, 1 < t → |u t - c * Real.log t| ≤ C) :
    Tendsto (fun s => s ^ 2 * K u s) (𝓝[>] 0) (𝓝 c) := by
  have hb : ∀ s ∈ Ioi (0:ℝ), |s ^ 2 * K u s - c| ≤ C * s := by
    intro s (hs : 0 < s)
    have h1 := K_close (I0 := c * (1 / s^2)) hu (L := fun t => c * Real.log t) (M := fun _ => C) (s := s)
      (by simp only [mul_assoc]; exact (m1 hs).1.const_mul c) (by exact (m0 hs).1.const_mul C) h
      (by simp only [mul_assoc]; rw [integral_const_mul, (m1 hs).2])
    rw [integral_const_mul, (m0 hs).2] at h1
    have : s ^ 2 * K u s - c = s ^ 2 * (K u s - c * (1 / s^2)) := by field_simp
    rw [this, abs_mul, abs_of_pos (by positivity)]
    calc s ^ 2 * |K u s - c * (1 / s^2)| ≤ s ^ 2 * (C * (1 / s)) := by gcongr
      _ = C * s := by field_simp
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hz : Tendsto (fun s : ℝ => C * s) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun s : ℝ => C * s) (𝓝 0) (𝓝 (C * 0)) := (continuous_const.mul continuous_id).tendsto 0
    rw [mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hz
  filter_upwards [self_mem_nhdsWithin] with s hs using hb s hs

lemma abel2 {u : ℝ → ℝ} (hu : Measurable u) {c : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ C, ∀ t, 1 < t → |u t - c * Real.log t ^ 2| ≤ ε * Real.log t ^ 2 + C) :
    Tendsto (fun s => s ^ 3 * K u s) (𝓝[>] 0) (𝓝 (2 * c)) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨C, hC⟩ := h (δ / 4) (by linarith)
  have hz : Tendsto (fun s : ℝ => C * s ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun s : ℝ => C * s ^ 2) (𝓝 0) (𝓝 (C * 0 ^ 2)) :=
      (continuous_const.mul (continuous_id.pow 2)).tendsto 0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hz.eventually (gt_mem_nhds (by linarith : (0:ℝ) < δ / 2))] with s hs hs2
  have hs : 0 < s := hs
  have hM1 : IntegrableOn (fun t : ℝ => δ / 4 * (Real.log t ^ 2 * t ^ (-(s+1)))) (Ioi 1) :=
    (m2 hs).1.const_mul _
  have hM2 : IntegrableOn (fun t : ℝ => C * t ^ (-(s+1))) (Ioi 1) := (m0 hs).1.const_mul _
  have he : (fun t : ℝ => (δ / 4 * Real.log t ^ 2 + C) * t ^ (-(s+1))) =
      fun t => δ / 4 * (Real.log t ^ 2 * t ^ (-(s+1))) + C * t ^ (-(s+1)) := by
    funext t; ring
  have h1 := K_close (I0 := c * (2 / s^3)) hu (L := fun t => c * Real.log t ^ 2)
    (M := fun t => δ / 4 * Real.log t ^ 2 + C) (s := s)
    (by simp only [mul_assoc]; exact (m2 hs).1.const_mul c) (by rw [he]; exact hM1.add hM2) hC
    (by simp only [mul_assoc]; rw [integral_const_mul, (m2 hs).2])
  rw [he, integral_add hM1 hM2, integral_const_mul, integral_const_mul, (m0 hs).2, (m2 hs).2] at h1
  have : s ^ 3 * K u s - 2 * c = s ^ 3 * (K u s - c * (2 / s^3)) := by field_simp
  rw [Real.dist_eq, this, abs_mul, abs_of_pos (by positivity)]
  calc s ^ 3 * |K u s - c * (2 / s^3)| ≤ s ^ 3 * (δ / 4 * (2 / s ^ 3) + C * (1 / s)) := by gcongr
    _ = δ / 2 + C * s ^ 2 := by field_simp; ring
    _ < δ := by linarith

end OMA.P_mo_452076_c2

namespace OMA.P_mo_452076_c2
open MeasureTheory Filter Topology
open OMA.S_mo_452076_c2

noncomputable def X (N : ℕ) : ℝ := ∑ n ∈ Finset.Icc 1 N, rowSum n
noncomputable def Y (N : ℕ) : ℝ := ∑ n ∈ Finset.Icc 1 N, g n

lemma Y_close (t : ℝ) (ht : 1 < t) : |Y ⌊t⌋₊ - (-1/2) * Real.log t| ≤ 1 := by
  set N := ⌊t⌋₊ with hN
  have hN1 : 1 ≤ N := Nat.le_floor (by simpa using ht.le)
  have h1 : (N : ℝ) ≤ t := Nat.floor_le (by linarith)
  have h2 : t < N + 1 := Nat.lt_floor_add_one t
  have h3 : Real.log N ≤ Real.log t := Real.log_le_log (by positivity) h1
  have h4 : Real.log t ≤ Real.log (N + 1) := Real.log_le_log (by linarith) h2.le
  have h5 := log_add_one_le_harmonic N
  have h6 := harmonic_le_one_add_log N
  rw [← H_eq] at h5 h6
  push_cast at h5
  have h7 : |(-1 : ℝ) ^ N * A N| ≤ 1 := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]; exact A_abs N
  rw [Y, sum_g]
  rw [abs_le] at h7 ⊢
  constructor <;> linarith [h7.1, h7.2]

lemma log_floor : Tendsto (fun t : ℝ => Real.log ⌊t⌋₊ / Real.log t) atTop (𝓝 1) := by
  have h1 : Tendsto (fun t : ℝ => Real.log (⌊t⌋₊ / t)) atTop (𝓝 0) := by
    have := (Real.continuousAt_log one_ne_zero).tendsto.comp (tendsto_nat_floor_div_atTop (R := ℝ))
    rwa [Real.log_one] at this
  have h2 := (h1.div_atTop Real.tendsto_log_atTop).const_add 1
  rw [add_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with t ht
  have hf : (⌊t⌋₊ : ℝ) ≠ 0 := by
    have : 1 ≤ ⌊t⌋₊ := Nat.le_floor (by simpa using ht.le)
    positivity
  have hl := Real.log_pos ht
  rw [Real.log_div hf (by positivity)]
  field_simp
  ring

lemma X_lim (h : Tendsto (fun x : ℕ => X x /
        (Real.log 2 * (Real.log x - Real.log 2) ^ 2 - Real.log 2 / 2)) atTop (𝓝 1)) :
    Tendsto (fun t : ℝ => X ⌊t⌋₊ / Real.log t ^ 2) atTop (𝓝 (Real.log 2)) := by
  have hl : Tendsto (fun x : ℕ => Real.log x) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hi : Tendsto (fun x : ℕ => (Real.log x)⁻¹) atTop (𝓝 0) := hl.inv_tendsto_atTop
  have hD : Tendsto (fun x : ℕ => (Real.log 2 * (Real.log x - Real.log 2) ^ 2 - Real.log 2 / 2)
      / Real.log x ^ 2) atTop (𝓝 (Real.log 2)) := by
    have h3 := (((hi.const_mul (Real.log 2)).const_sub 1).pow 2 |>.const_mul (Real.log 2)).sub
      ((hi.pow 2).const_mul (Real.log 2 / 2))
    have h4 : Real.log 2 * (1 - Real.log 2 * 0) ^ 2 - Real.log 2 / 2 * 0 ^ 2 = Real.log 2 := by ring
    rw [h4] at h3
    refine h3.congr' ?_
    filter_upwards [hl.eventually_gt_atTop 0] with x hx
    field_simp
  have hn : Tendsto (fun x : ℕ => X x / Real.log x ^ 2) atTop (𝓝 (Real.log 2)) := by
    have h5 := h.mul hD
    rw [one_mul] at h5
    refine h5.congr' ?_
    have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    filter_upwards [hD.eventually (lt_mem_nhds h2)] with x hx
    have : (Real.log 2 * (Real.log x - Real.log 2) ^ 2 - Real.log 2 / 2) ≠ 0 := by
      intro h0; rw [h0] at hx; simp at hx
    rw [div_mul_div_cancel₀ this]
  have h6 := (hn.comp (tendsto_nat_floor_atTop (α := ℝ))).mul (log_floor.pow 2)
  rw [one_pow, mul_one] at h6
  refine h6.congr' ?_
  filter_upwards [(Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp
    (tendsto_nat_floor_atTop (α := ℝ)))).eventually_gt_atTop 0] with t ht
  simp only [Function.comp_apply] at ht ⊢
  field_simp

lemma X_close {c : ℝ} (h : Tendsto (fun t : ℝ => X ⌊t⌋₊ / Real.log t ^ 2) atTop (𝓝 c))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C, ∀ t, 1 < t → |X ⌊t⌋₊ - c * Real.log t ^ 2| ≤ ε * Real.log t ^ 2 + C := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 h ε hε)
  obtain ⟨C, hC0, hC⟩ := bdd_on X T
  refine ⟨C + |c| * Real.log T ^ 2, fun t ht => ?_⟩
  have hl := Real.log_pos ht
  rcases le_or_gt T t with htT | htT
  · have h1 := hT t htT
    rw [Real.dist_eq] at h1
    have : X ⌊t⌋₊ - c * Real.log t ^ 2 = (X ⌊t⌋₊ / Real.log t ^ 2 - c) * Real.log t ^ 2 := by
      field_simp
    rw [this, abs_mul, abs_of_pos (by positivity : 0 < Real.log t ^ 2)]
    have h2 : |X ⌊t⌋₊ / Real.log t ^ 2 - c| * Real.log t ^ 2 ≤ ε * Real.log t ^ 2 := by gcongr
    have : 0 ≤ |c| * Real.log T ^ 2 := by positivity
    linarith
  · have h1 := hC t htT.le
    have h2 : Real.log t ≤ Real.log T := Real.log_le_log (by linarith) htT.le
    have h3 : |c * Real.log t ^ 2| ≤ |c| * Real.log T ^ 2 := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < Real.log t ^ 2)]; gcongr
    have h4 : 0 ≤ ε * Real.log t ^ 2 := by positivity
    linarith [abs_sub (X ⌊t⌋₊) (c * Real.log t ^ 2)]

lemma log_pow_O (k : ℕ) {r : ℝ} (hr : 0 < r) :
    (fun t : ℝ => Real.log t ^ k) =O[atTop] fun t : ℝ => t ^ r := by
  have := (isLittleO_log_rpow_rpow_atTop (k:ℝ) hr).isBigO
  simpa only [Real.rpow_natCast] using this

lemma X_O {c : ℝ} (h : Tendsto (fun t : ℝ => X ⌊t⌋₊ / Real.log t ^ 2) atTop (𝓝 c))
    {r : ℝ} (hr : 0 < r) : (fun t : ℝ => X ⌊t⌋₊) =O[atTop] fun t : ℝ => t ^ r := by
  refine Asymptotics.IsBigO.trans ?_ (log_pow_O 2 hr)
  refine Asymptotics.isBigO_of_div_tendsto_nhds ?_ c h
  filter_upwards [eventually_gt_atTop (1:ℝ)] with t ht h0
  have := Real.log_pos ht
  exact absurd h0 (by positivity)

lemma Y_O {r : ℝ} (hr : 0 < r) : (fun t : ℝ => Y ⌊t⌋₊) =O[atTop] fun t : ℝ => t ^ r := by
  have h1 : (fun t : ℝ => Y ⌊t⌋₊ - (-1/2) * Real.log t) =O[atTop] fun t : ℝ => t ^ r := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [eventually_gt_atTop (1:ℝ)] with t ht
    have h2 : 1 ≤ t ^ r := Real.one_le_rpow ht.le hr.le
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by linarith : 0 ≤ t ^ r), one_mul]
    exact (Y_close t ht).trans h2
  have h2 := (log_pow_O 1 hr).const_mul_left (-1/2)
  refine (h1.add h2).congr_left fun t => ?_
  ring

/-- Partial sums of size `n^(1/2)` give the L-series for real part above `2`. -/
lemma L_eq (f : ℕ → ℝ) (Z : ℕ → ℝ) (hZ : ∀ N, Z N = ∑ n ∈ Finset.Icc 1 N, f n)
    (hO : (fun t : ℝ => Z ⌊t⌋₊) =O[atTop] fun t : ℝ => t ^ (1/2 : ℝ)) {s : ℂ} (hs : 2 < s.re) :
    LSeriesSummable (fun n => (f n : ℂ)) s ∧ LSeries (fun n => (f n : ℂ)) s = s * J Z s := by
  have hN : Z =O[atTop] fun n : ℕ => (n : ℝ) ^ (1/2 : ℝ) := by
    have := hO.comp_tendsto (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa [Function.comp_def] using this
  obtain ⟨C, hC⟩ := hN.bound
  have hsum : LSeriesSummable (fun n => (f n : ℂ)) s := by
    refine LSeriesSummable_of_isBigO_rpow (x := 3/2) (by linarith) ?_
    refine Asymptotics.IsBigO.of_bound (2 * C) ?_
    obtain ⟨N0, hN0⟩ := eventually_atTop.1 hC
    filter_upwards [eventually_ge_atTop (N0 + 1)] with n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h1 := hN0 (m + 1) (by omega)
    have h2 := hN0 m (by omega)
    have h3 : f (m + 1) = Z (m + 1) - Z m := by
      rw [hZ, hZ, Finset.sum_Icc_succ_top (Nat.le_add_left 1 _)]; ring
    have h4 : ‖((m : ℕ) : ℝ) ^ (1/2 : ℝ)‖ ≤ ‖((m + 1 : ℕ) : ℝ) ^ (1/2 : ℝ)‖ := by
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      gcongr; simp
    have h5 : 0 < ‖((m + 1 : ℕ) : ℝ) ^ (1/2 : ℝ)‖ := norm_pos_iff.2 (by positivity)
    have hC0 : 0 ≤ C := by
      by_contra hneg
      push Not at hneg
      have := mul_neg_of_neg_of_pos hneg h5
      linarith [norm_nonneg (Z (m+1))]
    have h6 : C * ‖((m : ℕ) : ℝ) ^ (1/2 : ℝ)‖ ≤ C * ‖((m + 1 : ℕ) : ℝ) ^ (1/2 : ℝ)‖ := by gcongr
    rw [Complex.norm_real, h3, show (3/2 - 1 : ℝ) = 1/2 by norm_num]
    linarith [norm_sub_le (Z (m+1)) (Z m)]
  refine ⟨hsum, ?_⟩
  rw [LSeries_eq_mul_integral _ (r := 1/2) (by norm_num) (by linarith) hsum, J]
  · congr 2
    funext t
    rw [hZ]; push_cast; rfl
  · have : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (f k : ℂ)) = fun n => ((Z n : ℝ) : ℂ) := by
      funext n; rw [hZ]; push_cast; rfl
    rw [this]
    exact Complex.isBigO_ofReal_left.2 hN

noncomputable def E (s : ℂ) : ℂ := HurwitzZeta.cosZeta ((1/2 : ℝ) : UnitAddCircle) s

lemma E_diff : Differentiable ℂ E := by
  refine HurwitzZeta.differentiable_cosZeta_of_ne_zero ?_
  intro h
  rw [AddCircle.coe_eq_zero_iff] at h
  obtain ⟨n, hn⟩ := h
  simp only [zsmul_eq_mul, mul_one] at hn
  have : (2 * n : ℝ) = 1 := by linarith
  have h2 : (2 * n : ℤ) = 1 := by exact_mod_cast this
  omega

lemma o_summable {s : ℂ} (hs : 1 < s.re) : LSeriesSummable (fun n => (o n : ℂ)) s := by
  refine LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ => ?_) hs
  unfold o; split_ifs <;> simp

lemma E_rel {s : ℂ} (hs : 1 < s.re) :
    E s * (1 - 2 ^ (-s)) = (2 ^ (1 - s) - 1) * LSeries (fun n => (o n : ℂ)) s := by
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs; linarith
  let z : ℕ → ℂ := fun n => 1 / (n : ℂ) ^ s
  have hz : Summable z := Complex.summable_one_div_nat_cpow.2 hs
  have hz2 : Summable fun k => z (2 * k) := hz.comp_injective (mul_right_injective₀ two_ne_zero)
  have hz3 : Summable fun k => z (2 * k + 1) :=
    hz.comp_injective ((add_left_injective 1).comp (mul_right_injective₀ two_ne_zero))
  have hZ := tsum_even_add_odd hz2 hz3
  have hev : ∑' k, z (2 * k) = 2 ^ (-s) * ∑' k, z k := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k => ?_
    simp only [z]
    have h := Complex.natCast_mul_natCast_cpow 2 k s
    push_cast at h ⊢
    rw [h, Complex.cpow_neg]
    field_simp
  have hE : E s = ∑' k, z (2 * k) - ∑' k, z (2 * k + 1) := by
    have h1 := (HurwitzZeta.hasSum_nat_cosZeta (1/2) hs).tsum_eq
    rw [E, ← h1, sub_eq_add_neg, ← tsum_neg]
    have h2 : ∀ n : ℕ, ((Real.cos (2 * Real.pi * (1/2) * n) : ℝ) : ℂ) / (n:ℂ) ^ s = (-1) ^ n * z n := by
      intro n
      rw [show 2 * Real.pi * (1/2) * n = n * Real.pi by ring, Real.cos_nat_mul_pi]
      push_cast; simp only [z]; ring
    simp only [h2]
    have h3 : ∀ k, (-1 : ℂ) ^ (2 * k) * z (2 * k) = z (2 * k) := fun k => by simp
    have h4 : ∀ k, (-1 : ℂ) ^ (2 * k + 1) * z (2 * k + 1) = - z (2 * k + 1) := fun k => by
      simp [pow_succ]
    rw [← tsum_even_add_odd (f := fun n => (-1 : ℂ) ^ n * z n) (by simpa only [h3] using hz2)
      (by simpa only [h4] using hz3.neg)]
    simp only [h3, h4]
  have hO : LSeries (fun n => (o n : ℂ)) s = ∑' k, z (2 * k + 1) := by
    have h2 : ∀ n, LSeries.term (fun n => (o n : ℂ)) s n = (o n : ℂ) * z n := by
      intro n
      rw [LSeries.term_of_ne_zero' hs0]; simp only [z]; ring
    unfold LSeries
    simp only [h2]
    have h3 : ∀ k, (o (2 * k) : ℂ) * z (2 * k) = 0 := fun k => by simp [o]
    have h4 : ∀ k, (o (2 * k + 1) : ℂ) * z (2 * k + 1) = z (2 * k + 1) := fun k => by
      simp [o]
    rw [← tsum_even_add_odd (f := fun n => (o n : ℂ) * z n) (by simp only [h3]; exact summable_zero)
      (by simpa only [h4] using hz3)]
    simp only [h3, h4, tsum_zero, zero_add]
  have h2s : (2 : ℂ) ^ (1 - s) = 2 * 2 ^ (-s) := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ two_ne_zero, Complex.cpow_one]
  rw [hE, hO, h2s]
  rw [← hZ] at hev
  linear_combination hev

lemma ident (hX : ∀ r : ℝ, 0 < r → (fun t : ℝ => X ⌊t⌋₊) =O[atTop] fun t : ℝ => t ^ r)
    {s : ℂ} (hs : 0 < s.re) :
    E s * (1 - 2 ^ (-s)) * (s * J X s) = (2 ^ (1 - s) - 1) * (s * J Y s) := by
  have hopen : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hpre : IsPreconnected {s : ℂ | 0 < s.re} := (convex_halfSpace_re_gt 0).isPreconnected
  have hp : Differentiable ℂ (fun s : ℂ => (2:ℂ) ^ (-s)) := fun s =>
    (differentiableAt_id.neg).const_cpow (Or.inl two_ne_zero)
  have hp1 : Differentiable ℂ (fun s : ℂ => (2:ℂ) ^ (1 - s)) := fun s =>
    ((differentiableAt_const 1).sub differentiableAt_id).const_cpow (Or.inl two_ne_zero)
  have hJX := J_diff X (by simp [X]) hX
  have hJY := J_diff Y (by simp [Y]) (fun r hr => Y_O hr)
  have h1 : DifferentiableOn ℂ (fun s => E s * (1 - 2 ^ (-s)) * (s * J X s)) {s : ℂ | 0 < s.re} :=
    (E_diff.mul ((differentiable_const 1).sub hp)).differentiableOn.mul (differentiableOn_id.mul hJX)
  have h2 : DifferentiableOn ℂ (fun s => (2 ^ (1 - s) - 1) * (s * J Y s)) {s : ℂ | 0 < s.re} :=
    (hp1.sub (differentiable_const 1)).differentiableOn.mul (differentiableOn_id.mul hJY)
  refine (h1.analyticOnNhd hopen).eqOn_of_preconnected_of_eventuallyEq (h2.analyticOnNhd hopen) hpre
    (z₀ := 3) (by simp) ?_ hs
  have h3 : {s : ℂ | 2 < s.re} ∈ 𝓝 (3 : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp; norm_num)
  filter_upwards [h3] with w (hw : 2 < w.re)
  obtain ⟨hf1, hf2⟩ := L_eq rowSum X (fun _ => rfl) (hX _ (by norm_num)) hw
  obtain ⟨hg1, hg2⟩ := L_eq g Y (fun _ => rfl) (Y_O (by norm_num)) hw
  have hconv : LSeries.convolution (fun n => (o n : ℂ)) (fun n => (rowSum n : ℂ)) = fun n => (g n : ℂ) := by
    rw [LSeries.convolution_def]
    funext n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [g, A]
    · rw [← key hn]; push_cast; rfl
  have h4 := LSeries_convolution' (o_summable (s := w) (by linarith)) hf1
  rw [hconv, hf2, hg2] at h4
  rw [h4, E_rel (by linarith)]
  ring

lemma final (h : Tendsto (fun t : ℝ => X ⌊t⌋₊ / Real.log t ^ 2) atTop (𝓝 (Real.log 2))) : False := by
  have hX2 := abel2 (meas_floor X) (X_close h)
  have hY1 := abel1 (meas_floor Y) Y_close
  have hid : ∀ s : ℝ, 0 < s → E s * (((1 - 2 ^ (-s)) / s : ℝ) : ℂ) * ((s ^ 3 * K (fun t => X ⌊t⌋₊) s : ℝ) : ℂ)
      = ((2 ^ (1 - s) - 1 : ℝ) : ℂ) * ((s ^ 2 * K (fun t => Y ⌊t⌋₊) s : ℝ) : ℂ) := by
    intro s hs
    have h1 := ident (fun r hr => X_O h hr) (s := s) (by simpa using hs)
    rw [J_real, J_real] at h1
    have hsc : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    push_cast [Complex.ofReal_cpow (by norm_num : (0:ℝ) ≤ 2)]
    calc _ = (s : ℂ) * (E s * (1 - 2 ^ (-(s:ℂ))) * (s * (K (fun t => X ⌊t⌋₊) s : ℂ))) := by
          field_simp
      _ = _ := by rw [h1]; ring
  have hEl : Tendsto (fun s : ℝ => E s) (𝓝[>] 0) (𝓝 (-1/2)) := by
    have h1 : Tendsto (fun s : ℝ => E s) (𝓝 0) (𝓝 (E ((0:ℝ):ℂ))) :=
      (E_diff.continuous.comp Complex.continuous_ofReal).tendsto 0
    rw [Complex.ofReal_zero, E, HurwitzZeta.cosZeta_apply_zero] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have hsl : Tendsto (fun s : ℝ => (1 - (2:ℝ) ^ (-s)) / s) (𝓝[>] 0) (𝓝 (Real.log 2)) := by
    have hd : HasDerivAt (fun s : ℝ => 1 - (2:ℝ) ^ (-s)) (Real.log 2) 0 := by
      have := ((hasDerivAt_id (0:ℝ)).neg.const_rpow (a := 2) (by norm_num)).const_sub 1
      refine this.congr_deriv ?_
      simp
    refine hd.tendsto_slope_zero_right.congr fun s => ?_
    simp [div_eq_inv_mul]
  have h21 : Tendsto (fun s : ℝ => (2:ℝ) ^ (1 - s) - 1) (𝓝[>] 0) (𝓝 1) := by
    have : Continuous fun s : ℝ => (2:ℝ) ^ (1 - s) - 1 := by
      have : Continuous fun s : ℝ => (2:ℝ) ^ (1 - s) :=
        Continuous.rpow continuous_const (continuous_const.sub continuous_id) fun _ => Or.inl two_ne_zero
      exact this.sub continuous_const
    have h1 := this.tendsto 0
    norm_num at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have hL := (hEl.mul ((Complex.continuous_ofReal.tendsto _).comp hsl)).mul
    ((Complex.continuous_ofReal.tendsto _).comp hX2)
  have hR := ((Complex.continuous_ofReal.tendsto _).comp h21).mul
    ((Complex.continuous_ofReal.tendsto _).comp hY1)
  have heq := tendsto_nhds_unique_of_eventuallyEq hL hR (by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact hid s hs)
  have h5 : Real.log 2 * Real.log 2 = 1 / 2 := by
    have : ((Real.log 2 * Real.log 2 : ℝ) : ℂ) = ((1/2 : ℝ) : ℂ) := by
      push_cast at heq ⊢
      linear_combination -heq
    exact_mod_cast this
  nlinarith [Real.log_two_lt_d9, Real.log_two_gt_d9]

end OMA.P_mo_452076_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_452076_c2.main) := by
  intro h
  exact OMA.P_mo_452076_c2.final (OMA.P_mo_452076_c2.X_lim h)
