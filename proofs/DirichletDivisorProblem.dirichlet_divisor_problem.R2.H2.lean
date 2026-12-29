import OMAReductions.R_DirichletDivisorProblem_dirichlet_divisor_problem_R2

open Filter Asymptotics Real Finset

private lemma harmonicSum_le_one_add_log :
    ∀ n : ℕ, 1 ≤ n → (∑ d ∈ Icc 1 n, (1 : ℝ) / (d : ℝ)) ≤ 1 + Real.log (n : ℝ)
  | 0, h => by omega
  | 1, _ => by simp
  | n + 2, _ => by
    have ih := harmonicSum_le_one_add_log (n + 1) (by omega)
    have hsplit : ∑ d ∈ Icc 1 (n + 2), (1 : ℝ) / (d : ℝ) =
        (∑ d ∈ Icc 1 (n + 1), (1 : ℝ) / (d : ℝ)) + 1 / ((n + 2 : ℕ) : ℝ) := by
      have : Icc 1 (n + 2) = insert (n + 2) (Icc 1 (n + 1)) := by
        ext k; simp only [mem_Icc, mem_insert]; omega
      rw [this, sum_insert (by simp)]
      ring
    rw [hsplit]
    have h1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have h2 : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos h1 h2)
    rw [Real.log_div h1.ne' h2.ne'] at hlog
    have hstep : 1 / ((n + 2 : ℕ) : ℝ) ≤ Real.log ((n + 2 : ℕ) : ℝ) - Real.log ((n + 1 : ℕ) : ℝ) := by
      have heq : ((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) - 1 = -(1 / ((n + 2 : ℕ) : ℝ)) := by
        push_cast; field_simp; ring
      linarith
    linarith

private lemma card_dvd_Icc_le (N d : ℕ) (hd : 1 ≤ d) :
    ((Icc 1 N).filter (d ∣ ·)).card ≤ N / d := by
  have hsub : (Icc 1 N).filter (d ∣ ·) ⊆ (Icc 1 (N / d)).image (d * ·) := by
    intro n hn
    simp only [mem_filter, mem_Icc, mem_image] at hn ⊢
    obtain ⟨⟨hn1, hnN⟩, k, rfl⟩ := hn
    refine ⟨k, ⟨?_, ?_⟩, rfl⟩
    · by_contra hk
      have hk0 : k = 0 := by omega
      subst hk0
      omega
    · exact (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr (by rw [mul_comm]; exact hnN)
  calc
    ((Icc 1 N).filter (d ∣ ·)).card ≤ ((Icc 1 (N / d)).image (d * ·)).card := card_le_card hsub
    _ ≤ (Icc 1 (N / d)).card := card_image_le
    _ = N / d := by simp

private lemma divisorSummatory_nonneg (x : ℝ) : 0 ≤ DirichletDivisorProblem.divisorSummatory x := by
  unfold DirichletDivisorProblem.divisorSummatory
  exact sum_nonneg fun _ _ => Nat.cast_nonneg _

private lemma divisorSummatory_le (x : ℝ) (hx : 1 ≤ x) :
    DirichletDivisorProblem.divisorSummatory x ≤ x * (1 + Real.log x) := by
  unfold DirichletDivisorProblem.divisorSummatory
  set N := ⌊x⌋₊
  have hN1 : 1 ≤ N := Nat.le_floor (by exact_mod_cast hx)
  have hNx : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hdiv : ∀ n ∈ Icc 1 N, (n.divisors.card : ℝ) =
      ∑ d ∈ Icc 1 N, if d ∣ n then (1 : ℝ) else 0 := by
    intro n hn
    rw [mem_Icc] at hn
    have hsub : n.divisors = (Icc 1 N).filter (· ∣ n) := by
      ext d
      simp only [Nat.mem_divisors, mem_filter, mem_Icc]
      constructor
      · rintro ⟨hdn, hn0⟩
        have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdn (by omega)
        have hdN : d ≤ N := (Nat.le_of_dvd (by omega) hdn).trans hn.2
        exact ⟨⟨hd1, hdN⟩, hdn⟩
      · rintro ⟨⟨_, _⟩, hdn⟩
        exact ⟨hdn, by omega⟩
    rw [hsub, sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_one]
  calc
    ∑ n ∈ Icc 1 N, (n.divisors.card : ℝ)
      = ∑ n ∈ Icc 1 N, ∑ d ∈ Icc 1 N, if d ∣ n then (1 : ℝ) else 0 := sum_congr rfl hdiv
    _ = ∑ d ∈ Icc 1 N, ∑ n ∈ Icc 1 N, if d ∣ n then (1 : ℝ) else 0 := sum_comm
    _ = ∑ d ∈ Icc 1 N, (((Icc 1 N).filter (d ∣ ·)).card : ℝ) := by
        apply sum_congr rfl
        intro d _
        rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_one]
    _ ≤ ∑ d ∈ Icc 1 N, (N : ℝ) / (d : ℝ) := by
        apply sum_le_sum
        intro d hd
        have hd1 : 1 ≤ d := (mem_Icc.mp hd).1
        have h1 : (((Icc 1 N).filter (d ∣ ·)).card : ℝ) ≤ ((N / d : ℕ) : ℝ) := by
          exact_mod_cast card_dvd_Icc_le N d hd1
        exact h1.trans Nat.cast_div_le
    _ = (N : ℝ) * ∑ d ∈ Icc 1 N, (1 : ℝ) / (d : ℝ) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro d _
        ring
    _ ≤ (N : ℝ) * (1 + Real.log (N : ℝ)) :=
        mul_le_mul_of_nonneg_left (harmonicSum_le_one_add_log N hN1) hNpos.le
    _ ≤ x * (1 + Real.log x) := by
        have hlog_nonneg : 0 ≤ 1 + Real.log (N : ℝ) := by
          have : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN1)
          linarith
        exact mul_le_mul hNx (by linarith [Real.log_le_log hNpos hNx]) hlog_nonneg (by linarith)

theorem OMA.solution : OMA.R_DirichletDivisorProblem_dirichlet_divisor_problem_R2.H2 := by
  intro ε _ hε1
  have hεgt : (1 : ℝ) < ε := lt_of_not_ge hε1
  have hδ : (0 : ℝ) < ε - 3 / 4 := by linarith
  have hexp : (1 : ℝ) / 4 + ε = 1 + (ε - 3 / 4) := by ring
  have hlog : (fun x : ℝ => Real.log x) =O[atTop] fun x : ℝ => x ^ (ε - 3 / 4) :=
    (isLittleO_log_rpow_atTop hδ).isBigO
  have hone : (fun _ : ℝ => (1 : ℝ)) =O[atTop] fun x : ℝ => x ^ (ε - 3 / 4) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    rw [Real.norm_of_nonneg zero_le_one, one_mul,
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)]
    exact Real.one_le_rpow hx hδ.le
  have hmul_eq : (fun x : ℝ => x * x ^ (ε - 3 / 4)) =ᶠ[atTop] fun x : ℝ => x ^ ((1 : ℝ) / 4 + ε) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [hexp, Real.rpow_add hx, Real.rpow_one]
  have hx : (fun x : ℝ => x) =O[atTop] fun x : ℝ => x ^ ((1 : ℝ) / 4 + ε) := by
    have h := (isBigO_refl (fun x : ℝ => x) atTop).mul hone
    simpa only [mul_one] using h.trans hmul_eq.isBigO
  have hxlog : (fun x : ℝ => x * Real.log x) =O[atTop] fun x : ℝ => x ^ ((1 : ℝ) / 4 + ε) :=
    ((isBigO_refl (fun x : ℝ => x) atTop).mul hlog).trans hmul_eq.isBigO
  have hD : DirichletDivisorProblem.divisorSummatory =O[atTop]
      fun x : ℝ => x ^ ((1 : ℝ) / 4 + ε) := by
    have hD1 : DirichletDivisorProblem.divisorSummatory =O[atTop]
        fun x : ℝ => x * (1 + Real.log x) := by
      refine IsBigO.of_bound 1 ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx1
      have hpos : 0 ≤ x * (1 + Real.log x) :=
        mul_nonneg (by linarith) (by linarith [Real.log_nonneg hx1])
      rw [one_mul, Real.norm_of_nonneg (divisorSummatory_nonneg x), Real.norm_of_nonneg hpos]
      exact divisorSummatory_le x hx1
    have hD2 : (fun x : ℝ => x * (1 + Real.log x)) =O[atTop]
        fun x : ℝ => x ^ ((1 : ℝ) / 4 + ε) := by
      simpa only [mul_add, mul_one] using hx.add hxlog
    exact hD1.trans hD2
  have hlin : (fun x : ℝ => (2 * eulerMascheroniConstant - 1) * x) =O[atTop]
      fun x : ℝ => x ^ ((1 : ℝ) / 4 + ε) :=
    hx.const_mul_left (2 * eulerMascheroniConstant - 1)
  change (fun x : ℝ => DirichletDivisorProblem.divisorSummatory x - x * Real.log x -
      (2 * eulerMascheroniConstant - 1) * x) =O[atTop] fun x : ℝ => x ^ ((1 : ℝ) / 4 + ε)
  exact (hD.sub hxlog).sub hlin
