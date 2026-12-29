import OMAStatements.S_mo_229620_c2

namespace OMA.P_mo_229620_c2

open MeasureTheory Filter Topology OMA.S_mo_229620_c2

/-- partial quotients of an irrational number -/
lemma quot (ω : ℝ) (hω : Irrational ω) (n : ℕ) :
    ∃ a : ℕ, 1 ≤ a ∧ (GenContFract.of ω).s.get? n = some ⟨1, (a : ℝ)⟩ := by
  have hnt : ¬ (GenContFract.of ω).TerminatedAt n := by
    intro h
    have : (GenContFract.of ω).Terminates := ⟨n, h⟩
    rw [GenContFract.terminates_iff_rat] at this
    obtain ⟨q, hq⟩ := this
    exact hω ⟨q, hq.symm⟩
  obtain ⟨gp, hgp⟩ : ∃ gp, (GenContFract.of ω).s.get? n = some gp :=
    Option.ne_none_iff_exists'.1 hnt
  have h1 : gp.a = 1 := GenContFract.of_partNum_eq_one (GenContFract.partNum_eq_s_a hgp)
  have h2 : 1 ≤ gp.b := GenContFract.of_one_le_get?_partDen (GenContFract.partDen_eq_s_b hgp)
  obtain ⟨z, hz⟩ := GenContFract.exists_int_eq_of_partDen (GenContFract.partDen_eq_s_b hgp)
  have hz1 : 1 ≤ z := by rw [hz] at h2; exact_mod_cast h2
  refine ⟨z.toNat, by omega, ?_⟩
  rw [hgp]
  have h3 : ((z.toNat : ℕ) : ℝ) = gp.b := by
    rw [hz, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
  rw [h3, ← h1]

lemma not_term (ω : ℝ) (hω : Irrational ω) (n : ℕ) : ¬ (GenContFract.of ω).TerminatedAt n := by
  obtain ⟨a, _, h⟩ := quot ω hω n
  intro h'
  rw [GenContFract.terminatedAt_iff_s_none, h] at h'
  exact absurd h' (by simp)

lemma cf (ω : ℝ) (hω : Irrational ω) : ∃ (p : ℕ → ℤ) (q : ℕ → ℕ),
    (∀ k, (GenContFract.of ω).nums k = p k) ∧ (∀ k, (GenContFract.of ω).dens k = q k) ∧
    (∀ k, 1 ≤ q k) ∧ (∀ k, q k ≤ q (k + 1)) ∧ (∀ k, q (k + 1) + q k ≤ q (k + 2)) ∧
    (∀ k, p k * q (k + 1) - q k * p (k + 1) = (-1) ^ (k + 1)) := by
  choose a ha hs using quot ω hω
  have hd2 : ∀ k, (GenContFract.of ω).dens (k + 2) =
      a (k + 1) * (GenContFract.of ω).dens (k + 1) + (GenContFract.of ω).dens k := by
    intro k
    rw [GenContFract.dens_recurrence (hs (k + 1)) rfl rfl]; simp
  have hn2 : ∀ k, (GenContFract.of ω).nums (k + 2) =
      a (k + 1) * (GenContFract.of ω).nums (k + 1) + (GenContFract.of ω).nums k := by
    intro k
    rw [GenContFract.nums_recurrence (hs (k + 1)) rfl rfl]; simp
  have hD : ∀ k, (∃ z : ℕ, 1 ≤ z ∧ (GenContFract.of ω).dens k = z) ∧
      (∃ z : ℕ, 1 ≤ z ∧ (GenContFract.of ω).dens (k + 1) = z) := by
    intro k
    induction k with
    | zero =>
      refine ⟨⟨1, le_rfl, by simp⟩, ⟨a 0, ha 0, ?_⟩⟩
      rw [GenContFract.first_den_eq (hs 0)]
    | succ k ih =>
      obtain ⟨⟨x, hx, hx'⟩, ⟨y, hy, hy'⟩⟩ := ih
      refine ⟨⟨y, hy, hy'⟩, ⟨a (k + 1) * y + x, by omega, ?_⟩⟩
      rw [hd2, hx', hy']; push_cast; ring
  have hN : ∀ k, (∃ z : ℤ, (GenContFract.of ω).nums k = z) ∧
      (∃ z : ℤ, (GenContFract.of ω).nums (k + 1) = z) := by
    intro k
    induction k with
    | zero =>
      refine ⟨⟨⌊ω⌋, by simp [GenContFract.of_h_eq_floor]⟩, ⟨a 0 * ⌊ω⌋ + 1, ?_⟩⟩
      rw [GenContFract.first_num_eq (hs 0), GenContFract.of_h_eq_floor]; push_cast; ring
    | succ k ih =>
      obtain ⟨⟨x, hx'⟩, ⟨y, hy'⟩⟩ := ih
      refine ⟨⟨y, hy'⟩, ⟨a (k + 1) * y + x, ?_⟩⟩
      rw [hn2, hx', hy']; push_cast; ring
  choose q hq1 hq using fun k => (hD k).1
  choose p hp using fun k => (hN k).1
  refine ⟨p, q, hp, hq, hq1, ?_, ?_, ?_⟩
  · intro k
    have := GenContFract.of_den_mono (v := ω) (n := k)
    rw [hq, hq] at this
    exact_mod_cast this
  · intro k
    have h := hd2 k
    rw [hq, hq, hq] at h
    have h' : q (k + 2) = a (k + 1) * q (k + 1) + q k := by exact_mod_cast h
    rw [h']
    nlinarith [ha (k + 1), hq1 (k + 1)]
  · intro k
    have h := SimpContFract.determinant (s := SimpContFract.of ω) (n := k) (not_term ω hω k)
    change (GenContFract.of ω).nums k * (GenContFract.of ω).dens (k + 1) -
      (GenContFract.of ω).dens k * (GenContFract.of ω).nums (k + 1) = _ at h
    rw [hq, hq, hp, hp] at h
    exact_mod_cast h

/-- distance to the nearest integer of `nω` -/
noncomputable def N (ω : ℝ) (n : ℕ) : ℝ := |n * ω - round (n * ω)|

lemma R_one_iff (ω : ℝ) :
    R ω = 1 ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, Real.exp (-(ε * n)) ≤ N ω n := by
  have h0 : ∀ n, 0 ≤ N ω n := fun n => abs_nonneg _
  have h1 : ∀ n, N ω n ≤ 1 := fun n => (abs_sub_round _).trans (by norm_num)
  have hu0 : ∀ n : ℕ, 0 ≤ N ω n ^ (1 / (n : ℝ)) := fun n => Real.rpow_nonneg (h0 n) _
  have hu1 : ∀ n : ℕ, N ω n ^ (1 / (n : ℝ)) ≤ 1 := fun n =>
    Real.rpow_le_one (h0 n) (h1 n) (by positivity)
  have hb : IsBoundedUnder (· ≥ ·) atTop (fun n : ℕ => N ω n ^ (1 / (n : ℝ))) :=
    isBoundedUnder_of ⟨0, hu0⟩
  have hc : IsCoboundedUnder (· ≥ ·) atTop (fun n : ℕ => N ω n ^ (1 / (n : ℝ))) :=
    (isBoundedUnder_of ⟨1, hu1⟩ : IsBoundedUnder (· ≤ ·) atTop _).isCoboundedUnder_ge
  have hR : R ω = liminf (fun n : ℕ => N ω n ^ (1 / (n : ℝ))) atTop := rfl
  rw [hR]
  constructor
  · intro h ε hε
    have hlt : Real.exp (-ε) < liminf (fun n : ℕ => N ω n ^ (1 / (n : ℝ))) atTop := by
      rw [h]; rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
    filter_upwards [eventually_lt_of_lt_liminf hlt hb, eventually_ge_atTop 1] with n hn hn1
    have hn0 : n ≠ 0 := by omega
    calc Real.exp (-(ε * n)) = Real.exp (-ε) ^ n := by
          rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ (N ω n ^ (1 / (n : ℝ))) ^ n := pow_le_pow_left₀ (Real.exp_pos _).le hn.le n
      _ = N ω n := by rw [one_div]; exact Real.rpow_inv_natCast_pow (h0 n) hn0
  · intro h
    apply le_antisymm
    · refine liminf_le_of_le hb ?_
      intro b hbb
      obtain ⟨n, hn⟩ := hbb.exists
      exact hn.trans (hu1 n)
    · refine le_of_forall_lt fun c hc1 => ?_
      obtain ⟨d, hd1, hd2⟩ := exists_between (max_lt hc1 (zero_lt_one' ℝ))
      have hd0 : 0 < d := (le_max_right _ _).trans_lt hd1
      refine lt_of_lt_of_le ((le_max_left _ _).trans_lt hd1) (le_liminf_of_le hc ?_)
      have hl : 0 < -Real.log d := by linarith [Real.log_neg hd0 hd2]
      filter_upwards [h _ hl, eventually_ge_atTop 1] with n hn hn1
      have hn0 : n ≠ 0 := by omega
      have : d ^ n ≤ N ω n := by
        refine le_trans (le_of_eq ?_) hn
        rw [show -(-Real.log d * n) = n * Real.log d by ring, Real.exp_nat_mul, Real.exp_log hd0]
      calc d = (d ^ n) ^ (1 / (n : ℝ)) := by
            rw [one_div]; exact (Real.pow_rpow_inv_natCast hd0.le hn0).symm
        _ ≤ _ := Real.rpow_le_rpow (by positivity) this (by positivity)

lemma sq_le_exp (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ 2 ≤ Real.exp (ε * n) := by
  filter_upwards [eventually_ge_atTop ⌈6 / ε ^ 3⌉₊] with n hn
  have h1 : 6 / ε ^ 3 ≤ n := Nat.ceil_le.1 hn
  have h2 : 6 ≤ n * ε ^ 3 := (div_le_iff₀ (by positivity)).1 h1
  have h3 := Real.pow_div_factorial_le_exp (ε * n) (by positivity) 3
  refine le_trans ?_ h3
  rw [show ((Nat.factorial 3 : ℕ) : ℝ) = 6 by norm_num [Nat.factorial], le_div_iff₀ (by norm_num)]
  nlinarith [sq_nonneg (n : ℝ), mul_le_mul_of_nonneg_left h2 (sq_nonneg (n : ℝ))]

lemma part1 : ∀ᵐ ω : ℝ, R ω = 1 := by
  have hirr : ∀ᵐ ω : ℝ, Irrational ω := by
    have := (Set.countable_range ((↑) : ℚ → ℝ)).ae_notMem volume
    exact this
  filter_upwards [ae_not_liouvilleWith, hirr] with ω h hω
  rw [R_one_iff]
  intro ε hε
  have h3 := h 3 (by norm_num)
  unfold LiouvilleWith at h3
  push Not at h3
  filter_upwards [h3 1, sq_le_exp ε hε, eventually_ge_atTop 1] with n hn hsq hn1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hne : ω ≠ (round (n * ω) : ℤ) / (n : ℝ) := by
    intro he
    exact hω ⟨(round (n * ω) : ℤ) / (n : ℚ), by push_cast; exact he.symm⟩
  have h4 := hn _ hne
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h4
  have h5 : N ω n = n * |ω - (round (n * ω) : ℤ) / (n : ℝ)| := by
    rw [N, ← abs_of_pos hn0, ← abs_mul, abs_of_pos hn0]; congr 1; field_simp
  rw [h5, Real.exp_neg]
  calc (Real.exp (ε * n))⁻¹ ≤ ((n : ℝ) ^ 2)⁻¹ := inv_anti₀ (by positivity) hsq
    _ = n * (1 / (n : ℝ) ^ 3) := by field_simp
    _ ≤ _ := by gcongr

lemma part2 (ω : ℝ) (hω : Irrational ω) : R ω = 1 ↔ Tendsto (fun k : ℕ =>
      Real.log ((GenContFract.of ω).dens (k + 1)) / (GenContFract.of ω).dens k) atTop (𝓝 0) := by
  obtain ⟨p, q, hp, hq, hq1, hmono, hrec, hdet⟩ := cf ω hω
  have hq0 : ∀ k, (0 : ℝ) < q k := fun k => by exact_mod_cast hq1 k
  have hconv : ∀ k, (GenContFract.of ω).convs k = p k / q k := fun k => by
    rw [GenContFract.conv_eq_num_div_den, hp, hq]
  have hup : ∀ k, |ω - p k / q k| ≤ 1 / (q k * q (k + 1)) := fun k => by
    have := GenContFract.abs_sub_convs_le (not_term ω hω k)
    rwa [hconv, hq, hq] at this
  have hlow : ∀ k, 1 / (2 * (q k * q (k + 1)) : ℝ) ≤ |ω - p k / q k| := fun k => by
    have h1 := hup (k + 1)
    have h2 : (1 : ℝ) / (q k * q (k + 1)) = |(p k / q k : ℝ) - p (k + 1) / q (k + 1)| := by
      have h3 : (p k / q k : ℝ) - p (k + 1) / q (k + 1) = (-1) ^ (k + 1) / (q k * q (k + 1)) := by
        have h4 : (p k * q (k + 1) - q k * p (k + 1) : ℝ) = (-1) ^ (k + 1) := by
          exact_mod_cast hdet k
        rw [← h4]
        have := hq0 k
        have := hq0 (k + 1)
        field_simp
      rw [h3, abs_div, abs_neg_one_pow, abs_of_pos (mul_pos (hq0 k) (hq0 (k + 1)))]
    have h5 : (1 : ℝ) / (q (k + 1) * q (k + 1 + 1)) ≤ 1 / (2 * (q k * q (k + 1))) := by
      apply one_div_le_one_div_of_le
      · have := hq0 k
        have := hq0 (k + 1)
        positivity
      · have h6 : (2 * q k : ℝ) ≤ q (k + 1 + 1) := by
          have h9 : q (k + 1) + q k ≤ q (k + 1 + 1) := hrec k
          have := hmono k
          exact_mod_cast (by omega : 2 * q k ≤ q (k + 1 + 1))
        nlinarith [hq0 (k + 1)]
    have h7 := abs_sub_le (p k / q k : ℝ) ω (p (k + 1) / q (k + 1))
    rw [abs_sub_comm (p k / q k : ℝ) ω, ← h2] at h7
    have h8 : (1 : ℝ) / (q k * q (k + 1)) = 2 * (1 / (2 * (q k * q (k + 1)))) := by
      have := hq0 k
      have := hq0 (k + 1)
      field_simp
    linarith
  have hqm : Monotone q := monotone_nat_of_le_succ hmono
  have hqt : Tendsto q atTop atTop := by
    refine tendsto_atTop_atTop_of_monotone hqm fun b => ⟨2 * b, ?_⟩
    induction b with
    | zero => omega
    | succ b ih =>
      have := hrec (2 * b)
      have := hq1 (2 * b + 1)
      have := hmono (2 * b)
      rw [show 2 * (b + 1) = 2 * b + 2 by ring]; omega
  have hf : (fun k : ℕ => Real.log ((GenContFract.of ω).dens (k + 1)) /
      (GenContFract.of ω).dens k) = fun k => Real.log (q (k + 1)) / q k := by
    funext k; rw [hq, hq]
  have hnn : ∀ k, 0 ≤ Real.log (q (k + 1)) / q k := fun k =>
    div_nonneg (Real.log_natCast_nonneg _) (hq0 k).le
  rw [hf, R_one_iff]
  constructor
  · intro h
    rw [Metric.tendsto_atTop']
    intro ε hε
    obtain ⟨K, hK⟩ := eventually_atTop.1 (hqt.eventually (h (ε / 2) (by positivity)))
    refine ⟨K, fun k hk => ?_⟩
    have h1 := hK k hk.le
    have h2 : N ω (q k) ≤ 1 / q (k + 1) := by
      calc N ω (q k) ≤ |(q k : ℝ) * ω - p k| := round_le _ _
        _ = q k * |ω - p k / q k| := by
          have := hq0 k
          rw [← abs_of_pos this, ← abs_mul, abs_of_pos this]; congr 1; field_simp
        _ ≤ q k * (1 / (q k * q (k + 1))) := mul_le_mul_of_nonneg_left (hup k) (hq0 k).le
        _ = _ := by
          have := hq0 k
          have := hq0 (k + 1)
          field_simp
    have h3 : (q (k + 1) : ℝ) ≤ Real.exp (ε / 2 * q k) := by
      have := h1.trans h2
      rw [Real.exp_neg, one_div] at this
      exact (inv_le_inv₀ (Real.exp_pos _) (hq0 _)).1 this
    have h4 : Real.log (q (k + 1)) ≤ ε / 2 * q k := (Real.log_le_iff_le_exp (hq0 _)).2 h3
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnn k)]
    exact ((div_le_iff₀ (hq0 k)).2 h4).trans_lt (by linarith)
  · intro h ε hε
    have e1 : ∀ᶠ k in atTop, Real.log (q (k + 1)) / q k < ε / 2 :=
      h.eventually (gt_mem_nhds (by positivity))
    have e2 := hqt.eventually (sq_le_exp (ε / 2) (by positivity))
    have e3 := hqt.eventually (eventually_ge_atTop 2)
    obtain ⟨K, hK⟩ := eventually_atTop.1 (e1.and (e2.and e3))
    have hK' : ∀ k, K ≤ k → (2 * q (k + 1) : ℝ) ≤ Real.exp (ε * q k) := by
      intro k hk
      obtain ⟨a1, a2, a3⟩ := hK k hk
      have a4 : (q (k + 1) : ℝ) ≤ Real.exp (ε / 2 * q k) :=
        (Real.log_le_iff_le_exp (hq0 _)).1 ((div_lt_iff₀ (hq0 k)).1 a1).le
      have a3' : (2 : ℝ) ≤ q k := by exact_mod_cast a3
      have a5 : (2 : ℝ) ≤ Real.exp (ε / 2 * q k) := by nlinarith
      calc (2 * q (k + 1) : ℝ) ≤ Real.exp (ε / 2 * q k) * Real.exp (ε / 2 * q k) := by gcongr
        _ = _ := by rw [← Real.exp_add]; congr 1; ring
    filter_upwards [sq_le_exp ε hε, eventually_ge_atTop 2, eventually_ge_atTop (2 * q K)]
      with n hsq hn2 hnK
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hn2' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    have hnK' : (2 * q K : ℝ) ≤ n := by exact_mod_cast hnK
    set m : ℤ := round (n * ω) with hm
    have hN : N ω n = n * |ω - m / n| := by
      rw [N, ← abs_of_pos hn0, ← abs_mul, abs_of_pos hn0, ← hm]; congr 1; field_simp
    rw [hN, Real.exp_neg]
    by_cases hc : |ω - m / n| < 1 / (2 * (n : ℝ) ^ 2)
    · have hden : ((m : ℚ) / (n : ℚ)).den ≤ n := by
        have : (((m : ℚ) / ((n : ℤ) : ℚ)).den : ℤ) ∣ (n : ℤ) := by
          rw [← Rat.divInt_eq_div]; exact Rat.den_dvd m n
        rw [Int.cast_natCast] at this
        exact Nat.le_of_dvd (by omega) (Int.natCast_dvd_natCast.1 this)
      have hleg : |ω - (((m : ℚ) / (n : ℚ) : ℚ) : ℝ)| <
          1 / (2 * (((m : ℚ) / (n : ℚ)).den : ℝ) ^ 2) := by
        push_cast
        refine hc.trans_le ?_
        have hp0 : (0 : ℝ) < (((m : ℚ) / (n : ℚ)).den : ℝ) := by
          exact_mod_cast ((m : ℚ) / (n : ℚ)).den_pos
        have hd' : (((m : ℚ) / (n : ℚ)).den : ℝ) ≤ n := by exact_mod_cast hden
        gcongr
      obtain ⟨k, hk⟩ := Real.exists_convs_eq_rat hleg
      rw [hconv] at hk
      push_cast at hk
      have hcross : p k * (n : ℤ) = m * (q k : ℤ) := by
        have := (div_eq_div_iff (hq0 k).ne' hn0.ne').1 hk
        exact_mod_cast this
      have hcop : IsCoprime (q k : ℤ) (p k) := by
        rcases neg_one_pow_eq_or ℤ (k + 1) with hs | hs
        · exact ⟨-p (k + 1), q (k + 1), by have := hdet k; rw [hs] at this; linarith⟩
        · exact ⟨p (k + 1), -q (k + 1), by have := hdet k; rw [hs] at this; linarith⟩
      have hdvd : (q k : ℤ) ∣ (n : ℤ) :=
        hcop.dvd_of_dvd_mul_left ⟨m, by rw [hcross]; ring⟩
      have hle : q k ≤ n := Nat.le_of_dvd (by omega) (Int.natCast_dvd_natCast.1 hdvd)
      have hle' : (q k : ℝ) ≤ n := by exact_mod_cast hle
      rw [← hk]
      have b1 : (2 * q (k + 1) : ℝ) ≤ Real.exp (ε * n) := by
        rcases le_or_gt K k with hkK | hkK
        · refine (hK' k hkK).trans (Real.exp_le_exp.2 ?_)
          gcongr
        · have : (q (k + 1) : ℝ) ≤ q K := by exact_mod_cast hqm (by omega : k + 1 ≤ K)
          nlinarith
      calc (Real.exp (ε * n))⁻¹ ≤ (2 * q (k + 1) : ℝ)⁻¹ :=
            inv_anti₀ (mul_pos two_pos (hq0 _)) b1
        _ = q k * (1 / (2 * (q k * q (k + 1)))) := by
          have := hq0 k
          have := hq0 (k + 1)
          field_simp
        _ ≤ n * |ω - p k / q k| :=
          mul_le_mul hle' (hlow k) (by have := hq0 k; have := hq0 (k + 1); positivity) hn0.le
    · push Not at hc
      calc (Real.exp (ε * n))⁻¹ ≤ (2 * (n : ℝ))⁻¹ := inv_anti₀ (by positivity) (by nlinarith)
        _ = n * (1 / (2 * (n : ℝ) ^ 2)) := by field_simp
        _ ≤ _ := by gcongr

end OMA.P_mo_229620_c2

theorem OMA.solution : type_of% @OMA.S_mo_229620_c2.main :=
  ⟨OMA.P_mo_229620_c2.part1, OMA.P_mo_229620_c2.part2⟩
