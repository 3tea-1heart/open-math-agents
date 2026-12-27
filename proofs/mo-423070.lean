import OMAStatements.S_mo_423070

open OMA.S_mo_423070 Filter Topology
open scoped BigOperators

private theorem inverse_bound (p : ℕ) [Fact p.Prime] (m : ℕ) (hm : m ≠ 0) :
    ‖(m : ℚ_[p])‖⁻¹ ≤ (m : ℝ) := by
  have hm' : (m : ℚ_[p]) ≠ 0 := by exact_mod_cast hm
  rw [Padic.norm_eq_zpow_neg_valuation hm', Padic.valuation_natCast,
    ← zpow_neg, neg_neg, zpow_natCast]
  exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (pow_padicValNat_dvd)

private theorem dagger_image (p : ℕ) [Fact p.Prime] :
    differential p '' dagger p = dagger p := by
  ext f
  constructor
  · rintro ⟨g, ⟨r, hr, hg⟩, rfl⟩
    refine ⟨r, hr, squeeze_zero (g := fun n : ℕ => r⁻¹ * (‖g.val (n + 1)‖ * r ^ (n + 1))) (fun n => mul_nonneg (norm_nonneg _) (by positivity))
      (fun n => ?_) ?_⟩
    · change ‖((n + 1 : ℕ) : ℚ_[p]) * g.val (n + 1)‖ * r ^ n ≤
        r⁻¹ * (‖g.val (n + 1)‖ * r ^ (n + 1))
      rw [pow_succ]
      have h : 0 < r := by linarith
      rw [show r⁻¹ * (‖g.val (n + 1)‖ * (r ^ n * r)) =
          ‖g.val (n + 1)‖ * r ^ n by field_simp]
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one ℚ_[p] _))
        (by positivity)
    · simpa using (hg.comp (tendsto_add_atTop_nat 1)).const_mul r⁻¹
  · rintro ⟨r, hr, hf⟩
    obtain ⟨s, hs, hsr⟩ := exists_between hr
    have hr0 : 0 < r := by linarith
    have hs0 : 0 < s := by linarith
    have hq : |s / r| < 1 := by rw [abs_of_pos (div_pos hs0 hr0), div_lt_one hr0]; exact hsr
    have ht : Tendsto (fun n : ℕ => (n + 1 : ℝ) * (s / r) ^ n) atTop (𝓝 0) := by
      simpa [add_mul] using
        (tendsto_self_mul_const_pow_of_abs_lt_one hq).add (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hq)
    let a : ℕ → ℚ_[p] := fun n => n.casesOn 0 (fun k => ((k + 1 : ℕ) : ℚ_[p])⁻¹ * f.val k)
    have ha : Tendsto (fun n => ‖a n‖ * s ^ n) atTop (𝓝 0) := by
      rw [← tendsto_add_atTop_iff_nat 1]
      refine squeeze_zero (fun n => by positivity)
        (fun n => ?_) (show Tendsto
          (fun n : ℕ => s * (((n + 1 : ℝ) * (s / r) ^ n) * (‖f.val n‖ * r ^ n)))
          atTop (𝓝 0) by simpa using (ht.mul hf).const_mul s)
      change ‖((n + 1 : ℕ) : ℚ_[p])⁻¹ * f.val n‖ * s ^ (n + 1) ≤ _
      rw [norm_mul, norm_inv]
      calc
        _ ≤ ((n + 1 : ℝ) * ‖f.val n‖) * s ^ (n + 1) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by simpa using inverse_bound p (n + 1) (by omega))
              (norm_nonneg _)) (by positivity)
        _ = _ := by rw [div_pow, pow_succ]; field_simp
    have ha' : Tendsto a atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      exact squeeze_zero (fun n => norm_nonneg _) (fun n => le_mul_of_one_le_right
        (norm_nonneg _) (one_le_pow₀ hs.le)) ha
    refine ⟨⟨a, ha'⟩, ⟨s, hs, ha⟩, Subtype.ext (funext fun n => ?_)⟩
    change ((n + 1 : ℕ) : ℚ_[p]) * (((n + 1 : ℕ) : ℚ_[p])⁻¹ * f.val n) = f.val n
    rw [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast Nat.succ_ne_zero n), one_mul]

private theorem infinite_quotient (p : ℕ) [Fact p.Prime] :
    ¬ FiniteDimensional ℚ_[p] ((tate p) ⧸ LinearMap.range (differential p)) := by
  classical
  let e (i k : ℕ) := p ^ (Nat.pair i k + 1) - 1
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have he (i k : ℕ) : e i k + 1 = p ^ (Nat.pair i k + 1) :=
    Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega)))
  have hinj {i j k l : ℕ} (h : e i k = e j l) : i = j := by
    have hz := congrArg (· + 1) h
    rw [he, he] at hz
    have hpair : Nat.pair i k = Nat.pair j l := by
      have := (pow_right_injective₀ (show 0 < p by omega) (show p ≠ 1 by omega)) hz
      omega
    have := congrArg (fun n => (Nat.unpair n).1) hpair
    simpa using this
  have hnorm : Tendsto (fun k : ℕ => ‖(p : ℚ_[p])‖ ^ k) atTop (𝓝 0) := by
    apply tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _)
    rw [Padic.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp)
  let b (i n : ℕ) : ℚ_[p] := if ∃ k, e i k = n then ((n + 1 : ℕ) : ℚ_[p]) else 0
  have hb (i : ℕ) : Tendsto (b i) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hnorm ε hε
    refine ⟨p ^ K, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    by_cases H : ∃ k, e i k = n
    · obtain ⟨k, rfl⟩ := H
      have hk : K ≤ Nat.pair i k + 1 := by
        by_contra! h
        have := pow_le_pow_right₀ (show 1 ≤ p by omega) h.le
        have := he i k
        omega
      simp only [b, if_pos (show ∃ l, e i l = e i k from ⟨k, rfl⟩), he, Nat.cast_pow, norm_pow]
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (norm_nonneg _) _)] using hK _ hk
    · simpa [b, H] using hε
  let v (i : ℕ) : tate p := ⟨b i, hb i⟩
  let R := LinearMap.range (differential p)
  have hli : LinearIndependent ℚ_[p] (fun i => R.mkQ (v i)) := by
    rw [linearIndependent_iff']
    intro S c hsum i hi
    simp_rw [← map_smul, ← map_sum] at hsum
    have hm : ∑ j ∈ S, c j • v j ∈ R := by
      simpa only [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] using hsum
    obtain ⟨a, ha⟩ := hm
    have hval (k : ℕ) : a.val (e i k + 1) = c i := by
      have h := congrArg (fun f : tate p => f.val (e i k)) ha
      change ((e i k + 1 : ℕ) : ℚ_[p]) * a.val (e i k + 1) = _ at h
      have hsum' : (∑ j ∈ S, c j • v j : tate p).val (e i k) =
          c i * ((e i k + 1 : ℕ) : ℚ_[p]) := by
        change (∑ j ∈ S, c j • v j : tate p).val (e i k) = _
        rw [Submodule.coe_sum, Finset.sum_apply, Finset.sum_eq_single i]
        · simp [v, b]
        · intro j hj hji
          have H : ¬ ∃ l, e j l = e i k := fun ⟨l, hl⟩ => hji (hinj hl)
          simp [v, b, H]
        · exact fun h => (h hi).elim
      rw [hsum', mul_comm (c i)] at h
      exact mul_left_cancel₀ (by exact_mod_cast Nat.succ_ne_zero (e i k)) h
    have heTop : Tendsto (fun k => e i k + 1) atTop atTop := by
      apply tendsto_atTop_mono (g := fun k => e i k + 1) _ tendsto_id
      intro k
      rw [he]
      exact (Nat.right_le_pair i k).trans ((Nat.le_succ _).trans (Nat.lt_pow_self hp).le)
    have hc : Tendsto (fun _ : ℕ => c i) atTop (𝓝 0) := by
      simpa only [Function.comp_def, hval] using a.property.comp heTop
    exact tendsto_nhds_unique tendsto_const_nhds hc
  intro hd
  letI := hd
  letI := hli.finite
  exact not_finite ℕ

theorem OMA.solution : type_of% @OMA.S_mo_423070.main := by
  intro p hp
  exact ⟨dagger_image p, infinite_quotient p⟩
