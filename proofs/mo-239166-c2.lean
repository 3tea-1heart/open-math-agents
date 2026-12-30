import OMAStatements.S_mo_239166_c2
import Mathlib
namespace OMA.P_mo_239166_c2
open Filter Topology OMA.S_mo_239166_c2

def Fk (k : ℝ) : Filter (ℕ × ℝ) :=
  comap (fun p : ℕ × ℝ => p.1) atTop ⊓ comap (fun p : ℕ × ℝ => (p.1 : ℝ) * p.2) (𝓝 k)

lemma Fk_fst (k : ℝ) : Tendsto (fun p : ℕ × ℝ => p.1) (Fk k) atTop :=
  tendsto_comap.mono_left inf_le_left

lemma Fk_mul (k : ℝ) : Tendsto (fun p : ℕ × ℝ => (p.1 : ℝ) * p.2) (Fk k) (𝓝 k) :=
  tendsto_comap.mono_left inf_le_right

lemma tendsto_Fk {ι : Type*} {l : Filter ι} {k : ℝ} {φ : ι → ℕ × ℝ}
    (h1 : Tendsto (fun i => (φ i).1) l atTop)
    (h2 : Tendsto (fun i => ((φ i).1 : ℝ) * (φ i).2) l (𝓝 k)) : Tendsto φ l (Fk k) :=
  tendsto_inf.2 ⟨tendsto_comap_iff.2 h1, tendsto_comap_iff.2 h2⟩

lemma tendsto_phi (k : ℝ) : Tendsto (fun n : ℕ => ((n, k / n) : ℕ × ℝ)) atTop (Fk k) := by
  refine tendsto_Fk tendsto_id ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have : (n : ℝ) ≠ 0 := by positivity
  field_simp

lemma tendsto_psi (k : ℝ) : Tendsto (fun n : ℕ => ((n - 1, k / n) : ℕ × ℝ)) atTop (Fk k) := by
  refine tendsto_Fk (tendsto_sub_atTop_nat 1) ?_
  have h : Tendsto (fun n : ℕ => k - k / (n : ℝ)) atTop (𝓝 (k - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat k)
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have : (n : ℝ) ≠ 0 := by positivity
  push_cast [Nat.cast_sub hn]
  field_simp

instance (k : ℝ) : (Fk k).NeBot := (tendsto_phi k).neBot

lemma Fk_snd (k : ℝ) : Tendsto (fun p : ℕ × ℝ => p.2) (Fk k) (𝓝 0) := by
  have h := (Fk_mul k).div_atTop (tendsto_natCast_atTop_atTop.comp (Fk_fst k) :
    Tendsto (fun p : ℕ × ℝ => (p.1 : ℝ)) (Fk k) atTop)
  refine h.congr' ?_
  filter_upwards [(Fk_fst k).eventually (eventually_ge_atTop 1)] with p hp
  have : (p.1 : ℝ) ≠ 0 := by positivity
  simp only [Function.comp_apply]
  field_simp

lemma Fk_pos {k : ℝ} (hk : 0 < k) : ∀ᶠ p in Fk k, 0 < p.2 := by
  filter_upwards [(Fk_mul k).eventually (lt_mem_nhds hk)] with p hp
  exact pos_of_mul_pos_right hp (Nat.cast_nonneg _)

lemma riemann_bound {f : ℝ → ℂ} (hf : Continuous f) {η e K : ℝ} (hη : 0 < η)
    (he : ∀ x ∈ Set.Icc 0 K, ∀ y ∈ Set.Icc 0 K, |x - y| ≤ η → ‖f x - f y‖ ≤ e) (N : ℕ)
    (hN : (N : ℝ) * η ≤ K) :
    ‖∑ m ∈ Finset.Icc 1 N, f (η * m) * η - ∫ x in (0 : ℝ)..(N * η), f x‖ ≤ e * (N * η) := by
  induction N with
  | zero => simp
  | succ N ih =>
    push_cast at hN ⊢
    have h1 := ih (by nlinarith)
    have hi : ∀ a b, IntervalIntegrable f MeasureTheory.volume a b :=
      fun a b => hf.intervalIntegrable a b
    rw [Finset.sum_Icc_succ_top (by omega),
      ← intervalIntegral.integral_add_adjacent_intervals (hi 0 (N * η)) (hi (N * η) ((N + 1) * η))]
    have h2 : f (η * ((N + 1 : ℕ) : ℝ)) * η - ∫ x in (N * η : ℝ)..((N + 1) * η), f x
        = ∫ x in (N * η : ℝ)..((N + 1) * η), (f (η * ((N + 1 : ℕ) : ℝ)) - f x) := by
      rw [intervalIntegral.integral_sub (by simp) (hi _ _), intervalIntegral.integral_const]
      congr 1
      rw [show ((N : ℝ) + 1) * η - N * η = η by ring, Complex.real_smul, mul_comm]
    have h3 : ‖∫ x in (N * η : ℝ)..((N + 1) * η), (f (η * ((N + 1 : ℕ) : ℝ)) - f x)‖
        ≤ e * |((N : ℝ) + 1) * η - N * η| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro x hx
      rw [Set.uIoc_of_le (by nlinarith)] at hx
      have h0 : 0 ≤ (N : ℝ) * η := by positivity
      apply he
      · push_cast; constructor <;> nlinarith [hx.1, hx.2]
      · constructor <;> linarith [hx.1, hx.2]
      · push_cast
        rw [abs_le]; constructor <;> nlinarith [hx.1, hx.2]
    rw [show ((N : ℝ) + 1) * η - N * η = η by ring, abs_of_pos hη, ← h2] at h3
    calc _ = ‖(∑ m ∈ Finset.Icc 1 N, f (η * m) * η - ∫ x in (0 : ℝ)..(N * η), f x)
          + (f (η * ((N + 1 : ℕ) : ℝ)) * η - ∫ x in (N * η : ℝ)..((N + 1) * η), f x)‖ := by
            congr 1; push_cast; ring
      _ ≤ _ := norm_add_le _ _
      _ ≤ e * (N * η) + e * η := add_le_add h1 h3
      _ = _ := by ring

lemma riemann {ι : Type*} {l : Filter ι} {N : ι → ℕ} {η : ι → ℝ} {k : ℝ} (hk : 0 < k)
    (hη : Tendsto η l (𝓝 0)) (hηp : ∀ᶠ i in l, 0 < η i)
    (hNη : Tendsto (fun i => (N i : ℝ) * η i) l (𝓝 k)) {f : ℝ → ℂ} (hf : Continuous f) :
    Tendsto (fun i => ∑ m ∈ Finset.Icc 1 (N i), f (η i * m) * η i) l
      (𝓝 (∫ x in (0 : ℝ)..k, f x)) := by
  have hint : Tendsto (fun i => ∫ x in (0 : ℝ)..(N i * η i), f x) l
      (𝓝 (∫ x in (0 : ℝ)..k, f x)) :=
    ((intervalIntegral.continuous_primitive (fun a b => hf.intervalIntegrable a b) 0).tendsto
      k).comp hNη
  have hd : Tendsto (fun i => ∑ m ∈ Finset.Icc 1 (N i), f (η i * m) * η i
      - ∫ x in (0 : ℝ)..(N i * η i), f x) l (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have huc := isCompact_Icc.uniformContinuousOn_of_continuous
      (hf.continuousOn (s := Set.Icc 0 (k + 1)))
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δ, hδ, hu⟩ := huc (ε / (2 * (k + 1))) (by positivity)
    filter_upwards [hηp, hη.eventually (gt_mem_nhds hδ),
      hNη.eventually (gt_mem_nhds (lt_add_one k))] with i h1 h2 h3
    rw [dist_zero_right]
    refine (riemann_bound hf (e := ε / (2 * (k + 1))) (K := k + 1) h1 ?_ (N i) h3.le).trans_lt ?_
    · intro x hx y hy hxy
      rw [← dist_eq_norm]
      exact (hu x hx y hy (by rw [Real.dist_eq]; linarith)).le
    · calc _ ≤ ε / (2 * (k + 1)) * (k + 1) := by gcongr
        _ = ε / 2 := by field_simp
        _ < ε := by linarith
  simpa using hd.add hint

lemma swap (a g : ℕ → ℂ) (n : ℕ) :
    ∑ r ∈ Finset.Icc 1 n, (∑ d ∈ r.divisors, a d) * g r
      = ∑' d : ℕ, a d * ∑ m ∈ Finset.Icc 1 (n / d), g (d * m) := by
  rw [tsum_eq_sum (s := Finset.Icc 1 n)]
  · simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij' (fun x => ⟨x.2, x.1 / x.2⟩) (fun x => ⟨x.1 * x.2, x.1⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨r, d⟩ h
      simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at h ⊢
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
      have hd := Nat.pos_of_dvd_of_pos h3 h1
      have := Nat.le_of_dvd h1 h3
      exact ⟨⟨hd, by omega⟩, Nat.div_pos this hd, Nat.div_le_div_right h2⟩
    · rintro ⟨d, m⟩ h
      simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at h ⊢
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
      have h5 := (Nat.le_div_iff_mul_le h1).1 h4
      have : 0 < d * m := Nat.mul_pos h1 h3
      exact ⟨⟨this, by rw [mul_comm]; exact h5⟩, dvd_mul_right _ _, this.ne'⟩
    · rintro ⟨r, d⟩ h
      simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at h
      simp [Nat.mul_div_cancel' h.2.1]
    · rintro ⟨d, m⟩ h
      simp only [Finset.mem_sigma, Finset.mem_Icc] at h
      simp [Nat.mul_div_cancel_left m h.1.1]
    · rintro ⟨r, d⟩ h
      simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at h
      simp [Nat.mul_div_cancel' h.2.1]
  · intro d hd
    have : n / d = 0 := by
      rw [Finset.mem_Icc] at hd
      rcases Nat.eq_zero_or_pos d with rfl | h
      · simp
      · exact Nat.div_eq_of_lt (by omega)
    simp [this]

lemma inner_cont {a : ℕ → ℂ} (ha : Summable (fun r : ℕ => ‖a r / r‖)) {f : ℝ → ℂ}
    (hf : Continuous f) {k : ℝ} (hk : 0 < k) :
    Tendsto (fun p : ℕ × ℝ => ∑ r ∈ Finset.Icc 1 p.1, (∑ d ∈ r.divisors, a d) * f (p.2 * r) * p.2)
      (Fk k) (𝓝 ((∫ x in (0 : ℝ)..k, f x) * ∑' r : ℕ, a r / r)) := by
  have h1 : ∀ p : ℕ × ℝ,
      ∑ r ∈ Finset.Icc 1 p.1, (∑ d ∈ r.divisors, a d) * f (p.2 * r) * p.2
      = ∑' d : ℕ, a d / d * ∑ m ∈ Finset.Icc 1 (p.1 / d), f (d * p.2 * m) * ((d * p.2 : ℝ) : ℂ) := by
    intro p
    simp_rw [mul_assoc _ (f _) _]
    rw [swap a (fun r => f (p.2 * r) * p.2)]
    refine tsum_congr fun d => ?_
    rcases Nat.eq_zero_or_pos d with rfl | h
    · simp
    · have : (d : ℂ) ≠ 0 := by exact_mod_cast h.ne'
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [show p.2 * ((d * m : ℕ) : ℝ) = d * p.2 * m by push_cast; ring]
      push_cast
      field_simp
  simp_rw [h1]
  rw [← tsum_mul_left]
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hf.continuousOn (s := Set.Icc 0 (k + 1)))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, by linarith⟩)
  refine tendsto_tsum_of_dominated_convergence (bound := fun d : ℕ => ‖a d / d‖ * (M * (k + 1)))
    (ha.mul_right _) ?_ ?_
  · intro d
    rcases Nat.eq_zero_or_pos d with rfl | h
    · simp
    · rw [mul_comm (∫ x in (0 : ℝ)..k, f x)]
      refine Tendsto.const_mul _ ?_
      have hdR : (0 : ℝ) < d := by exact_mod_cast h
      have hη : Tendsto (fun p : ℕ × ℝ => (d : ℝ) * p.2) (Fk k) (𝓝 0) := by
        simpa using (Fk_snd k).const_mul (d : ℝ)
      refine riemann (N := fun p : ℕ × ℝ => p.1 / d) (η := fun p : ℕ × ℝ => d * p.2) hk hη ?_ ?_ hf
      · filter_upwards [Fk_pos hk] with p hp
        positivity
      · have h2 : Tendsto (fun p : ℕ × ℝ => ((p.1 % d : ℕ) : ℝ) * p.2) (Fk k) (𝓝 0) := by
          refine squeeze_zero_norm' ?_ hη
          filter_upwards [Fk_pos hk] with p hp
          rw [Real.norm_of_nonneg (by positivity)]
          have : ((p.1 % d : ℕ) : ℝ) ≤ d := by exact_mod_cast (Nat.mod_lt _ h).le
          gcongr
        have h3 := (Fk_mul k).sub h2
        rw [sub_zero] at h3
        refine h3.congr fun p => ?_
        have : (p.1 : ℝ) = d * ((p.1 / d : ℕ) : ℝ) + ((p.1 % d : ℕ) : ℝ) := by
          exact_mod_cast (Nat.div_add_mod p.1 d).symm
        rw [this]; ring_nf
        try simp [this]
  · filter_upwards [Fk_pos hk, (Fk_mul k).eventually (gt_mem_nhds (lt_add_one k))] with p h1 h2 d
    rw [norm_mul]
    gcongr
    have hle : ((p.1 / d : ℕ) : ℝ) * d ≤ p.1 := by exact_mod_cast Nat.div_mul_le_self p.1 d
    have hle2 : ((p.1 / d : ℕ) : ℝ) * (d * p.2) ≤ k + 1 := by nlinarith
    calc _ ≤ ∑ m ∈ Finset.Icc 1 (p.1 / d), M * (d * p.2) := by
          refine norm_sum_le_of_le _ fun m hm => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          rw [Finset.mem_Icc] at hm
          have hm' : (m : ℝ) ≤ ((p.1 / d : ℕ) : ℝ) := by exact_mod_cast hm.2
          gcongr
          refine hM _ ⟨by positivity, le_trans ?_ hle2⟩
          rw [mul_comm]
          gcongr
      _ = M * (((p.1 / d : ℕ) : ℝ) * (d * p.2)) := by simp; ring
      _ ≤ _ := by gcongr

/-! ### the counterexample -/

noncomputable def ev (d : ℕ) : ZeroAtInftyContinuousMap ℕ ℂ →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun u => u d, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } 1
    (fun u => by
      rw [one_mul]
      exact (u.toBCF.norm_coe_le_norm d))

noncomputable def gg (n : ℕ) : ZeroAtInftyContinuousMap ℕ ℂ →L[ℂ] ℂ :=
  (1 / (n : ℂ)) • ∑ d ∈ n.divisors, (d : ℂ) • (ev d - ev (d - 1))

lemma gg_apply (n : ℕ) (u : ZeroAtInftyContinuousMap ℕ ℂ) :
    gg n u = (∑ d ∈ n.divisors, (d : ℂ) * (u d - u (d - 1))) / n := by
  simp [gg, ev]
  ring

noncomputable def ind (n : ℕ) : ZeroAtInftyContinuousMap ℕ ℂ where
  toFun := fun d => if d ∈ n.divisors then 1 else 0
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    rw [Filter.cocompact_eq_cofinite]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [n.divisors.finite_toSet.compl_mem_cofinite] with d hd
    have : d ∉ n.divisors := hd
    rw [if_neg this]

lemma ind_apply (n d : ℕ) : ind n d = if d ∈ n.divisors then 1 else 0 := rfl

lemma ind_norm (n : ℕ) : ‖ind n‖ ≤ 1 := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  refine (BoundedContinuousFunction.norm_le zero_le_one).2 fun d => ?_
  change ‖(if d ∈ n.divisors then (1 : ℂ) else 0)‖ ≤ 1
  split_ifs <;> simp

lemma gg_ind {n : ℕ} (hn : Odd n) : gg n (ind n) = ((∑ d ∈ n.divisors, (1 / d : ℝ) : ℝ) : ℂ) := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn0
  rw [gg_apply]
  have h1 : ∑ d ∈ n.divisors, (d : ℂ) * (ind n d - ind n (d - 1)) = ∑ d ∈ n.divisors, (d : ℂ) := by
    refine Finset.sum_congr rfl fun d hd => ?_
    have h2 : d - 1 ∉ n.divisors := by
      intro h
      have o1 := Odd.of_dvd_nat hn (Nat.dvd_of_mem_divisors hd)
      have o2 := Odd.of_dvd_nat hn (Nat.dvd_of_mem_divisors h)
      have := Nat.pos_of_mem_divisors hd
      obtain ⟨x, hx⟩ := o1
      obtain ⟨y, hy⟩ := o2
      omega
    rw [ind_apply, ind_apply, if_pos hd, if_neg h2]; ring
  rw [h1, ← Nat.sum_div_divisors n (fun d => (d : ℂ)), Finset.sum_div]
  push_cast
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
  rw [Nat.cast_div (Nat.dvd_of_mem_divisors hd) hd0]
  field_simp

lemma unbounded (C : ℝ) : ∃ n : ℕ, Odd n ∧ C < ∑ d ∈ n.divisors, (1 / d : ℝ) := by
  obtain ⟨m, hm⟩ := (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually_gt_atTop
    (2 * C)).exists
  have hodd : Odd (∏ i ∈ Finset.range m, (2 * i + 1)) := by
    refine Finset.prod_induction _ Odd (fun a b => Odd.mul) odd_one fun i _ => ⟨i, rfl⟩
  refine ⟨_, hodd, ?_⟩
  have h1 : ∑ i ∈ Finset.range m, (1 / ((2 * i + 1 : ℕ) : ℝ))
      ≤ ∑ d ∈ (∏ i ∈ Finset.range m, (2 * i + 1)).divisors, (1 / d : ℝ) := by
    rw [← Finset.sum_image (s := Finset.range m) (g := fun i => 2 * i + 1)
      (f := fun d : ℕ => (1 / d : ℝ)) (by intro x _ y _ h; simpa using h)]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
    intro d hd
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hd
    refine Nat.mem_divisors.2 ⟨Finset.dvd_prod_of_mem _ hi, ?_⟩
    rintro h
    rw [h] at hodd
    simp at hodd
  refine lt_of_lt_of_le ?_ h1
  have h2 : (∑ i ∈ Finset.range m, 1 / ((i : ℝ) + 1)) / 2
      ≤ ∑ i ∈ Finset.range m, (1 / ((2 * i + 1 : ℕ) : ℝ)) := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun i _ => ?_
    push_cast
    rw [div_div]
    apply one_div_le_one_div_of_le <;> linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  linarith

lemma exists_bad : ∃ u : ZeroAtInftyContinuousMap ℕ ℂ, ¬ Tendsto (fun n => gg n u) atTop (𝓝 0) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨C, hC⟩ := banach_steinhaus (g := gg) fun u => by
    obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ (hcon u)).exists_norm_le
    exact ⟨C, fun n => hC _ ⟨n, rfl⟩⟩
  obtain ⟨n, hn, h⟩ := unbounded C
  have h1 := (gg n).le_opNorm (ind n)
  rw [gg_ind hn, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h1
  have h2 : ‖gg n‖ * ‖ind n‖ ≤ C * 1 :=
    mul_le_mul (hC n) (ind_norm n) (norm_nonneg _) ((norm_nonneg _).trans (hC n))
  linarith

lemma div_tendsto {c : ℕ → ℂ} {f : ℝ → ℂ} {k : ℝ} (hk : 0 < k) (hfk : f k ≠ 0) {I : ℂ}
    (h : Tendsto (fun p : ℕ × ℝ => ∑ r ∈ Finset.Icc 1 p.1, c r * f (p.2 * r) * p.2) (Fk k) (𝓝 I)) :
    Tendsto (fun n : ℕ => c n / n) atTop (𝓝 0) := by
  have h1 := (h.comp (tendsto_phi k)).sub (h.comp (tendsto_psi k))
  have h2 := h1.div_const (f k * k)
  rw [sub_self, zero_div] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hnR : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hnC : ((m + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hnR
  simp only [Function.comp_apply, Nat.add_sub_cancel]
  rw [Finset.sum_Icc_succ_top (by omega), add_sub_cancel_left, div_mul_cancel₀ _ hnR]
  rw [Complex.ofReal_div, Complex.ofReal_natCast]
  field_simp

lemma part1 (a : ℕ → ℂ) (f : ℝ → ℂ) (C : ℂ) (hf : HasImproperIntegral f C)
    (ha : Summable (fun r : ℕ => ‖a r / r‖)) :
    IteratedLimit (divisorSum a) f (C * ∑' r : ℕ, a r / r) := by
  refine ⟨fun k => (∫ x in (0 : ℝ)..k, f x) * ∑' r : ℕ, a r / r, fun k hk => ?_,
    hf.2.mul_const _⟩
  have hg : Continuous (fun x : ℝ => f (max x 0)) :=
    hf.1.comp_continuous (by fun_prop) fun x => le_max_right x 0
  have h := inner_cont ha hg hk
  have hi : ∫ x in (0 : ℝ)..k, f (max x 0) = ∫ x in (0 : ℝ)..k, f x := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le hk.le] at hx
    simp only [max_eq_left hx.1]
  rw [hi] at h
  refine Tendsto.congr' ?_ h
  filter_upwards [Fk_pos hk] with p hp
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [max_eq_left (by positivity)]
  rfl

lemma part2 : ∃ a : ℕ → ℂ,
      (∃ A : ℂ, Tendsto (fun n : ℕ => ∑ r ∈ Finset.Icc 1 n, a r / r) atTop (𝓝 A)) ∧
      ∀ f : ℝ → ℂ, ContinuousOn f (Set.Ici 0) → ∀ k > 0, f k ≠ 0 →
        ¬ ∃ I : ℂ, InnerLimit (divisorSum a) f k I := by
  obtain ⟨u, hu⟩ := exists_bad
  refine ⟨fun d => d * (u d - u (d - 1)), ⟨0 - u 0, ?_⟩, ?_⟩
  · have h0 : Tendsto (fun n : ℕ => u n) atTop (𝓝 0) := by
      have := u.zero_at_infty'
      rw [Filter.cocompact_eq_cofinite, Nat.cofinite_eq_atTop] at this
      exact this
    refine (h0.sub_const (u 0)).congr fun n => ?_
    induction n with
    | zero => simp
    | succ n ih =>
      have : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast n.succ_ne_zero
      rw [Finset.sum_Icc_succ_top (by omega), ← ih, mul_div_cancel_left₀ _ this]
      simp
  · rintro f _ k hk hfk ⟨I, hI⟩
    refine hu ((div_tendsto hk hfk hI).congr fun n => ?_)
    rw [gg_apply]; rfl

lemma uniq {c : ℕ → ℂ} {f : ℝ → ℂ} {L L' : ℂ} (h : IteratedLimit c f L)
    (h' : IteratedLimit c f L') : L = L' := by
  obtain ⟨I, h1, h2⟩ := h
  obtain ⟨J, h3, h4⟩ := h'
  refine tendsto_nhds_unique (h2.congr' ?_) h4
  filter_upwards [eventually_gt_atTop 0] with k hk
  exact tendsto_nhds_unique (f := _) (l := Fk k) (h1 k hk) (h3 k hk)

lemma part3 (a : ℕ → ℂ) (f : ℝ → ℂ) (C : ℂ) (hf : HasImproperIntegral f C) (s : ℂ)
    (hs : LSeriesSummable a s) :
    IteratedLimit (divisorSum fun r => a r * (r : ℂ) ^ (1 - s)) f (C * LSeries a s) := by
  have key : ∀ r : ℕ, a r * (r : ℂ) ^ (1 - s) / r = LSeries.term a s r := by
    intro r
    rcases Nat.eq_zero_or_pos r with rfl | h
    · simp
    · have h0 : (r : ℂ) ≠ 0 := by exact_mod_cast h.ne'
      rw [LSeries.term_of_ne_zero h.ne', Complex.cpow_sub _ _ h0, Complex.cpow_one]
      field_simp
  have h := part1 (fun r => a r * (r : ℂ) ^ (1 - s)) f C hf (by
    simp_rw [key]; exact hs.norm)
  simp_rw [key] at h
  exact h

end OMA.P_mo_239166_c2

open OMA.P_mo_239166_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_239166_c2.main := by
  refine ⟨part1, part2, fun a f C σ hf hs => ⟨fun s h => part3 a f C hf s (hs s h), ?_⟩⟩
  intro hC U _ _
  constructor
  · rintro ⟨F, hF, h⟩
    refine ⟨fun s => C⁻¹ * F s, fun s hsU => analyticAt_const.mul (hF s hsU), fun s h1 => ?_⟩
    simp only [uniq (h s h1) (part3 a f C hf s (hs s h1))]
    field_simp
  · rintro ⟨G, hG, h⟩
    refine ⟨fun s => C * G s, fun s hsU => analyticAt_const.mul (hG s hsU), fun s h1 => ?_⟩
    simp only [h s h1]
    exact part3 a f C hf s (hs s h1)
