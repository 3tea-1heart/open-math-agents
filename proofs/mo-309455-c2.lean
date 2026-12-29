import OMAStatements.S_mo_309455_c2

namespace OMA.P_mo_309455_c2

open MeasureTheory PiNat OMA.S_mo_309455_c2
open scoped Topology

abbrev Y := ℕ → Bool

open Classical in
noncomputable def dd (x y : Y) : ℝ :=
  if x = y then 0 else Real.exp (-(2 ^ firstDiff x y : ℝ))

lemma dd_self (x : Y) : dd x x = 0 := by simp [dd]

lemma dd_ne {x y : Y} (h : x ≠ y) : dd x y = Real.exp (-(2 ^ firstDiff x y : ℝ)) := by
  simp [dd, h]

lemma dd_nonneg (x y : Y) : 0 ≤ dd x y := by
  unfold dd; split_ifs <;> positivity

lemma dd_comm (x y : Y) : dd x y = dd y x := by
  by_cases h : x = y
  · rw [h]
  · rw [dd_ne h, dd_ne (Ne.symm h), firstDiff_comm]

lemma exp_anti {m n : ℕ} (h : m ≤ n) :
    Real.exp (-(2 ^ n : ℝ)) ≤ Real.exp (-(2 ^ m : ℝ)) := by
  have : (2 : ℝ) ^ m ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) h
  exact Real.exp_le_exp.2 (by linarith)

lemma dd_tri (x y z : Y) : dd x z ≤ dd x y + dd y z := by
  by_cases hxz : x = z
  · subst hxz; rw [dd_self]; have := dd_nonneg x y; have := dd_nonneg y x; linarith
  by_cases hxy : x = y
  · subst hxy; rw [dd_self]; linarith
  by_cases hyz : y = z
  · subst hyz; rw [dd_self]; linarith
  have h1 := dd_nonneg x y
  have h2 := dd_nonneg y z
  rcases min_le_iff.1 (min_firstDiff_le x y z hxz) with h | h
  · have := exp_anti h
    rw [← dd_ne hxy, ← dd_ne hxz] at this; linarith
  · have := exp_anti h
    rw [← dd_ne hyz, ← dd_ne hxz] at this; linarith

lemma dd_eq (x y : Y) (h : dd x y = 0) : x = y := by
  by_contra hne
  rw [dd_ne hne] at h
  exact (Real.exp_pos _).ne' h

lemma dd_le_of_mem {x y : Y} {n : ℕ} (h : y ∈ cylinder x n) :
    dd x y ≤ Real.exp (-(2 ^ n : ℝ)) := by
  by_cases hxy : x = y
  · subst hxy; rw [dd_self]; positivity
  · rw [dd_ne hxy]
    apply exp_anti
    rw [firstDiff_comm]
    exact (mem_cylinder_iff_le_firstDiff (Ne.symm hxy) n).1 h

lemma mem_of_dd_lt {x y : Y} {n : ℕ} (h : dd x y < Real.exp (-(2 ^ n : ℝ))) :
    y ∈ cylinder x (n + 1) := by
  by_cases hxy : x = y
  · subst hxy; exact self_mem_cylinder _ _
  · rw [mem_cylinder_iff_le_firstDiff (Ne.symm hxy), firstDiff_comm]
    by_contra hc
    have := exp_anti (show firstDiff x y ≤ n by omega)
    rw [← dd_ne hxy] at this
    linarith

lemma exists_exp_lt {r : ℝ} (hr : 0 < r) : ∃ n : ℕ, Real.exp (-(2 ^ n : ℝ)) < r := by
  have h : Filter.Tendsto (fun n : ℕ => Real.exp (-(2 ^ n : ℝ))) Filter.atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  exact (h.eventually (gt_mem_nhds hr)).exists

lemma isOpen_iff_cyl (s : Set Y) : IsOpen s ↔ ∀ x ∈ s, ∃ n, cylinder x n ⊆ s := by
  constructor
  · intro hs x hx
    obtain ⟨v, ⟨z, n, rfl⟩, hxv, hv⟩ :=
      (isTopologicalBasis_cylinders (fun _ => Bool)).exists_subset_of_mem_open hx hs
    exact ⟨n, by rwa [mem_cylinder_iff_eq.1 hxv]⟩
  · intro h
    rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨n, hn⟩ := h x hx
    exact Filter.mem_of_superset
      ((isOpen_cylinder (fun _ => Bool) x n).mem_nhds (self_mem_cylinder x n)) hn

lemma isOpen_iff_dd (s : Set Y) :
    IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y, dd x y < ε → y ∈ s := by
  rw [isOpen_iff_cyl]
  refine forall₂_congr fun x _ => ⟨?_, ?_⟩
  · rintro ⟨n, hn⟩
    exact ⟨_, Real.exp_pos (-(2 ^ n : ℝ)), fun y hy =>
      hn (cylinder_anti x (Nat.le_succ n) (mem_of_dd_lt hy))⟩
  · rintro ⟨ε, hε, h⟩
    obtain ⟨n, hn⟩ := exists_exp_lt hε
    exact ⟨n, fun y hy => h y ((dd_le_of_mem hy).trans_lt hn)⟩

noncomputable abbrev mY : MetricSpace Y :=
  MetricSpace.ofDistTopology dd dd_self dd_comm dd_tri isOpen_iff_dd dd_eq

noncomputable def coin : Measure Bool := (PMF.uniformOfFintype Bool).toMeasure

instance : IsProbabilityMeasure coin := by unfold coin; infer_instance

lemma coin_singleton (b : Bool) : coin {b} = 2⁻¹ := by
  unfold coin
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b)]
  simp

noncomputable def mu : Measure Y := Measure.infinitePi (fun _ => coin)

instance : IsProbabilityMeasure mu := by unfold mu; infer_instance

lemma mu_cyl (x : Y) (n : ℕ) : mu (cylinder x n) = (2⁻¹ : ENNReal) ^ n := by
  have : cylinder x n = Set.pi (Finset.range n : Set ℕ) (fun i => {x i}) := by
    ext y; simp [PiNat.cylinder, Set.mem_pi]
  rw [this, mu, Measure.infinitePi_pi _ (fun i _ => measurableSet_singleton _)]
  simp [coin_singleton]

lemma mu_singleton (x : Y) : mu {x} = 0 := by
  have h : Filter.Tendsto (fun n : ℕ => (2⁻¹ : ENNReal) ^ n) Filter.atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by simp)
  refine le_antisymm (ge_of_tendsto' h fun n => ?_) zero_le
  rw [← mu_cyl x n]
  exact measure_mono (Set.singleton_subset_iff.2 (self_mem_cylinder x n))

lemma cyl_sub {x : Y} {r : ℝ} {n : ℕ} (h : Real.exp (-(2 ^ n : ℝ)) < r) :
    cylinder x n ⊆ {y | dd y x < r} := fun y hy => by
  have := dd_le_of_mem hy
  rw [Set.mem_ofPred_eq, dd_comm]; linarith

lemma doubling_aux (x : Y) (r : ℝ) (hr : 0 < r) :
    mu {y | dd y x < 2 * r} ≤ 2 * mu {y | dd y x < r} := by
  classical
  have hex := exists_exp_lt hr
  have hn := Nat.find_spec hex
  have hmin := fun m => @Nat.find_min _ _ hex m
  set n := Nat.find hex
  have h1 : (2⁻¹ : ENNReal) ^ n ≤ mu {y | dd y x < r} := by
    rw [← mu_cyl x n]; exact measure_mono (cyl_sub hn)
  have key : mu {y | dd y x < 2 * r} ≤ 2 * (2⁻¹ : ENNReal) ^ n := by
    rcases hk : n with _ | k
    · simp only [pow_zero, mul_one]
      exact prob_le_one.trans (by norm_num)
    · have h2 : r ≤ Real.exp (-(2 ^ k : ℝ)) := not_lt.1 (hmin k (by omega))
      have h3 : {y | dd y x < 2 * r} ⊆ cylinder x k := by
        intro y hy
        rw [Set.mem_ofPred_eq, dd_comm] at hy
        rcases k with _ | j
        · simp
        · apply mem_of_dd_lt
          refine hy.trans_le ?_
          have h4 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
          have h5 : (2 : ℝ) ≤ Real.exp (2 ^ j) := by
            have := Real.add_one_le_exp ((2 : ℝ) ^ j); linarith
          have h6 : Real.exp (-(2 ^ j : ℝ)) = Real.exp (2 ^ j) * Real.exp (-(2 ^ (j + 1) : ℝ)) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [h6]
          have := Real.exp_pos (-(2 ^ (j + 1) : ℝ))
          nlinarith
      refine (measure_mono h3).trans ?_
      rw [mu_cyl, pow_succ', ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
  exact key.trans (by gcongr)

lemma inner_top (y : Y) : ∫⁻ x, ENNReal.ofReal (Real.log (dd x y) ^ 2) ∂mu = ⊤ := by
  have hb : ∀ n : ℕ, (2 : ENNReal) ^ n ≤ ∫⁻ x, ENNReal.ofReal (Real.log (dd x y) ^ 2) ∂mu := by
    intro n
    have hms : MeasurableSet (cylinder y n \ {y}) :=
      (isOpen_cylinder (fun _ => Bool) y n).measurableSet.diff (measurableSet_singleton y)
    have hm : mu (cylinder y n \ {y}) = (2⁻¹ : ENNReal) ^ n := by
      rw [measure_sdiff_null (mu_singleton y), mu_cyl]
    calc (2 : ENNReal) ^ n = ∫⁻ x in cylinder y n \ {y}, (4 : ENNReal) ^ n ∂mu := by
          rw [setLIntegral_const, hm, ← mul_pow]
          congr 1
          rw [show (4 : ENNReal) = 2 * 2 by norm_num, mul_assoc,
            ENNReal.mul_inv_cancel (by simp) (by simp), mul_one]
      _ ≤ ∫⁻ x in cylinder y n \ {y}, ENNReal.ofReal (Real.log (dd x y) ^ 2) ∂mu := by
          refine setLIntegral_mono' hms fun x hx => ?_
          have hne : x ≠ y := hx.2
          have hle := (mem_cylinder_iff_le_firstDiff hne n).1 hx.1
          rw [dd_ne hne, Real.log_exp, neg_sq, ← pow_mul, mul_comm, pow_mul,
            show ((2 : ℝ) ^ 2) = 4 by norm_num, ENNReal.ofReal_pow (by norm_num),
            show ENNReal.ofReal 4 = 4 by norm_num]
          exact pow_le_pow_right₀ (by norm_num) hle
      _ ≤ _ := setLIntegral_le_lintegral _ _
  have ht : Filter.Tendsto (fun n : ℕ => (2 : ENNReal) ^ n) Filter.atTop (𝓝 ⊤) :=
    ENNReal.tendsto_pow_atTop_nhds_top_iff.2 (by norm_num)
  exact top_le_iff.1 (le_of_tendsto' ht hb)

end OMA.P_mo_309455_c2

open OMA.P_mo_309455_c2 OMA.S_mo_309455_c2 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_309455_c2.main := by
  have hpos : ∀ (x : Y) (r : ℝ), 0 < r → 0 < mu {y | dd y x < r} := by
    intro x r hr
    obtain ⟨n, hn⟩ := exists_exp_lt hr
    refine lt_of_lt_of_le ?_ (measure_mono (cyl_sub hn))
    rw [mu_cyl]
    exact ENNReal.pow_pos (by simp) n
  refine ⟨Y, mY, inferInstance, (inferInstance : BorelSpace Y), mu, ⟨?_, 2, ?_⟩,
    ⟨mu_singleton⟩, ?_, Set.univ, ?_, ?_⟩
  · intro x r hr
    exact ⟨hpos x r hr, measure_lt_top _ _⟩
  · intro x r hr
    exact doubling_aux x r hr
  · intro x
    constructor
    intro h
    have ho : IsOpen ({x} : Set Y) := (isOpen_singleton_iff_punctured_nhds x).2 h
    obtain ⟨n, hn⟩ := (isOpen_iff_cyl _).1 ho x rfl
    have h1 := (measure_mono hn).trans_eq (mu_singleton x)
    rw [mu_cyl] at h1
    exact absurd h1 (not_le.2 (ENNReal.pow_pos (by simp) n))
  · exact (isClosed_closure (X := Y)).isCompact
  · show ∫⁻ y in Set.univ, ∫⁻ x in Set.univ, ENNReal.ofReal (Real.log (dd x y) ^ 2) ∂mu ∂mu = ⊤
    simp only [Measure.restrict_univ, inner_top]
    simp
