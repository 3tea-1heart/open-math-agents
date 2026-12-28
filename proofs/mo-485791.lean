import OMAStatements.S_mo_485791
import Mathlib

/-! Write `r n = 3 / (4 n)`. For a sample `x`, let `S` be the set of `n ≥ m` with `r j - r n < dist (x j) (x n)` for all
`m ≤ j < n`. If `n` is the first index with `dist (x n) q ≤ r n`, then `n ∈ S`. So the closed balls of radius `r n`, `n ∈ S`,
contain every point `q` of a countable dense set (almost surely each such `q` is covered); when `S` is finite they cover the
circle, and the open balls of radius `1 / n` do too. Hence the least subcover has at most `#S` elements, and the expectation is at
most `∑ P(n ∈ S)`. Resampling the coordinate `n` (theorem `U`) and using independence, `P(n ∈ S)` is at most the product of
`exp (-2 (r j - r n))` over `m ≤ j < n` (theorem `B`), which is `O(n ^ (-3 / 2))`, a summable bound. No dyadic tree of cells and
no grid, unlike the previous proof. -/

open MeasureTheory Measure Metric Finset Real ENNReal

abbrev C := UnitAddCircle

instance : IsProbabilityMeasure (volume : Measure C) := ⟨by simp [AddCircle.measure_univ]⟩

noncomputable abbrev μ : Measure (ℕ → C) := infinitePi fun _ => volume

noncomputable def r (n : ℕ) : ℝ := 3 / 4 / n

theorem U (n : ℕ) : (μ.prod volume).map (fun z => Function.update z.1 n z.2) = μ := eq_infinitePi _ fun s t h => by
  rw [map_apply (by fun_prop) (.pi s.countable_toSet fun i _ => h i), show _ ⁻¹' _ = Set.pi (s.erase n) t ×ˢ {y | n ∈ s → y ∈ t n} by ext; simp [Function.update_apply, Set.mem_pi]; grind, prod_prod, infinitePi_pi _ fun i _ => h i]
  by_cases k : n ∈ s <;> simp [k, prod_erase_mul]

theorem B {m : ℕ} (h : 1 < m) : ∃ K : ℝ, ∀ n ≥ m, ∀ y, μ (Set.pi (Ico m n) fun j => (closedBall y (r j - r n))ᶜ) ≤ .ofReal (K * n ^ (-(3 / 2) : ℝ)) := by
  refine ⟨exp (2 * (∑ j ∈ range m, r j + 1)), fun n k y => ?_⟩
  rw [infinitePi_pi _ fun _ _ => measurableSet_closedBall.compl]
  refine (prod_le_prod' (g := fun j => .ofReal (exp (-(2 * (r j - r n))))) fun j _ => ?_).trans ?_
  · rw [prob_compl_eq_one_sub measurableSet_closedBall, AddCircle.volume_closedBall, tsub_le_iff_right, ← ofReal_one]
    refine (ofReal_le_ofReal ?_).trans ofReal_add_le
    grind [add_one_le_exp (-(2 * (r j - r n))), exp_pos (-(2 * (r j - r n)))]
  · have h : 0 < n := by omega
    rw [← ofReal_prod_of_nonneg fun _ _ => by positivity, ← exp_sum, Real.rpow_def_of_pos (by positivity), ← exp_add]
    gcongr
    have : 3 / 4 * Real.log n ≤ ∑ j ∈ range n, r j := by
      obtain _ | l := n
      · omega
      simpa [r, sum_range_succ', harmonic, div_eq_mul_inv, ← mul_sum] using log_add_one_le_harmonic l
    have : (n - m) * r n ≤ 1 := by
      unfold r
      field_simp
      grind
    simp [← mul_sum, sum_sub_distrib, sum_Ico_eq_sub, k]
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_485791.main := by
  intro m h
  obtain ⟨K, B⟩ := B h
  have s := (summable_nat_rpow.2 (by norm_num : -(3 / 2) < (-1 : ℝ))).mul_left K
  obtain ⟨Q, c, d⟩ := TopologicalSpace.exists_countable_dense C
  let E n := {x : ℕ → C | m ≤ n ∧ ∀ j ∈ Ico m n, r j - r n < dist (x j) (x n)}
  have M n : MeasurableSet (E n) := by measurability
  refine (lintegral_mono_ae (g := fun x => ∑' n, (E n).indicator 1 x) (((ae_ball_iff c).2 fun q _ => ?_ : ∀ᵐ x ∂μ, ∀ q ∈ Q, ∃ n, m ≤ n ∧ dist (x n) q ≤ r n).mono fun x k => ?_)).trans_lt (lt_of_le_of_lt ?_ s.tsum_ofReal_lt_top)
  · refine le_antisymm (ge_of_tendsto ((tendsto_ofReal s.tendsto_atTop_zero).trans_eq (by simp)) (Filter.eventually_atTop.2 ⟨m, fun n k => (measure_mono fun x i j a => ?_).trans (B n k q)⟩)) zero_le
    have : 0 ≤ r n := by unfold r; positivity
    simp at *
    linarith [i j a.1]
  · classical
    let S := {n | x ∈ E n}
    refine le_of_le_of_eq ?_ ((tsum_set_one S).symm.trans (_root_.tsum_subtype S 1))
    obtain i | i := S.finite_or_infinite
    · refine sInf_le ⟨i.toFinset, by simp [i.encard_eq_coe_toFinset_card], by simp +contextual [S, E], fun t => ?_⟩
      have := closure_minimal (s := Q) (fun q hq => ?_) (i.isClosed_biUnion fun n _ => isClosed_closedBall (x := x n) (ε := r n)) (d t)
      · obtain ⟨n, a, b⟩ := Set.mem_iUnion₂.1 this
        have := h.trans_le a.1
        exact ⟨n, by simpa using a, (mem_closedBall.1 b).trans_lt (by unfold r; gcongr; norm_num)⟩
      · have k := k q hq
        obtain ⟨a, b⟩ := Nat.find_spec k
        refine Set.mem_biUnion (x := Nat.find k) ⟨a, fun j hj => ?_⟩ (by rwa [mem_closedBall, dist_comm])
        have := Nat.find_min k (mem_Ico.1 hj).2
        have := dist_triangle (x j) (x (Nat.find k)) q
        grind
    · simp [i.encard_eq]
  · rw [lintegral_tsum fun n => (measurable_one.indicator (M n)).aemeasurable]
    refine ENNReal.tsum_le_tsum fun n => ?_
    rw [lintegral_indicator_one (M n)]
    by_cases k : m ≤ n
    · rw [← U n, map_apply (by fun_prop) (M n), prod_apply_symm (by measurability)]
      refine (lintegral_mono fun y => (measure_mono fun x i j a => ?_).trans (B n k y)).trans (by simp)
      simpa [(mem_Ico.1 a).2.ne] using i.2 j a
    · simp [E, k]
