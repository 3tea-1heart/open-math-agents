import OMAStatements.S_mo_319758
import Mathlib

/-! After unfolding, only `L = lower` is left, with `4 * L n ≤ L m` for `m < n`; so neither `0` nor an endpoint of an interval lies in the domain
(`E`), and test functions vanish near these points. This gives the zero boundary (fundamental theorem of calculus) and the weak
convergence (the intervals shrink to `0`). For the flat norm, as in the previous proof, use a
`ContDiffBump` centred at `3 / 2 * L n` with radii `L n / 4` and
`L n / 3`: its integral is at least the length `L n / 2` of the inner ball, so its normalized integral is at least `1 / 2`. -/

open Set Filter MeasureTheory OMA.S_mo_319758 intervalIntegral
theorem OMA.solution : type_of% @OMA.S_mo_319758.main := by
  have P n : 0 < lower n := by unfold lower; positivity
  have S {m n} (h : m < n) : 4 * lower n ≤ lower m := by
    unfold lower
    grw [pow_le_pow_of_le_one (by simp) (by norm_num) (by omega : m + 1 + 1 ≤ n + 1)]
    ring_nf
    rfl
  have Q n : lower n ≤ 1 / 4 := pow_le_of_le_one (by norm_num) (by norm_num) (by simp)
  have t : Tendsto lower atTop (nhds 0) := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp (tendsto_add_atTop_nat 1)
  unfold flat test current domain upper
  generalize lower = L at *
  have K n : 2 * L n - L n = L n := by ring
  simp only [K]
  have E n x (h : x = 0 ∨ x = L n ∨ x = 2 * L n) : x ∉ ⋃ n, Ioo (L n) (2 * L n) := by
    simp
    intro k
    have := @S n k
    have := @S k n
    grind
  have M n (f : ℝ → ℝ) (h : ∀ x, |f x| ≤ 1) : |(L n)⁻¹ * ∫ x in L n..2 * L n, f x| ≤ 1 := by
    rw [abs_mul, abs_inv, abs_of_pos (P n), inv_mul_le_one₀ (P n)]
    simpa [K, abs_of_pos (P n)] using intervalIntegral.norm_integral_le_of_norm_le_const (a := L n) (b := 2 * L n) (f := f) (C := 1) fun x _ ↦ h x
  refine ⟨isOpen_iUnion fun _ ↦ isOpen_Ioo, iUnion_subset fun n ↦ Ioo_subset_Ioo (P n).le (by linarith [Q n]), fun n f _ ↦ M n f, fun n f h ↦ ?_, fun f h ↦ ?_, (and_iff_left_of_imp fun F h ↦ by linarith [ge_of_tendsto' h F]).2 fun n ↦ ?_⟩
  · have z x (i : x = 0 ∨ x = L n ∨ x = 2 * L n) : f x = 0 := image_eq_zero_of_notMem_tsupport fun j ↦ E n x i (h.2.2 j)
    rw [integral_deriv_eq_sub (fun x _ ↦ h.1.differentiable (by simp) x) ((h.1.continuous_deriv (by simp)).intervalIntegrable _ _)]
    simp [z]
  · obtain ⟨ε, e, i⟩ := Metric.eventually_nhds_iff.1 (notMem_tsupport_iff_eventuallyEq.1 fun j ↦ E 0 0 (.inl rfl) (h.2.2 j))
    filter_upwards [t.eventually_lt_const (half_pos e)] with n j
    rw [integral_congr (g := 0) fun x k ↦ i ?_]
    · simp
    · rw [uIcc_of_le (by linarith [P n])] at k
      simp [abs_lt]
      grind [P n]
  · have p := P n
    let f : ContDiffBump (3 / 2 * L n) := ⟨L n / 4, L n / 3, by linarith, by linarith⟩
    have q : tsupport f ⊆ Ioo (L n) (2 * L n) := by
      rw [f.tsupport_eq, Real.closedBall_eq_Icc]
      apply Icc_subset_Ioo <;> simp only [f] <;> linarith
    refine le_csSup_of_le ⟨1, ?_⟩ ⟨f, ⟨f.contDiff, f.hasCompactSupport, subset_iUnion_of_subset n q⟩, fun x ↦ (abs_of_nonneg f.nonneg).trans_le f.le_one, rfl⟩ ?_
    · rintro _ ⟨g, -, h, rfl⟩
      exact (abs_le.1 (M n g h)).2
    · rw [integral_eq_integral_of_support_subset ((subset_tsupport f).trans (q.trans Ioo_subset_Ioc_self)), ← div_eq_inv_mul, le_div_iff₀ p]
      have := f.measure_closedBall_le_integral volume
      simp only [f, Real.volume_real_closedBall (by linarith : 0 ≤ L n / 4)] at *
      linarith
