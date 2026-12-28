import OMAReductions.R_aist_ovals_problem_benguria_loss_R1

/-!
# L²-Normalization and Dimension Split of the Benguria–Loss Ovals Conjecture (`R1.H2`)

Unconditionally normalizes the smooth `2π`-periodic test function `φ` by its `L²`-norm on
`[0, 2π]` (using `∫ φ • T ≠ 0` to prove `0 < ∫ ‖φ • T‖²` and homogeneity of the Rayleigh
quotient), reducing `aist-ovals-problem-benguria-loss.R1.H2` to unit `L²`-norm test functions
`∫ ‖ψ • T‖² = 1` and splitting:
- `H1`: planar ovals (`m = 2`, the original Benguria–Loss conjecture in `ℝ²`);
- `H2`: higher-dimensional closed unit-speed curves (`3 ≤ m`).
-/

namespace OMA.R_aist_ovals_problem_benguria_loss_R1_H2_R1

private lemma integral_norm_sq_pos {m : ℕ}
    {T : ℝ → EuclideanSpace ℝ (Fin m)} {φ : ℝ → ℝ}
    (hT : Continuous T) (hφ : Continuous φ)
    (hmean : (∫ s in (0 : ℝ)..2 * Real.pi, φ s • T s) ≠ 0) :
    0 < ∫ s in (0 : ℝ)..2 * Real.pi, ‖φ s • T s‖ ^ 2 := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hex : ∃ s ∈ Set.Icc (0 : ℝ) (2 * Real.pi), φ s • T s ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hmean
    have hzero : ∫ s in (0 : ℝ)..2 * Real.pi, φ s • T s =
        ∫ _ in (0 : ℝ)..2 * Real.pi, (0 : EuclideanSpace ℝ (Fin m)) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [Set.uIcc_of_le (le_of_lt hpi)] at hs
      exact hall s hs
    rw [hzero, intervalIntegral.integral_zero]
  obtain ⟨s₀, hs₀, hne⟩ := hex
  have hcont : Continuous (fun s => ‖φ s • T s‖ ^ 2) :=
    ((hφ.smul hT).norm).pow 2
  exact intervalIntegral.integral_pos hpi hcont.continuousOn (fun s _ => sq_nonneg _)
    ⟨s₀, hs₀, sq_pos_of_pos (norm_pos_iff.mpr hne)⟩

private lemma reduce_to_unit_l2 {m : ℕ}
    {T : ℝ → EuclideanSpace ℝ (Fin m)}
    (hTcont : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) T)
    {φ : ℝ → ℝ}
    (hφcont : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hφper : Function.Periodic φ (2 * Real.pi))
    (hmean : (∫ s in (0 : ℝ)..2 * Real.pi, φ s • T s) ≠ 0)
    (hunit : ∀ (ψ : ℝ → ℝ),
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ →
      Function.Periodic ψ (2 * Real.pi) →
      (∫ s in (0 : ℝ)..2 * Real.pi, ψ s • T s) ≠ 0 →
      (∫ s in (0 : ℝ)..2 * Real.pi, ‖ψ s • T s‖ ^ 2) = 1 →
      (1 : ℝ) ≤ ∫ s in (0 : ℝ)..2 * Real.pi, ‖deriv (fun t : ℝ => ψ t • T t) s‖ ^ 2) :
    ∫ s in (0 : ℝ)..2 * Real.pi, ‖φ s • T s‖ ^ 2 ≤
      ∫ s in (0 : ℝ)..2 * Real.pi, ‖deriv (fun t : ℝ => φ t • T t) s‖ ^ 2 := by
  let I : ℝ := ∫ s in (0 : ℝ)..2 * Real.pi, ‖φ s • T s‖ ^ 2
  have hI_pos : 0 < I := integral_norm_sq_pos hTcont.continuous hφcont.continuous hmean
  let c : ℝ := (Real.sqrt I)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr hI_pos)
  have hc_sq : c ^ 2 = I⁻¹ := by
    simp [c, inv_pow, Real.sq_sqrt (le_of_lt hI_pos)]
  have hc2_pos : 0 < c ^ 2 := sq_pos_of_pos hc_pos
  let ψ : ℝ → ℝ := fun s => c * φ s
  have hψcont : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ := contDiff_const.mul hφcont
  have hψper : Function.Periodic ψ (2 * Real.pi) := fun s => by
    simp only [ψ, hφper s]
  have hfun_eq : (fun t : ℝ => ψ t • T t) = fun t : ℝ => c • (φ t • T t) := by
    ext t
    simp [ψ, mul_smul]
  have hψmean : (∫ s in (0 : ℝ)..2 * Real.pi, ψ s • T s) ≠ 0 := by
    rw [hfun_eq, intervalIntegral.integral_smul]
    exact smul_ne_zero (ne_of_gt hc_pos) hmean
  have hψnorm : (∫ s in (0 : ℝ)..2 * Real.pi, ‖ψ s • T s‖ ^ 2) = 1 := by
    have hpt : (fun s : ℝ => ‖ψ s • T s‖ ^ 2) = fun s : ℝ => c ^ 2 * ‖φ s • T s‖ ^ 2 := by
      ext s
      have h1 : ψ s • T s = c • (φ s • T s) := by simp [ψ, mul_smul]
      rw [h1, norm_smul, Real.norm_of_nonneg (le_of_lt hc_pos), mul_pow]
    rw [hpt, intervalIntegral.integral_const_mul]
    change c ^ 2 * I = 1
    rw [hc_sq, inv_mul_cancel₀ (ne_of_gt hI_pos)]
  have hbound := hunit ψ hψcont hψper hψmean hψnorm
  have hdiff : Differentiable ℝ (fun t : ℝ => φ t • T t) :=
    (hφcont.differentiable (by simp)).smul (hTcont.differentiable (by simp))
  have hderiv_eq : (fun s : ℝ => ‖deriv (fun t : ℝ => ψ t • T t) s‖ ^ 2) =
      fun s : ℝ => c ^ 2 * ‖deriv (fun t : ℝ => φ t • T t) s‖ ^ 2 := by
    ext s
    have hd : deriv (fun t : ℝ => c • (φ t • T t)) s = c • deriv (fun t : ℝ => φ t • T t) s :=
      deriv_const_smul c (hdiff s)
    rw [hfun_eq, hd, norm_smul, Real.norm_of_nonneg (le_of_lt hc_pos), mul_pow]
  rw [hderiv_eq, intervalIntegral.integral_const_mul] at hbound
  have hmul : c ^ 2 * I ≤ c ^ 2 * ∫ s in (0 : ℝ)..2 * Real.pi, ‖deriv (fun t : ℝ => φ t • T t) s‖ ^ 2 := by
    have hcI : c ^ 2 * I = 1 := by rw [hc_sq, inv_mul_cancel₀ (ne_of_gt hI_pos)]
    linarith
  exact le_of_mul_le_mul_left hmul hc2_pos

/-- Planar Benguria–Loss conjecture (`m = 2`) for unit `L²`-norm test functions. -/
def H1 : Prop :=
  ∀ (T : ℝ → EuclideanSpace ℝ (Fin 2)),
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) T →
    Function.Periodic T (2 * Real.pi) →
    (∀ s : ℝ, ‖T s‖ = 1) →
    (∫ s in (0 : ℝ)..2 * Real.pi, T s) = 0 →
    ∀ (ψ : ℝ → ℝ),
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ →
      Function.Periodic ψ (2 * Real.pi) →
      (∫ s in (0 : ℝ)..2 * Real.pi, ψ s • T s) ≠ 0 →
      (∫ s in (0 : ℝ)..2 * Real.pi, ‖ψ s • T s‖ ^ 2) = 1 →
      (1 : ℝ) ≤ ∫ s in (0 : ℝ)..2 * Real.pi, ‖deriv (fun t : ℝ => ψ t • T t) s‖ ^ 2

/-- Higher-dimensional vector ovals conjecture (`3 ≤ m`) for unit `L²`-norm test functions. -/
def H2 : Prop :=
  ∀ (m : ℕ), 3 ≤ m →
    ∀ (T : ℝ → EuclideanSpace ℝ (Fin m)),
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) T →
      Function.Periodic T (2 * Real.pi) →
      (∀ s : ℝ, ‖T s‖ = 1) →
      (∫ s in (0 : ℝ)..2 * Real.pi, T s) = 0 →
      ∀ (ψ : ℝ → ℝ),
        ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ →
        Function.Periodic ψ (2 * Real.pi) →
        (∫ s in (0 : ℝ)..2 * Real.pi, ψ s • T s) ≠ 0 →
        (∫ s in (0 : ℝ)..2 * Real.pi, ‖ψ s • T s‖ ^ 2) = 1 →
        (1 : ℝ) ≤ ∫ s in (0 : ℝ)..2 * Real.pi, ‖deriv (fun t : ℝ => ψ t • T t) s‖ ^ 2

theorem main : H1 → H2 → OMA.R_aist_ovals_problem_benguria_loss_R1.H2 := by
  intro h1 h2 m hm T hTcont hTper hTunit hTclose φ hφcont hφper hmean
  by_cases hm2 : m = 2
  · subst hm2
    exact reduce_to_unit_l2 hTcont hφcont hφper hmean (h1 T hTcont hTper hTunit hTclose)
  · exact reduce_to_unit_l2 hTcont hφcont hφper hmean (h2 m (by omega) T hTcont hTper hTunit hTclose)

end OMA.R_aist_ovals_problem_benguria_loss_R1_H2_R1
