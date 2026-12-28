import OMAStatements.S_mo_147224

namespace OMA.S_mo_147224

private lemma twist_eq_one (χ : ℝˣ →* ℂ) (m : ℤ) (x : ℝˣ) :
    twist χ m x = 1 ↔ χ x = ((x : ℝ) : ℂ) ^ m := by
  change χ x / ((x : ℝ) : ℂ) ^ m = 1 ↔ _
  exact div_eq_one_iff_eq (zpow_ne_zero m (Complex.ofReal_ne_zero.mpr x.ne_zero))

private lemma twist_diff (χ : ℝˣ →* ℂ) (m : ℤ)
    (hχ : DifferentiableAt ℝ (fun t => χ (expUnit t)) 0) :
    DifferentiableAt ℝ (fun t => twist χ m (expUnit t)) 0 := by
  have hr : DifferentiableAt ℝ (fun t => Real.exp t ^ m) 0 :=
    (Real.hasDerivAt_exp 0).differentiableAt.zpow (Or.inl (Real.exp_ne_zero 0))
  have hp : DifferentiableAt ℝ (fun t : ℝ => (Real.exp t : ℂ) ^ m) 0 := by
    simpa only [Complex.ofReal_zpow] using hr.hasDerivAt.ofReal_comp.differentiableAt
  exact hχ.fun_div hp (by simp [expUnit])

/-- 利用乘法性把单位元处的零导数平移到整条指数曲线。 -/
private lemma trivial_on_positive (τ : ℝˣ →* ℂ)
    (ht : DifferentiableAt ℝ (fun t => τ (expUnit t)) 0)
    (hz : deriv (fun t => τ (expUnit t)) 0 = 0) :
    ∀ x : ℝˣ, 0 < (x : ℝ) → τ x = 1 := by
  let f : ℝ → ℂ := fun t => τ (expUnit t)
  have hadd (a b : ℝ) : f (a + b) = f a * f b := by
    have he : expUnit (a + b) = expUnit a * expUnit b :=
      Units.ext (Real.exp_add a b)
    exact (congrArg τ he).trans (map_mul τ _ _)
  have hzero : HasDerivAt f 0 0 := hz ▸ ht.hasDerivAt
  have hd (a : ℝ) : HasDerivAt f 0 a := by
    have h : HasDerivAt f 0 (a - a) := by simpa using hzero
    have h' := (h.comp_sub_const a a).const_mul (f a)
    have he : (fun y => f a * f (y - a)) = f := by
      funext y
      rw [← hadd, add_comm, sub_add_cancel]
    rwa [he, mul_zero] at h'
  intro x hx
  have e : expUnit (Real.log x) = x := Units.ext (Real.exp_log hx)
  have e₀ : expUnit 0 = 1 := Units.ext Real.exp_zero
  have h := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv) (Real.log x) 0
  change τ (expUnit (Real.log x)) = τ (expUnit 0) at h
  rwa [e, e₀, map_one] at h

private lemma criterion (χ : ℝˣ →* ℂ) (m : ℤ) (K : Subgroup ℝˣ)
    (hχ : DifferentiableAt ℝ (fun t => χ (expUnit t)) 0)
    (hK : ∀ k ∈ K, k = 1 ∨ k = -1) :
    (deriv (fun t => twist χ m (expUnit t)) 0 = 0 ∧
      ∀ k : K, twist χ m k = 1) ↔
    ∀ x : ℝˣ, 0 < (x : ℝ) ∨ (-1 : ℝˣ) ∈ K → χ x = ((x : ℝ) : ℂ) ^ m := by
  constructor
  · rintro ⟨hd, hk⟩ x hx
    apply (twist_eq_one χ m x).mp
    have hp := trivial_on_positive _ (twist_diff χ m hχ) hd
    rcases lt_or_gt_of_ne x.ne_zero with hn | hpos
    · have hm := hk ⟨-1, hx.resolve_left (not_lt.mpr hn.le)⟩
      have hneg : 0 < ((-x : ℝˣ) : ℝ) := neg_pos.mpr hn
      change twist χ m (-1) = 1 at hm
      calc
        twist χ m x = twist χ m ((-1) * (-x)) := by simp
        _ = 1 := by rw [map_mul, hm, hp (-x) hneg, one_mul]
    · exact hp x hpos
  · intro h
    constructor
    · have he : (fun t => twist χ m (expUnit t)) = fun _ : ℝ => (1 : ℂ) := by
        funext t
        exact (twist_eq_one χ m _).mpr (h _ (Or.inl (Real.exp_pos t)))
      rw [he]
      simp
    · rintro ⟨k, hk⟩
      change twist χ m k = 1
      rcases hK k hk with rfl | rfl
      · exact map_one _
      · exact (twist_eq_one χ m _).mpr (h _ (Or.inr hk))

open Classical in
private lemma dim_cochains (τ : ℝˣ →* ℂ) (K : Subgroup ℝˣ) :
    Module.finrank ℂ (cochains τ K) = if ∀ k : K, τ k = 1 then 1 else 0 := by
  by_cases h : ∀ k : K, τ k = 1
  · have ht : cochains τ K = ⊤ := by
      apply top_unique
      intro z _
      change ∀ k : K, τ k * z = z
      simp [h]
    rw [if_pos h, ht, finrank_top, Module.finrank_self]
  · rw [if_neg h]
    push Not at h
    obtain ⟨k, hk⟩ := h
    have hb : cochains τ K = ⊥ := by
      apply bot_unique
      intro z hz
      change ∀ j : K, τ j * z = z at hz
      change z = 0
      by_contra hn
      exact hk (mul_right_cancel₀ hn ((hz k).trans (one_mul z).symm))
    rw [hb, finrank_bot]

open Classical in
private lemma dim_kernel (τ : ℝˣ →* ℂ) (K : Subgroup ℝˣ) :
    Module.finrank ℂ (LinearMap.ker (differential τ K)) =
      if deriv (fun t => τ (expUnit t)) 0 = 0 ∧ ∀ k : K, τ k = 1 then 1 else 0 := by
  unfold differential
  by_cases h : deriv (fun t => τ (expUnit t)) 0 = 0
  · rw [h, zero_smul, LinearMap.ker_zero, finrank_top, dim_cochains]
    simp
  · rw [LinearMap.ker_smul _ _ h, LinearMap.ker_id, finrank_bot, if_neg (fun hc => h hc.1)]

end OMA.S_mo_147224

open OMA.S_mo_147224 in
theorem OMA.solution : type_of% @OMA.S_mo_147224.main := by
  classical
  intro χ hχ m K hK τ d b
  have h₀ : Module.finrank ℂ (LinearMap.ker d) = b := by
    unfold d τ b
    rw [dim_kernel]
    exact if_congr (criterion χ m K hχ hK) rfl rfl
  refine ⟨h₀, ?_⟩
  have h₁ := d.finrank_range_add_finrank_ker
  have h₂ := (LinearMap.range d).finrank_quotient_add_finrank
  omega
