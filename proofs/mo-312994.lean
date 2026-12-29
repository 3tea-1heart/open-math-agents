import OMAStatements.S_mo_312994

open MeasureTheory OMA.S_mo_312994

-- 将特征线的切向量分解为时间和伸长量两个方向。
private theorem alongCurve {σ : ℝ × ℝ → ℝ} (hσ : Differentiable ℝ σ)
    {γ : ℝ → ℝ} {v t : ℝ} (hγ : HasDerivAt γ v t) :
    HasDerivAt (fun s => σ (s, γ s))
      (deriv (fun s => σ (s, γ t)) t + v * deriv (fun x => σ (t, x)) (γ t)) t := by
  let L := fderiv ℝ σ (t, γ t)
  have hL : HasFDerivAt σ L (t, γ t) := (hσ _).hasFDerivAt
  have ht : HasDerivAt (fun s => σ (s, γ t)) (L (1, 0)) t :=
    hL.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t (γ t)))
  have hq : HasDerivAt (fun x => σ (t, x)) (L (0, 1)) (γ t) :=
    hL.comp_hasDerivAt (γ t) ((hasDerivAt_const (γ t) t).prodMk (hasDerivAt_id' (γ t)))
  have hc : HasDerivAt (fun s => σ (s, γ s)) (L (1, v)) t :=
    hL.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk hγ)
  have hv : ((1, v) : ℝ × ℝ) = (1, 0) + v • ((0, 1) : ℝ × ℝ) := by
    ext <;> simp
  rw [hv, map_add, map_smul, smul_eq_mul] at hc
  rw [ht.deriv, hq.deriv]
  exact hc

private theorem solution_iff_translation {ℓ f : ℝ → ℝ}
    (hℓ : Differentiable ℝ ℓ) (hf : Differentiable ℝ f) (σ : ℝ × ℝ → ℝ) :
    IsSolution ℓ f σ ↔ σ = fun z => f (z.2 - (ℓ z.1 - ℓ 0)) := by
  constructor
  · rintro ⟨hσ, hinit, hpde⟩
    -- 每条特征线上的 q - ℓ(t) 为常数，密度也为常数。
    have hchar (a s : ℝ) : HasDerivAt (fun u => σ (u, a + ℓ u)) 0 s := by
      have hc := alongCurve hσ ((hℓ s).hasDerivAt.const_add a)
      rw [hpde s (a + ℓ s)] at hc
      exact hc
    funext z
    rcases z with ⟨t, q⟩
    have heq := is_const_of_deriv_eq_zero
      (fun s => (hchar (q - ℓ t) s).differentiableAt)
      (fun s => (hchar (q - ℓ t) s).deriv) t 0
    rw [sub_add_cancel, hinit, show q - ℓ t + ℓ 0 = q - (ℓ t - ℓ 0) by ring] at heq
    exact heq
  · rintro rfl
    refine ⟨by fun_prop, fun q => by simp, ?_⟩
    intro t q
    have hd := (hf (q - (ℓ t - ℓ 0))).hasDerivAt
    have ht : HasDerivAt (fun s => f (q - (ℓ s - ℓ 0)))
        (deriv f (q - (ℓ t - ℓ 0)) * (-deriv ℓ t)) t :=
      hd.comp t (((hℓ t).hasDerivAt.sub_const (ℓ 0)).const_sub q)
    have hq : HasDerivAt (fun x => f (x - (ℓ t - ℓ 0)))
        (deriv f (q - (ℓ t - ℓ 0)) * 1) q :=
      hd.comp q ((hasDerivAt_id' q).sub_const (ℓ t - ℓ 0))
    rw [ht.deriv, hq.deriv]
    ring

-- 将平移后的一阶矩被积函数写成两个可积函数之和再换元。
private theorem translatedMoment {f : ℝ → ℝ} (h₀ : Integrable f)
    (h₁ : Integrable (fun q : ℝ => q * f q)) (d : ℝ) :
    Integrable (fun q : ℝ => q * f (q - d)) ∧
    (∫ q : ℝ, q * f (q - d)) = (∫ q : ℝ, q * f q) + d * (∫ q : ℝ, f q) := by
  let g := fun x : ℝ => x * f x + d * f x
  have hg : Integrable g := h₁.add (h₀.const_mul d)
  have heq : (fun q : ℝ => q * f (q - d)) = fun q => g (q - d) := by
    funext q
    dsimp [g]
    ring
  rw [heq]
  refine ⟨hg.comp_sub_right d, ?_⟩
  rw [integral_sub_right_eq_self g d]
  unfold g
  rw [integral_add h₁ (h₀.const_mul d), integral_const_mul]

theorem OMA.solution : type_of% @OMA.S_mo_312994.main := by
  intro ℓ f hℓ hf
  dsimp only
  refine ⟨solution_iff_translation hℓ hf, ?_, ?_⟩
  · intro h₀ t
    exact ⟨h₀.comp_sub_right (ℓ t - ℓ 0), integral_sub_right_eq_self f (ℓ t - ℓ 0)⟩
  · intro h₀ h₁ t
    have hm (s : ℝ) := translatedMoment h₀ h₁ (ℓ s - ℓ 0)
    refine ⟨(hm t).1, (hm t).2, ?_⟩
    simp_rw [fun s => (hm s).2]
    exact (((hℓ t).hasDerivAt.sub_const (ℓ 0)).mul_const
      (∫ q : ℝ, f q)).const_add (∫ q : ℝ, q * f q)
