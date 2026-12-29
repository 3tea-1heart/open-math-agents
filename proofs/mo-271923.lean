import OMAStatements.S_mo_271923

namespace OMA.Aux
open OMA.S_mo_271923

noncomputable def P (m a b : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => m*a
  | n+2 => (2*n+2+m)*a*P m a b (n+1) - (n+1)*(n+m)*b*P m a b n

lemma D (m a b : ℝ) : ∀ n : ℕ,
    HasDerivAt (fun s => P m (a+s) (b+2*a*s+s^2) n) (n*(n-1+m)*P m a b (n-1)) 0
  | 0 => by simp [P, hasDerivAt_const]
  | 1 => by simpa [P] using ((hasDerivAt_id' (0:ℝ)).const_add a).const_mul m
  | n+2 => by
    have ha := ((hasDerivAt_id' (0:ℝ)).const_add a).const_mul (2*n+2+m : ℝ)
    have hb := ((((hasDerivAt_id' (0:ℝ)).const_mul (2*a)).const_add b).add
      (hasDerivAt_pow 2 0)).const_mul ((n+1)*(n+m) : ℝ)
    simp only [P]
    refine ((ha.mul (D m a b (n+1))).sub (hb.mul (D m a b n))).congr_deriv ?_
    cases n <;> simp [P] <;> ring

lemma P_chain (m a b : ℝ) (hm : 0 < m) (hb : 0 < b) : ∀ n, P m a b n = 0 → P m a b (n+1) ≠ 0
  | 0, h, _ => by simp [P] at h
  | n+1, h, h2 => by
    have : (n:ℝ)+m ≠ 0 := by positivity
    simp [P, h, this, hb.ne', n.cast_add_one_ne_zero] at h2
    exact P_chain m a b hm hb n h2 h

lemma iter (m a b : ℝ) (n : ℕ) :
    iteratedDeriv n (fun t : ℝ => (1-2*a*t+t^2*b)^(-m/2)) 0 = P m a b n := by
  set h := fun t : ℝ => (1-2*a*t+t^2*b)^(-m/2)
  have d : ∀ k t, 1-2*a*t+t^2*b ≠ 0 →
      HasDerivAt (iteratedDeriv k h) (iteratedDeriv (k+1) h t) t := fun k t ht => by
    have : AnalyticAt ℝ h t := ((show ContDiffAt ℝ ⊤ (fun t : ℝ => 1-2*a*t+t^2*b) t by
      fun_prop).rpow_const_of_ne ht).analyticAt
    rw [iteratedDeriv_succ, iteratedDeriv_eq_iterate]
    exact (this.iterated_deriv k).differentiableAt.hasDerivAt
  have hV : ∀ᶠ t : ℝ in nhds 0, 1-2*a*t+t^2*b ≠ 0 :=
    (show Continuous fun t : ℝ => 1-2*a*t+t^2*b by fun_prop).continuousAt.eventually_ne (by simp)
  have R : ∀ k : ℕ, ∀ᶠ t in nhds 0, (1-2*a*t+t^2*b) * iteratedDeriv (k+1) h t
      = (2*k+m)*(a-b*t)*iteratedDeriv k h t - k*(k-1+m)*b*iteratedDeriv (k-1) h t := fun k => by
    have hq : ∀ t : ℝ, HasDerivAt (fun t => 1-2*a*t+t^2*b) (-2*(a-b*t)) t := fun t =>
      ((((hasDerivAt_id' t).const_mul (2*a)).const_sub 1).add
        ((hasDerivAt_pow 2 t).mul_const b)).congr_deriv (by simp; ring)
    induction k with
    | zero =>
      filter_upwards [hV] with t ht
      have H : HasDerivAt h _ t := (hq t).rpow_const (p := -m/2) (Or.inl ht)
      simp [H.deriv, Real.rpow_sub_one ht, h]
      field_simp
    | succ k ih =>
      filter_upwards [hV, ih.eventually_nhds] with t ht e
      have := ((hq t).mul (d (k+1) t ht)).unique
        ((((((hasDerivAt_id' t).const_mul b).const_sub a).const_mul (2*k+m : ℝ)).mul
          (d k t ht) |>.sub ((d (k-1) t ht).const_mul (k*(k-1+m)*b : ℝ))).congr_of_eventuallyEq e)
      cases k <;> simp at this ⊢ <;> linear_combination this
  induction n using Nat.twoStepInduction with
  | zero => simp [P, h]
  | one => simpa [P, h] using (R 0).self_of_nhds
  | more k h0 h1 =>
    have E := (R (k+1)).self_of_nhds
    simp [h0, h1] at E
    rw [P, E]; ring

lemma Z_eq (d n : ℕ) (e x : EuclideanSpace ℝ (Fin d)) (he : ‖e‖ = 1) :
    Z d n e x = (n.factorial : ℝ)⁻¹ * P (d-2 : ℕ) (inner ℝ x e) (‖x‖^2) n := by
  have fs : fundSol d e = fun y => (‖y-e‖^2) ^ (-((d-2 : ℕ) : ℝ)/2) := by
    funext y
    rw [fundSol, one_div, ← Real.rpow_natCast, ← Real.rpow_neg (norm_nonneg _),
      ← Real.rpow_natCast_mul (norm_nonneg _)]
    congr 1; push_cast; ring
  set g := (1 : ℝ →L[ℝ] ℝ).smulRight x
  have hs : IsOpen ({e}ᶜ : Set (EuclideanSpace ℝ (Fin d))) := isOpen_compl_singleton
  have h0 : g 0 ∈ ({e}ᶜ : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [map_zero]; rintro rfl; simp at he
  have hf : ContDiffOn ℝ n (fundSol d e) {e}ᶜ := fs ▸
    ((contDiff_id.sub contDiff_const).norm_sq ℝ).contDiffOn.rpow_const_of_ne
      fun y hy => by simpa [sub_eq_zero] using hy
  have := g.iteratedFDerivWithin_comp_right hf hs.uniqueDiffOn
    (hs.preimage g.continuous).uniqueDiffOn h0 le_rfl
  rw [iteratedFDerivWithin_of_isOpen n (hs.preimage g.continuous) h0,
    iteratedFDerivWithin_of_isOpen n hs h0, map_zero] at this
  have H : iteratedDeriv n (fundSol d e ∘ g) 0 = iteratedFDeriv ℝ n (fundSol d e) 0 fun _ => x := by
    rw [iteratedDeriv_eq_iteratedFDeriv, this]; simp [g]
  rw [Z, ← H, ← iter]
  congr 2
  funext t
  simp [g, fs]
  congr 1
  rw [norm_sub_sq_real, norm_smul, real_inner_smul_left, he]
  simp [mul_pow]; ring

end OMA.Aux

open OMA.Aux OMA.S_mo_271923 in
theorem OMA.solution : type_of% @OMA.S_mo_271923.main := by
  intro d hd n hn e he x hx hfd
  obtain ⟨k, rfl⟩ : ∃ k, n = k+1 := ⟨n-1, by omega⟩
  have hm : (0:ℝ) < (d-2 : ℕ) := by exact_mod_cast (show 0 < d-2 by omega)
  have key : ∀ v, HasDerivAt (fun s : ℝ => Z d (k+1) e (x + s • v)) 0 0 := fun v => by
    have H := (show DifferentiableAt ℝ (Z d (k+1) e) (x + (0:ℝ) • v) by
      exact ((ContinuousMultilinearMap.hasFDerivAt _ _).differentiableAt.comp _
        (differentiableAt_pi.2 fun _ => differentiableAt_id)).const_mul _).hasFDerivAt.comp_hasDerivAt 0
        (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x)
    simpa [hfd, Function.comp_def] using H
  have radial := key x
  have : (fun s : ℝ => Z d (k+1) e (x + s • x)) = fun s => (1+s)^(k+1) * Z d (k+1) e x := by
    funext s
    rw [show x + s • x = (1+s) • x by module]
    simp [Z, ContinuousMultilinearMap.map_smul_univ, mul_left_comm]
  rw [this] at radial
  have hZ := radial.unique ((((hasDerivAt_id' (0:ℝ)).const_add 1).pow (k+1)).mul_const _)
  simp [Z_eq d (k+1) e x he, Nat.factorial_ne_zero, k.cast_add_one_ne_zero] at hZ
  have dir := key e
  have : (fun s : ℝ => Z d (k+1) e (x + s • e)) = fun s => ((k+1).factorial : ℝ)⁻¹ *
      P (d-2 : ℕ) (inner ℝ x e + s) (‖x‖^2 + 2*inner ℝ x e*s + s^2) (k+1) := by
    funext s
    rw [Z_eq d (k+1) e _ he, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      norm_add_sq_real, real_inner_smul_right, norm_smul, he, mul_pow, Real.norm_eq_abs, sq_abs]
    ring_nf
  rw [this] at dir
  have hP := dir.unique ((D _ _ _ (k+1)).const_mul _)
  have : (k:ℝ)+(d-2 : ℕ) ≠ 0 := by positivity
  simp [Nat.factorial_ne_zero, k.cast_add_one_ne_zero, this] at hP
  exact P_chain _ _ _ hm (by have := norm_pos_iff.mpr hx; positivity) k hP hZ
