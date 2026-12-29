import OMAStatements.S_arxiv_2606_01764_c2
open scoped RealInnerProductSpace
section partA
open Polynomial
namespace OMA.P_arxiv_2606_01764_c2

section spectral
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

noncomputable def fac (γ η : ℕ → ℝ) (t : ℕ) : ℝ[X] :=
  (1 - C (γ t * η t) * X) ^ 2 + C (η t ^ 2) * X

theorem fac_eval (γ η : ℕ → ℝ) (t : ℕ) (u : ℝ) :
    (fac γ η t).eval u = (1 - γ t * η t * u) ^ 2 + η t ^ 2 * u := by
  simp [fac]

theorem commute_aeval (M N : V →ₗ[ℝ] V) (h : Commute M N) (Q : ℝ[X]) : Commute M (aeval N Q) := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact Commute.add_right hp hq
  | monomial n a =>
    rw [aeval_monomial]
    exact Commute.mul_right (Algebra.commutes a M).symm (h.pow_right n)

theorem inner_step (M : V →ₗ[ℝ] V) (hM : ∀ x y, ⟪M x, y⟫ = -⟪x, M y⟫) (Q : ℝ[X]) (g h : ℝ) (w : V) :
    ⟪w - h • M (w - g • M w), aeval (-(M * M)) Q (w - h • M (w - g • M w))⟫ =
      ⟪w, aeval (-(M * M)) (((1 - C (g * h) * X) ^ 2 + C (h ^ 2) * X) * Q) w⟫ := by
  set N : V →ₗ[ℝ] V := -(M * M) with hN
  have hcomm : Commute M N := by
    rw [hN]; exact ((Commute.refl M).mul_right (Commute.refl M)).neg_right
  set q := aeval N Q with hq
  have hcq : Commute M q := by
    rw [hq]
    exact commute_aeval M N hcomm Q
  have hqM : ∀ v, q (M v) = M (q v) := fun v => by
    have := congrArg (fun f : V →ₗ[ℝ] V => f v) hcq.eq
    simpa using this.symm
  have e : aeval N (((1 - C (g * h) * X) ^ 2 + C (h ^ 2) * X) * Q) w =
      q w - (2 * g * h) • N (q w) + (g * h) ^ 2 • N (N (q w)) + h ^ 2 • N (q w) := by
    rw [map_mul, ← hq]
    simp only [map_add, map_pow, map_sub, map_one, map_mul, aeval_C, aeval_X, Module.End.mul_apply,
      LinearMap.add_apply, LinearMap.sub_apply, pow_two, Module.End.one_apply,
      Module.algebraMap_end_apply, map_smul, smul_sub]
    module
  rw [e]
  have hNv : ∀ v, N v = - M (M v) := fun v => by simp [hN]
  simp only [map_sub, map_smul, hqM, hNv, map_neg, inner_sub_left, inner_sub_right, inner_add_right,
    inner_neg_right, inner_smul_left, inner_smul_right, hM, RCLike.conj_to_real, smul_sub, smul_neg]
  ring

theorem inner_iter (M : V →ₗ[ℝ] V) (hM : ∀ x y, ⟪M x, y⟫ = -⟪x, M y⟫) (γ η : ℕ → ℝ) (w : ℕ → V)
    (hw : ∀ t, w (t + 1) = w t - η t • M (w t - γ t • M (w t))) (T : ℕ) : ∀ Q : ℝ[X],
    ⟪w T, aeval (-(M * M)) Q (w T)⟫ =
      ⟪w 0, aeval (-(M * M)) ((∏ t ∈ Finset.range T, fac γ η t) * Q) (w 0)⟫ := by
  induction T with
  | zero => intro Q; simp
  | succ T ih =>
    intro Q
    rw [hw, inner_step M hM, ih, Finset.prod_range_succ, fac, mul_assoc]

theorem quad_le [FiniteDimensional ℝ V] (N : V →ₗ[ℝ] V) (hN : N.IsSymmetric) (P : ℝ[X]) (B K : ℝ)
    (h0 : ∀ v, 0 ≤ ⟪N v, v⟫) (h1 : ∀ v, ⟪N v, v⟫ ≤ K * ‖v‖ ^ 2)
    (hP : ∀ u, 0 ≤ u → u ≤ K → P.eval u ≤ B) (w : V) : ⟪w, aeval N P w⟫ ≤ B * ‖w‖ ^ 2 := by
  set b := hN.eigenvectorBasis rfl with hb
  set lam := hN.eigenvalues rfl with hlam
  have hev : ∀ i, N (b i) = lam i • b i := fun i => by
    exact hN.apply_eigenvectorBasis rfl i
  have hei : ∀ i, Module.End.HasEigenvector N (lam i) (b i) := fun i => by
    simpa using hN.hasEigenvector_eigenvectorBasis rfl i
  have hap : ∀ i, aeval N P (b i) = (P.eval (lam i)) • b i := fun i =>
    Module.End.aeval_apply_of_hasEigenvector (hei i)
  have hli : ∀ i, 0 ≤ lam i ∧ lam i ≤ K := fun i => by
    have a := h0 (b i)
    have c := h1 (b i)
    have n1 : ‖b i‖ = 1 := b.orthonormal.1 i
    rw [hev, inner_smul_left, real_inner_self_eq_norm_sq, n1] at a c
    simp at a c
    exact ⟨a, c⟩
  have hw : w = ∑ i, ⟪b i, w⟫ • b i := (b.sum_repr w).symm.trans (by simp [b.repr_apply_apply])
  have h2 : aeval N P w = ∑ i, (⟪b i, w⟫ * P.eval (lam i)) • b i := by
    conv_lhs => rw [hw]
    simp [map_sum, hap, smul_smul]
  have h3 : ⟪w, aeval N P w⟫ = ∑ i, P.eval (lam i) * ⟪b i, w⟫ ^ 2 := by
    rw [h2, inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_right, real_inner_comm]; ring
  have h4 : ‖w‖ ^ 2 = ∑ i, ⟪b i, w⟫ ^ 2 := by
    have := b.sum_sq_norm_inner_right w
    simpa using this.symm
  rw [h3, h4, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hP _ (hli i).1 (hli i).2) (sq_nonneg _)

theorem norm_iter_le [FiniteDimensional ℝ V] (M : V →ₗ[ℝ] V) (hM : ∀ x y, ⟪M x, y⟫ = -⟪x, M y⟫)
    (L : ℝ) (hL : ∀ v, ‖M v‖ ≤ L * ‖v‖) (γ η : ℕ → ℝ) (w : ℕ → V)
    (hw : ∀ t, w (t + 1) = w t - η t • M (w t - γ t • M (w t))) (T : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (hP : ∀ u, 0 ≤ u → u ≤ L ^ 2 →
      u * ∏ t ∈ Finset.range T, ((1 - γ t * η t * u) ^ 2 + η t ^ 2 * u) ≤ B ^ 2) :
    ‖M (w T)‖ ≤ B * ‖w 0‖ := by
  have hNi : ∀ v, ⟪(-(M * M)) v, v⟫ = ‖M v‖ ^ 2 := fun v => by
    simp only [LinearMap.neg_apply, Module.End.mul_apply, inner_neg_left, hM (M v) v, neg_neg]
    exact real_inner_self_eq_norm_sq (M v)
  have hNs : (-(M * M)).IsSymmetric := fun x y => by
    simp [hM, inner_neg_left, inner_neg_right]
  have key := inner_iter M hM γ η w hw T X
  rw [aeval_X, real_inner_comm, hNi] at key
  have := quad_le (-(M * M)) hNs ((∏ t ∈ Finset.range T, fac γ η t) * X) (B ^ 2) (L ^ 2)
    (fun v => by rw [hNi]; positivity)
    (fun v => by
      rw [hNi, ← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hL v) 2)
    (fun u h0 h1 => by
      rw [eval_mul, eval_X, eval_prod, mul_comm]
      simpa only [fac_eval] using hP u h0 h1) (w 0)
  rw [← key, ← mul_pow] at this
  exact abs_le_of_sq_le_sq' this (by positivity) |>.2

theorem norm_iter_eq (M : V →ₗ[ℝ] V) (hM : ∀ x y, ⟪M x, y⟫ = -⟪x, M y⟫)
    (a : ℝ) (hL : ∀ v, M (M v) = -(a • v)) (γ η : ℕ → ℝ) (w : ℕ → V)
    (hw : ∀ t, w (t + 1) = w t - η t • M (w t - γ t • M (w t))) (T : ℕ) :
    ‖M (w T)‖ ^ 2 =
      a * (∏ t ∈ Finset.range T, ((1 - γ t * η t * a) ^ 2 + η t ^ 2 * a)) * ‖w 0‖ ^ 2 := by
  have h1 : ∀ v, ‖M v‖ ^ 2 = a * ‖v‖ ^ 2 := fun v => by
    rw [← real_inner_self_eq_norm_sq, hM, hL, inner_neg_right, neg_neg, inner_smul_right,
      real_inner_self_eq_norm_sq]
  have h2 : ∀ t, ‖w (t + 1)‖ ^ 2 = ((1 - γ t * η t * a) ^ 2 + η t ^ 2 * a) * ‖w t‖ ^ 2 := fun t => by
    have e : w (t + 1) = (1 - γ t * η t * a) • w t - η t • M (w t) := by
      rw [hw, map_sub, map_smul, hL]; module
    have o : ⟪w t, M (w t)⟫ = 0 := by
      have := hM (w t) (w t)
      rw [real_inner_comm] at this; linarith
    rw [e, @norm_sub_sq_real, norm_smul, norm_smul, mul_pow, mul_pow, h1, inner_smul_left,
      inner_smul_right, o]
    simp; ring
  rw [h1]
  induction T with
  | zero => simp
  | succ T ih => rw [h2, Finset.prod_range_succ]; linear_combination ((1 - γ T * η T * a) ^ 2 + η T ^ 2 * a) * ih
end spectral
end OMA.P_arxiv_2606_01764_c2
end partA
section partB
open Finset
namespace OMA.P_arxiv_2606_01764_c2

noncomputable def f (ρ x : ℝ) : ℝ := 1 - (2 - ρ) * x + x ^ 2

theorem f_pos {ρ : ℝ} (_h0 : 0 < ρ) (_h2 : ρ < 2) (x : ℝ) : 1 - (1 - ρ / 2) ^ 2 ≤ f ρ x := by
  unfold f; nlinarith [sq_nonneg (x - (1 - ρ / 2))]

theorem kap_pos {ρ : ℝ} (h0 : 0 < ρ) (h2 : ρ < 2) : 0 < 1 - (1 - ρ / 2) ^ 2 := by nlinarith

theorem log_one_add_le {x a : ℝ} (hx : 0 ≤ x) (ha : 0 < a) (ha1 : a ≤ 1) :
    Real.log (1 + x) ≤ x ^ a / a := by
  have h1 : (1 + x) ^ a ≤ 1 + x ^ a := by
    simpa using Real.rpow_add_le_add_rpow (a := 1) (b := x) zero_le_one hx ha.le ha1
  have h2 : a * Real.log (1 + x) ≤ x ^ a := by
    rw [← Real.log_rpow (by linarith)]
    calc Real.log ((1 + x) ^ a) ≤ Real.log (1 + x ^ a) :=
          Real.log_le_log (Real.rpow_pos_of_pos (by linarith) _) h1
      _ ≤ _ := by
          have := Real.log_le_sub_one_of_pos (x := 1 + x ^ a) (by positivity)
          linarith
  rw [le_div_iff₀ ha]; linarith

theorem abs_log_f_le {ρ a : ℝ} (h0 : 0 < ρ) (h2 : ρ < 2) (ha : 0 < a) (ha1 : a ≤ 1) :
    ∃ D : ℝ, 0 < D ∧ ∀ x, 0 ≤ x → |Real.log (f ρ x)| ≤ D * x ^ a := by
  have hk := kap_pos h0 h2
  set κ := 1 - (1 - ρ / 2) ^ 2 with hκ
  refine ⟨2 / a + 4 / κ, by positivity, fun x hx => ?_⟩
  have hf : κ ≤ f ρ x := f_pos h0 h2 x
  have hf0 : 0 < f ρ x := hk.trans_le hf
  have hxa : 0 ≤ x ^ a := Real.rpow_nonneg hx a
  have p1 : 0 ≤ 2 / a * x ^ a := by positivity
  have p2 : 0 ≤ 4 / κ * x ^ a := by positivity
  rw [abs_le]
  constructor
  · by_cases hx2 : 2 ≤ x
    · have : 1 ≤ f ρ x := by unfold f; nlinarith
      have := Real.log_nonneg this
      nlinarith
    · push Not at hx2
      have h3 := Real.one_sub_inv_le_log_of_pos hf0
      have h4 : (f ρ x)⁻¹ - 1 ≤ 2 * x / κ := by
        have : (f ρ x)⁻¹ - 1 = (1 - f ρ x) / f ρ x := by field_simp
        rw [this]
        have h5 : 1 - f ρ x ≤ 2 * x := by unfold f; nlinarith
        calc (1 - f ρ x) / f ρ x ≤ 2 * x / f ρ x := by gcongr
          _ ≤ _ := by gcongr
      have h6 : x ≤ 2 * x ^ a := by
        rcases hx.eq_or_lt with rfl | hx'
        · positivity
        have : x = x ^ a * x ^ (1 - a) := by rw [← Real.rpow_add hx']; simp
        have h7 : x ^ (1 - a) ≤ 2 := by
          calc x ^ (1 - a) ≤ 2 ^ (1 - a) := Real.rpow_le_rpow hx hx2.le (by linarith)
            _ ≤ 2 ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            _ = 2 := by simp
        nlinarith
      have h8 : 2 * x / κ ≤ 4 / κ * x ^ a := by
        rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (by linarith) hk.le
      nlinarith
  · have h3 : f ρ x ≤ (1 + x) ^ 2 := by unfold f; nlinarith
    have h4 := Real.log_le_log hf0 h3
    rw [Real.log_pow] at h4
    have h5 := log_one_add_le hx ha ha1
    have h6 : 2 / a * x ^ a = 2 * (x ^ a / a) := by ring
    push_cast at h4
    nlinarith

/-- the ruler sequence -/
theorem ruler_two (G : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range (2 * n), G (padicValNat 2 (i + 1)) =
      n * G 0 + ∑ i ∈ range n, G (padicValNat 2 (i + 1) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ _ n]
    have h1 : padicValNat 2 (2 * n + 1) = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
    have h2 : padicValNat 2 (2 * n + 1 + 1) = padicValNat 2 (n + 1) + 1 := by
      rw [show 2 * n + 1 + 1 = 2 * (n + 1) by ring, padicValNat.mul (by norm_num) (by omega)]
      simp [add_comm]
    rw [h1, h2]; push_cast; ring

theorem ruler_odd (G : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range (2 * n + 1), G (padicValNat 2 (i + 1)) =
      (n + 1) * G 0 + ∑ i ∈ range n, G (padicValNat 2 (i + 1) + 1) := by
  have h1 : padicValNat 2 (2 * n + 1) = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
  rw [sum_range_succ, ruler_two, h1]; ring

theorem ruler_le (K : ℕ) : ∀ (G : ℕ → ℝ) (Q : ℕ), Q < 2 ^ K →
    ∑ i ∈ range Q, G (padicValNat 2 (i + 1)) ≤
      Q * ∑ k ∈ range K, (1 / 2 : ℝ) ^ (k + 1) * G k +
        ∑ k ∈ range K, (1 - (1 / 2 : ℝ) ^ (k + 1)) * |G k| := by
  induction K with
  | zero => intro G Q hQ; have : Q = 0 := by simpa using hQ
            subst this; simp
  | succ K ih =>
    intro G Q hQ
    obtain ⟨n, hn⟩ := Nat.even_or_odd' Q
    have hnK : n < 2 ^ K := by rw [pow_succ] at hQ; omega
    have h := ih (fun k => G (k + 1)) n hnK
    rw [sum_range_succ' _ K, sum_range_succ' _ K]
    have e1 : ∑ k ∈ range K, (1 / 2 : ℝ) ^ (k + 1 + 1) * G (k + 1) =
        1 / 2 * ∑ k ∈ range K, (1 / 2 : ℝ) ^ (k + 1) * G (k + 1) := by
      rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
    have e2 : ∑ k ∈ range K, (1 - (1 / 2 : ℝ) ^ (k + 1 + 1)) * |G (k + 1)| =
        ∑ k ∈ range K, (1 - (1 / 2 : ℝ) ^ (k + 1)) * |G (k + 1)| +
        1 / 2 * ∑ k ∈ range K, (1 / 2 : ℝ) ^ (k + 1) * |G (k + 1)| := by
      rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun k _ => by ring
    have e3 : -(∑ k ∈ range K, (1 / 2 : ℝ) ^ (k + 1) * |G (k + 1)|) ≤
        ∑ k ∈ range K, (1 / 2 : ℝ) ^ (k + 1) * G (k + 1) := by
      rw [← sum_neg_distrib]
      refine sum_le_sum fun k _ => ?_
      have := neg_abs_le (G (k + 1))
      have p : (0:ℝ) ≤ (1 / 2) ^ (k + 1) := by positivity
      nlinarith
    have e4 : 0 ≤ ∑ k ∈ range K, (1 / 2 : ℝ) ^ (k + 1) * |G (k + 1)| :=
      sum_nonneg fun k _ => by positivity
    have e5 := le_abs_self (G 0)
    have e6 := abs_nonneg (G 0)
    rw [e1, e2]
    rcases hn with rfl | rfl
    · rw [ruler_two]; push_cast; nlinarith
    · rw [ruler_odd]; push_cast; nlinarith

open MeasureTheory Set
noncomputable def psi (ρ s u : ℝ) : ℝ := Real.log (f ρ u) * u ^ (-s - 1)

theorem f_pos' {ρ : ℝ} (h0 : 0 < ρ) (h2 : ρ < 2) (x : ℝ) : 0 < f ρ x :=
  (kap_pos h0 h2).trans_le (f_pos h0 h2 x)

theorem psi_cont {ρ : ℝ} (h0 : 0 < ρ) (h2 : ρ < 2) (s : ℝ) : ContinuousOn (psi ρ s) (Ioi 0) := by
  unfold psi
  refine ContinuousOn.mul ?_ ?_
  · refine ContinuousOn.log ?_ fun x _ => (f_pos' h0 h2 x).ne'
    unfold f; fun_prop
  · exact fun x hx => (Real.continuousAt_rpow_const x _ (Or.inl (ne_of_gt hx))).continuousWithinAt

theorem psi_int {ρ s : ℝ} (h0 : 0 < ρ) (h2 : ρ < 2) (hs : 0 < s) (hs1 : s < 1) :
    IntegrableOn (psi ρ s) (Ioi 0) := by
  have hm : ∀ S : Set ℝ, MeasurableSet S → S ⊆ Ioi 0 → AEStronglyMeasurable (psi ρ s) (volume.restrict S) :=
    fun S hS hsub => ((psi_cont h0 h2 s).mono hsub).aestronglyMeasurable hS
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
  refine IntegrableOn.union ?_ ?_
  · obtain ⟨D, hD, h⟩ := abs_log_f_le h0 h2 one_pos le_rfl
    have hi : IntegrableOn (fun x : ℝ => D * x ^ (-s)) (Ioc 0 1) := by
      have := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := -s) (by linarith)).const_mul D
      rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at this
    refine Integrable.mono' hi (hm _ measurableSet_Ioc Ioc_subset_Ioi_self) ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun x hx => ?_)
    have hx0 : 0 < x := hx.1
    rw [psi, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hx0 _)]
    have e : D * x ^ (-s) = D * x ^ (1:ℝ) * x ^ (-s - 1) := by
      rw [mul_assoc, ← Real.rpow_add hx0]; ring_nf
    rw [e]
    exact mul_le_mul_of_nonneg_right (h x hx0.le) (Real.rpow_pos_of_pos hx0 _).le
  · obtain ⟨D, hD, h⟩ := abs_log_f_le h0 h2 (a := s / 2) (by linarith) (by linarith)
    have hi : IntegrableOn (fun x : ℝ => D * x ^ (-s / 2 - 1)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).const_mul D
    refine Integrable.mono' hi (hm _ measurableSet_Ioi (Ioi_subset_Ioi zero_le_one)) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun x hx => ?_)
    have hx0 : 0 < x := zero_lt_one.trans hx
    rw [psi, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hx0 _)]
    have e : D * x ^ (-s / 2 - 1) = D * x ^ (s / 2) * x ^ (-s - 1) := by
      rw [mul_assoc, ← Real.rpow_add hx0]; ring_nf
    rw [e]
    exact mul_le_mul_of_nonneg_right (h x hx0.le) (Real.rpow_pos_of_pos hx0 _).le

theorem psi_ii {ρ s a b : ℝ} (h0 : 0 < ρ) (h2 : ρ < 2) (hs : 0 < s) (hs1 : s < 1) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (psi ρ s) volume a b := by
  rw [intervalIntegrable_iff]
  exact (psi_int h0 h2 hs hs1).mono_set fun x hx => (le_min ha hb).trans_lt hx.1

/-- the small-end cut -/
theorem small_end {ρ s : ℝ} (h0 : 0 < ρ) (h2 : ρ < 2) (hs : 0 < s) (hs1 : s < 1) {e : ℝ} (he : 0 < e) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ z, 0 ≤ z → z ≤ c → -e ≤ ∫ u in (0:ℝ)..z, psi ρ s u := by
  have hi : IntegrableOn (psi ρ s) (uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one, integrableOn_Icc_iff_integrableOn_Ioc]
    exact (psi_int h0 h2 hs hs1).mono_set Ioc_subset_Ioi_self
  have hc := intervalIntegral.continuousOn_primitive_interval hi 0 (by simp)
  rw [Metric.continuousWithinAt_iff] at hc
  obtain ⟨d, hd, h⟩ := hc e he
  refine ⟨min (d / 2) 1, by positivity, min_le_right _ _, fun z hz hzc => ?_⟩
  have := h (x := z) (by rw [Set.uIcc_of_le zero_le_one]; exact ⟨hz, hzc.trans (min_le_right _ _)⟩)
    (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hz]; linarith [hzc.trans (min_le_left (d/2) 1)])
  rw [intervalIntegral.integral_same, Real.dist_eq, sub_zero] at this
  exact (abs_lt.1 this).1.le

theorem partial_le {ρ s z X e : ℝ} (h0 : 0 < ρ) (h2 : ρ < 2) (hs : 0 < s) (hs1 : s < 1)
    (hz : 0 ≤ z) (hX : 2 ≤ X) (he : -e ≤ ∫ u in (0:ℝ)..z, psi ρ s u) :
    ∫ u in z..X, psi ρ s u ≤ (∫ u in Ioi 0, psi ρ s u) + e := by
  have hX0 : 0 ≤ X := by linarith
  have h1 := intervalIntegral.integral_interval_add_Ioi (psi_int h0 h2 hs hs1)
    ((psi_int h0 h2 hs hs1).mono_set (Ioi_subset_Ioi hX0))
  have h3 := intervalIntegral.integral_add_adjacent_intervals
    (psi_ii h0 h2 hs hs1 le_rfl hz) (psi_ii h0 h2 hs hs1 hz hX0)
  have h4 : 0 ≤ ∫ u in Ioi X, psi ρ s u := by
    refine setIntegral_nonneg measurableSet_Ioi fun x hx => ?_
    have hx' : X < x := hx
    refine mul_nonneg (Real.log_nonneg ?_) (Real.rpow_nonneg (by linarith) _)
    unfold f; nlinarith
  linarith

/-- one cell -/
theorem cell {ρ ρ' s z y y' : ℝ} (h0 : 0 < ρ) (h2 : ρ < 2) (h0' : 0 < ρ') (h2' : ρ' < 2)
    (hs : 0 < s) (hs1 : s < 1) (hz : 0 < z) (hy' : 0 < y') (hyy : y' ≤ y)
    (hr : (2 - ρ') * (y / y') ^ (1 / s) ≤ 2 - ρ) :
    (y - y') * Real.log (f ρ (z * y ^ (-1 / s))) ≤
      s * z ^ s * ∫ u in (z * y ^ (-1 / s))..(z * y' ^ (-1 / s)), psi ρ' s u := by
  have hy : 0 < y := hy'.trans_le hyy
  set t := z * y ^ (-1 / s) with ht
  set t' := z * y' ^ (-1 / s) with ht'
  have ht0 : 0 < t := by positivity
  have htt : t ≤ t' := by
    refine mul_le_mul_of_nonneg_left ?_ hz.le
    exact Real.rpow_le_rpow_of_nonpos hy' hyy (by rw [neg_div]; have := one_div_pos.2 hs; linarith)
  have hratio : t' = t * (y / y') ^ (1 / s) := by
    rw [ht, ht', Real.div_rpow hy.le hy'.le, neg_div, Real.rpow_neg hy.le, Real.rpow_neg hy'.le]
    have := (Real.rpow_pos_of_pos hy (1/s)).ne'
    field_simp
  have hpt : ∀ u ∈ Icc t t', Real.log (f ρ t) * u ^ (-s - 1) ≤ psi ρ' s u := by
    intro u hu
    have hu0 : 0 < u := ht0.trans_le hu.1
    refine mul_le_mul_of_nonneg_right (Real.log_le_log (f_pos' h0 h2 t) ?_) (Real.rpow_nonneg hu0.le _)
    have : (2 - ρ') * u ≤ (2 - ρ) * t := by
      calc (2 - ρ') * u ≤ (2 - ρ') * (t * (y / y') ^ (1 / s)) := by
            rw [← hratio]; exact mul_le_mul_of_nonneg_left hu.2 (by linarith)
        _ = ((2 - ρ') * (y / y') ^ (1 / s)) * t := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hr ht0.le
    unfold f; nlinarith [hu.1]
  have hint : IntervalIntegrable (fun u : ℝ => u ^ (-s - 1)) volume t t' := by
    apply intervalIntegral.intervalIntegrable_rpow
    right; rw [Set.uIcc_of_le htt]; exact fun h => absurd h.1 (by linarith)
  have hmono := intervalIntegral.integral_mono_on htt (hint.const_mul (Real.log (f ρ t)))
    (psi_ii h0' h2' hs hs1 ht0.le (ht0.le.trans htt)) hpt
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inr ⟨by linarith, by
    rw [Set.uIcc_of_le htt]; exact fun h => absurd h.1 (by linarith)⟩)] at hmono
  have hpow : ∀ w, 0 < w → z ^ s * (z * w ^ (-1 / s)) ^ (-s) = w := by
    intro w hw
    rw [Real.mul_rpow hz.le (by positivity), ← mul_assoc, ← Real.rpow_add hz, ← Real.rpow_mul hw.le]
    have : -1 / s * -s = 1 := by field_simp
    rw [this]; simp
  have e1 := hpow y hy
  have e2 := hpow y' hy'
  rw [← ht] at e1
  rw [← ht'] at e2
  have e3 : -s - 1 + 1 = -s := by ring
  rw [e3] at hmono
  calc (y - y') * Real.log (f ρ t)
      = s * z ^ s * (Real.log (f ρ t) * ((t' ^ (-s) - t ^ (-s)) / -s)) := by
        field_simp; linear_combination (Real.log (f ρ t)) * (e2 - e1)
    _ ≤ _ := mul_le_mul_of_nonneg_left hmono (by positivity)

noncomputable def nd (m k j : ℕ) : ℝ := (1 / 2 : ℝ) ^ k * (1 - j / (2 * m))

theorem nd_lb {m : ℕ} (hm : 0 < m) (k : ℕ) {j : ℕ} (hj : j ≤ m) : (1 / 2 : ℝ) ^ (k + 1) ≤ nd m k j := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hj' : (j:ℝ) ≤ m := by exact_mod_cast hj
  have : (j:ℝ) / (2 * m) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  rw [nd, pow_succ]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem nd_pos {m : ℕ} (hm : 0 < m) (k : ℕ) {j : ℕ} (hj : j ≤ m) : 0 < nd m k j :=
  lt_of_lt_of_le (by positivity) (nd_lb hm k hj)

theorem cells {ρ ρ' s z : ℝ} (h0 : 0 < ρ) (h2 : ρ < 2) (h0' : 0 < ρ') (h2' : ρ' < 2)
    (hs : 0 < s) (hs1 : s < 1) (hz : 0 < z) {m : ℕ} (hm : 0 < m)
    (hr : (2 - ρ') * (1 + 1 / (m:ℝ)) ^ (1 / s) ≤ 2 - ρ) (K : ℕ) :
    ∑ k ∈ range K, (1 / 2 : ℝ) ^ (k + 1) * ∑ j ∈ range m, Real.log (f ρ (z * nd m k j ^ (-1 / s))) ≤
      m * (s * z ^ s * ∫ u in z..(z * ((1 / 2 : ℝ) ^ K) ^ (-1 / s)), psi ρ' s u) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hz' : ∀ w : ℝ, 0 < w → 0 ≤ z * w ^ (-1 / s) := fun w hw => by positivity
  have row : ∀ k, (1 / 2 : ℝ) ^ (k + 1) * ∑ j ∈ range m, Real.log (f ρ (z * nd m k j ^ (-1 / s))) ≤
      m * (s * z ^ s * ∫ u in (z * ((1 / 2 : ℝ) ^ k) ^ (-1 / s))..(z * ((1 / 2 : ℝ) ^ (k+1)) ^ (-1 / s)), psi ρ' s u) := by
    intro k
    have hadj := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := psi ρ' s)
      (a := fun j => z * nd m k j ^ (-1 / s)) (n := m) (fun j hj =>
        psi_ii h0' h2' hs hs1 (hz' _ (nd_pos hm k hj.le)) (hz' _ (nd_pos hm k hj)))
    have a0 : nd m k 0 = (1 / 2 : ℝ) ^ k := by simp [nd]
    have am : nd m k m = (1 / 2 : ℝ) ^ (k + 1) := by rw [nd, pow_succ]; field_simp; try norm_num
    simp only [a0, am] at hadj
    rw [← hadj, mul_sum, mul_sum, mul_sum]
    refine sum_le_sum fun j hj => ?_
    have hj : j < m := mem_range.1 hj
    have hd : nd m k j - nd m k (j + 1) = (1 / 2 : ℝ) ^ (k + 1) / m := by
      simp only [nd]; push_cast; rw [pow_succ]; field_simp; ring
    have hle : nd m k (j + 1) ≤ nd m k j := by
      have : 0 ≤ (1 / 2 : ℝ) ^ (k + 1) / m := by positivity
      linarith
    have hp := nd_pos hm k (Nat.succ_le_of_lt hj)
    have hr' : nd m k j / nd m k (j + 1) ≤ 1 + 1 / (m:ℝ) := by
      rw [div_le_iff₀ hp]
      have := nd_lb hm k (Nat.succ_le_of_lt hj)
      have h5 : (1 / 2 : ℝ) ^ (k + 1) / m ≤ nd m k (j + 1) / m := by gcongr
      have : (1 + 1 / (m:ℝ)) * nd m k (j + 1) = nd m k (j+1) + nd m k (j + 1) / m := by ring
      linarith
    have hc := cell h0 h2 h0' h2' hs hs1 hz hp hle (le_trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (div_nonneg (nd_pos hm k hj.le).le hp.le) hr' (by positivity)) (by linarith)) hr)
    rw [hd] at hc
    have hc' := mul_le_mul_of_nonneg_left hc hm'.le
    calc _ = (m:ℝ) * ((1 / 2 : ℝ) ^ (k + 1) / m * Real.log (f ρ (z * nd m k j ^ (-1 / s)))) := by field_simp
      _ ≤ _ := hc'
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ]
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (psi_ii (a := z) (b := z * ((1 / 2 : ℝ) ^ K) ^ (-1 / s)) h0' h2' hs hs1 hz.le (hz' _ (by positivity)))
      (psi_ii (b := z * ((1 / 2 : ℝ) ^ (K+1)) ^ (-1 / s)) h0' h2' hs hs1 (hz' _ (by positivity)) (hz' _ (by positivity)))
    rw [← hadd, mul_add, mul_add]
    exact add_le_add ih (row K)

noncomputable def xi (s : ℝ) (m t : ℕ) : ℝ := nd m (padicValNat 2 (t / m + 1)) (t % m) ^ (-1 / s)

theorem xi_pos (s : ℝ) {m : ℕ} (hm : 0 < m) (t : ℕ) : 0 < xi s m t :=
  Real.rpow_pos_of_pos (nd_pos hm _ (Nat.mod_lt _ hm).le) _

theorem sum_blocks (F : ℕ → ℝ) (m Q : ℕ) :
    ∑ t ∈ range (m * Q), F t = ∑ q ∈ range Q, ∑ j ∈ range m, F (m * q + j) := by
  induction Q with
  | zero => simp
  | succ Q ih => rw [mul_add, mul_one, sum_range_add, ih, sum_range_succ]

theorem geo_sqrt (q : ℝ) (K : ℕ) :
    ∑ k ∈ range K, √(q * 2 ^ (k + 1)) ≤ 4 * √(q * 2 ^ K) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ]
    have e : √(q * 2 ^ (K + 1)) = √2 * √(q * 2 ^ K) := by
      rw [← Real.sqrt_mul (by norm_num)]; congr 1; ring
    rw [e]
    have h1 : (1.4:ℝ) ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
    have := Real.sqrt_nonneg (q * 2 ^ K)
    nlinarith

theorem term_le {ρ s D z : ℝ} (hs : 0 < s) (hD : 0 < D)
    (h : ∀ x, 0 ≤ x → |Real.log (f ρ x)| ≤ D * x ^ (s / 2)) (hz : 0 < z) {m : ℕ} (hm : 0 < m)
    (k : ℕ) {j : ℕ} (hj : j ≤ m) :
    |Real.log (f ρ (z * nd m k j ^ (-1 / s)))| ≤ D * √(z ^ s * 2 ^ (k + 1)) := by
  have hp := nd_pos hm k hj
  refine (h _ (by positivity)).trans (mul_le_mul_of_nonneg_left ?_ hD.le)
  have e : (z * nd m k j ^ (-1 / s)) ^ (s / 2) = √(z ^ s * (nd m k j)⁻¹) := by
    rw [Real.sqrt_eq_rpow, Real.mul_rpow hz.le (by positivity), Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hz.le, ← Real.rpow_mul hp.le, ← Real.rpow_neg_one, ← Real.rpow_mul hp.le]
    congr 2 <;> field_simp
  rw [e]
  refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [inv_le_comm₀ hp (by positivity)]
  calc _ = (1 / 2 : ℝ) ^ (k + 1) := by rw [one_div, inv_pow]
    _ ≤ _ := nd_lb hm k hj

set_option maxHeartbeats 2000000 in
theorem sum_le {ρ ρ' s : ℝ} (h0 : 0 < ρ) (hρ : ρ < ρ') (h2' : ρ' < 2)
    (hs : 0 < s) (hs1 : s < 1) (hI : ∫ u in Ioi 0, psi ρ' s u < 0) :
    ∃ m : ℕ, 0 < m ∧ ∃ c a C : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 < a ∧ ∀ z, 0 < z → z ≤ c → ∀ T : ℕ,
      ∑ t ∈ range T, Real.log (f ρ (z * xi s m t)) ≤ -(a * (z ^ s * T)) + C := by
  have h2 : ρ < 2 := hρ.trans h2'
  have h0' : 0 < ρ' := h0.trans hρ
  -- the mesh
  obtain ⟨m, hm, hmesh⟩ : ∃ m : ℕ, 0 < m ∧ (2 - ρ') * (1 + 1 / (m:ℝ)) ^ (1 / s) ≤ 2 - ρ := by
    set κ := (2 - ρ) / (2 - ρ') with hκ
    have hκ1 : 1 < κ := by rw [hκ, one_lt_div (by linarith)]; linarith
    have h3 : 1 < κ ^ s := Real.one_lt_rpow hκ1 hs
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 h3)
    refine ⟨n + 1, n.succ_pos, ?_⟩
    have h4 : (1 + 1 / ((n + 1 : ℕ):ℝ)) ^ (1 / s) ≤ κ := by
      calc _ ≤ (κ ^ s) ^ (1 / s) := Real.rpow_le_rpow (by positivity) (by push_cast; linarith) (by positivity)
        _ = κ := by rw [← Real.rpow_mul (by linarith)]; field_simp; simp
    calc _ ≤ (2 - ρ') * κ := mul_le_mul_of_nonneg_left h4 (by linarith)
      _ = _ := by rw [hκ]; field_simp [(by linarith : (2 - ρ') ≠ 0)]
  obtain ⟨D, hD, hDb⟩ := abs_log_f_le h0 h2 (a := s / 2) (by linarith) (by linarith)
  set e := -(∫ u in Ioi 0, psi ρ' s u) / 2 with he
  have he0 : 0 < e := by rw [he]; linarith
  obtain ⟨c, hc0, hc1, hc⟩ := small_end h0' h2' hs hs1 he0
  have hmr : (0:ℝ) < m := by exact_mod_cast hm
  have ha0 : 0 < s * e := by positivity
  refine ⟨m, hm, c, s * e / 2, m * (s * e / 2 + 2 * (s * e) + 25 * D ^ 2 / (s * e)), hc0, hc1, by positivity, ?_⟩
  intro z hz hzc T
  set q := z ^ s with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q ≤ 1 := Real.rpow_le_one hz.le (hzc.trans hc1) hs.le
  set Q := T / m with hQ
  have hTQ : m * Q + T % m = T := Nat.div_add_mod T m
  have hrm : T % m < m := Nat.mod_lt _ hm
  set M := q * Q with hM
  have hM0 : 0 ≤ M := by positivity
  set y := √(2 * M + 8) with hy
  have hy2 : y ^ 2 = 2 * M + 8 := Real.sq_sqrt (by positivity)
  have hy0 : 0 ≤ y := Real.sqrt_nonneg _
  -- the number of levels
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near (x := (Q:ℝ) + 4 / q) (y := 2)
    (by have : 4 ≤ 4 / q := by rw [le_div_iff₀ hq0]; linarith
        have : (0:ℝ) ≤ Q := by positivity
        linarith) (by norm_num)
  set K := n + 1 with hK
  have hQK : Q < 2 ^ K := by
    have : (Q:ℝ) < 2 ^ K := lt_of_le_of_lt (by have : 0 ≤ 4 / q := by positivity
                                               linarith) hn2
    exact_mod_cast this
  have hqK1 : 4 ≤ q * 2 ^ K := by
    have := mul_lt_mul_of_pos_left hn2 hq0
    rw [mul_add, mul_div_cancel₀ _ hq0.ne'] at this
    linarith
  have hqK2 : q * 2 ^ K ≤ 2 * M + 8 := by
    have := mul_le_mul_of_nonneg_left hn1 hq0.le
    rw [mul_add, mul_div_cancel₀ _ hq0.ne'] at this
    rw [hK, pow_succ]; linarith
  have hX : 2 ≤ z * ((1 / 2 : ℝ) ^ K) ^ (-1 / s) := by
    have e1 : z * ((1 / 2 : ℝ) ^ K) ^ (-1 / s) = (q * 2 ^ K) ^ (1 / s) := by
      rw [Real.mul_rpow hq0.le (by positivity), hq, ← Real.rpow_mul hz.le, mul_one_div_cancel hs.ne',
        Real.rpow_one, neg_div, Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), one_div,
        inv_pow, inv_inv]
    rw [e1]
    calc (2:ℝ) ≤ 4 := by norm_num
      _ = 4 ^ (1:ℝ) := by simp
      _ ≤ 4 ^ (1 / s) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rw [le_div_iff₀ hs]; linarith)
      _ ≤ _ := Real.rpow_le_rpow (by norm_num) hqK1 (by positivity)
  have hint := partial_le h0' h2' hs hs1 hz.le hX (hc z hz.le hzc)
  have hint' : ∫ u in z..(z * ((1 / 2 : ℝ) ^ K) ^ (-1 / s)), psi ρ' s u ≤ -e := by
    refine hint.trans (le_of_eq ?_); rw [he]; ring
  set G : ℕ → ℝ := fun k => ∑ j ∈ range m, Real.log (f ρ (z * nd m k j ^ (-1 / s))) with hG
  have hmain : ∑ k ∈ range K, (1 / 2 : ℝ) ^ (k + 1) * G k ≤ -(m * (s * e) * q) := by
    refine (cells h0 h2 h0' h2' hs hs1 hz hm hmesh K).trans ?_
    have := mul_le_mul_of_nonneg_left hint' (by positivity : 0 ≤ m * (s * q))
    calc _ = m * (s * q) * ∫ u in z..(z * ((1 / 2 : ℝ) ^ K) ^ (-1 / s)), psi ρ' s u := by ring
      _ ≤ _ := this
      _ = _ := by ring
  have hGa : ∀ k, |G k| ≤ m * D * √(q * 2 ^ (k + 1)) := by
    intro k
    calc |G k| ≤ ∑ j ∈ range m, |Real.log (f ρ (z * nd m k j ^ (-1 / s)))| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ range m, D * √(q * 2 ^ (k + 1)) :=
          sum_le_sum fun j hj => term_le hs hD hDb hz hm k (mem_range.1 hj).le
      _ = _ := by simp; ring
  have herr : ∑ k ∈ range K, (1 - (1 / 2 : ℝ) ^ (k + 1)) * |G k| ≤ m * D * (4 * y) := by
    calc _ ≤ ∑ k ∈ range K, m * D * √(q * 2 ^ (k + 1)) := by
          refine sum_le_sum fun k _ => ?_
          have p : (0:ℝ) ≤ (1 / 2) ^ (k + 1) := by positivity
          exact (mul_le_of_le_one_left (abs_nonneg (G k)) (by linarith only [p])).trans (hGa k)
      _ = m * D * ∑ k ∈ range K, √(q * 2 ^ (k + 1)) := by rw [mul_sum]
      _ ≤ m * D * (4 * √(q * 2 ^ K)) := mul_le_mul_of_nonneg_left (geo_sqrt q K) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hqK2) (by norm_num)) (by positivity)
  have hfull : ∑ t ∈ range (m * Q), Real.log (f ρ (z * xi s m t)) ≤ -(m * (s * e) * M) + m * D * (4 * y) := by
    rw [sum_blocks]
    have : ∀ i ∈ range Q, ∑ j ∈ range m, Real.log (f ρ (z * xi s m (m * i + j))) = G (padicValNat 2 (i + 1)) := by
      intro i _
      refine sum_congr rfl fun j hj => ?_
      have hj := mem_range.1 hj
      rw [xi, Nat.mul_add_div hm, Nat.div_eq_of_lt hj, Nat.mul_add_mod, Nat.mod_eq_of_lt hj, add_zero]
    rw [sum_congr rfl this]
    refine (ruler_le K G Q hQK).trans ?_
    have := mul_le_mul_of_nonneg_left hmain (Nat.cast_nonneg (α := ℝ) Q)
    have e2 : (Q:ℝ) * -(m * (s * e) * q) = -(m * (s * e) * M) := by rw [hM]; ring
    linarith
  have hpart : ∑ j ∈ range (T % m), Real.log (f ρ (z * xi s m (m * Q + j))) ≤ m * (D * y) := by
    calc _ ≤ ∑ j ∈ range (T % m), D * y := by
          refine sum_le_sum fun j hj => ?_
          have hj := (mem_range.1 hj).trans hrm
          rw [xi, Nat.mul_add_div hm, Nat.div_eq_of_lt hj, Nat.mul_add_mod, Nat.mod_eq_of_lt hj, add_zero]
          refine (le_abs_self _).trans ((term_le hs hD hDb hz hm _ hj.le).trans ?_)
          refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hD.le
          have h7 : 2 ^ padicValNat 2 (Q + 1) ≤ Q + 1 := Nat.le_of_dvd (Nat.succ_pos _) pow_padicValNat_dvd
          have h8 : (2:ℝ) ^ padicValNat 2 (Q + 1) ≤ Q + 1 := by exact_mod_cast h7
          have h9 := mul_le_mul_of_nonneg_left h8 hq0.le
          rw [pow_succ]; linarith
      _ = (T % m : ℕ) * (D * y) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hrm.le) (by positivity)
  have hT : (T:ℝ) ≤ m * (Q + 1) := by
    have : T ≤ m * (Q + 1) := by rw [mul_add, mul_one]; omega
    exact_mod_cast this
  have hqT : q * T ≤ m * M + m := by
    have := mul_le_mul_of_nonneg_left hT hq0.le
    have h9 : q * m ≤ m := mul_le_of_le_one_left hmr.le hq1
    calc q * T ≤ q * (m * (Q + 1)) := this
      _ = m * M + q * m := by rw [hM]; ring
      _ ≤ _ := by linarith
  have hyb : 5 * D * y ≤ s * e / 4 * y ^ 2 + 25 * D ^ 2 / (s * e) := by
    have := sq_nonneg (s * e / 2 * y - 5 * D)
    have h10 : s * e / 4 * y ^ 2 + 25 * D ^ 2 / (s * e) - 5 * D * y = (s * e / 2 * y - 5 * D) ^ 2 / (s * e) := by
      field_simp; ring
    have : 0 ≤ (s * e / 2 * y - 5 * D) ^ 2 / (s * e) := by positivity
    linarith
  rw [hy2] at hyb
  have h11 := mul_le_mul_of_nonneg_left hyb hmr.le
  have h12 := mul_le_mul_of_nonneg_left hqT (by positivity : 0 ≤ s * e / 2)
  conv_lhs => rw [← hTQ, sum_range_add]
  linarith

theorem core {ρ ρ' s : ℝ} (h0 : 0 < ρ) (hρ : ρ < ρ') (h2' : ρ' < 2)
    (hs : 1 / 2 ≤ s) (hs1 : s < 1) (hI : ∫ u in Ioi 0, psi ρ' s u < 0) :
    ∃ x : ℕ → ℝ, (∀ t, 0 < x t) ∧ ∃ C : ℝ, 0 < C ∧ ∀ v, 0 ≤ v → v ≤ 1 → ∀ T : ℕ, 1 ≤ T →
      v * ∏ t ∈ range T, f ρ (v * x t) ≤ C * (T:ℝ) ^ (-1 / s) := by
  have hs0 : 0 < s := by linarith
  obtain ⟨m, hm, c, a, C, hc, hc1, ha, h⟩ := sum_le h0 hρ h2' hs0 hs1 hI
  refine ⟨fun t => c * xi s m t, fun t => mul_pos hc (xi_pos s hm t),
    (2 + 4 / a ^ 2) * Real.exp C / c, by positivity, ?_⟩
  intro v hv hv1 T hT
  have hT0 : (0:ℝ) < T := by exact_mod_cast hT
  rcases hv.eq_or_lt with rfl | hv
  · simp; positivity
  have hz : 0 < c * v := by positivity
  have h1 := h (c * v) hz (mul_le_of_le_one_right hc.le hv1) T
  have h2 : ∏ t ∈ range T, f ρ (v * (c * xi s m t)) =
      Real.exp (∑ t ∈ range T, Real.log (f ρ (c * v * xi s m t))) := by
    rw [Real.exp_sum]
    refine prod_congr rfl fun t _ => ?_
    rw [Real.exp_log (f_pos' h0 (hρ.trans h2') _)]; congr 1; ring
  rw [h2]
  set p := (c * v) ^ s * T with hp
  have hp0 : 0 < p := by positivity
  have hpp : p ^ (1 / s) = c * v * (T:ℝ) ^ (1 / s) := by
    rw [hp, Real.mul_rpow (by positivity) hT0.le, ← Real.rpow_mul hz.le, mul_one_div_cancel hs0.ne', Real.rpow_one]
  have h3 : p ^ (1 / s) ≤ (2 + 4 / a ^ 2) * Real.exp (a * p) := by
    have e1 : p ^ (1 / s) ≤ (1 + p) ^ (2:ℝ) :=
      (Real.rpow_le_rpow hp0.le (by linarith) (by positivity)).trans
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (by rw [div_le_iff₀ hs0]; linarith))
    have e2 := Real.quadratic_le_exp_of_nonneg (x := a * p) (by positivity)
    have e3 : (1 + p) ^ (2:ℝ) = (1 + p) ^ 2 := by norm_cast
    rw [e3] at e1
    have e4 : (2 + 4 / a ^ 2) * (1 + a * p + (a * p) ^ 2 / 2) = 2 + 2 * a * p + a ^ 2 * p ^ 2 + 4 / a ^ 2 + 4 / a * p + 2 * p ^ 2 := by
      field_simp; ring
    have e5 := mul_le_mul_of_nonneg_left e2 (by positivity : 0 ≤ 2 + 4 / a ^ 2)
    have e6 : 0 ≤ 2 * a * p + a ^ 2 * p ^ 2 + 4 / a ^ 2 + 4 / a * p := by positivity
    have e7 : (1 + p) ^ 2 ≤ 2 + 2 * p ^ 2 := by linarith only [sq_nonneg (p - 1), (by ring : (p - 1) ^ 2 = 2 + 2 * p ^ 2 - (1 + p) ^ 2)]
    rw [e4] at e5
    linarith only [e1, e5, e6, e7]
  have h4 : v = p ^ (1 / s) / c * (T:ℝ) ^ (-1 / s) := by
    rw [hpp, neg_div, Real.rpow_neg hT0.le]
    have := (Real.rpow_pos_of_pos hT0 (1 / s)).ne'
    field_simp
  calc v * Real.exp (∑ t ∈ range T, Real.log (f ρ (c * v * xi s m t)))
      ≤ v * Real.exp (-(a * p) + C) := by gcongr
    _ = p ^ (1 / s) * Real.exp (-(a * p)) * Real.exp C / c * (T:ℝ) ^ (-1 / s) := by
        rw [Real.exp_add]; nth_rewrite 1 [h4]; ring
    _ ≤ (2 + 4 / a ^ 2) * Real.exp C / c * (T:ℝ) ^ (-1 / s) := by
        have : p ^ (1 / s) * Real.exp (-(a * p)) ≤ 2 + 4 / a ^ 2 := by
          rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]; exact h3
        gcongr
theorem ii_rpow {r : ℝ} (h : -1 < r) : IntegrableOn (fun x : ℝ => x ^ r) (Ioc 0 1) := by
  have := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) h
  rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at this

theorem int_rpow {r : ℝ} (h : -1 < r) : ∫ x in Ioc (0:ℝ) 1, x ^ r = 1 / (r + 1) := by
  rw [← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl h)]
  rw [Real.one_rpow, Real.zero_rpow (by linarith)]; ring

theorem int_rpow' {r : ℝ} (h : r < -1) : ∫ x in Ioi (1:ℝ), x ^ r = -1 / (r + 1) := by
  rw [integral_Ioi_rpow_of_lt h one_pos, Real.one_rpow]

theorem psi_split {ρ s : ℝ} (h0 : 0 < ρ) (h2 : ρ < 2) (hs : 0 < s) (hs1 : s < 1) :
    ∫ u in Ioi 0, psi ρ s u = (∫ u in Ioc 0 1, psi ρ s u) + ∫ u in Ioi 1, psi ρ s u := by
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
  exact setIntegral_union (by rw [Set.disjoint_left]; exact fun x hx hx' => absurd hx.2 (not_le.2 hx'))
    measurableSet_Ioi ((psi_int h0 h2 hs hs1).mono_set Ioc_subset_Ioi_self)
    ((psi_int h0 h2 hs hs1).mono_set (Ioi_subset_Ioi zero_le_one))

noncomputable def P (N : ℕ) (x : ℝ) : ℝ := ∑ n ∈ range N, x ^ (n + 1) / (n + 1)

theorem log_f_le {ρ : ℝ} (h0 : 0 < ρ) (h2 : ρ < 2) (N : ℕ) {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.log (f ρ x) ≤ -2 * P N x + ρ * Real.exp (2 * P N 1) * x := by
  have h1 : (1 - x) ^ 2 ≤ Real.exp (-2 * P N x) := by
    rcases hx1.eq_or_lt with rfl | hx1
    · simp; positivity
    have h := Real.hasSum_pow_div_log_of_abs_lt_one (x := x) (by rw [abs_of_nonneg hx]; exact hx1)
    have h3 : P N x ≤ -Real.log (1 - x) := sum_le_hasSum _ (fun n _ => by positivity) h
    rw [← Real.log_le_iff_le_exp (by have : 0 < 1 - x := by linarith
                                     positivity), Real.log_pow]
    push_cast; linarith
  have h3 : P N x ≤ P N 1 := by
    refine sum_le_sum fun n _ => ?_
    gcongr
  have h4 : f ρ x ≤ Real.exp (-2 * P N x) * (1 + ρ * Real.exp (2 * P N 1) * x) := by
    have e1 : 1 ≤ Real.exp (-2 * P N x) * Real.exp (2 * P N 1) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
    have e2 : f ρ x = (1 - x) ^ 2 + ρ * x := by unfold f; ring
    have e3 := mul_le_mul_of_nonneg_left e1 (by positivity : 0 ≤ ρ * x)
    rw [e2]; nlinarith
  have h5 := Real.log_le_log (f_pos' h0 h2 x) h4
  have h6 : 0 < 1 + ρ * Real.exp (2 * P N 1) * x := by positivity
  rw [Real.log_mul (Real.exp_pos _).ne' h6.ne', Real.log_exp] at h5
  have := Real.log_le_sub_one_of_pos h6
  linarith

theorem log_int {s : ℝ} (hs : 0 < s) : IntegrableOn (fun x : ℝ => Real.log x * x ^ (-s - 1)) (Ioi 1) ∧
    ∫ x in Ioi (1:ℝ), Real.log x * x ^ (-s - 1) = 1 / s ^ 2 := by
  have hd : ∀ x ∈ Ici (1:ℝ), HasDerivAt (fun x : ℝ => -(Real.log x * x ^ (-s) / s) - x ^ (-s) / s ^ 2)
      (Real.log x * x ^ (-s - 1)) x := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le one_pos hx
    have a1 := Real.hasDerivAt_log hx0.ne'
    have a2 := Real.hasDerivAt_rpow_const (x := x) (p := -s) (Or.inl hx0.ne')
    refine HasDerivAt.congr_deriv (((a1.mul a2).div_const s).neg.sub (a2.div_const (s ^ 2))) ?_
    have : x ^ (-s) = x * x ^ (-s - 1) := by
      rw [← Real.rpow_one_add' hx0.le (by linarith)]; congr 1; ring
    rw [this]; field_simp; ring
  have ht : Filter.Tendsto (fun x : ℝ => -(Real.log x * x ^ (-s) / s) - x ^ (-s) / s ^ 2) Filter.atTop (nhds 0) := by
    have b1 : Filter.Tendsto (fun x : ℝ => x ^ (-s)) Filter.atTop (nhds 0) := tendsto_rpow_neg_atTop hs
    have b2 : Filter.Tendsto (fun x : ℝ => Real.log x * x ^ (-s)) Filter.atTop (nhds 0) := by
      have := (isLittleO_log_rpow_atTop hs).tendsto_div_nhds_zero
      refine this.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop 0] with x hx
      rw [Real.rpow_neg hx.le, div_eq_mul_inv]
    simpa using ((b2.div_const s).neg).sub (b1.div_const (s ^ 2))
  have hp : ∀ x ∈ Ioi (1:ℝ), 0 ≤ Real.log x * x ^ (-s - 1) := fun x hx =>
    mul_nonneg (Real.log_nonneg (le_of_lt hx)) (Real.rpow_nonneg (zero_le_one.trans (le_of_lt hx)) _)
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hp ht, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hp ht]; simp

theorem double_neg {s : ℝ} (hs : 1 / 2 < s) (hs1 : s < 1) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∫ u in Ioi 0, psi ρ s u < 0 := by
  have hs0 : 0 < s := by linarith
  have hgap : 0 < 8 - 2 / s ^ 2 := by
    rw [sub_pos, div_lt_iff₀ (by positivity)]; nlinarith
  obtain ⟨N, hN⟩ := exists_nat_gt (4 / (8 - 2 / s ^ 2))
  set E := Real.exp (2 * P N 1) with hE
  have hE0 : 0 < E := Real.exp_pos _
  -- the bound of the integral
  have hb : ∀ ρ : ℝ, 0 < ρ → ρ < 2 → ∫ u in Ioi 0, psi ρ s u ≤
      -4 * ∑ n ∈ range N, 1 / (((n:ℝ) + 1) ^ 2 - s ^ 2) + 2 / s ^ 2 + ρ * (E * (1 / (1 - s) + 1 / (1 + s))) := by
    intro ρ h0 h2
    have i1 : ∀ n ∈ range N, IntegrableOn (fun x : ℝ => -2 / ((n:ℝ) + 1) * x ^ ((n:ℝ) - s)) (Ioc 0 1) :=
      fun n _ => (ii_rpow (by have : (0:ℝ) ≤ n := Nat.cast_nonneg n
                              linarith)).const_mul _
    have i2 : IntegrableOn (fun x : ℝ => ρ * E * x ^ (-s)) (Ioc 0 1) := (ii_rpow (by linarith)).const_mul _
    have i3 : ∀ n ∈ range N, IntegrableOn (fun x : ℝ => -2 / ((n:ℝ) + 1) * x ^ (-(n:ℝ) - s - 2)) (Ioi 1) :=
      fun n _ => (integrableOn_Ioi_rpow_of_lt (by have : (0:ℝ) ≤ n := Nat.cast_nonneg n
                                                  linarith) one_pos).const_mul _
    have i4 : IntegrableOn (fun x : ℝ => ρ * E * x ^ (-s - 2)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).const_mul _
    have i5 : IntegrableOn (fun x : ℝ => 2 * (Real.log x * x ^ (-s - 1))) (Ioi 1) := (log_int hs0).1.const_mul _
    have i34 : IntegrableOn (fun x : ℝ => ∑ n ∈ range N, -2 / ((n:ℝ) + 1) * x ^ (-(n:ℝ) - s - 2) +
        ρ * E * x ^ (-s - 2)) (Ioi 1) := (integrable_finsetSum _ i3).add i4
    have b1 : ∫ u in Ioc 0 1, psi ρ s u ≤
        ∑ n ∈ range N, -2 / ((n:ℝ) + 1) * (1 / ((n:ℝ) - s + 1)) + ρ * E * (1 / (1 - s)) := by
      calc _ ≤ ∫ x in Ioc (0:ℝ) 1, (∑ n ∈ range N, -2 / ((n:ℝ) + 1) * x ^ ((n:ℝ) - s) + ρ * E * x ^ (-s)) := by
            refine setIntegral_mono_on ((psi_int h0 h2 hs0 hs1).mono_set Ioc_subset_Ioi_self)
              ((integrable_finsetSum _ i1).add i2) measurableSet_Ioc fun x hx => ?_
            have hx0 : 0 < x := hx.1
            have := mul_le_mul_of_nonneg_right (log_f_le h0 h2 N hx0.le hx.2) (Real.rpow_nonneg hx0.le (-s - 1))
            refine this.trans (le_of_eq ?_)
            rw [add_mul, P, mul_sum, sum_mul]
            congr 1
            · refine sum_congr rfl fun n _ => ?_
              have : x ^ ((n:ℝ) - s) = x ^ (n + 1) * x ^ (-s - 1) := by
                rw [← Real.rpow_natCast, ← Real.rpow_add hx0]; congr 1; push_cast; ring
              rw [this]; ring
            · have : x ^ (-s) = x * x ^ (-s - 1) := by
                rw [← Real.rpow_one_add' hx0.le (by linarith)]; congr 1; ring
              rw [this]; ring
        _ = _ := by
            rw [integral_add (integrable_finsetSum _ i1) i2, integral_finsetSum _ i1, integral_const_mul,
              int_rpow (by linarith)]
            congr 1
            · refine sum_congr rfl fun n _ => ?_
              rw [integral_const_mul, int_rpow (by have : (0:ℝ) ≤ n := Nat.cast_nonneg n
                                                   linarith)]
            · ring
    have b2 : ∫ u in Ioi 1, psi ρ s u ≤
        ∑ n ∈ range N, -2 / ((n:ℝ) + 1) * (1 / ((n:ℝ) + s + 1)) + ρ * E * (1 / (1 + s)) + 2 * (1 / s ^ 2) := by
      calc _ ≤ ∫ x in Ioi (1:ℝ), (∑ n ∈ range N, -2 / ((n:ℝ) + 1) * x ^ (-(n:ℝ) - s - 2) + ρ * E * x ^ (-s - 2)
              + 2 * (Real.log x * x ^ (-s - 1))) := by
            refine setIntegral_mono_on ((psi_int h0 h2 hs0 hs1).mono_set (Ioi_subset_Ioi zero_le_one))
              (i34.add i5) measurableSet_Ioi fun x hx => ?_
            have hx1 : 1 < x := hx
            have hx0 : 0 < x := by linarith
            have hxi : x⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx1.le
            have hl := log_f_le h0 h2 N (inv_nonneg.2 hx0.le) hxi
            have hfe : f ρ x = x ^ 2 * f ρ x⁻¹ := by unfold f; field_simp; ring
            have hl2 : Real.log (f ρ x) = 2 * Real.log x + Real.log (f ρ x⁻¹) := by
              rw [hfe, Real.log_mul (by positivity) (f_pos' h0 h2 _).ne', Real.log_pow]; norm_num
            have := mul_le_mul_of_nonneg_right hl (Real.rpow_nonneg hx0.le (-s - 1))
            rw [psi, hl2, add_mul]
            have e : (-2 * P N x⁻¹ + ρ * E * x⁻¹) * x ^ (-s - 1) =
                ∑ n ∈ range N, -2 / ((n:ℝ) + 1) * x ^ (-(n:ℝ) - s - 2) + ρ * E * x ^ (-s - 2) := by
              rw [add_mul, P, mul_sum, sum_mul]
              congr 1
              · refine sum_congr rfl fun n _ => ?_
                have : x ^ (-(n:ℝ) - s - 2) = x⁻¹ ^ (n + 1) * x ^ (-s - 1) := by
                  rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hx0.le, ← Real.rpow_add hx0]
                  congr 1; push_cast; ring
                rw [this]; ring
              · have : x ^ (-s - 2) = x⁻¹ * x ^ (-s - 1) := by
                  rw [← Real.rpow_neg_one, ← Real.rpow_add hx0]; congr 1; ring
                rw [this]; ring
            rw [← e]; linarith
        _ = _ := by
            rw [integral_add i34 i5,
              integral_add (integrable_finsetSum _ i3) i4, integral_finsetSum _ i3, integral_const_mul,
              integral_const_mul, int_rpow' (by linarith), (log_int hs0).2]
            congr 2
            · refine sum_congr rfl fun n _ => ?_
              have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
              rw [integral_const_mul, int_rpow' (by linarith)]
              have : -(n:ℝ) - s - 2 + 1 = -((n:ℝ) + s + 1) := by ring
              rw [this, neg_div_neg_eq]
            · have : -s - 2 + 1 = -(1 + s) := by ring
              rw [this, neg_div_neg_eq]
    rw [psi_split h0 h2 hs0 hs1]
    have e : ∑ n ∈ range N, -2 / ((n:ℝ) + 1) * (1 / ((n:ℝ) - s + 1)) + ∑ n ∈ range N, -2 / ((n:ℝ) + 1) * (1 / ((n:ℝ) + s + 1))
        = -4 * ∑ n ∈ range N, 1 / (((n:ℝ) + 1) ^ 2 - s ^ 2) := by
      rw [← sum_add_distrib, mul_sum]
      refine sum_congr rfl fun n _ => ?_
      have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
      have a1 : (n:ℝ) - s + 1 ≠ 0 := by linarith
      have a2 : (n:ℝ) + s + 1 ≠ 0 := by linarith
      have a3 : (n:ℝ) + 1 ≠ 0 := by linarith
      have a4 : ((n:ℝ) + 1) ^ 2 - s ^ 2 = ((n:ℝ) - s + 1) * ((n:ℝ) + s + 1) := by ring
      rw [a4]; field_simp; ring
    have e2 : ρ * (E * (1 / (1 - s) + 1 / (1 + s))) = ρ * E * (1 / (1 - s)) + ρ * E * (1 / (1 + s)) := by ring
    have e3 : 2 / s ^ 2 = 2 * (1 / s ^ 2) := by ring
    rw [← e, e2, e3]; linarith
  have hsum : 2 - 1 / ((N:ℝ) + 1 / 2) ≤ ∑ n ∈ range N, 1 / (((n:ℝ) + 1) ^ 2 - s ^ 2) := by
    have : ∀ N : ℕ, 2 - 1 / ((N:ℝ) + 1 / 2) ≤ ∑ n ∈ range N, 1 / (((n:ℝ) + 1) ^ 2 - s ^ 2) := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [sum_range_succ]
        have hn : (0:ℝ) ≤ N := Nat.cast_nonneg N
        have a : 1 / (((N:ℝ) + 1) ^ 2 - (1 / 2) ^ 2) ≤ 1 / (((N:ℝ) + 1) ^ 2 - s ^ 2) :=
          one_div_le_one_div_of_le (by nlinarith) (by nlinarith)
        have b : 1 / (((N:ℝ) + 1) ^ 2 - (1 / 2) ^ 2) = 1 / ((N:ℝ) + 1 / 2) - 1 / ((N:ℝ) + 1 + 1 / 2) := by
          have : ((N:ℝ) + 1) ^ 2 - (1 / 2) ^ 2 = ((N:ℝ) + 1 / 2) * ((N:ℝ) + 1 + 1 / 2) := by ring
          rw [this]; field_simp; ring
        push_cast; linarith
    exact this N
  have hNN : (N:ℝ) + 1 / 2 ≠ 0 := by positivity
  have hneg : -4 * ∑ n ∈ range N, 1 / (((n:ℝ) + 1) ^ 2 - s ^ 2) + 2 / s ^ 2 < 0 := by
    have hN' : 4 * (1 / ((N:ℝ) + 1 / 2)) < 8 - 2 / s ^ 2 := by
      rw [div_lt_iff₀ hgap] at hN
      rw [mul_one_div, div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  set W := E * (1 / (1 - s) + 1 / (1 + s)) with hW
  have hW0 : 0 < W := by
    have : 0 < 1 - s := by linarith
    positivity
  set A := -4 * ∑ n ∈ range N, 1 / (((n:ℝ) + 1) ^ 2 - s ^ 2) + 2 / s ^ 2 with hA
  refine ⟨min (1 / 2) (-A / (2 * W)), lt_min (by norm_num) (by apply div_pos <;> linarith),
    lt_of_le_of_lt (min_le_left _ _) (by norm_num), ?_⟩
  refine (hb _ (lt_min (by norm_num) (by apply div_pos <;> linarith))
    (lt_of_le_of_lt (min_le_left _ _) (by norm_num))).trans_lt ?_
  have : min (1 / 2) (-A / (2 * W)) * W ≤ -A / 2 := by
    calc _ ≤ -A / (2 * W) * W := mul_le_mul_of_nonneg_right (min_le_right _ _) hW0.le
      _ = _ := by field_simp
  linarith
/-- integrability on the half line from power bounds at both ends -/
theorem int_of_bounds {g : ℝ → ℝ} (hg : ContinuousOn g (Ioi 0)) {a b A B : ℝ} (ha : -1 < a) (hb : b < -1)
    (h1 : ∀ x, 0 < x → x ≤ 1 → |g x| ≤ A * x ^ a) (h2 : ∀ x, 1 < x → |g x| ≤ B * x ^ b) :
    IntegrableOn g (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
  refine IntegrableOn.union ?_ ?_
  · refine Integrable.mono' ((ii_rpow ha).const_mul A)
      ((hg.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
    exact (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun x hx => h1 x hx.1 hx.2)
  · refine Integrable.mono' ((integrableOn_Ioi_rpow_of_lt hb one_pos).const_mul B)
      ((hg.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi) ?_
    exact (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun x hx => h2 x hx)

theorem rpow_co (r : ℝ) : ContinuousOn (fun x : ℝ => x ^ r) (Ioi 0) :=
  fun x hx => (Real.continuousAt_rpow_const x _ (Or.inl (ne_of_gt hx))).continuousWithinAt

theorem log_co : ContinuousOn (fun x : ℝ => Real.log (1 + x)) (Ioi 0) :=
  ContinuousOn.log (by fun_prop) fun x hx => by have : 0 < x := hx
                                                linarith

noncomputable def J (p : ℝ) : ℝ := ∫ x in Ioi (0:ℝ), Real.log (1 + x) * x ^ (-p - 1)
noncomputable def K (p : ℝ) : ℝ := ∫ x in Ioi (0:ℝ), x ^ (-p) / (1 + x)

theorem J_int {p : ℝ} (h0 : 0 < p) (h1 : p < 1) :
    IntegrableOn (fun x : ℝ => Real.log (1 + x) * x ^ (-p - 1)) (Ioi 0) := by
  refine int_of_bounds (log_co.mul (rpow_co _)) (a := -p) (b := -p / 2 - 1) (A := 1) (B := 1 / (p / 2))
    (by linarith) (by linarith) ?_ ?_
  · intro x hx hx1
    have hl := log_one_add_le hx.le one_pos le_rfl
    have hl0 := Real.log_nonneg (by linarith : 1 ≤ 1 + x)
    rw [abs_of_nonneg (by positivity)]
    have : x ^ (-p) = x ^ (1:ℝ) * x ^ (-p - 1) := by rw [← Real.rpow_add hx]; congr 1; ring
    rw [this, one_mul]
    exact mul_le_mul_of_nonneg_right (by simpa using hl) (by positivity)
  · intro x hx
    have hx0 : 0 < x := by linarith
    have hl := log_one_add_le hx0.le (a := p / 2) (by linarith) (by linarith)
    have hl0 := Real.log_nonneg (by linarith : 1 ≤ 1 + x)
    rw [abs_of_nonneg (by positivity)]
    have : x ^ (-p / 2 - 1) = x ^ (p / 2) * x ^ (-p - 1) := by rw [← Real.rpow_add hx0]; congr 1; ring
    rw [this, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hl.trans (le_of_eq (by ring))) (by positivity)

theorem K_int {p : ℝ} (h0 : 0 < p) (h1 : p < 1) :
    IntegrableOn (fun x : ℝ => x ^ (-p) / (1 + x)) (Ioi 0) := by
  refine int_of_bounds ((rpow_co _).div (by fun_prop) fun x hx => by
      have : 0 < x := hx
      positivity) (a := -p) (b := -p - 1) (A := 1) (B := 1)
    (by linarith) (by linarith) ?_ ?_
  · intro x hx hx1
    rw [abs_of_nonneg (by positivity), one_mul]
    exact div_le_self (by positivity) (by linarith)
  · intro x hx
    have hx0 : 0 < x := by linarith
    rw [abs_of_nonneg (by positivity), one_mul, Real.rpow_sub_one hx0.ne']
    exact div_le_div_of_nonneg_left (by positivity) hx0 (by linarith)

theorem J_eq {p : ℝ} (h0 : 0 < p) (h1 : p < 1) : p * J p = K p := by
  set F : ℝ → ℝ := fun x => Real.log (1 + x) * x ^ (-p) with hF
  have hd : ∀ x ∈ Ioi (0:ℝ), HasDerivAt F (x ^ (-p) / (1 + x) - p * (Real.log (1 + x) * x ^ (-p - 1))) x := by
    intro x hx
    have hx0 : 0 < x := hx
    have a1 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + x)) x :=
      ((hasDerivAt_id x).const_add 1).log (by simp; linarith)
    have a2 := Real.hasDerivAt_rpow_const (x := x) (p := -p) (Or.inl hx0.ne')
    exact (a1.mul a2).congr_deriv (by ring)
  have hb : ∀ x, 0 ≤ x → ∀ a, 0 < a → a ≤ 1 → |F x| ≤ x ^ a / a * x ^ (-p) := by
    intro x hx a ha ha1
    have := Real.log_nonneg (by linarith : 1 ≤ 1 + x)
    rw [hF, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (log_one_add_le hx ha ha1) (by positivity)
  have hF0 : F 0 = 0 := by simp [hF]
  have hc : ContinuousWithinAt F (Ici 0) 0 := by
    rw [ContinuousWithinAt, hF0]
    refine squeeze_zero_norm' (a := fun x : ℝ => x ^ (1 - p)) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with x hx
      rcases (show (0:ℝ) ≤ x from hx).eq_or_lt with rfl | hx0
      · rw [hF0, norm_zero]; positivity
      refine (hb x hx0.le 1 one_pos le_rfl).trans (le_of_eq ?_)
      rw [div_one, ← Real.rpow_add hx0]; congr 1
    · have : ContinuousAt (fun x : ℝ => x ^ (1 - p)) 0 := Real.continuousAt_rpow_const _ _ (Or.inr (by linarith))
      have h := this.tendsto
      rw [Real.zero_rpow (by linarith)] at h
      exact h.mono_left nhdsWithin_le_nhds
  have ht : Filter.Tendsto F Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm' (a := fun x : ℝ => 1 / (p / 2) * x ^ (-(p / 2))) ?_ ?_
    · filter_upwards [Filter.eventually_gt_atTop 0] with x hx0
      refine (hb x hx0.le (p / 2) (by linarith) (by linarith)).trans (le_of_eq ?_)
      have : x ^ (-(p / 2)) = x ^ (p / 2) * x ^ (-p) := by rw [← Real.rpow_add hx0]; congr 1; ring
      rw [this]; ring
    · simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < p / 2)).const_mul (1 / (p / 2))
  have h := integral_Ioi_of_hasDerivAt_of_tendsto hc hd ((K_int h0 h1).sub ((J_int h0 h1).const_mul p)) ht
  rw [integral_sub (K_int h0 h1) ((J_int h0 h1).const_mul p), integral_const_mul, hF0] at h
  rw [J, K]; linarith

theorem K_symm (p : ℝ) : K (1 - p) = K p := by
  rw [K, ← integral_comp_rpow_Ioi _ (by norm_num : (-1:ℝ) ≠ 0), K]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx0 : 0 < x := hx
  simp only [smul_eq_mul, abs_neg, abs_one, one_mul]
  rw [← Real.rpow_mul hx0.le, Real.rpow_neg_one, ← mul_div_assoc, ← Real.rpow_add hx0]
  have : (-1:ℝ) - 1 + -1 * -(1 - p) = -p - 1 := by ring
  rw [this, Real.rpow_sub_one hx0.ne']
  field_simp; ring

theorem K_lt {s q : ℝ} (hs1 : s < 1) (hq1 : 1 - s < q) (hq2 : q < s) : K q < K s := by
  set θ := (q - (1 - s)) / (2 * s - 1) with hθ
  have hd : 0 < 2 * s - 1 := by linarith
  have h0 : 0 < θ := div_pos (by linarith) hd
  have h1 : 0 < 1 - θ := by rw [sub_pos, hθ, div_lt_one hd]; linarith
  have hqe : q = θ * s + (1 - θ) * (1 - s) := by
    have : θ * (2 * s - 1) = q - (1 - s) := by rw [hθ]; exact div_mul_cancel₀ _ hd.ne'
    linarith
  have i1 := K_int (p := s) (by linarith) hs1
  have i2 := K_int (p := 1 - s) (by linarith) (by linarith)
  have i3 := K_int (p := q) (by linarith) (by linarith)
  have i12 : IntegrableOn (fun x : ℝ => θ * (x ^ (-s) / (1 + x)) + (1 - θ) * (x ^ (-(1 - s)) / (1 + x))) (Ioi 0) :=
    (i1.const_mul θ).add (i2.const_mul (1 - θ))
  have i4 := i12.sub i3
  have key : 0 < ∫ x in Ioi (0:ℝ), (θ * (x ^ (-s) / (1 + x)) + (1 - θ) * (x ^ (-(1 - s)) / (1 + x)) - x ^ (-q) / (1 + x)) := by
    have e : ∀ x : ℝ, θ * (x ^ (-s) / (1 + x)) + (1 - θ) * (x ^ (-(1 - s)) / (1 + x)) - x ^ (-q) / (1 + x) =
        (θ * x ^ (-s) + (1 - θ) * x ^ (-(1 - s)) - x ^ (-q)) / (1 + x) := fun x => by ring
    have hx3 : ∀ x : ℝ, 0 < x → x ^ (-q) = Real.exp (θ * (Real.log x * -s) + (1 - θ) * (Real.log x * -(1 - s))) := by
      intro x hx; rw [Real.rpow_def_of_pos hx]; congr 1; rw [hqe]; ring
    refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ i4).2 ?_
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun x hx => ?_)
      have hx0 : 0 < x := hx
      show 0 ≤ θ * (x ^ (-s) / (1 + x)) + (1 - θ) * (x ^ (-(1 - s)) / (1 + x)) - x ^ (-q) / (1 + x)
      rw [e, hx3 x hx0, Real.rpow_def_of_pos hx0, Real.rpow_def_of_pos hx0]
      have := convexOn_exp.2 (mem_univ (Real.log x * -s)) (mem_univ (Real.log x * -(1 - s))) h0.le h1.le (by ring)
      simp only [smul_eq_mul] at this
      exact div_nonneg (by linarith) (by linarith)
    · refine lt_of_lt_of_le (b := volume (Ioi (1:ℝ))) (by simp) (measure_mono fun x hx => ?_)
      have hx1 : 1 < x := hx
      have hx0 : 0 < x := by linarith
      refine ⟨?_, hx0⟩
      rw [Function.mem_support]
      show θ * (x ^ (-s) / (1 + x)) + (1 - θ) * (x ^ (-(1 - s)) / (1 + x)) - x ^ (-q) / (1 + x) ≠ 0
      rw [e, hx3 x hx0, Real.rpow_def_of_pos hx0, Real.rpow_def_of_pos hx0]
      have hl := Real.log_pos hx1
      have := strictConvexOn_exp.2 (mem_univ (Real.log x * -s)) (mem_univ (Real.log x * -(1 - s)))
        (by intro h; have := mul_left_cancel₀ hl.ne' h; linarith) h0 h1 (by ring)
      simp only [smul_eq_mul] at this
      exact (div_pos (by linarith) (by linarith)).ne'
  rw [integral_sub i12 i3,
    integral_add (i1.const_mul θ) (i2.const_mul (1 - θ)), integral_const_mul, integral_const_mul] at key
  have hs := K_symm s
  rw [K, K] at hs
  rw [hs] at key
  rw [K, K]; linarith

theorem psi_one_neg {s : ℝ} (hs : 3 / 4 < s) (hs1 : s < 1) : ∫ u in Ioi 0, psi 1 s u < 0 := by
  have i1 := J_int (p := s) (by linarith) hs1
  have hc := integral_comp_rpow_Ioi_of_pos (g := fun y : ℝ => Real.log (1 + y) * y ^ (-(s / 3) - 1)) (p := 3) (by norm_num)
  have i2 : IntegrableOn (fun x : ℝ => Real.log (1 + x ^ 3) * x ^ (-s - 1)) (Ioi 0) := by
    have h := (integrableOn_Ioi_comp_rpow_iff (fun y : ℝ => Real.log (1 + y) * y ^ (-(s / 3) - 1)) (p := 3) (by norm_num)).2
      (J_int (p := s / 3) (by linarith) (by linarith))
    refine IntegrableOn.congr_fun (h.const_mul (1 / 3)) (fun x hx => ?_) measurableSet_Ioi
    have hx0 : 0 < x := hx
    simp only [smul_eq_mul]
    have e1 : (x ^ (3:ℝ)) ^ (-(s / 3) - 1) = x ^ (-s - 3) := by rw [← Real.rpow_mul hx0.le]; congr 1; ring
    have e2 : x ^ (-s - 1) = x ^ ((3:ℝ) - 1) * x ^ (-s - 3) := by rw [← Real.rpow_add hx0]; congr 1; ring
    have e3 : x ^ (3:ℝ) = x ^ 3 := by norm_cast
    rw [e1, e2, e3, abs_of_pos (by norm_num : (0:ℝ) < 3)]; ring
  have e : ∫ x in Ioi (0:ℝ), Real.log (1 + x ^ 3) * x ^ (-s - 1) = J (s / 3) / 3 := by
    rw [J, ← hc, eq_div_iff (by norm_num), mul_comm, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx0 : 0 < x := hx
    simp only [smul_eq_mul]
    have e1 : (x ^ (3:ℝ)) ^ (-(s / 3) - 1) = x ^ (-s - 3) := by rw [← Real.rpow_mul hx0.le]; congr 1; ring
    have e2 : x ^ (-s - 1) = x ^ ((3:ℝ) - 1) * x ^ (-s - 3) := by rw [← Real.rpow_add hx0]; congr 1; ring
    have e3 : x ^ (3:ℝ) = x ^ 3 := by norm_cast
    rw [e1, e2, e3]; ring
  have h1 : ∫ u in Ioi 0, psi 1 s u = J (s / 3) / 3 - J s := by
    rw [← e, J, ← integral_sub i2 i1]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx0 : 0 < x := hx
    have : f 1 x = (1 + x ^ 3) / (1 + x) := by unfold f; field_simp; ring
    simp only [psi]
    rw [this, Real.log_div (by positivity) (by positivity)]; ring
  have a1 := J_eq (p := s / 3) (by linarith) (by linarith)
  have a2 := J_eq (p := s) (by linarith) hs1
  have a3 := K_lt (s := s) (q := s / 3) hs1 (by linarith) (by linarith)
  rw [h1]
  have : s * (J (s / 3) / 3 - J s) < 0 := by linarith
  exact neg_of_mul_neg_right this (by linarith)

theorem single_neg {s : ℝ} (hs : 3 / 4 < s) (hs1 : s < 1) :
    ∃ ρ : ℝ, 1 < ρ ∧ ρ < 2 ∧ ∫ u in Ioi 0, psi ρ s u < 0 := by
  have hI := psi_one_neg hs hs1
  set I := ∫ u in Ioi 0, psi 1 s u with hIdef
  have hf1 : ∀ x : ℝ, 0 < f 1 x := f_pos' one_pos one_lt_two
  have ig : IntegrableOn (fun x : ℝ => x / f 1 x * x ^ (-s - 1)) (Ioi 0) := by
    refine int_of_bounds (ContinuousOn.mul (ContinuousOn.div (by fun_prop) (by unfold f; fun_prop)
      fun x _ => (hf1 x).ne') (rpow_co _)) (a := -s) (b := -s - 1) (A := 4 / 3) (B := 1)
      (by linarith) (by linarith) ?_ ?_
    · intro x hx hx1
      have := hf1 x
      rw [abs_of_nonneg (by positivity)]
      have e : x ^ (-s) = x * x ^ (-s - 1) := by rw [← Real.rpow_one_add' hx.le (by linarith)]; congr 1; ring
      rw [e, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [div_le_iff₀ this]; unfold f; nlinarith [mul_nonneg hx.le (sq_nonneg (x - 1 / 2))]
    · intro x hx
      have hx0 : 0 < x := by linarith
      have := hf1 x
      rw [abs_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [div_le_one this]; unfold f; nlinarith [sq_nonneg (x - 1)]
  set W := ∫ x in Ioi (0:ℝ), x / f 1 x * x ^ (-s - 1) with hW
  have hW0 : 0 ≤ W := setIntegral_nonneg measurableSet_Ioi fun x hx => by
    have hx0 : 0 < x := hx
    have := hf1 x
    positivity
  set d := min (1 / 2) (-I / (2 * (W + 1))) with hd
  have hd0 : 0 < d := lt_min (by norm_num) (by apply div_pos <;> linarith)
  have hd1 : d ≤ 1 / 2 := min_le_left _ _
  refine ⟨1 + d, by linarith, by linarith, ?_⟩
  have hle : ∫ u in Ioi 0, psi (1 + d) s u ≤ I + d * W := by
    have ip := psi_int (ρ := 1) (s := s) one_pos one_lt_two (by linarith) hs1
    rw [hIdef, hW, ← integral_const_mul, ← integral_add ip (ig.const_mul d)]
    refine setIntegral_mono_on (psi_int (by linarith) (by linarith) (by linarith) hs1)
      (ip.add (ig.const_mul d)) measurableSet_Ioi fun x hx => ?_
    have hx0 : 0 < x := hx
    have h1 := hf1 x
    have e : f (1 + d) x = f 1 x * (1 + d * (x / f 1 x)) := by
      have : f (1 + d) x = f 1 x + d * x := by unfold f; ring
      rw [this]; field_simp
    have hp : 0 < 1 + d * (x / f 1 x) := by positivity
    have hl := Real.log_le_sub_one_of_pos hp
    have : Real.log (f (1 + d) x) ≤ Real.log (f 1 x) + d * (x / f 1 x) := by
      rw [e, Real.log_mul h1.ne' hp.ne']; linarith
    have := mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hx0.le (-s - 1))
    refine this.trans (le_of_eq ?_)
    simp only [psi]; ring
  have : d * W ≤ -I / 2 := by
    calc d * W ≤ d * (W + 1) := by nlinarith
      _ ≤ -I / (2 * (W + 1)) * (W + 1) := mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)
      _ = _ := by field_simp
  linarith
end OMA.P_arxiv_2606_01764_c2
end partB

namespace OMA.P_arxiv_2606_01764_c2
open OMA.S_arxiv_2606_01764_c2
section reduction
variable {n m : ℕ}

abbrev Z (n m : ℕ) := WithLp 2 (E n × E m)

noncomputable def skew (A : E m →L[ℝ] E n) : Z n m →ₗ[ℝ] Z n m where
  toFun z := WithLp.toLp 2 (A z.ofLp.2, -(ContinuousLinearMap.adjoint A z.ofLp.1))
  map_add' x y := by
    have h1 : A (x + y).ofLp.2 = A x.ofLp.2 + A y.ofLp.2 := map_add A _ _
    have h2 : -(ContinuousLinearMap.adjoint A (x + y).ofLp.1) =
        -(ContinuousLinearMap.adjoint A x.ofLp.1) + -(ContinuousLinearMap.adjoint A y.ofLp.1) := by
      rw [← neg_add]; exact congrArg Neg.neg (map_add (ContinuousLinearMap.adjoint A) _ _)
    rw [h1, h2]; rfl
  map_smul' c x := by
    have h1 : A (c • x).ofLp.2 = c • A x.ofLp.2 := map_smul A _ _
    have h2 : -(ContinuousLinearMap.adjoint A (c • x).ofLp.1) =
        c • -(ContinuousLinearMap.adjoint A x.ofLp.1) := by
      rw [smul_neg]; exact congrArg Neg.neg (map_smul (ContinuousLinearMap.adjoint A) _ _)
    rw [h1, h2]; rfl

theorem skew_apply (A : E m →L[ℝ] E n) (z : E n × E m) :
    skew A (WithLp.toLp 2 z) = WithLp.toLp 2 (A z.2, -(ContinuousLinearMap.adjoint A z.1)) := rfl

theorem skew_skew (A : E m →L[ℝ] E n) (x y : Z n m) : ⟪skew A x, y⟫ = -⟪x, skew A y⟫ := by
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  simp only [skew, LinearMap.coe_mk, AddHom.coe_mk, inner_neg_left, inner_neg_right,
    ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
  ring

theorem pairNorm_eq (z : E n × E m) : pairNorm z = ‖(WithLp.toLp 2 z : Z n m)‖ := by
  rw [WithLp.prod_norm_eq_of_L2]; rfl

theorem grad_aff {k : ℕ} (g : E k → ℝ) (v : E k) (c : ℝ) (h : ∀ x, g x = ⟪v, x⟫ + c) (x : E k) :
    gradient g x = v := by
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  have : g = fun x => innerSL ℝ v x + c := by funext x; rw [h]; rfl
  rw [this]
  exact ((innerSL ℝ v).hasFDerivAt).add_const c

theorem G_eq {l : E n → E m → ℝ} {A : E m →L[ℝ] E n} {p : E m} {q : E n} {c : ℝ}
    (h : ∀ x y, l x y = ⟪x, A y⟫ + ⟪p, y⟫ + ⟪x, q⟫ + c) (z : E n × E m) :
    G l z = (A z.2 + q, -(ContinuousLinearMap.adjoint A z.1 + p)) := by
  unfold G
  rw [grad_aff (fun x => l x z.2) (A z.2 + q) (⟪p, z.2⟫ + c) (fun x => by
      rw [h, inner_add_left, real_inner_comm x, real_inner_comm x]; ring),
    grad_aff (fun y => l z.1 y) (ContinuousLinearMap.adjoint A z.1 + p) (⟪z.1, q⟫ + c) (fun y => by
      rw [h, inner_add_left, ContinuousLinearMap.adjoint_inner_left]; ring)]

theorem saddle_zero {l : E n → E m → ℝ} {A : E m →L[ℝ] E n} {p : E m} {q : E n} {c : ℝ}
    (h : ∀ x y, l x y = ⟪x, A y⟫ + ⟪p, y⟫ + ⟪x, q⟫ + c) {zs : E n × E m} (hs : IsSaddle l zs) :
    A zs.2 + q = 0 ∧ ContinuousLinearMap.adjoint A zs.1 + p = 0 := by
  constructor
  · have h1 := (hs (zs.1 - (A zs.2 + q)) zs.2).2
    rw [h, h, inner_sub_left, inner_sub_left] at h1
    have h2 : ⟪A zs.2 + q, A zs.2⟫ + ⟪A zs.2 + q, q⟫ = ‖A zs.2 + q‖ ^ 2 := by
      rw [← inner_add_right, real_inner_self_eq_norm_sq]
    have : ‖A zs.2 + q‖ ^ 2 ≤ 0 := by linarith
    simpa using this
  · set v := ContinuousLinearMap.adjoint A zs.1 + p with hv
    have h1 := (hs zs.1 (zs.2 + v)).1
    rw [h, h, map_add, inner_add_right, inner_add_right] at h1
    have h2 : ⟪zs.1, A v⟫ + ⟪p, v⟫ = ‖v‖ ^ 2 := by
      rw [← ContinuousLinearMap.adjoint_inner_left, ← inner_add_left, ← hv, real_inner_self_eq_norm_sq]
    have : ‖v‖ ^ 2 ≤ 0 := by linarith
    simpa using this

theorem G_skew {l : E n → E m → ℝ} {A : E m →L[ℝ] E n} {p : E m} {q : E n} {c : ℝ}
    (h : ∀ x y, l x y = ⟪x, A y⟫ + ⟪p, y⟫ + ⟪x, q⟫ + c) {zs : E n × E m} (hs : IsSaddle l zs)
    (z : E n × E m) : (WithLp.toLp 2 (G l z) : Z n m) = skew A (WithLp.toLp 2 (z - zs)) := by
  obtain ⟨h1, h2⟩ := saddle_zero h hs
  have h1' : q = -(A zs.2) := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact h1
  have h2' : p = -(ContinuousLinearMap.adjoint A zs.1) := by
    rw [eq_neg_iff_add_eq_zero, add_comm]; exact h2
  rw [G_eq h, skew_apply, h1', h2']
  simp [map_sub, sub_eq_add_neg]

theorem eg_rec {l : E n → E m → ℝ} {A : E m →L[ℝ] E n} {p : E m} {q : E n} {c : ℝ}
    (h : ∀ x y, l x y = ⟪x, A y⟫ + ⟪p, y⟫ + ⟪x, q⟫ + c) {zs : E n × E m} (hs : IsSaddle l zs)
    (γ η : ℕ → ℝ) (z₀ : E n × E m) (t : ℕ) :
    (WithLp.toLp 2 (eg l γ η z₀ (t + 1) - zs) : Z n m) =
      WithLp.toLp 2 (eg l γ η z₀ t - zs) - η t • skew A (WithLp.toLp 2 (eg l γ η z₀ t - zs)
        - γ t • skew A (WithLp.toLp 2 (eg l γ η z₀ t - zs))) := by
  rw [← G_skew h hs]
  have e : (WithLp.toLp 2 (eg l γ η z₀ t - zs) : Z n m) - γ t • WithLp.toLp 2 (G l (eg l γ η z₀ t)) =
      WithLp.toLp 2 ((eg l γ η z₀ t - γ t • G l (eg l γ η z₀ t)) - zs) := by
    rw [← WithLp.toLp_smul, ← WithLp.toLp_sub]; congr 1; abel
  rw [e, ← G_skew h hs, ← WithLp.toLp_smul, ← WithLp.toLp_sub, eg]
  congr 1; abel

theorem skew_le {l : E n → E m → ℝ} {A : E m →L[ℝ] E n} {p : E m} {q : E n} {c L : ℝ}
    (h : ∀ x y, l x y = ⟪x, A y⟫ + ⟪p, y⟫ + ⟪x, q⟫ + c) (hL : IsSmooth l L) (v : Z n m) :
    ‖skew A v‖ ≤ L * ‖v‖ := by
  have h1 := hL v.ofLp 0
  rw [pairNorm_eq, pairNorm_eq, sub_zero] at h1
  convert h1 using 2
  rw [G_eq h, G_eq h]
  show WithLp.toLp 2 _ = _
  congr 1
  ext1 <;> simp

end reduction

theorem rate_of {ρ r C : ℝ} (hρ : 0 < ρ) (hC : 0 < C) (x : ℕ → ℝ) (hx : ∀ t, 0 < x t)
    (h : ∀ v, 0 ≤ v → v ≤ 1 → ∀ T : ℕ, 1 ≤ T →
      v * ∏ t ∈ Finset.range T, f ρ (v * x t) ≤ C * (T:ℝ) ^ (-(2 * r))) {L : ℝ} (hL : 0 < L) :
    HasRate (fun t => √(x t / ρ) / L) (fun t => √(ρ * x t) / L) L (√C) r := by
  intro n m l hl hsm zs hs z₀ T hT
  obtain ⟨A, p, q, c, hl⟩ := hl
  have hT0 : (0:ℝ) < T := by exact_mod_cast hT
  have key := norm_iter_le (skew A) (skew_skew A) L (skew_le hl hsm) (fun t => √(x t / ρ) / L)
    (fun t => √(ρ * x t) / L) (fun t => WithLp.toLp 2 (eg l (fun t => √(x t / ρ) / L) (fun t => √(ρ * x t) / L) z₀ t - zs))
    (fun t => eg_rec hl hs _ _ z₀ t) T (√C * L * (T:ℝ) ^ (-r)) (by positivity) (by
      intro u hu hu1
      have hv1 : u / L ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; exact hu1
      have h1 := h (u / L ^ 2) (by positivity) hv1 T hT
      have h2 : ∏ t ∈ Finset.range T, ((1 - √(x t / ρ) / L * (√(ρ * x t) / L) * u) ^ 2 + (√(ρ * x t) / L) ^ 2 * u)
          = ∏ t ∈ Finset.range T, f ρ (u / L ^ 2 * x t) := by
        refine Finset.prod_congr rfl fun t _ => ?_
        have hxt := hx t
        have e1 : √(x t / ρ) * √(ρ * x t) = x t := by
          rw [← Real.sqrt_mul (by positivity)]
          have : x t / ρ * (ρ * x t) = x t ^ 2 := by field_simp
          rw [this, Real.sqrt_sq hxt.le]
        have e2 : √(ρ * x t) ^ 2 = ρ * x t := Real.sq_sqrt (by positivity)
        have e3 : √(x t / ρ) / L * (√(ρ * x t) / L) * u = u / L ^ 2 * x t := by
          calc _ = (√(x t / ρ) * √(ρ * x t)) * (u / L ^ 2) := by field_simp
            _ = _ := by rw [e1]; ring
        rw [e3, div_pow, e2]; unfold f; ring
      rw [h2]
      have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ L ^ 2)
      have e4 : L ^ 2 * (u / L ^ 2 * ∏ t ∈ Finset.range T, f ρ (u / L ^ 2 * x t)) =
          u * ∏ t ∈ Finset.range T, f ρ (u / L ^ 2 * x t) := by field_simp
      rw [e4] at h3
      refine h3.trans (le_of_eq ?_)
      have e5 : ((T:ℝ) ^ (-r)) ^ 2 = (T:ℝ) ^ (-(2 * r)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hT0.le]; congr 1; push_cast; ring
      rw [mul_pow, mul_pow, Real.sq_sqrt hC.le, e5]; ring)
  rw [gradNorm, pairNorm_eq, pairNorm_eq, G_skew hl hs]
  refine key.trans (le_of_eq ?_)
  show √C * L * (T:ℝ) ^ (-r) * ‖(WithLp.toLp 2 (z₀ - zs) : Z n m)‖ = _
  ring

theorem rate_mono {γ η : ℕ → ℝ} {L C r r' : ℝ} (hL : 0 < L) (hC : 0 < C) (hr : r' ≤ r)
    (h : HasRate γ η L C r) : HasRate γ η L C r' := by
  intro n m l hl hsm zs hs z₀ T hT
  refine (h n m l hl hsm zs hs z₀ T hT).trans ?_
  have : 0 ≤ pairNorm (z₀ - zs) := Real.sqrt_nonneg _
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hT) (by linarith)

theorem scalar_lower {L : ℝ} (hL : 0 < L) (γ η : ℝ) {T : ℕ} (hT : 1 ≤ T) :
    ∃ u, 0 < u ∧ u ≤ L ^ 2 ∧ L ^ 2 / (16 * T) ≤ u * ((1 - γ * η * u) ^ 2 + η ^ 2 * u) ^ T := by
  have hT1 : (1:ℝ) ≤ T := by exact_mod_cast hT
  have hT0 : (0:ℝ) < T := by linarith
  set g := γ * η with hg
  have hL2 : 0 < L ^ 2 := by positivity
  have base : L ^ 2 / (16 * T) ≤ L ^ 2 / 4 := by
    apply div_le_div_of_nonneg_left hL2.le (by norm_num); linarith
  -- small multiples keep a quarter
  have small : ∀ u, 0 < u → g * u ≤ 1 / (2 * T) → 1 / 4 ≤ ((1 - g * u) ^ 2 + η ^ 2 * u) ^ T := by
    intro u hu hgu
    have h2T : 1 / (2 * (T:ℝ)) ≤ 1 / 2 := by apply one_div_le_one_div_of_le <;> linarith
    have h1 := one_add_mul_le_pow (a := -(1 / (2 * (T:ℝ)))) (by linarith) T
    have h2 : 1 + (T:ℝ) * -(1 / (2 * (T:ℝ))) = 1 / 2 := by field_simp; norm_num
    rw [h2] at h1
    have h3 : (1 + -(1 / (2 * (T:ℝ)))) ^ 2 ≤ (1 - g * u) ^ 2 + η ^ 2 * u := by
      have : (1 + -(1 / (2 * (T:ℝ)))) ^ 2 ≤ (1 - g * u) ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 2
      have : 0 ≤ η ^ 2 * u := by positivity
      linarith
    calc (1:ℝ) / 4 = (1 / 2) ^ 2 := by norm_num
      _ ≤ ((1 + -(1 / (2 * (T:ℝ)))) ^ T) ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
      _ = ((1 + -(1 / (2 * (T:ℝ)))) ^ 2) ^ T := by rw [← pow_mul, ← pow_mul, mul_comm T 2]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) h3 T
  by_cases h1 : g * L ^ 2 ≤ 1 / (2 * T)
  · refine ⟨L ^ 2, hL2, le_rfl, base.trans ?_⟩
    have := mul_le_mul_of_nonneg_left (small _ hL2 h1) hL2.le
    linarith
  · push Not at h1
    have hg0 : 0 < g := by
      have : 0 < 1 / (2 * (T:ℝ)) := by positivity
      exact pos_of_mul_pos_left (this.trans h1) hL2.le
    by_cases h2 : 2 ≤ g * L ^ 2
    · refine ⟨L ^ 2, hL2, le_rfl, base.trans ?_⟩
      have h3 : 1 ≤ (1 - g * L ^ 2) ^ 2 + η ^ 2 * L ^ 2 := by
        have : 0 ≤ η ^ 2 * L ^ 2 := by positivity
        nlinarith
      have := mul_le_mul_of_nonneg_left (one_le_pow₀ h3 (n := T)) hL2.le
      linarith
    · push Not at h2
      refine ⟨1 / (2 * T * g), by positivity, ?_, ?_⟩
      · rw [div_le_iff₀ (by positivity)]
        rw [div_lt_iff₀ (by positivity)] at h1
        linarith
      · have h3 := small (1 / (2 * T * g)) (by positivity) (le_of_eq (by field_simp))
        have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 1 / (2 * T * g))
        refine le_trans ?_ h4
        rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith

theorem lower {L : ℝ} (hL : 0 < L) (γ η R : ℝ) (hR : 0 < R) {T : ℕ} (hT : 1 ≤ T) :
    ∃ l : E 1 → E 1 → ℝ, IsBiaffine l ∧ IsSmooth l L ∧ ∃ zs z₀, IsSaddle l zs ∧
        pairNorm (z₀ - zs) = R ∧
        1 / 4 * L * R * (T : ℝ) ^ (-(1 / 2) : ℝ) ≤
          gradNorm l (eg l (fun _ => γ) (fun _ => η) z₀ T) := by
  obtain ⟨u, hu, hu1, hu2⟩ := scalar_lower hL γ η hT
  have hT0 : (0:ℝ) < T := by exact_mod_cast hT
  set a := √u with ha
  have ha2 : a ^ 2 = u := Real.sq_sqrt hu.le
  set A : E 1 →L[ℝ] E 1 := a • ContinuousLinearMap.id ℝ (E 1) with hA
  set l : E 1 → E 1 → ℝ := fun x y => ⟪x, A y⟫ with hl
  have hla : ∀ x y, l x y = ⟪x, A y⟫ + ⟪(0 : E 1), y⟫ + ⟪x, (0 : E 1)⟫ + 0 := by intro x y; simp [hl]
  have hAd : ∀ x, ContinuousLinearMap.adjoint A x = a • x := by
    intro x
    refine ext_inner_right ℝ fun y => ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    simp [hA, inner_smul_left, inner_smul_right]
  have hss : ∀ v : Z 1 1, skew A (skew A v) = -(u • v) := by
    intro v
    apply (WithLp.ofLp_injective 2)
    simp only [skew, LinearMap.coe_mk, AddHom.coe_mk, hAd]
    rw [← ha2]
    ext1 <;> simp [hA, smul_smul, pow_two]
  have hn : ∀ v : Z 1 1, ‖skew A v‖ ≤ L * ‖v‖ := by
    intro v
    have h1 : ‖skew A v‖ ^ 2 = u * ‖v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, skew_skew, hss, inner_neg_right, neg_neg, inner_smul_right,
        real_inner_self_eq_norm_sq]
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [h1, mul_pow]
    exact mul_le_mul_of_nonneg_right hu1 (sq_nonneg _)
  have hsad : IsSaddle l 0 := by intro x y; simp [hl]
  refine ⟨l, ⟨A, 0, 0, 0, hla⟩, ?_, 0, (EuclideanSpace.single 0 R, 0), hsad, ?_, ?_⟩
  · intro z w
    rw [pairNorm_eq, pairNorm_eq, WithLp.toLp_sub, G_skew hla hsad, G_skew hla hsad, ← map_sub,
      ← WithLp.toLp_sub, sub_zero, sub_zero]
    exact hn _
  · simp [pairNorm, abs_of_pos hR, Real.sqrt_sq hR.le]
  · set z₀ : E 1 × E 1 := (EuclideanSpace.single 0 R, 0) with hz
    have hR0 : ‖(WithLp.toLp 2 (z₀ - 0) : Z 1 1)‖ = R := by
      rw [← pairNorm_eq]; simp [pairNorm, hz, abs_of_pos hR, Real.sqrt_sq hR.le]
    have key := norm_iter_eq (skew A) (skew_skew A) u hss (fun _ => γ) (fun _ => η)
      (fun t => WithLp.toLp 2 (eg l (fun _ => γ) (fun _ => η) z₀ t - 0))
      (fun t => eg_rec hla hsad _ _ z₀ t) T
    rw [gradNorm, pairNorm_eq, G_skew hla hsad]
    refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
    rw [key]
    have e0 : ‖(WithLp.toLp 2 (eg l (fun _ => γ) (fun _ => η) z₀ 0 - 0) : Z 1 1)‖ = R := hR0
    have e1 : ((T:ℝ) ^ (-(1 / 2) : ℝ)) ^ 2 = 1 / T := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hT0.le, one_div]
      norm_num [Real.rpow_neg_one]
    simp only [e0, Finset.prod_const, Finset.card_range]
    rw [mul_pow, mul_pow, mul_pow, e1]
    have := mul_le_mul_of_nonneg_right hu2 (sq_nonneg R)
    refine le_trans (le_of_eq ?_) this
    field_simp; norm_num

theorem exists_rate {ρ ρ' r : ℝ} (h0 : 0 < ρ) (hρ : ρ < ρ') (h2 : ρ' < 2) (hr : 1 / 2 < r) (hr1 : r ≤ 1)
    (hI : ∫ u in Set.Ioi 0, psi ρ' (1 / (2 * r)) u < 0) : ∃ C : ℝ, 0 < C ∧ ∃ x : ℕ → ℝ, (∀ t, 0 < x t) ∧
      ∀ L : ℝ, 0 < L → HasRate (fun t => √(x t / ρ) / L) (fun t => √(ρ * x t) / L) L C r := by
  obtain ⟨x, hx, C, hC, h⟩ := core h0 hρ h2 (s := 1 / (2 * r))
    (one_div_le_one_div_of_le (by linarith) (by linarith))
    (by rw [div_lt_one (by linarith)]; linarith) hI
  refine ⟨√C, Real.sqrt_pos.2 hC, x, hx, fun L hL => rate_of h0 hC x hx ?_ hL⟩
  intro v h1 h2 T hT
  have := h v h1 h2 T hT
  have e : -1 / (1 / (2 * r)) = -(2 * r) := by field_simp
  rwa [e] at this
end OMA.P_arxiv_2606_01764_c2

open OMA.P_arxiv_2606_01764_c2 OMA.S_arxiv_2606_01764_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2606_01764_c2.main := by
  refine ⟨⟨1 / 4, by norm_num, fun L hL γ η R hR T hT => lower hL γ η R hR hT⟩, ?_, ?_⟩
  · intro ε hε
    set r := max (2 / 3 - ε) (7 / 12) with hr
    have r1 : 7 / 12 ≤ r := le_max_right _ _
    have r2 : r < 2 / 3 := max_lt (by linarith) (by norm_num)
    obtain ⟨ρ', a1, a2, hI⟩ := single_neg (s := 1 / (2 * r))
      (by rw [div_lt_div_iff₀ (by norm_num) (by linarith)]; linarith)
      (by rw [div_lt_one (by linarith)]; linarith)
    obtain ⟨C, hC, x, hx, h⟩ := exists_rate one_pos a1 a2 (by linarith) (by linarith) hI
    refine ⟨C, hC, fun L hL => ⟨fun t => √(x t) / L, fun t => ?_, ?_⟩⟩
    · have := hx t; positivity
    · have := h L hL
      simp only [div_one, one_mul] at this
      exact rate_mono hL hC (le_max_left _ _) this
  · intro ε hε
    set r := max (1 - ε) (3 / 4) with hr
    have r1 : 3 / 4 ≤ r := le_max_right _ _
    have r2 : r < 1 := max_lt (by linarith) (by norm_num)
    obtain ⟨ρ', a1, a2, hI⟩ := double_neg (s := 1 / (2 * r))
      (by rw [div_lt_div_iff₀ (by norm_num) (by linarith)]; linarith)
      (by rw [div_lt_one (by linarith)]; linarith)
    obtain ⟨C, hC, x, hx, h⟩ := exists_rate (ρ := ρ' / 2) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) hI
    refine ⟨C, hC, fun L hL => ⟨_, _, fun t => ?_, rate_mono hL hC (le_max_left _ _) (h L hL)⟩⟩
    have := hx t
    constructor <;> positivity
