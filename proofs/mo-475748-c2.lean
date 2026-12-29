import OMAStatements.S_mo_475748_c2

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator

namespace OMA.P_mo_475748_c2

open OMA.S_mo_475748_c2

lemma entry_le {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) (j : Fin k) : M j j ≤ ‖M‖ := by
  have h := inner_toEuclideanCLM M (EuclideanSpace.single j 1) (EuclideanSpace.single j 1)
  have h2 : (EuclideanSpace.single j (1:ℝ)).ofLp ⬝ᵥ M *ᵥ (EuclideanSpace.single j (1:ℝ)).ofLp
      = M j j := by simp
  rw [h2] at h
  rw [← h, ← l2_opNorm_toEuclideanCLM (𝕜 := ℝ) M]
  refine (real_inner_le_norm _ _).trans ?_
  have h3 := (toEuclideanCLM (𝕜 := ℝ) M).le_opNorm (EuclideanSpace.single j (1:ℝ))
  simpa using h3

lemma trace_eq {n k : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin k)) :
    ∑ j, fourthOrderSum a j j = ∑ i, (‖a i‖ ^ 2) ^ 2 := by
  unfold fourthOrderSum
  simp only [Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum, sq (‖a i‖ ^ 2)]
  congr 1
  rw [EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_congr rfl fun j _ => (sq _).symm

lemma sq_sum_le {n k : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin k)) :
    (∑ i, ‖a i‖ ^ 2) ^ 2 ≤ n * (k * ‖fourthOrderSum a‖) := by
  have h1 : (∑ i, ‖a i‖ ^ 2) ^ 2 ≤ n * ∑ i, (‖a i‖ ^ 2) ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => ‖a i‖ ^ 2)
  have h2 : ∑ j, fourthOrderSum a j j ≤ k * ‖fourthOrderSum a‖ := by
    simpa using Finset.sum_le_sum (s := Finset.univ) fun (j : Fin k) _ => entry_le (fourthOrderSum a) j
  rw [trace_eq] at h2
  exact h1.trans (by gcongr)

lemma memLp_sq {k : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin k))) [IsGaussian μ] :
    MemLp (fun x => ‖x‖ ^ 2) 2 μ := by
  rw [memLp_two_iff_integrable_sq (by fun_prop)]
  have h := (IsGaussian.memLp_id μ 4 (by simp)).integrable_norm_pow (p := 4) (by norm_num)
  refine h.congr (ae_of_all _ fun x => ?_)
  simp only [id]
  ring

lemma mean_sq {k : ℕ} {L : ℝ} (hL : 0 < L) :
    ∫ x, ‖x‖ ^ 2 ∂(multivariateGaussian 0 (diagonal fun _ : Fin k => L)) = k * L := by
  have hS : (diagonal fun _ : Fin k => L).PosSemidef := by
    rw [posSemidef_diagonal_iff]; exact fun _ => hL.le
  set μ := multivariateGaussian 0 (diagonal fun _ : Fin k => L) with hμ
  have hm : ∀ j : Fin k, MemLp (fun x : EuclideanSpace ℝ (Fin k) => x.ofLp j) 2 μ := fun j =>
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ).comp_memLp'
      (IsGaussian.memLp_id μ 2 (by simp))
  have h0 : ∀ j : Fin k, ∫ x, x.ofLp j ∂μ = 0 := by
    intro j
    have h := (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ).integral_comp_comm
      ((IsGaussian.memLp_id μ 1 (by simp)).integrable le_rfl)
    simp only [id] at h
    rw [hμ, integral_id_multivariateGaussian] at h
    simpa using h
  have h2 : ∀ j : Fin k, ∫ x, x.ofLp j ^ 2 ∂μ = L := by
    intro j
    have h := variance_eval_multivariateGaussian (μ := 0) hS j
    rw [← hμ, variance_of_integral_eq_zero (hm j).aemeasurable (h0 j)] at h
    simpa using h
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  rw [integral_finsetSum _ fun j _ => (hm j).integrable_sq]
  simp [h2]

lemma prob_le {n k : ℕ} {L c₁ : ℝ} (hL : 0 < L) (hn : 0 < n) (hk : 0 < k) (hc : 4 * c₁ ≤ k * L) :
    (sampleLaw n fun _ : Fin k => L).real {a | ‖fourthOrderSum a‖ ≤ c₁ * n * L} ≤
      4 * Var[fun x => ‖x‖ ^ 2; multivariateGaussian 0 (diagonal fun _ : Fin k => L)]
        / (k * L) ^ 2 / n := by
  unfold sampleLaw
  set μ := multivariateGaussian 0 (diagonal fun _ : Fin k => L) with hμ
  set V := Var[fun x => ‖x‖ ^ 2; μ] with hV
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hM := memLp_sq μ
  have hcomp : ∀ i : Fin n, MemLp (fun a : Fin n → EuclideanSpace ℝ (Fin k) => ‖a i‖ ^ 2) 2
      (Measure.pi fun _ => μ) := fun i =>
    hM.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n => μ) i)
  have hvar : Var[∑ i, fun a : Fin n → EuclideanSpace ℝ (Fin k) => ‖a i‖ ^ 2;
      Measure.pi fun _ => μ] = n * V := by
    have h := variance_sum_pi (μ := fun _ : Fin n => μ) (X := fun _ x => ‖x‖ ^ 2) fun _ => hM
    rw [h]; simp [hV]
  have hsum : MemLp (∑ i, fun a : Fin n → EuclideanSpace ℝ (Fin k) => ‖a i‖ ^ 2) 2
      (Measure.pi fun _ => μ) := memLp_finsetSum' _ fun i _ => hcomp i
  have hmean : ∫ a, (∑ i, fun a : Fin n → EuclideanSpace ℝ (Fin k) => ‖a i‖ ^ 2) a
      ∂(Measure.pi fun _ => μ) = n * (k * L) := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ fun i _ => (hcomp i).integrable (by norm_num)]
    have : ∀ i : Fin n, ∫ a : Fin n → EuclideanSpace ℝ (Fin k), ‖a i‖ ^ 2
        ∂(Measure.pi fun _ => μ) = k * L := by
      intro i
      rw [integral_comp_eval (μ := fun _ : Fin n => μ) (f := fun x => ‖x‖ ^ 2)
        hM.aestronglyMeasurable, hμ, mean_sq hL]
    simp [this]
  have hpos : 0 < (n:ℝ) * (k * L) / 2 := by positivity
  have hch := meas_ge_le_variance_div_sq hsum hpos
  rw [hmean, hvar] at hch
  have hV0 : 0 ≤ V := variance_nonneg _ _
  have hsub : {a : Fin n → EuclideanSpace ℝ (Fin k) | ‖fourthOrderSum a‖ ≤ c₁ * n * L} ⊆
      {a | (n:ℝ) * (k * L) / 2 ≤
        |(∑ i, fun a : Fin n → EuclideanSpace ℝ (Fin k) => ‖a i‖ ^ 2) a - n * (k * L)|} := by
    intro a ha
    simp only [Set.mem_ofPred_eq, Finset.sum_apply] at ha ⊢
    have h1 := sq_sum_le a
    have h2 : (∑ i, ‖a i‖ ^ 2) ^ 2 ≤ ((n:ℝ) * (k * L) / 2) ^ 2 := by
      calc _ ≤ (n:ℝ) * (k * ‖fourthOrderSum a‖) := h1
        _ ≤ n * (k * (c₁ * n * L)) := by gcongr
        _ = (n ^ 2 * (k * L) / 4) * (4 * c₁) := by ring
        _ ≤ (n ^ 2 * (k * L) / 4) * (k * L) := by gcongr
        _ = _ := by ring
    have h3 := abs_le_of_sq_le_sq h2 hpos.le
    have h4 := (le_abs_self _).trans h3
    rw [abs_sub_comm]
    exact le_trans (by linarith) (le_abs_self _)
  have hfin := (measure_mono hsub).trans hch
  refine (ENNReal.toReal_le_of_le_ofReal (by positivity) hfin).trans (le_of_eq ?_)
  field_simp
  ring

lemma key {L K : ℝ} (hL : 0 < L) (hK : 0 < K) : ¬ ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∃ N : ℕ,
      ∀ n k : ℕ, N ≤ n → 0 < n → 0 < k → (k : ℝ) ≤ K * n → BoundAt L c₁ c₂ n k := by
  rintro ⟨c₁, c₂, h1, h2, N, h⟩
  obtain ⟨k, hk⟩ := exists_nat_ge (4 * c₁ / L)
  have hk0 : 0 < k := by
    have : (0:ℝ) < k := lt_of_lt_of_le (by positivity) hk
    exact_mod_cast this
  rw [div_le_iff₀ hL] at hk
  set A := 4 * Var[fun x => ‖x‖ ^ 2; multivariateGaussian 0 (diagonal fun _ : Fin k => L)]
        / (k * L) ^ 2 with hA
  obtain ⟨n₁, hn₁⟩ := exists_nat_gt (A / c₂)
  obtain ⟨n₂, hn₂⟩ := exists_nat_ge (k / K)
  set n := N + n₁ + n₂ + 1 with hn
  have hn0 : 0 < n := by omega
  have hn0' : (0:ℝ) < n := by exact_mod_cast hn0
  have e1 : (n₁:ℝ) ≤ n := by exact_mod_cast (by omega : n₁ ≤ n)
  have e2 : (n₂:ℝ) ≤ n := by exact_mod_cast (by omega : n₂ ≤ n)
  have hkn : (k:ℝ) ≤ K * n := by
    rw [div_le_iff₀ hK] at hn₂
    nlinarith
  have hb := h n k (by omega) hn0 hk0 hkn hk0 (fun _ => L) antitone_const (fun _ => hL.le) rfl
  have hp := hb.trans (prob_le hL hn0 hk0 hk)
  rw [← hA, le_div_iff₀ hn0'] at hp
  rw [div_lt_iff₀ h2] at hn₁
  nlinarith

end OMA.P_mo_475748_c2

theorem OMA.solution : type_of% @OMA.S_mo_475748_c2.main := by
  refine ⟨fun L hL => ?_, fun L K hL hK => OMA.P_mo_475748_c2.key hL hK⟩
  rintro ⟨c₁, c₂, h1, h2, h⟩
  exact OMA.P_mo_475748_c2.key hL one_pos
    ⟨c₁, c₂, h1, h2, 0, fun n k _ hn hk _ => h n k hn hk⟩
