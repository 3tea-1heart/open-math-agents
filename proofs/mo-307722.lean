import OMAStatements.S_mo_307722
import Mathlib

-- Problem: A relative Kuiper theorem
-- Upstream: formal-conjectures statements/mo-307722.lean:0

open OMA.S_mo_307722
open Filter Set TopologicalSpace
open scoped Topology
namespace OMA.RelativeCounterexample
abbrev L := ↥(lp (fun _ : ℕ => ℝ) 2)
abbrev P (n : ℕ) := Fin (n+1) → ℝ

noncomputable def diagonal (a : ℕ → ℝ) (C : ℝ) (ha : ∀ k, ‖a k‖ ≤ C) : L →L[ℝ] L := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (ha 0)
  have hh (x : L) (k : ℕ) : ‖a k * x k‖ ≤ ‖C * x k‖ := by
    rw [norm_mul, norm_mul, Real.norm_of_nonneg hC]
    exact mul_le_mul_of_nonneg_right (ha k) (norm_nonneg _)
  have hmem (x : L) : Memℓp (fun k => a k * x k) 2 := (lp.memℓp (C • x)).mono' (hh x)
  let f : L →ₗ[ℝ] L :=
    { toFun := fun x => ⟨_, hmem x⟩
      map_add' := by intro x y; ext k; change a k * (x k + y k) = _; rw [mul_add]; rfl
      map_smul' := by intro c x; ext k; change a k * (c * x k) = c * (a k * x k); ring }
  refine f.mkContinuous C (fun x => ?_)
  calc
    ‖f x‖ ≤ ‖C • x‖ := lp.norm_mono (by norm_num : (2 : ENNReal) ≠ 0) (hh x)
    _ = C * ‖x‖ := by rw [norm_smul, Real.norm_of_nonneg hC]

@[simp] lemma diagonal_apply (a : ℕ → ℝ) (C : ℝ) (ha : ∀ k, ‖a k‖ ≤ C) (x : L) (k : ℕ) :
    diagonal a C ha x k = a k * x k := rfl

lemma diagonal_norm (a : ℕ → ℝ) (C : ℝ) (ha : ∀ k, ‖a k‖ ≤ C) : ‖diagonal a C ha‖ ≤ C := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (ha 0)
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro x
  calc
    ‖diagonal a C ha x‖ ≤ ‖C • x‖ := by
      apply lp.norm_mono (by norm_num : (2 : ENNReal) ≠ 0)
      intro k
      change ‖a k * x k‖ ≤ ‖C * x k‖
      rw [norm_mul, norm_mul, Real.norm_of_nonneg hC]
      exact mul_le_mul_of_nonneg_right (ha k) (norm_nonneg _)
    _ = C * ‖x‖ := by rw [norm_smul, Real.norm_of_nonneg hC]

noncomputable def weight (n : ℕ) : ℝ := (1 / 2) ^ (n * n)
lemma weight_pos (n : ℕ) : 0 < weight n := by unfold weight; positivity
lemma weight_anti : Antitone weight := by
  intro m n h
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.mul_le_mul h h)
lemma weight_step (n : ℕ) : weight (n+1) = weight n * (1/2 : ℝ) ^ (2*n+1) := by
  unfold weight
  rw [← pow_add]
  congr 1
  ring
noncomputable def inclusion : L →L[ℝ] L :=
  diagonal weight 1 (fun k => by
    rw [Real.norm_of_nonneg (weight_pos k).le]
    simpa [weight] using weight_anti (Nat.zero_le k))

@[simp] lemma inclusion_apply (x : L) (k : ℕ) : inclusion x k = weight k * x k := rfl

lemma inclusion_inj : Function.Injective inclusion := by
  intro x y h
  ext k
  have hk := congrArg (fun z : L => z k) h
  simp only [inclusion_apply] at hk
  exact mul_left_cancel₀ (weight_pos k).ne' hk

noncomputable def insertPrefix (n : ℕ) : P n →L[ℝ] L :=
  ∑ i : Fin (n+1), (lp.singleContinuousLinearMap ℝ (fun _ : ℕ => ℝ) 2 i.val).comp
    (ContinuousLinearMap.proj i)
noncomputable def restrictPrefix (n : ℕ) : L →L[ℝ] P n :=
  ContinuousLinearMap.pi (fun i : Fin (n+1) => lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 i.val)
@[simp] lemma restrictPrefix_apply (n : ℕ) (x : L) (i : Fin (n+1)) :
    restrictPrefix n x i = x i.val := rfl

lemma insertPrefix_apply (n : ℕ) (x : P n) (k : ℕ) :
    insertPrefix n x k = if h : k ≤ n then x ⟨k, by omega⟩ else 0 := by
  classical
  simp only [insertPrefix, sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, lp.singleContinuousLinearMap_apply, lp.coeFn_sum, Finset.sum_apply,
    lp.single_apply, Pi.single_apply]
  split_ifs
  · rw [Finset.sum_eq_single (⟨k, by omega⟩ : Fin (n+1))]
    · simp
    · intro i hi hne
      have hh : (i : ℕ) ≠ k := fun e => hne (Fin.ext e)
      simp [Ne.symm hh]
    · simp
  · apply Finset.sum_eq_zero
    intro i hi
    have hh : (i : ℕ) ≠ k := by omega
    simp [Ne.symm hh]

lemma restrict_insert (n : ℕ) (x : P n) : restrictPrefix n (insertPrefix n x) = x := by
  funext i
  have hi : i.val ≤ n := by omega
  simp [insertPrefix_apply, hi]

lemma insert_restrict (n : ℕ) (x : L) (h : ∀ k, n < k → x k = 0) :
    insertPrefix n (restrictPrefix n x) = x := by
  ext k
  by_cases hk : k ≤ n
  · simp [insertPrefix_apply, hk]
  · simp [insertPrefix_apply, hk, h k (by omega)]

noncomputable def liftPrefix (n : ℕ) : L →L[ℝ] L :=
  diagonal (fun k => if k ≤ n then (weight k)⁻¹ else 0) (weight n)⁻¹ (by
    intro k
    split_ifs with h
    · rw [Real.norm_of_nonneg (inv_nonneg.mpr (weight_pos k).le)]
      exact (inv_le_inv₀ (weight_pos k) (weight_pos n)).2 (weight_anti h)
    · simpa using inv_nonneg.mpr (weight_pos n).le)

lemma lift_norm (n : ℕ) : ‖liftPrefix n‖ ≤ (weight n)⁻¹ := diagonal_norm _ _ _

lemma inclusion_lift (n : ℕ) (x : L) (h : ∀ k, n < k → x k = 0) :
    inclusion (liftPrefix n x) = x := by
  ext k
  by_cases hk : k ≤ n
  · simp [liftPrefix, hk, (weight_pos k).ne']
  · simp [liftPrefix, hk, h k (by omega)]

lemma dense_of_supported (s : Set L)
    (hs : ∀ (x : L) (n : ℕ), (∀ k, n < k → x k = 0) → x ∈ s) : Dense s := by
  intro x
  apply mem_closure_of_tendsto (lp.hasSum_single (by norm_num : (2 : ENNReal) ≠ ⊤) x)
  apply Eventually.of_forall
  intro t
  apply hs _ (t.sup id)
  intro k hk
  rw [lp.coeFn_sum, Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro i hi
  have hle : i ≤ t.sup id := Finset.le_sup (f := id) hi
  have hne : i ≠ k := by omega
  simp [lp.single_apply, Ne.symm hne]

lemma inclusion_dense : DenseRange inclusion :=
  dense_of_supported _ (fun x n hx => ⟨liftPrefix n x, inclusion_lift n x hx⟩)

lemma separable : SeparableSpace L := by
  have hd : Dense (⋃ n : ℕ, range (insertPrefix n)) :=
    dense_of_supported _ (fun x n hx => mem_iUnion.mpr ⟨n, restrictPrefix n x, insert_restrict n x hx⟩)
  exact hd.isSeparable_iff.mp (IsSeparable.iUnion (fun n => isSeparable_range (insertPrefix n).continuous))

lemma infinite_dim : ¬ FiniteDimensional ℝ L := by
  intro hf
  let n := Module.finrank ℝ L
  have hh := LinearMap.finrank_le_finrank_of_injective (f := (insertPrefix n).toLinearMap)
    (Function.LeftInverse.injective (restrict_insert n))
  simp [P, Module.finrank_fintype_fun_eq_card] at hh
  omega

noncomputable def tailIncl (n : ℕ) : L →L[ℝ] L :=
  diagonal (fun k => if n < k then weight k else 0) (weight (n+1)) (by
    intro k
    split_ifs with h
    · rw [Real.norm_of_nonneg (weight_pos k).le]
      exact weight_anti h
    · simpa using (weight_pos (n+1)).le)

lemma tail_norm (n : ℕ) : ‖tailIncl n‖ ≤ weight (n+1) := diagonal_norm _ _ _

lemma inclusion_compact : IsCompactOperator inclusion := by
  let F := fun n => (insertPrefix n).comp ((restrictPrefix n).comp inclusion)
  have hF : ∀ n, IsCompactOperator (F n) := fun n =>
    (isCompactOperator_of_locallyCompactSpace_rng (insertPrefix n)).comp_clm _
  have hdiff (n : ℕ) : inclusion - F n = tailIncl n := by
    ext x k
    change inclusion x k - insertPrefix n (restrictPrefix n (inclusion x)) k = _
    by_cases hk : k ≤ n
    · simp [insertPrefix_apply, hk, tailIncl, show ¬ n < k by omega]
    · simp [insertPrefix_apply, hk, tailIncl, show n < k by omega]
  have h : Tendsto F atTop (𝓝 inclusion) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num : (1/2 : ℝ) < 1)) ε hε
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_comm, dist_eq_norm, hdiff]
    apply (tail_norm n).trans_lt
    calc
      weight (n+1) ≤ (1/2 : ℝ)^n := by
        unfold weight
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by nlinarith)
      _ < ε := by
        simpa only [dist_zero_right, Real.norm_of_nonneg (by positivity : 0 ≤ (1/2 : ℝ)^n)] using hN n hn
  exact (isClosed_setOfPred_isCompactOperator (σ₁₂ := RingHom.id ℝ)).mem_of_tendsto h (Eventually.of_forall hF)

noncomputable def scalar (j : L →L[ℝ] L) (s : ℝ) (hs : s * s = 1) (hn : ‖s‖ = 1) : RelativeGroup j := by
  let f : L →L[ℝ] L := s • ContinuousLinearMap.id ℝ L
  have hff : Function.Involutive f := by
    intro x
    change s • (s • x) = x
    rw [smul_smul, hs, one_smul]
  refine ⟨(f, f), ?_, hff.surjective, ⟨hff.injective, hff.surjective⟩, ?_⟩
  · apply Isometry.of_dist_eq
    intro x y
    change dist (s • x) (s • y) = _
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, hn, one_mul]
  · ext x k
    change (s • j x : L) k = j (s • x) k
    rw [j.map_smul]

noncomputable def compress {j : L →L[ℝ] L} (n : ℕ) (u : RelativeGroup j) : P n →L[ℝ] P n :=
  (restrictPrefix n).comp (u.val.1.comp (insertPrefix n))

lemma compress_inj (n : ℕ) (u : RelativeGroup inclusion)
    (hsmall : (1/2 : ℝ)^(2*n+1) * ‖u.val.2‖ < 1) : Function.Injective (compress n u) := by
  apply (compress n u).toLinearMap.ker_eq_bot.1
  apply LinearMap.ker_eq_bot'.2
  intro x hzero
  let z := insertPrefix n x
  let y := liftPrefix n z
  have hJ : inclusion y = z := inclusion_lift n z (fun k hk => by
    simp [z, insertPrefix_apply, show ¬ k ≤ n by omega])
  have hU : u.val.1 z = inclusion (u.val.2 y) := hJ ▸ DFunLike.congr_fun u.property.2.2.2 y
  have ht : u.val.1 z = tailIncl n (u.val.2 y) := by
    ext k
    by_cases hk : n < k
    · rw [hU]; simp [tailIncl, hk]
    · have hh := congrFun hzero (⟨k, by omega⟩ : Fin (n+1))
      change u.val.1 z k = 0 at hh
      simp [tailIncl, hk, hh]
  have hz : ‖z‖ ≤ ((1/2 : ℝ)^(2*n+1) * ‖u.val.2‖) * ‖z‖ := by
    calc
      ‖z‖ = ‖u.val.1 z‖ := by
        symm
        simpa only [map_zero, dist_zero_right] using u.property.1.dist_eq z 0
      _ = ‖tailIncl n (u.val.2 y)‖ := congrArg norm ht
      _ ≤ weight (n+1) * ‖u.val.2 y‖ :=
        ((tailIncl n).le_opNorm _).trans (mul_le_mul_of_nonneg_right (tail_norm n) (norm_nonneg _))
      _ ≤ weight (n+1) * (‖u.val.2‖ * ‖y‖) :=
        mul_le_mul_of_nonneg_left (u.val.2.le_opNorm y) (weight_pos _).le
      _ ≤ weight (n+1) * (‖u.val.2‖ * ((weight n)⁻¹ * ‖z‖)) := by
        apply mul_le_mul_of_nonneg_left _ (weight_pos _).le
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        exact ((liftPrefix n).le_opNorm z).trans (mul_le_mul_of_nonneg_right (lift_norm n) (norm_nonneg _))
      _ = _ := by rw [weight_step]; field_simp [(weight_pos n).ne']
  have hz0 : z = 0 := by
    by_contra h
    have hpos := norm_pos_iff.mpr h
    nlinarith [mul_lt_mul_of_pos_right hsmall hpos]
  simpa [z, restrict_insert] using congrArg (restrictPrefix n) hz0

lemma det_cont {j : L →L[ℝ] L} (n : ℕ) :
    Continuous (fun u : RelativeGroup j => LinearMap.det (compress n u).toLinearMap) := by
  let b := Pi.basisFun ℝ (Fin (n+1))
  simp only [← LinearMap.det_toMatrix b]
  apply Continuous.matrix_det
  apply continuous_pi
  intro i
  apply continuous_pi
  intro k
  simp only [LinearMap.toMatrix_apply]
  change Continuous (fun u : RelativeGroup j => restrictPrefix n (u.val.1 (insertPrefix n (b k))) i)
  exact (continuous_apply i).comp ((restrictPrefix n).continuous.comp
    ((ContinuousLinearMap.apply ℝ L (insertPrefix n (b k))).continuous.comp
      (continuous_fst.comp continuous_subtype_val)))

lemma det_nz (n : ℕ) (f : P n →ₗ[ℝ] P n) (hi : Function.Injective f) : LinearMap.det f ≠ 0 := by
  intro h
  exact (LinearMap.det_eq_zero_iff_ker_ne_bot.mp h) (LinearMap.ker_eq_bot.mpr hi)

lemma det_scalar {j : L →L[ℝ] L} (n : ℕ) (s : ℝ) (hs : s * s = 1) (hn : ‖s‖ = 1) :
    LinearMap.det (compress n (scalar j s hs hn)).toLinearMap = s^(n+1) := by
  have h : (compress n (scalar j s hs hn)).toLinearMap = s • LinearMap.id := by
    apply LinearMap.ext
    intro x
    change restrictPrefix n (s • insertPrefix n x) = s • x
    rw [(restrictPrefix n).map_smul, restrict_insert]
  rw [h]
  simp [P, Module.finrank_fintype_fun_eq_card]

lemma no_path : ¬ PathConnectedSpace (RelativeGroup inclusion) := by
  intro hp
  let positive := scalar inclusion 1 (by norm_num) (by norm_num)
  let negative := scalar inclusion (-1) (by norm_num) (by norm_num)
  obtain ⟨p⟩ := PathConnectedSpace.joined negative positive
  have hc : Continuous (fun t => ‖(p t).val.2‖) :=
    (continuous_snd.comp (continuous_subtype_val.comp p.continuous)).norm
  obtain ⟨B, hB⟩ := (isCompact_range hc).bddAbove
  let C := max B 1
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right ..)
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr hC) (by norm_num : (1/2 : ℝ) < 1)
  let n := 2*m
  have hb (t : unitInterval) : ‖(p t).val.2‖ ≤ C := (hB ⟨t, rfl⟩).trans (le_max_left ..)
  have hsmall (t : unitInterval) : (1/2 : ℝ)^(2*n+1) * ‖(p t).val.2‖ < 1 := by
    calc
      _ ≤ (1/2 : ℝ)^m * C := mul_le_mul
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by dsimp [n]; omega))
        (hb t) (norm_nonneg _) (by positivity)
      _ < 1 := (lt_div_iff₀ hC).mp (by simpa only [one_div] using hm)
  let d := fun t => LinearMap.det (compress n (p t)).toLinearMap
  have hd : Continuous d := (det_cont n).comp p.continuous
  have h₀ : d 0 = -1 := by
    dsimp only [d]
    rw [p.source, det_scalar]
    simp [n, pow_add, pow_mul]
  have h₁ : d 1 = 1 := by
    dsimp only [d]
    rw [p.target, det_scalar]
    simp
  obtain ⟨t, ht⟩ := intermediate_value_univ (0 : unitInterval) 1 hd
    (show (0 : ℝ) ∈ Icc (d 0) (d 1) by rw [h₀, h₁]; norm_num)
  exact det_nz n _ (compress_inj n (p t) (hsmall t)) ht
end OMA.RelativeCounterexample

open OMA.RelativeCounterexample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_307722.main) := by
  intro h
  let _ : SeparableSpace L := separable
  exact no_path (h L L infinite_dim inclusion inclusion_inj inclusion_dense inclusion_compact)