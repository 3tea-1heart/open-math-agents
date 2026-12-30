import OMAStatements.S_arxiv_2405_18079_c2
import Mathlib
namespace OMA.P_arxiv_2405_18079_c2
open MeasureTheory Filter Asymptotics Topology
open OMA.S_arxiv_2405_18079_c2

/-- product functions -/
noncomputable def prodF {n : ℕ} (f : Fin n → ℝ → ℝ) (x : E n) : ℝ := ∏ j, f j (x j)

lemma grad_apply {n : ℕ} (φ : E n → ℝ) (x : E n) (i : Fin n) :
    gradient φ x i = fderiv ℝ φ x (EuclideanSpace.single i 1) := by
  rw [← inner_gradient_left, EuclideanSpace.inner_single_right]; simp

lemma contDiff_prodF {n : ℕ} {f : Fin n → ℝ → ℝ} (hf : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (f j)) :
    ContDiff ℝ (⊤ : ℕ∞) (prodF f) := by
  unfold prodF
  apply contDiff_prod
  intro j _
  exact (hf j).comp (by fun_prop)

lemma prodF_update {n : ℕ} (f : Fin n → ℝ → ℝ) (i : Fin n) (g : ℝ → ℝ) (x : E n) :
    prodF (Function.update f i g) x = g (x i) * ∏ j ∈ Finset.univ.erase i, f j (x j) := by
  unfold prodF
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

lemma grad_prodF {n : ℕ} {f : Fin n → ℝ → ℝ} (hf : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (f j)) (x : E n) (i : Fin n) :
    gradient (prodF f) x i = prodF (Function.update f i (deriv (f i))) x := by
  classical
  rw [grad_apply, prodF_update]
  have h1 : ∀ j ∈ (Finset.univ : Finset (Fin n)), HasFDerivAt (fun x : E n => f j (x j))
      ((deriv (f j) (x j)) • (EuclideanSpace.proj j : E n →L[ℝ] ℝ)) x := by
    intro j _
    have h2 : HasDerivAt (f j) (deriv (f j) (x j)) (x j) :=
      ((hf j).differentiable (by simp) (x j)).hasDerivAt
    exact h2.comp_hasFDerivAt x (EuclideanSpace.proj j : E n →L[ℝ] ℝ).hasFDerivAt
  have h3 := HasFDerivAt.finsetProd h1
  have h4 : prodF f = fun x : E n => ∏ j, f j (x j) := rfl
  have h5 := h3.fderiv
  rw [h4]
  rw [h5]
  simp only [sum_apply, smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · simp [mul_comm]
  · intro j _ hj
    simp [hj]
  · simp

/-- the profile -/
noncomputable def eta (t : ℝ) : ℝ := Real.smoothTransition (t - 1)

lemma eta_smooth : ContDiff ℝ (⊤ : ℕ∞) eta := by
  unfold eta
  exact Real.smoothTransition.contDiff.comp (by fun_prop)

lemma eta_abs (t : ℝ) : |eta t| ≤ 1 := by
  unfold eta; rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]; exact Real.smoothTransition.le_one _

lemma eta_zero {t : ℝ} (h : t ≤ 1) : eta t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
lemma eta_one {t : ℝ} (h : 2 ≤ t) : eta t = 1 := Real.smoothTransition.one_of_one_le (by linarith)

lemma eta_deriv : ∃ M, ∀ t, |t * deriv eta t| ≤ M := by
  have hc : Continuous (fun t => |t * deriv eta t|) := by
    have := eta_smooth.continuous_deriv (by simp)
    fun_prop
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 3)).bddAbove_image hc.continuousOn
  refine ⟨max M 0, fun t => ?_⟩
  by_cases h : t ∈ Set.Icc (0:ℝ) 3
  · exact le_max_of_le_left (hM ⟨t, h, rfl⟩)
  · have : deriv eta t = 0 := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at h
      rcases h with h | h
      · have : eta =ᶠ[𝓝 t] fun _ => 0 := by
          filter_upwards [Iio_mem_nhds (show t < 1 by linarith)] with y hy using eta_zero (le_of_lt hy)
        rw [this.deriv_eq]; simp
      · have : eta =ᶠ[𝓝 t] fun _ => 1 := by
          filter_upwards [Ioi_mem_nhds (show 2 < t by linarith)] with y hy using eta_one (le_of_lt hy)
        rw [this.deriv_eq]; simp
    rw [this]; simp

/-- one dimensional cut-off -/
noncomputable def cut (a : ℝ) (k : ℕ) (x : ℝ) : ℝ := eta ((k+1) * x) * eta ((k+1) * (a - x))

lemma cut_smooth (a : ℝ) (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (cut a k) := by
  unfold cut
  exact (eta_smooth.comp (by fun_prop)).mul (eta_smooth.comp (by fun_prop))

lemma cut_abs (a : ℝ) (k : ℕ) (x : ℝ) : |cut a k x| ≤ 1 := by
  unfold cut; rw [abs_mul]; exact mul_le_one₀ (eta_abs _) (abs_nonneg _) (eta_abs _)

lemma cut_supp (a : ℝ) (k : ℕ) (x : ℝ) (h : cut a k x ≠ 0) :
    x ∈ Set.Icc (1/((k:ℝ)+1)) (a - 1/((k:ℝ)+1)) := by
  have hk : (0:ℝ) < k+1 := by positivity
  constructor
  · by_contra hc
    push Not at hc
    apply h
    unfold cut
    rw [eta_zero, zero_mul]
    rw [lt_div_iff₀ hk] at hc; linarith
  · by_contra hc
    push Not at hc
    apply h
    unfold cut
    rw [eta_zero (t := (k+1) * (a-x)), mul_zero]
    have : a - x < 1/((k:ℝ)+1) := by linarith
    rw [lt_div_iff₀ hk] at this; linarith

lemma cut_event (a : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo 0 a) : ∀ᶠ k : ℕ in atTop, cut a k =ᶠ[𝓝 x] fun _ => 1 := by
  obtain ⟨h1, h2⟩ := hx
  set δ := min (x/2) ((a-x)/2) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (by linarith)
  obtain ⟨N, hN⟩ := exists_nat_ge (2/δ)
  filter_upwards [eventually_ge_atTop N] with k hk
  have hk' : 2/δ ≤ (k:ℝ) + 1 := by
    have : (N:ℝ) ≤ k := by exact_mod_cast hk
    linarith
  rw [div_le_iff₀ hδ0] at hk'
  filter_upwards [Ioo_mem_nhds (show x/2 < x by linarith) (show x < x + (a-x)/2 by linarith)] with y hy
  have a1 : δ ≤ y := (min_le_left _ _).trans hy.1.le
  have a2 : δ ≤ a - y := (min_le_right _ _).trans (by linarith [hy.2])
  have hk0 : (0:ℝ) < k+1 := by positivity
  unfold cut
  rw [eta_one, eta_one, mul_one] <;> nlinarith

lemma cut_deriv (a : ℝ) : ∃ M, ∀ k : ℕ, ∀ x ∈ Set.Ioo 0 a, |deriv (cut a k) x| * min x (a-x) ≤ M := by
  obtain ⟨M, hM⟩ := eta_deriv
  refine ⟨2*M, fun k x hx => ?_⟩
  have hk0 : (0:ℝ) < k+1 := by positivity
  have hd : ∀ t, HasDerivAt eta (deriv eta t) t := fun t =>
    (eta_smooth.differentiable (by simp) t).hasDerivAt
  have e1 : HasDerivAt (fun x => eta ((k+1) * x)) (deriv eta ((k+1)*x) * (k+1)) x := by
    have := (hd ((k+1)*x)).comp x ((hasDerivAt_id x).const_mul ((k:ℝ)+1))
    simpa [Function.comp_def] using this
  have e2 : HasDerivAt (fun x => eta ((k+1) * (a - x))) (-(deriv eta ((k+1)*(a-x)) * (k+1))) x := by
    have := (hd ((k+1)*(a-x))).comp x (((hasDerivAt_id x).const_sub a).const_mul ((k:ℝ)+1))
    exact this.congr_deriv (by ring)
  have e3 : deriv (cut a k) x = deriv eta ((k+1)*x) * (k+1) * eta ((k+1) * (a - x)) +
      eta ((k+1) * x) * (-(deriv eta ((k+1)*(a-x)) * (k+1))) := (e1.mul e2).deriv
  have hm0 : 0 ≤ min x (a-x) := le_min hx.1.le (by linarith [hx.2])
  have t1 : |deriv eta ((k+1)*x) * (k+1) * eta ((k+1) * (a - x))| * min x (a-x) ≤ M := by
    calc _ ≤ |deriv eta ((k+1)*x) * (k+1)| * 1 * x := by
            rw [abs_mul]; gcongr
            · exact eta_abs _
            · exact min_le_left _ _
      _ = |((k+1)*x) * deriv eta ((k+1)*x)| := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos hx.1]; ring
      _ ≤ M := hM _
  have hax : 0 < a - x := by linarith [hx.2]
  have t2 : |eta ((k+1) * x) * (-(deriv eta ((k+1)*(a-x)) * (k+1)))| * min x (a-x) ≤ M := by
    calc _ ≤ 1 * |deriv eta ((k+1)*(a-x)) * (k+1)| * (a-x) := by
            rw [abs_mul, abs_neg]; gcongr
            · exact eta_abs _
            · exact min_le_right _ _
      _ = |((k+1)*(a-x)) * deriv eta ((k+1)*(a-x))| := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos hax]; ring
      _ ≤ M := hM _
  rw [e3]
  calc _ ≤ (|deriv eta ((k+1)*x) * (k+1) * eta ((k+1) * (a - x))| + |eta ((k+1) * x) * (-(deriv eta ((k+1)*(a-x)) * (k+1)))|) * min x (a-x) := by
        gcongr; exact abs_add_le _ _
    _ ≤ _ := by rw [add_mul]; linarith

lemma cont_bdd (a : ℝ) {h : ℝ → ℝ} (hc : Continuous h) : ∃ M, ∀ x ∈ Set.Icc 0 a, |h x| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := a)).bddAbove_image (hc.abs.continuousOn)
  exact ⟨M, fun x hx => hM ⟨x, hx, rfl⟩⟩

lemma cut_mul (a : ℝ) {h : ℝ → ℝ} (hc : Continuous h) :
    (∃ M, ∀ k : ℕ, ∀ x ∈ Set.Ioo 0 a, |cut a k x * h x| ≤ M) ∧
    ∀ x ∈ Set.Ioo 0 a, Tendsto (fun k : ℕ => cut a k x * h x) atTop (𝓝 (h x)) := by
  constructor
  · obtain ⟨M, hM⟩ := cont_bdd a hc
    refine ⟨M, fun k x hx => ?_⟩
    rw [abs_mul]
    calc _ ≤ 1 * |h x| := by gcongr; exact cut_abs _ _ _
      _ ≤ M := by rw [one_mul]; exact hM x ⟨hx.1.le, hx.2.le⟩
  · intro x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [cut_event a hx] with k hk
    rw [hk.eq_of_nhds, one_mul]

lemma cut_mul_deriv (a : ℝ) {h : ℝ → ℝ} (hc : ContDiff ℝ (⊤ : ℕ∞) h) (h0 : h 0 = 0) (ha : h a = 0) :
    (∃ M, ∀ k : ℕ, ∀ x ∈ Set.Ioo 0 a, |deriv (fun y => cut a k y * h y) x| ≤ M) ∧
    ∀ x ∈ Set.Ioo 0 a, Tendsto (fun k : ℕ => deriv (fun y => cut a k y * h y) x) atTop (𝓝 (deriv h x)) := by
  have hd : Differentiable ℝ h := hc.differentiable (by simp)
  constructor
  · obtain ⟨M, hM⟩ := cont_bdd a (hc.continuous_deriv (by simp))
    obtain ⟨M', hM'⟩ := cut_deriv a
    refine ⟨M' * M + M, fun k x hx => ?_⟩
    have hx' : x ∈ Set.Icc 0 a := ⟨hx.1.le, hx.2.le⟩
    have h0a : 0 ≤ a := hx.1.le.trans hx.2.le
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x hx')
    have b1 : |h x| ≤ M * x := by
      have := (convex_Icc (0:ℝ) a).norm_image_sub_le_of_norm_deriv_le (f := h) (C := M)
        (fun y _ => hd y) (fun y hy => hM y hy) (Set.left_mem_Icc.2 h0a) hx'
      simpa [h0, abs_of_pos hx.1] using this
    have b2 : |h x| ≤ M * (a - x) := by
      have := (convex_Icc (0:ℝ) a).norm_image_sub_le_of_norm_deriv_le (f := h) (C := M)
        (fun y _ => hd y) (fun y hy => hM y hy) (Set.right_mem_Icc.2 h0a) hx'
      rw [ha, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm, abs_of_pos (sub_pos.2 hx.2)] at this
      exact this
    have b3 : |h x| ≤ M * min x (a-x) := by
      rcases min_choice x (a-x) with e | e <;> rw [e] <;> assumption
    have e : deriv (fun y => cut a k y * h y) x = deriv (cut a k) x * h x + cut a k x * deriv h x :=
      ((((cut_smooth a k).differentiable (by simp) x).hasDerivAt).mul (hd x).hasDerivAt).deriv
    rw [e]
    calc _ ≤ |deriv (cut a k) x| * |h x| + |cut a k x| * |deriv h x| := by
            rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ |deriv (cut a k) x| * (M * min x (a-x)) + 1 * M := by
            gcongr
            · exact cut_abs _ _ _
            · exact hM x hx'
      _ = (|deriv (cut a k) x| * min x (a-x)) * M + M := by ring
      _ ≤ M' * M + M := by gcongr; exact hM' k x hx
  · intro x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [cut_event a hx] with k hk
    have : (fun y => cut a k y * h y) =ᶠ[𝓝 x] h := by
      filter_upwards [hk] with y hy
      rw [hy, one_mul]
    rw [this.deriv_eq]

lemma prod_conv {n : ℕ} (a : Fin n → ℝ) (F : ℕ → Fin n → ℝ → ℝ) (f : Fin n → ℝ → ℝ)
    (h : ∀ j, (∃ M, ∀ k : ℕ, ∀ x ∈ Set.Ioo 0 (a j), |F k j x| ≤ M) ∧
      ∀ x ∈ Set.Ioo 0 (a j), Tendsto (fun k : ℕ => F k j x) atTop (𝓝 (f j x))) :
    (∃ M, ∀ k : ℕ, ∀ x ∈ openBox a, |prodF (F k) x| ≤ M) ∧
      ∀ x ∈ openBox a, Tendsto (fun k : ℕ => prodF (F k) x) atTop (𝓝 (prodF f x)) := by
  constructor
  · choose M hM using fun j => (h j).1
    refine ⟨∏ j, M j, fun k x hx => ?_⟩
    unfold prodF
    rw [Finset.abs_prod]
    exact Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun j _ => hM j k _ (hx j))
  · intro x hx
    exact tendsto_finsetProd _ (fun j _ => (h j).2 _ (hx j))

/-- the cut-off product -/
noncomputable def cutF {n : ℕ} (a : Fin n → ℝ) (f : Fin n → ℝ → ℝ) (k : ℕ) (j : Fin n) (y : ℝ) : ℝ :=
  cut (a j) k y * f j y

lemma cutF_smooth {n : ℕ} (a : Fin n → ℝ) {f : Fin n → ℝ → ℝ} (hf : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (f j)) (k : ℕ)
    (j : Fin n) : ContDiff ℝ (⊤ : ℕ∞) (cutF a f k j) := (cut_smooth _ _).mul (hf j)

lemma cutF_test {n : ℕ} (a : Fin n → ℝ) {f : Fin n → ℝ → ℝ} (hf : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (f j)) (k : ℕ) :
    IsTest (openBox a) (prodF (cutF a f k)) := by
  have hk : (0:ℝ) < 1/((k:ℝ)+1) := by positivity
  set K : Set (E n) := (WithLp.ofLp) ⁻¹' (Set.univ.pi fun j => Set.Icc (1/((k:ℝ)+1)) (a j - 1/((k:ℝ)+1))) with hK
  have hKc : IsCompact K :=
    (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.isCompact_preimage.2 (isCompact_univ_pi fun _ => isCompact_Icc)
  have hs : Function.support (prodF (cutF a f k)) ⊆ K := by
    intro x hx
    simp only [hK, Set.mem_preimage, Set.mem_univ_pi]
    intro j
    apply cut_supp
    have := Finset.prod_ne_zero_iff.1 hx j (Finset.mem_univ j)
    exact left_ne_zero_of_mul this
  have ht : tsupport (prodF (cutF a f k)) ⊆ K := closure_minimal hs hKc.isClosed
  refine ⟨contDiff_prodF (cutF_smooth a hf k), hKc.of_isClosed_subset (isClosed_tsupport _) ht, ht.trans ?_⟩
  intro x hx j
  simp only [hK, Set.mem_preimage, Set.mem_univ_pi] at hx
  exact ⟨hk.trans_le (hx j).1, (hx j).2.trans_lt (by linarith)⟩

lemma cutF_conv {n : ℕ} (a : Fin n → ℝ) {f : Fin n → ℝ → ℝ} (hf : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (f j)) :
    (∃ M, ∀ k : ℕ, ∀ x ∈ openBox a, |prodF (cutF a f k) x| ≤ M) ∧
      ∀ x ∈ openBox a, Tendsto (fun k : ℕ => prodF (cutF a f k) x) atTop (𝓝 (prodF f x)) :=
  prod_conv a _ _ (fun j => cut_mul (a j) (hf j).continuous)

lemma cutF_grad_conv {n : ℕ} (a : Fin n → ℝ) {f : Fin n → ℝ → ℝ} (hf : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (f j))
    (i : Fin n) (h0 : f i 0 = 0) (ha : f i (a i) = 0) :
    (∃ M, ∀ k : ℕ, ∀ x ∈ openBox a, |gradient (prodF (cutF a f k)) x i| ≤ M) ∧
      ∀ x ∈ openBox a, Tendsto (fun k : ℕ => gradient (prodF (cutF a f k)) x i) atTop
        (𝓝 (gradient (prodF f) x i)) := by
  simp only [grad_prodF hf, fun k x => grad_prodF (cutF_smooth a hf k) x i]
  apply prod_conv
  intro j
  by_cases hj : j = i
  · subst hj
    simp only [Function.update_self]
    exact cut_mul_deriv (a j) (hf j) h0 ha
  · simp only [Function.update_of_ne hj]
    exact cut_mul (a j) (hf j).continuous

/-- energy -/
noncomputable def En {n : ℕ} (κ : Fin n → ℝ) (m : Fin n → ℕ) : ℝ := ∑ i, (κ i * m i) ^ 2

lemma card_face {d : ℕ} (S : Finset (Fin (d+1) → ℕ)) (B : ℕ) (hB : ∀ m ∈ S, ∀ i, m i ≤ B)
    (i : Fin (d+1)) (hi : ∀ m ∈ S, ∀ m' ∈ S, (∀ j, m (i.succAbove j) = m' (i.succAbove j)) → m i = m' i) :
    S.card ≤ (B+1)^d := by
  have h : S.card ≤ (Fintype.piFinset (fun _ : Fin d => Finset.range (B+1))).card := by
    apply Finset.card_le_card_of_injOn (fun m j => m (i.succAbove j))
    · intro m hm
      simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range]
      intro j
      have := hB m hm (i.succAbove j)
      omega
    · intro m hm m' hm' h
      have h' : ∀ j, m (i.succAbove j) = m' (i.succAbove j) := fun j => congrFun h j
      funext l
      rcases Fin.eq_self_or_eq_succAbove i l with rfl | ⟨j, rfl⟩
      · exact hi m hm m' hm' h'
      · exact h' j
  simpa using h

lemma En_coord_le {n : ℕ} (κ : Fin n → ℝ) (m : Fin n → ℕ) (i : Fin n) : (κ i * m i)^2 ≤ En κ m :=
  Finset.single_le_sum (f := fun i => (κ i * m i)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

lemma count_bound {d : ℕ} (κ : Fin (d+1) → ℝ) (hκ : ∀ i, 0 < κ i) :
    ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ∀ k K : ℕ, 1 ≤ k →
      (∀ S : Finset (Fin (d+1) → ℕ), (∀ m ∈ S, (∀ i, 1 ≤ m i) ∧ En κ m < t) → S.card < k) →
      (∃ T : Finset (Fin (d+1) → ℕ), (∀ m ∈ T, En κ m ≤ t) ∧ K ≤ T.card) →
      (K : ℝ) ≤ k + C * (k : ℝ) ^ (1 - 1 / ((d+1 : ℕ) : ℝ)) := by
  classical
  obtain ⟨b, hb0, hb⟩ : ∃ b : ℝ, 0 < b ∧ ∀ i, 1 ≤ b * κ i := by
    refine ⟨∑ i, (κ i)⁻¹, Finset.sum_pos (fun i _ => inv_pos.2 (hκ i)) Finset.univ_nonempty, fun i => ?_⟩
    have : (κ i)⁻¹ ≤ ∑ i, (κ i)⁻¹ :=
      Finset.single_le_sum (f := fun i => (κ i)⁻¹) (fun i _ => (inv_pos.2 (hκ i)).le) (Finset.mem_univ i)
    calc (1:ℝ) = (κ i)⁻¹ * κ i := (inv_mul_cancel₀ (hκ i).ne').symm
      _ ≤ _ := by gcongr; exact (hκ i).le
  set σ := √(∑ i, (κ i)^2) with hσ
  have hσpos : 0 < ∑ i, (κ i)^2 := Finset.sum_pos (fun i _ => pow_pos (hκ i) 2) Finset.univ_nonempty
  have hσ0 : 0 < σ := Real.sqrt_pos.2 hσpos
  have hσ2 : σ^2 = ∑ i, (κ i)^2 := Real.sq_sqrt hσpos.le
  refine ⟨(d+2) * (2*b*σ+1)^d, ?_⟩
  intro t ht k K hk hD ⟨T, hT, hKT⟩
  set r := √t with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r^2 = t := Real.sq_sqrt ht
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  set x : ℝ := (k:ℝ) ^ (1 / ((d+1 : ℕ) : ℝ)) with hx
  have hx1 : 1 ≤ x := Real.one_le_rpow hk1 (by positivity)
  have hxd : x^(d+1) = k := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    rw [one_div, inv_mul_cancel₀ (by positivity), Real.rpow_one]
  have hxd' : x^d = (k:ℝ) ^ (1 - 1 / ((d+1 : ℕ) : ℝ)) := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1
    push_cast
    field_simp
    ring
  -- lower bound
  have hrs : r ≤ 2 * σ * x := by
    by_contra hcon
    push Not at hcon
    set q := ⌊x⌋₊ + 1 with hq
    have hq1 : x < q := by rw [hq]; push_cast; exact Nat.lt_floor_add_one x
    have hq2 : (q:ℝ) ≤ 2 * x := by
      rw [hq]; push_cast; have := Nat.floor_le (show 0 ≤ x by linarith); linarith
    have := hD (Fintype.piFinset (fun _ => Finset.Icc 1 q)) (by
      intro m hm
      simp only [Fintype.mem_piFinset, Finset.mem_Icc] at hm
      refine ⟨fun i => (hm i).1, ?_⟩
      have h1 : En κ m ≤ σ^2 * q^2 := by
        rw [hσ2, En, Finset.sum_mul]
        apply Finset.sum_le_sum
        intro i _
        rw [mul_pow]
        have : (m i : ℝ) ≤ q := by exact_mod_cast (hm i).2
        gcongr
      have h2 : σ * q < r := by nlinarith
      calc En κ m ≤ (σ * q)^2 := by rw [mul_pow]; exact h1
        _ < r^2 := by gcongr
        _ = t := hr2)
    simp only [Fintype.card_piFinset, Nat.card_Icc, add_tsub_cancel_right, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin] at this
    have h3 : ((q:ℝ))^(d+1) < k := by exact_mod_cast this
    rw [← hxd] at h3
    exact absurd h3 (not_lt.2 (by gcongr))
  set B := ⌊b * r⌋₊ with hB
  have hTB : ∀ m ∈ T, ∀ i, m i ≤ B := by
    intro m hm i
    apply Nat.le_floor
    have h1 : κ i * m i ≤ r := by
      apply le_of_sq_le_sq _ hr0
      rw [hr2]; exact (En_coord_le κ m i).trans (hT m hm)
    calc (m i : ℝ) ≤ (b * κ i) * m i := by
            have := hb i
            nlinarith [Nat.cast_nonneg (α := ℝ) (m i)]
      _ = b * (κ i * m i) := by ring
      _ ≤ _ := by gcongr
  have hBx : ((B+1 : ℕ) : ℝ) ≤ (2*b*σ+1) * x := by
    push_cast
    have h1 : (B:ℝ) ≤ b * r := Nat.floor_le (by positivity)
    nlinarith
  have hsub : T ⊆ T.filter (fun m => (∀ i, 1 ≤ m i) ∧ En κ m < t) ∪
      ((Finset.univ : Finset (Fin (d+1))).biUnion (fun i => T.filter (fun m => m i = 0)) ∪
        T.filter (fun m => En κ m = t)) := by
    intro m hm
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and, hm]
    by_cases h1 : ∃ i, m i = 0
    · exact Or.inr (Or.inl h1)
    · push Not at h1
      rcases (hT m hm).lt_or_eq with h2 | h2
      · exact Or.inl ⟨fun i => Nat.one_le_iff_ne_zero.2 (h1 i), h2⟩
      · exact Or.inr (Or.inr h2)
  have c1 : (T.filter (fun m => (∀ i, 1 ≤ m i) ∧ En κ m < t)).card < k :=
    hD _ (fun m hm => (Finset.mem_filter.1 hm).2)
  have c2 : ((Finset.univ : Finset (Fin (d+1))).biUnion (fun i => T.filter (fun m => m i = 0))).card
      ≤ (d+1) * (B+1)^d := by
    refine (Finset.card_biUnion_le_card_mul _ _ ((B+1)^d) ?_).trans (by simp)
    intro i _
    apply card_face _ B (fun m hm => hTB m (Finset.mem_filter.1 hm).1) i
    intro m hm m' hm' _
    rw [(Finset.mem_filter.1 hm).2, (Finset.mem_filter.1 hm').2]
  have c3 : (T.filter (fun m => En κ m = t)).card ≤ (B+1)^d := by
    apply card_face _ B (fun m hm => hTB m (Finset.mem_filter.1 hm).1) 0
    intro m hm m' hm' h
    have e1 := (Finset.mem_filter.1 hm).2
    have e2 := (Finset.mem_filter.1 hm').2
    rw [← e2, En, En, Fin.sum_univ_succ, Fin.sum_univ_succ] at e1
    simp only [Fin.zero_succAbove] at h
    simp only [h, add_left_inj] at e1
    have h4 : κ 0 * m 0 = κ 0 * m' 0 :=
      (sq_eq_sq₀ (mul_nonneg (hκ 0).le (Nat.cast_nonneg _)) (mul_nonneg (hκ 0).le (Nat.cast_nonneg _))).1 e1
    exact_mod_cast mul_left_cancel₀ (hκ 0).ne' h4
  have c4 : K ≤ k + (d+2) * (B+1)^d := by
    have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h5 := Finset.card_union_le ((Finset.univ : Finset (Fin (d+1))).biUnion (fun i => T.filter (fun m => m i = 0))) (T.filter (fun m => En κ m = t))
    have h6 : (d+2) * (B+1)^d = (d+1) * (B+1)^d + (B+1)^d := by ring
    omega
  calc (K:ℝ) ≤ k + (d+2) * ((B+1 : ℕ):ℝ)^d := by exact_mod_cast c4
    _ ≤ k + (d+2) * ((2*b*σ+1) * x)^d := by gcongr
    _ = _ := by rw [mul_pow, hxd']; ring
/-! box measure and `L²` -/
lemma box_eq {n : ℕ} (a : Fin n → ℝ) :
    openBox a = (WithLp.ofLp) ⁻¹' (Set.univ.pi fun j => Set.Ioo 0 (a j)) := by
  ext x; simp [openBox]

lemma box_open {n : ℕ} (a : Fin n → ℝ) : IsOpen (openBox a) := by
  rw [box_eq]
  exact (isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo)).preimage (PiLp.continuous_ofLp 2 _)

/-- closed box -/
def cBox {n : ℕ} (a : Fin n → ℝ) : Set (E n) :=
  (WithLp.ofLp) ⁻¹' (Set.univ.pi fun j => Set.Icc 0 (a j))

lemma cBox_compact {n : ℕ} (a : Fin n → ℝ) : IsCompact (cBox a) :=
  (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.isCompact_preimage.2 (isCompact_univ_pi fun _ => isCompact_Icc)

lemma box_sub {n : ℕ} (a : Fin n → ℝ) : openBox a ⊆ cBox a := by
  intro x hx
  simp only [cBox, Set.mem_preimage, Set.mem_univ_pi]
  exact fun j => ⟨(hx j).1.le, (hx j).2.le⟩

instance box_fin {n : ℕ} (a : Fin n → ℝ) : IsFiniteMeasure (volume.restrict (openBox a)) := by
  constructor
  rw [Measure.restrict_apply_univ]
  exact (measure_mono (box_sub a)).trans_lt (cBox_compact a).measure_lt_top

lemma cont_memLp {n : ℕ} (a : Fin n → ℝ) {G : Type*} [NormedAddCommGroup G]
    [SecondCountableTopology G] {F : E n → G} (hF : Continuous F) :
    MemLp F 2 (volume.restrict (openBox a)) := by
  obtain ⟨M, hM⟩ := (cBox_compact a).bddAbove_image hF.norm.continuousOn
  apply MemLp.of_bound hF.aestronglyMeasurable M
  filter_upwards [ae_restrict_mem (box_open a).measurableSet] with x hx
  exact hM ⟨x, box_sub a hx, rfl⟩

lemma grad_cont {n : ℕ} {φ : E n → ℝ} (h : ContDiff ℝ (⊤ : ℕ∞) φ) : Continuous (gradient φ) := by
  unfold gradient
  exact (LinearIsometryEquiv.continuous _).comp (h.continuous_fderiv (by simp))

/-- the pair of a smooth function -/
noncomputable def pairOf {n : ℕ} (a : Fin n → ℝ) {φ : E n → ℝ} (h : ContDiff ℝ (⊤ : ℕ∞) φ) :
    Pairs (openBox a) :=
  ((cont_memLp a h.continuous).toLp φ, (cont_memLp a (grad_cont h)).toLp (gradient φ))

lemma pairOf_fst {n : ℕ} (a : Fin n → ℝ) {φ : E n → ℝ} (h : ContDiff ℝ (⊤ : ℕ∞) φ) :
    (pairOf a h).1 =ᵐ[volume.restrict (openBox a)] φ := MemLp.coeFn_toLp (cont_memLp a h.continuous)

lemma pairOf_snd {n : ℕ} (a : Fin n → ℝ) {φ : E n → ℝ} (h : ContDiff ℝ (⊤ : ℕ∞) φ) :
    (pairOf a h).2 =ᵐ[volume.restrict (openBox a)] gradient φ :=
  MemLp.coeFn_toLp (cont_memLp a (grad_cont h))

lemma ibp_smooth {n : ℕ} (a : Fin n → ℝ) {φ ψ : E n → ℝ} (h : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hψ : IsTest (openBox a) ψ) (i : Fin n) :
    ∫ x in openBox a, φ x * gradient ψ x i = - ∫ x in openBox a, gradient φ x i * ψ x := by
  have z1 : ∀ x, x ∉ openBox a → ψ x = 0 := fun x hx => by
    by_contra hc
    exact hx (hψ.inside (subset_tsupport _ hc))
  have z2 : ∀ x, x ∉ openBox a → gradient ψ x i = 0 := fun x hx => by
    rw [grad_apply]
    have : x ∉ tsupport (fderiv ℝ ψ) := fun hc => hx (hψ.inside (tsupport_fderiv_subset ℝ hc))
    rw [image_eq_zero_of_notMem_tsupport this]; simp
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by rw [z2 x hx, mul_zero]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by rw [z1 x hx, mul_zero])]
  simp only [grad_apply]
  have cφ := h.continuous
  have cψ := hψ.smooth.continuous
  have c1 : Continuous fun x => fderiv ℝ φ x (EuclideanSpace.single i 1) :=
    (h.continuous_fderiv (by simp)).clm_apply continuous_const
  have c2 : Continuous fun x => fderiv ℝ ψ x (EuclideanSpace.single i 1) :=
    (hψ.smooth.continuous_fderiv (by simp)).clm_apply continuous_const
  have s2 : HasCompactSupport fun x => fderiv ℝ ψ x (EuclideanSpace.single i 1) :=
    hψ.compact.fderiv_apply ℝ _
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
  · exact (c1.mul cψ).integrable_of_hasCompactSupport hψ.compact.mul_left
  · exact (cφ.mul c2).integrable_of_hasCompactSupport s2.mul_left
  · exact (cφ.mul cψ).integrable_of_hasCompactSupport hψ.compact.mul_left
  · exact fun x _ => (h.differentiable (by simp) x)
  · exact fun x _ => (hψ.smooth.differentiable (by simp) x)

lemma smooth_H1 {n : ℕ} (a : Fin n → ℝ) {φ : E n → ℝ} (h : ContDiff ℝ (⊤ : ℕ∞) φ) :
    pairOf a h ∈ H1 (openBox a) := by
  intro ψ hψ i
  have e1 : ∫ x in openBox a, (pairOf a h).1 x * gradient ψ x i = ∫ x in openBox a, φ x * gradient ψ x i := by
    apply integral_congr_ae
    filter_upwards [pairOf_fst a h] with x hx
    rw [hx]
  have e2 : ∫ x in openBox a, (pairOf a h).2 x i * ψ x = ∫ x in openBox a, gradient φ x i * ψ x := by
    apply integral_congr_ae
    filter_upwards [pairOf_snd a h] with x hx
    rw [hx]
  rw [e1, e2, ibp_smooth a h hψ i]

/-- the weak equation against a product that vanishes on the two faces in direction `i` -/
lemma weak_prod {n : ℕ} (a : Fin n → ℝ) {w : Pairs (openBox a)} (hw : w ∈ H1 (openBox a))
    {f : Fin n → ℝ → ℝ} (hf : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (f j)) (i : Fin n) (h0 : f i 0 = 0) (ha : f i (a i) = 0) :
    ∫ x in openBox a, w.1 x * gradient (prodF f) x i = - ∫ x in openBox a, w.2 x i * prodF f x := by
  obtain ⟨⟨M1, hM1⟩, t1⟩ := cutF_grad_conv a hf i h0 ha
  obtain ⟨⟨M2, hM2⟩, t2⟩ := cutF_conv a hf
  have i1 : Integrable (fun x => w.1 x) (volume.restrict (openBox a)) :=
    (Lp.memLp w.1).integrable (by norm_num)
  have i2 : Integrable (fun x => w.2 x i) (volume.restrict (openBox a)) :=
    (EuclideanSpace.proj i : E n →L[ℝ] ℝ).integrable_comp ((Lp.memLp w.2).integrable (by norm_num))
  have cg : ∀ k, Continuous fun x => gradient (prodF (cutF a f k)) x i := fun k =>
    (EuclideanSpace.proj i : E n →L[ℝ] ℝ).continuous.comp (grad_cont (contDiff_prodF (cutF_smooth a hf k)))
  have cc : ∀ k, Continuous (prodF (cutF a f k)) := fun k =>
    (contDiff_prodF (cutF_smooth a hf k)).continuous
  have l1 : Tendsto (fun k : ℕ => ∫ x in openBox a, w.1 x * gradient (prodF (cutF a f k)) x i) atTop
      (𝓝 (∫ x in openBox a, w.1 x * gradient (prodF f) x i)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => |w.1 x| * M1)
    · exact fun k => i1.aestronglyMeasurable.mul (cg k).aestronglyMeasurable
    · exact i1.abs.mul_const _
    · intro k
      filter_upwards [ae_restrict_mem (box_open a).measurableSet] with x hx
      rw [Real.norm_eq_abs, abs_mul]
      gcongr
      exact hM1 k x hx
    · filter_upwards [ae_restrict_mem (box_open a).measurableSet] with x hx
      exact (t1 x hx).const_mul _
  have l2 : Tendsto (fun k : ℕ => ∫ x in openBox a, w.2 x i * prodF (cutF a f k) x) atTop
      (𝓝 (∫ x in openBox a, w.2 x i * prodF f x)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => |w.2 x i| * M2)
    · exact fun k => i2.aestronglyMeasurable.mul (cc k).aestronglyMeasurable
    · exact i2.abs.mul_const _
    · intro k
      filter_upwards [ae_restrict_mem (box_open a).measurableSet] with x hx
      rw [Real.norm_eq_abs, abs_mul]
      gcongr
      exact hM2 k x hx
    · filter_upwards [ae_restrict_mem (box_open a).measurableSet] with x hx
      exact (t2 x hx).const_mul _
  refine tendsto_nhds_unique l1 (l2.neg.congr fun k => ?_)
  exact (hw _ (cutF_test a hf k) i).symm

lemma L2_conv {n : ℕ} (a : Fin n → ℝ) {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [SecondCountableTopology G] {F : ℕ → E n → G} {f : E n → G} (hF : ∀ k, Continuous (F k))
    (hf : Continuous f) (M : ℝ) (hM : ∀ k, ∀ x ∈ openBox a, ‖F k x‖ ≤ M)
    (ht : ∀ x ∈ openBox a, Tendsto (fun k => F k x) atTop (𝓝 (f x))) :
    Tendsto (fun k => (cont_memLp a (hF k)).toLp (F k)) atTop (𝓝 ((cont_memLp a hf).toLp f)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have e : ∀ k, ‖(cont_memLp a (hF k)).toLp (F k) - (cont_memLp a hf).toLp f‖ =
      √(∫ x in openBox a, ‖F k x - f x‖^2) := by
    intro k
    rw [← MemLp.toLp_sub, norm_eq_sqrt_real_inner, L2.inner_def]
    congr 1
    apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp ((cont_memLp a (hF k)).sub (cont_memLp a hf))] with x hx
    rw [hx, real_inner_self_eq_norm_sq]; simp
  simp only [e]
  rw [← Real.sqrt_zero]
  apply (Real.continuous_sqrt.tendsto _).comp
  have : (0:ℝ) = ∫ x in openBox a, (0:ℝ) := by simp
  rw [this]
  have hfM : ∀ x ∈ openBox a, ‖f x‖ ≤ M := fun x hx =>
    le_of_tendsto (ht x hx).norm (Eventually.of_forall fun k => hM k x hx)
  apply tendsto_integral_of_dominated_convergence (fun _ => (M + M)^2)
  · exact fun k => (((hF k).sub hf).norm.pow 2).aestronglyMeasurable
  · exact integrable_const _
  · intro k
    filter_upwards [ae_restrict_mem (box_open a).measurableSet] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    gcongr
    exact (norm_sub_le _ _).trans (add_le_add (hM k x hx) (hfM x hx))
  · filter_upwards [ae_restrict_mem (box_open a).measurableSet] with x hx
    have := (((ht x hx).sub_const (f x)).norm.pow 2)
    simpa using this

/-- products vanishing on the boundary lie in `H¹₀` -/
lemma prod_H10 {n : ℕ} (a : Fin n → ℝ) {f : Fin n → ℝ → ℝ} (hf : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (f j))
    (h0 : ∀ i, f i 0 = 0) (ha : ∀ i, f i (a i) = 0) :
    pairOf a (contDiff_prodF hf) ∈ H10 (openBox a) := by
  have hs := fun k => contDiff_prodF (cutF_smooth a hf k)
  apply mem_closure_of_tendsto (f := fun k : ℕ => pairOf a (hs k)) (b := atTop)
  · obtain ⟨⟨M2, hM2⟩, t2⟩ := cutF_conv a hf
    choose hb t1 using fun i => cutF_grad_conv a hf i (h0 i) (ha i)
    choose M1 hM1 using hb
    apply Tendsto.prodMk_nhds
    · exact L2_conv a (fun k => (hs k).continuous) (contDiff_prodF hf).continuous M2 hM2 t2
    · apply L2_conv a (fun k => grad_cont (hs k)) (grad_cont (contDiff_prodF hf)) (∑ i, M1 i)
      · intro k x hx
        have : ‖gradient (prodF (cutF a f k)) x‖ ≤ ∑ i, |gradient (prodF (cutF a f k)) x i| := by
          rw [EuclideanSpace.norm_eq]
          apply Real.sqrt_le_iff.2
          refine ⟨by positivity, ?_⟩
          simp only [Real.norm_eq_abs]
          exact Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => abs_nonneg _)
        exact this.trans (Finset.sum_le_sum fun i _ => hM1 i k x hx)
      · intro x hx
        have h1 : Tendsto (fun k => WithLp.ofLp (gradient (prodF (cutF a f k)) x)) atTop
            (𝓝 (WithLp.ofLp (gradient (prodF f) x))) := tendsto_pi_nhds.2 fun i => t1 i x hx
        exact ((PiLp.continuous_toLp 2 _).tendsto _).comp h1
  · exact Eventually.of_forall fun k => ⟨_, cutF_test a hf k, pairOf_fst a _, pairOf_snd a _⟩
/-! modes -/
/-- cosine factors -/
noncomputable def cf {n : ℕ} (κ : Fin n → ℝ) (m : Fin n → ℕ) (j : Fin n) (y : ℝ) : ℝ := Real.cos (κ j * m j * y)
/-- sine factors -/
noncomputable def sf {n : ℕ} (κ : Fin n → ℝ) (m : Fin n → ℕ) (j : Fin n) (y : ℝ) : ℝ := Real.sin (κ j * m j * y)

lemma cf_smooth {n : ℕ} (κ : Fin n → ℝ) (m : Fin n → ℕ) (j : Fin n) : ContDiff ℝ (⊤ : ℕ∞) (cf κ m j) := by
  unfold cf; fun_prop
lemma sf_smooth {n : ℕ} (κ : Fin n → ℝ) (m : Fin n → ℕ) (j : Fin n) : ContDiff ℝ (⊤ : ℕ∞) (sf κ m j) := by
  unfold sf; fun_prop

lemma deriv_cos_mul (c : ℝ) : deriv (fun y => Real.cos (c * y)) = fun y => -c * Real.sin (c * y) := by
  ext y
  have := (Real.hasDerivAt_cos (c * y)).comp y ((hasDerivAt_id y).const_mul c)
  have h2 : HasDerivAt (fun y => Real.cos (c * y)) (-Real.sin (c * y) * (c * 1)) y := this
  rw [h2.deriv]; ring

lemma deriv_sin_mul (c : ℝ) : deriv (fun y => Real.sin (c * y)) = fun y => c * Real.cos (c * y) := by
  ext y
  have := (Real.hasDerivAt_sin (c * y)).comp y ((hasDerivAt_id y).const_mul c)
  have h2 : HasDerivAt (fun y => Real.sin (c * y)) (Real.cos (c * y) * (c * 1)) y := this
  rw [h2.deriv]; ring

lemma deriv2_cos (c : ℝ) : deriv (deriv (fun y => Real.cos (c * y))) = fun y => -c^2 * Real.cos (c * y) := by
  rw [deriv_cos_mul]
  ext y
  rw [deriv_const_mul_field, deriv_sin_mul]; ring

lemma deriv2_sin (c : ℝ) : deriv (deriv (fun y => Real.sin (c * y))) = fun y => -c^2 * Real.sin (c * y) := by
  rw [deriv_sin_mul]
  ext y
  rw [deriv_const_mul_field, deriv_cos_mul]; ring

lemma upd_smooth {n : ℕ} {f : Fin n → ℝ → ℝ} (hf : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (f j)) (i : Fin n) :
    ∀ j, ContDiff ℝ (⊤ : ℕ∞) (Function.update f i (deriv (f i)) j) := by
  intro j
  by_cases h : j = i
  · subst h
    rw [Function.update_self]
    exact ((contDiff_infty_iff_deriv (𝕜 := ℝ)).1 (hf j)).2
  · rw [Function.update_of_ne h]; exact hf j

/-- second derivative of a product -/
lemma grad2 {n : ℕ} {f : Fin n → ℝ → ℝ} (hf : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (f j)) (i : Fin n) (c : ℝ)
    (hc : deriv (deriv (f i)) = fun y => c * f i y) (x : E n) :
    gradient (prodF (Function.update f i (deriv (f i)))) x i = c * prodF f x := by
  rw [grad_prodF (upd_smooth hf i), Function.update_self, Function.update_idem, hc, prodF_update]
  unfold prodF
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  ring

/-- inner products of gradients: from the componentwise weak equation -/
lemma inner_grad {n : ℕ} (a : Fin n → ℝ) (w : Pairs (openBox a)) {f : Fin n → ℝ → ℝ}
    (hf : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (f j)) (e : Fin n → ℝ)
    (h : ∀ i, ∫ x in openBox a, w.2 x i * prodF (Function.update f i (deriv (f i))) x =
      e i * ∫ x in openBox a, w.1 x * prodF f x) :
    inner ℝ w.2 (pairOf a (contDiff_prodF hf)).2 = (∑ i, e i) * inner ℝ w.1 (pairOf a (contDiff_prodF hf)).1 := by
  have e1 : inner ℝ w.1 (pairOf a (contDiff_prodF hf)).1 = ∫ x in openBox a, w.1 x * prodF f x := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [pairOf_fst a (contDiff_prodF hf)] with x hx
    rw [hx]; simp [mul_comm]
  have e2 : inner ℝ w.2 (pairOf a (contDiff_prodF hf)).2 =
      ∫ x in openBox a, ∑ i, w.2 x i * prodF (Function.update f i (deriv (f i))) x := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [pairOf_snd a (contDiff_prodF hf)] with x hx
    rw [hx, PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [grad_prodF hf]; simp [mul_comm]
  rw [e1, e2, integral_finsetSum, Finset.sum_mul]
  · exact Finset.sum_congr rfl fun i _ => h i
  · intro i _
    have i2 : MemLp (fun x => w.2 x i) 2 (volume.restrict (openBox a)) :=
      (EuclideanSpace.proj i : E n →L[ℝ] ℝ).comp_memLp' (Lp.memLp w.2)
    exact i2.integrable_mul (cont_memLp a (contDiff_prodF (upd_smooth hf i)).continuous)

section modes
variable {n : ℕ} (a : Fin n → ℝ)

/-- frequencies -/
noncomputable def kap (j : Fin n) : ℝ := Real.pi / a j

/-- cosine mode -/
noncomputable def cM (m : Fin n → ℕ) : Pairs (openBox a) := pairOf a (contDiff_prodF (cf_smooth (kap a) m))
/-- sine mode -/
noncomputable def sM (m : Fin n → ℕ) : Pairs (openBox a) := pairOf a (contDiff_prodF (sf_smooth (kap a) m))

lemma sin_end (ha : ∀ i, 0 < a i) (m : Fin n → ℕ) (i : Fin n) : Real.sin (kap a i * m i * a i) = 0 := by
  have : kap a i * m i * a i = m i * Real.pi := by
    unfold kap; have := (ha i).ne'; field_simp
  rw [this]; exact Real.sin_nat_mul_pi _

lemma sM_H10 (ha : ∀ i, 0 < a i) (m : Fin n → ℕ) : sM a m ∈ H10 (openBox a) := by
  apply prod_H10 a (sf_smooth (kap a) m)
  · intro i; simp [sf]
  · intro i; exact sin_end a ha m i

lemma sM_H1 (m : Fin n → ℕ) : sM a m ∈ H1 (openBox a) := smooth_H1 a _

lemma cM_H1 (m : Fin n → ℕ) : cM a m ∈ H1 (openBox a) := smooth_H1 a _

/-- weak Neumann equation of the cosine modes -/
lemma cM_weak (ha : ∀ i, 0 < a i) (m : Fin n → ℕ) {w : Pairs (openBox a)} (hw : w ∈ H1 (openBox a)) :
    inner ℝ w.2 (cM a m).2 = En (kap a) m * inner ℝ w.1 (cM a m).1 := by
  apply inner_grad a w (cf_smooth (kap a) m)
  intro i
  have hd : deriv (cf (kap a) m i) = fun y => -(kap a i * m i) * Real.sin (kap a i * m i * y) :=
    deriv_cos_mul _
  have h1 := weak_prod a hw (upd_smooth (cf_smooth (kap a) m) i) i (by simp [hd])
    (by simp only [Function.update_self, hd]; rw [sin_end a ha m i]; ring)
  rw [← neg_eq_iff_eq_neg] at h1
  rw [← h1, ← integral_neg, ← integral_const_mul]
  congr 1
  ext x
  rw [grad2 (cf_smooth (kap a) m) i (-(kap a i * m i)^2) (deriv2_cos _)]
  ring

/-- weak equation of the sine modes on `H¹₀` -/
lemma sM_weak (m : Fin n → ℕ) {w : Pairs (openBox a)} (hw : w ∈ H10 (openBox a)) :
    inner ℝ w.2 (sM a m).2 = En (kap a) m * inner ℝ w.1 (sM a m).1 := by
  have hcl : IsClosed {w : Pairs (openBox a) | inner ℝ w.2 (sM a m).2 = En (kap a) m * inner ℝ w.1 (sM a m).1} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  refine closure_minimal ?_ hcl hw
  rintro w ⟨φ, hφ, h1, h2⟩
  apply inner_grad a w (sf_smooth (kap a) m)
  intro i
  have h3 := ibp_smooth a (contDiff_prodF (upd_smooth (sf_smooth (kap a) m) i)) hφ i
  have e1 : ∫ x in openBox a, w.2 x i * prodF (Function.update (sf (kap a) m) i (deriv (sf (kap a) m i))) x =
      ∫ x in openBox a, prodF (Function.update (sf (kap a) m) i (deriv (sf (kap a) m i))) x * gradient φ x i := by
    apply integral_congr_ae
    filter_upwards [h2] with x hx
    rw [hx, mul_comm]
  rw [e1, h3, ← integral_neg, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [h1] with x hx
  rw [hx, grad2 (sf_smooth (kap a) m) i (-(kap a i * m i)^2) (deriv2_sin _)]
  ring

lemma box_integral (f : Fin n → ℝ → ℝ) :
    ∫ x in openBox a, prodF f x = ∏ j, ∫ y in Set.Ioo 0 (a j), f j y := by
  have h := (PiLp.volume_preserving_ofLp (Fin n)).setIntegral_preimage_emb
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.measurableEmbedding
    (fun y : Fin n → ℝ => ∏ j, f j (y j)) (Set.univ.pi fun j => Set.Ioo 0 (a j))
  rw [box_eq]
  refine Eq.trans h ?_
  rw [volume_pi, Measure.restrict_pi_pi, integral_fintype_prod_eq_prod]

lemma int_cos (b : ℝ) (hb : 0 < b) (r : ℤ) (hr : r ≠ 0) :
    ∫ y in (0:ℝ)..b, Real.cos (Real.pi / b * r * y) = 0 := by
  have h0 : Real.pi / b * r ≠ 0 := by
    have : (r:ℝ) ≠ 0 := by exact_mod_cast hr
    have := Real.pi_pos.ne'
    positivity
  rw [intervalIntegral.integral_comp_mul_left (fun y => Real.cos y) h0, integral_cos]
  have : Real.pi / b * r * b = r * Real.pi := by field_simp
  rw [this, Real.sin_int_mul_pi]; simp

lemma int_cc (b : ℝ) (hb : 0 < b) (p q : ℕ) (hpq : p ≠ q) :
    ∫ y in Set.Ioo 0 b, Real.cos (Real.pi / b * p * y) * Real.cos (Real.pi / b * q * y) = 0 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hb.le]
  have : ∀ y, Real.cos (Real.pi / b * p * y) * Real.cos (Real.pi / b * q * y) =
      (Real.cos (Real.pi / b * ((p:ℤ) - (q:ℤ) : ℤ) * y) + Real.cos (Real.pi / b * ((p:ℤ) + (q:ℤ) : ℤ) * y)) / 2 := by
    intro y
    have e1 : Real.pi / b * ((p:ℤ) - (q:ℤ) : ℤ) * y = Real.pi / b * p * y - Real.pi / b * q * y := by push_cast; ring
    have e2 : Real.pi / b * ((p:ℤ) + (q:ℤ) : ℤ) * y = Real.pi / b * p * y + Real.pi / b * q * y := by push_cast; ring
    rw [e1, e2, Real.cos_sub, Real.cos_add]; ring
  simp only [this]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add, int_cos b hb _ (by omega), int_cos b hb _ (by omega)]
  · simp
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

lemma int_ss (b : ℝ) (hb : 0 < b) (p q : ℕ) (hp : 1 ≤ p) (hpq : p ≠ q) :
    ∫ y in Set.Ioo 0 b, Real.sin (Real.pi / b * p * y) * Real.sin (Real.pi / b * q * y) = 0 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hb.le]
  have : ∀ y, Real.sin (Real.pi / b * p * y) * Real.sin (Real.pi / b * q * y) =
      (Real.cos (Real.pi / b * ((p:ℤ) - (q:ℤ) : ℤ) * y) - Real.cos (Real.pi / b * ((p:ℤ) + (q:ℤ) : ℤ) * y)) / 2 := by
    intro y
    have e1 : Real.pi / b * ((p:ℤ) - (q:ℤ) : ℤ) * y = Real.pi / b * p * y - Real.pi / b * q * y := by push_cast; ring
    have e2 : Real.pi / b * ((p:ℤ) + (q:ℤ) : ℤ) * y = Real.pi / b * p * y + Real.pi / b * q * y := by push_cast; ring
    rw [e1, e2, Real.cos_sub, Real.cos_add]; ring
  simp only [this]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub, int_cos b hb _ (by omega), int_cos b hb _ (by omega)]
  · simp
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

lemma int_sq_pos (b : ℝ) (hb : 0 < b) {h : ℝ → ℝ} (hc : Continuous h) (y0 : ℝ) (hy : y0 ∈ Set.Icc 0 b) (h0 : h y0 ≠ 0) :
    0 < ∫ y in Set.Ioo 0 b, h y * h y := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hb.le]
  exact intervalIntegral.integral_pos hb (hc.mul hc).continuousOn (fun y _ => mul_self_nonneg _)
    ⟨y0, hy, mul_self_pos.2 h0⟩

lemma inner_prod {f g : Fin n → ℝ → ℝ} (hf : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (f j)) (hg : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (g j)) :
    inner ℝ (pairOf a (contDiff_prodF hf)).1 (pairOf a (contDiff_prodF hg)).1 =
      ∏ j, ∫ y in Set.Ioo 0 (a j), f j y * g j y := by
  rw [← box_integral a (fun j y => f j y * g j y), L2.inner_def]
  apply integral_congr_ae
  filter_upwards [pairOf_fst a (contDiff_prodF hf), pairOf_fst a (contDiff_prodF hg)] with x h1 h2
  rw [h1, h2]
  simp [prodF, Finset.prod_mul_distrib, mul_comm]

lemma cM_orth (ha : ∀ i, 0 < a i) {m l : Fin n → ℕ} (h : m ≠ l) : inner ℝ (cM a m).1 (cM a l).1 = 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h
  rw [cM, cM, inner_prod a (cf_smooth (kap a) m) (cf_smooth (kap a) l)]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (int_cc (a j) (ha j) _ _ hj)

lemma sM_orth (ha : ∀ i, 0 < a i) {m l : Fin n → ℕ} (hm : ∀ i, 1 ≤ m i) (h : m ≠ l) :
    inner ℝ (sM a m).1 (sM a l).1 = 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h
  rw [sM, sM, inner_prod a (sf_smooth (kap a) m) (sf_smooth (kap a) l)]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (int_ss (a j) (ha j) _ _ (hm j) hj)

lemma cM_pos (ha : ∀ i, 0 < a i) (m : Fin n → ℕ) : 0 < inner ℝ (cM a m).1 (cM a m).1 := by
  rw [cM, inner_prod a (cf_smooth (kap a) m) (cf_smooth (kap a) m)]
  apply Finset.prod_pos
  intro j _
  exact int_sq_pos (a j) (ha j) (cf_smooth _ m j).continuous 0 ⟨le_rfl, (ha j).le⟩ (by simp [cf])

lemma sM_pos (ha : ∀ i, 0 < a i) (m : Fin n → ℕ) (hm : ∀ i, 1 ≤ m i) : 0 < inner ℝ (sM a m).1 (sM a m).1 := by
  rw [sM, inner_prod a (sf_smooth (kap a) m) (sf_smooth (kap a) m)]
  apply Finset.prod_pos
  intro j _
  have hmj : (1:ℝ) ≤ m j := by exact_mod_cast hm j
  have haj := ha j
  refine int_sq_pos (a j) (ha j) (sf_smooth _ m j).continuous (a j / (2 * m j)) ⟨by positivity, ?_⟩ ?_
  · apply div_le_self haj.le; linarith
  · have : kap a j * m j * (a j / (2 * m j)) = Real.pi / 2 := by
      unfold kap; field_simp
    simp [sf, this]

end modes
/-! completeness of the cosine modes -/
section complete
variable {n : ℕ} (a : Fin n → ℝ)

/-- cosine mode as a continuous function on the closed box -/
noncomputable def cK (m : Fin n → ℕ) : C(cBox a, ℝ) :=
  ⟨fun x => prodF (cf (kap a) m) x.1, (contDiff_prodF (cf_smooth (kap a) m)).continuous.comp continuous_subtype_val⟩

/-- single cosines -/
noncomputable def c1 (j : Fin n) : C(cBox a, ℝ) := ⟨fun x => Real.cos (kap a j * x.1 j), by fun_prop⟩

lemma prodF_split (f : Fin n → ℝ → ℝ) (j : Fin n) (x : E n) :
    prodF f x = f j (x j) * ∏ i ∈ Finset.univ.erase j, f i (x i) :=
  (Finset.mul_prod_erase _ _ (Finset.mem_univ j)).symm

lemma cf_update (κ : Fin n → ℝ) (m : Fin n → ℕ) (j : Fin n) (r : ℕ) (x : E n) :
    prodF (cf κ (Function.update m j r)) x =
      Real.cos (κ j * r * x j) * ∏ i ∈ Finset.univ.erase j, cf κ m i (x i) := by
  rw [prodF_split _ j]
  congr 1
  · simp [cf]
  · apply Finset.prod_congr rfl
    intro i hi
    simp [cf, Function.update_of_ne (Finset.ne_of_mem_erase hi)]

lemma c1_mul (j : Fin n) (m : Fin n → ℕ) :
    c1 a j * cK a m ∈ Submodule.span ℝ (Set.range (cK a)) := by
  have hm : ∀ l, cK a l ∈ Submodule.span ℝ (Set.range (cK a)) := fun l => Submodule.subset_span ⟨l, rfl⟩
  by_cases h : m j = 0
  · have : c1 a j * cK a m = cK a (Function.update m j 1) := by
      ext x
      simp only [c1, cK, ContinuousMap.mul_apply, ContinuousMap.coe_mk]
      rw [cf_update, prodF_split _ j]
      simp [cf, h]
    rw [this]; exact hm _
  · obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero h
    have : c1 a j * cK a m = (1/2:ℝ) • (cK a (Function.update m j (r+2)) + cK a (Function.update m j r)) := by
      ext x
      simp only [c1, cK, ContinuousMap.mul_apply, ContinuousMap.coe_mk, ContinuousMap.smul_apply,
        ContinuousMap.add_apply, smul_eq_mul]
      rw [cf_update, cf_update, prodF_split _ j]
      have e : Real.cos (kap a j * ((r+2 : ℕ):ℝ) * x.1 j) + Real.cos (kap a j * (r:ℝ) * x.1 j) =
          2 * (Real.cos (kap a j * x.1 j) * Real.cos (kap a j * ((r+1 : ℕ):ℝ) * x.1 j)) := by
        have e1 : kap a j * ((r+2 : ℕ):ℝ) * x.1 j = kap a j * ((r+1 : ℕ):ℝ) * x.1 j + kap a j * x.1 j := by
          push_cast; ring
        have e2 : kap a j * (r:ℝ) * x.1 j = kap a j * ((r+1 : ℕ):ℝ) * x.1 j - kap a j * x.1 j := by
          push_cast; ring
        rw [e1, e2, Real.cos_add, Real.cos_sub]; ring
      have e3 : cf (kap a) m j (x.1 j) = Real.cos (kap a j * ((r+1 : ℕ):ℝ) * x.1 j) := by
        simp only [cf, hr, Nat.succ_eq_add_one]
      rw [← add_mul, e, e3]; ring
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.add_mem _ (hm _) (hm _))

lemma adj_le {f : C(cBox a, ℝ)} (hf : f ∈ Algebra.adjoin ℝ (Set.range (c1 a))) :
    f ∈ Submodule.span ℝ (Set.range (cK a)) := by
  have key : ∀ h ∈ Submodule.span ℝ (Set.range (cK a)), f * h ∈ Submodule.span ℝ (Set.range (cK a)) := by
    induction hf using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      intro h hh
      induction hh using Submodule.span_induction with
      | mem y hy => obtain ⟨m, rfl⟩ := hy; exact c1_mul a j m
      | zero => rw [mul_zero]; exact Submodule.zero_mem _
      | add y z _ _ h1 h2 => rw [mul_add]; exact Submodule.add_mem _ h1 h2
      | smul r y _ h1 => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ h1
    | algebraMap r =>
      intro h hh
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]; exact Submodule.smul_mem _ _ hh
    | add x y _ _ h1 h2 => intro h hh; rw [add_mul]; exact Submodule.add_mem _ (h1 h hh) (h2 h hh)
    | mul x y _ _ h1 h2 => intro h hh; rw [mul_assoc]; exact h1 _ (h2 h hh)
  have h1 : cK a 0 = 1 := by ext x; simp [cK, prodF, cf]
  have := key (cK a 0) (Submodule.subset_span ⟨0, rfl⟩)
  rwa [h1, mul_one] at this

lemma adj_sep (ha : ∀ i, 0 < a i) : (Algebra.adjoin ℝ (Set.range (c1 a))).SeparatesPoints := by
  intro x y hxy
  have : ∃ j, x.1 j ≠ y.1 j := by
    by_contra hc
    push Not at hc
    exact hxy (Subtype.ext (PiLp.ext hc))
  obtain ⟨j, hj⟩ := this
  refine ⟨_, ⟨c1 a j, Algebra.subset_adjoin ⟨j, rfl⟩, rfl⟩, ?_⟩
  intro h
  apply hj
  have hx : ∀ z : cBox a, kap a j * z.1 j ∈ Set.Icc 0 Real.pi := by
    intro z
    have hz := z.2
    simp only [cBox, Set.mem_preimage, Set.mem_univ_pi] at hz
    have h1 := (hz j).1
    have h2 := (hz j).2
    have h3 := Real.pi_pos
    have h4 := ha j
    unfold kap
    refine ⟨by positivity, ?_⟩
    calc Real.pi / a j * z.1 j ≤ Real.pi / a j * a j := by gcongr
      _ = Real.pi := by field_simp
  have h2 := Real.injOn_cos (hx x) (hx y) h
  have : kap a j ≠ 0 := by
    have := ha j; have := Real.pi_pos; unfold kap; positivity
  exact mul_left_cancel₀ this h2

lemma complete (ha : ∀ i, 0 < a i) (u : Lp ℝ 2 (volume.restrict (openBox a)))
    (hu : ∀ m, inner ℝ (cM a m).1 u = 0) : u = 0 := by
  have hKm : MeasurableSet (cBox a) := (cBox_compact a).isClosed.measurableSet
  have : CompactSpace (cBox a) := isCompact_iff_compactSpace.1 (cBox_compact a)
  have hemb : MeasurableEmbedding (Subtype.val : cBox a → E n) := MeasurableEmbedding.subtype_coe hKm
  set ν : Measure (cBox a) := Measure.comap Subtype.val (volume.restrict (openBox a)) with hν
  have hmap : ν.map Subtype.val = volume.restrict (openBox a) := by
    rw [hν, hemb.map_comap, Subtype.range_coe, Measure.restrict_restrict hKm,
      Set.inter_eq_self_of_subset_right (box_sub a)]
  have iu0 : Integrable (fun x => u x) (volume.restrict (openBox a)) :=
    (Lp.memLp u).integrable (by norm_num)
  have iu : Integrable (fun x : cBox a => u x.1) ν := by
    have h0 : Integrable (fun x => u x) (ν.map Subtype.val) := by simpa only [hmap] using iu0
    exact hemb.integrable_map_iff.1 h0
  have tr : ∀ G : E n → ℝ, ∫ x in openBox a, G x = ∫ x : cBox a, G x.1 ∂ν := by
    intro G
    rw [← hmap, hemb.integral_map]
  have ih : ∀ h : C(cBox a, ℝ), Integrable (fun x : cBox a => u x.1 * h x) ν := by
    intro h
    refine iu.mul_bdd (c := ‖h‖) h.continuous.aestronglyMeasurable (Eventually.of_forall fun x => h.norm_coe_le_norm x)
  have L0 : ∀ h ∈ Submodule.span ℝ (Set.range (cK a)), ∫ x : cBox a, u x.1 * h x ∂ν = 0 := by
    intro h hh
    induction hh using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨m, rfl⟩ := hy
      refine (tr (fun x => u x * prodF (cf (kap a) m) x)).symm.trans ?_
      rw [← hu m, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [pairOf_fst a (contDiff_prodF (cf_smooth (kap a) m))] with x hx
      rw [cM, hx]; simp
    | zero => simp
    | add y z _ _ h1 h2 =>
      simp only [ContinuousMap.add_apply, mul_add]
      rw [integral_add (ih y) (ih z), h1, h2, add_zero]
    | smul r y _ h1 =>
      simp only [ContinuousMap.smul_apply, smul_eq_mul, mul_left_comm _ r]
      rw [integral_const_mul, h1, mul_zero]
  have L1 : ∀ h : C(cBox a, ℝ), ∫ x : cBox a, u x.1 * h x ∂ν = 0 := by
    intro h
    have hb : ∀ ε > 0, |∫ x : cBox a, u x.1 * h x ∂ν| ≤ 0 + ε := by
      intro ε hε
      set I := ∫ x : cBox a, |u x.1| ∂ν with hI
      have hI0 : 0 ≤ I := integral_nonneg fun _ => abs_nonneg _
      obtain ⟨g, hg⟩ := ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints
        _ (adj_sep a ha) h (ε / (I+1)) (by positivity)
      have e : ∫ x : cBox a, u x.1 * h x ∂ν = ∫ x : cBox a, u x.1 * (h - g.1) x ∂ν := by
        have h0 := L0 _ (adj_le a g.2)
        simp only [ContinuousMap.sub_apply, mul_sub]
        rw [integral_sub (ih h) (ih g.1), h0, sub_zero]
      rw [e, zero_add]
      calc _ ≤ ∫ x : cBox a, |u x.1 * (h - g.1) x| ∂ν := abs_integral_le_integral_abs
        _ ≤ ∫ x : cBox a, |u x.1| * (ε/(I+1)) ∂ν := by
            apply integral_mono (ih _).abs (iu.abs.mul_const _)
            intro x
            simp only [abs_mul]
            gcongr
            have := (h - g.1).norm_coe_le_norm x
            rw [norm_sub_rev] at hg
            exact this.trans hg.le
        _ = I * (ε/(I+1)) := by rw [integral_mul_const]
        _ ≤ ε := by
            rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
    have := le_of_forall_pos_le_add hb
    exact abs_nonpos_iff.1 this
  have h3 := (box_open a).ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume) (f := fun x => u x)
    (IntegrableOn.locallyIntegrableOn iu0) (by
      intro g hg _ hgs
      have e : ∫ x, g x • u x = ∫ x in openBox a, u x * g x := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
        · simp [mul_comm]
        · intro x hx
          have : g x = 0 := by
            by_contra hc; exact hx (hgs (subset_tsupport _ hc))
          rw [this, mul_zero]
      rw [e, tr (fun x => u x * g x)]
      exact L1 ⟨fun x => g x.1, hg.continuous.comp continuous_subtype_val⟩)
  rw [Lp.eq_zero_iff_ae_eq_zero]
  rw [Filter.EventuallyEq, ae_restrict_iff' (box_open a).measurableSet]
  exact h3

end complete
/-! min-max -/
section minmax

lemma sum_orth {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (F : Finset ι) (β : ι → ℝ)
    (G : ι → V) (h : ∀ m ∈ F, ∀ l ∈ F, m ≠ l → inner ℝ (G m) (G l) = 0) :
    ‖∑ m ∈ F, β m • G m‖^2 = ∑ m ∈ F, β m ^ 2 * inner ℝ (G m) (G m) := by
  classical
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  apply Finset.sum_congr rfl
  intro m hm
  rw [inner_sum, Finset.sum_eq_single_of_mem m hm]
  · rw [real_inner_smul_left, real_inner_smul_right]; ring
  · intro l hl hlm
    rw [real_inner_smul_left, real_inner_smul_right, h m hm l hl hlm.symm]; ring

variable {n : ℕ} (a : Fin n → ℝ)

/-- normalised cosine modes -/
noncomputable def vM (m : Fin n → ℕ) : Lp ℝ 2 (volume.restrict (openBox a)) := ‖(cM a m).1‖⁻¹ • (cM a m).1

lemma cM_norm (ha : ∀ i, 0 < a i) (m : Fin n → ℕ) : 0 < ‖(cM a m).1‖ := by
  have := cM_pos a ha m
  exact norm_pos_iff.2 (fun h => by rw [h, inner_zero_left] at this; exact lt_irrefl _ this)

lemma vM_orth (ha : ∀ i, 0 < a i) : Orthonormal ℝ (vM a) := by
  constructor
  · intro m
    have := cM_norm a ha m
    rw [vM, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ this.ne']
  · intro m l h
    change inner ℝ (vM a m) (vM a l) = 0
    rw [vM, vM, real_inner_smul_left, real_inner_smul_right, cM_orth a ha h]; simp

lemma vM_complete (ha : ∀ i, 0 < a i) : (Submodule.span ℝ (Set.range (vM a)))ᗮ = ⊥ := by
  rw [eq_bot_iff]
  intro u hu
  rw [Submodule.mem_bot]
  apply complete a ha
  intro m
  have h1 := (Submodule.mem_orthogonal _ _).1 hu (vM a m) (Submodule.subset_span ⟨m, rfl⟩)
  rw [vM, real_inner_smul_left] at h1
  exact (mul_eq_zero.1 h1).resolve_left (inv_ne_zero (cM_norm a ha m).ne')

lemma parseval (ha : ∀ i, 0 < a i) (u : Lp ℝ 2 (volume.restrict (openBox a))) :
    HasSum (fun m => (inner ℝ u (vM a m))^2) (‖u‖^2) := by
  have h := (HilbertBasis.mkOfOrthogonalEqBot (vM_orth a ha) (vM_complete a ha)).hasSum_inner_mul_inner u u
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot, real_inner_self_eq_norm_sq] at h
  have e : (fun m => (inner ℝ u (vM a m))^2) = fun m => inner ℝ u (vM a m) * inner ℝ (vM a m) u := by
    ext m; rw [real_inner_comm (vM a m) u, sq]
  rw [e]; exact h

/-- lower bound for the Dirichlet integral of a function orthogonal to the low modes -/
lemma rayleigh_lower (ha : ∀ i, 0 < a i) {w : Pairs (openBox a)} (hw : w ∈ H1 (openBox a)) (t' : ℝ)
    (h : ∀ m, En (kap a) m < t' → inner ℝ w.1 (cM a m).1 = 0) :
    t' * ‖w.1‖^2 ≤ ‖w.2‖^2 := by
  apply hasSum_le_of_sum_le ((parseval a ha w.1).mul_left t')
  intro F
  set α := fun m => inner ℝ w.1 (vM a m) with hα
  set β := fun m => α m * ‖(cM a m).1‖⁻¹ with hβ
  have hαc : ∀ m, α m = ‖(cM a m).1‖⁻¹ * inner ℝ w.1 (cM a m).1 := by
    intro m; simp only [hα, vM]; rw [real_inner_smul_right]
  set Q := ∑ m ∈ F, En (kap a) m * α m ^ 2 with hQ
  set z := ∑ m ∈ F, β m • (cM a m).2 with hz
  have z1 : inner ℝ w.2 z = Q := by
    rw [hz, inner_sum]
    apply Finset.sum_congr rfl
    intro m _
    rw [real_inner_smul_right, cM_weak a ha m hw]
    simp only [hβ]
    rw [hαc]; ring
  have z2 : ‖z‖^2 = Q := by
    rw [hz, sum_orth]
    · apply Finset.sum_congr rfl
      intro m _
      rw [cM_weak a ha m (cM_H1 a m), real_inner_self_eq_norm_sq]
      have := (cM_norm a ha m).ne'
      simp only [hβ]
      field_simp
    · intro m _ l _ hml
      rw [cM_weak a ha l (cM_H1 a m), cM_orth a ha hml, mul_zero]
  have h1 : 0 ≤ ‖w.2 - z‖^2 := by positivity
  rw [norm_sub_sq_real, z1, z2] at h1
  have h2 : ∑ m ∈ F, t' * α m ^ 2 ≤ Q := by
    apply Finset.sum_le_sum
    intro m _
    by_cases hm : En (kap a) m < t'
    · rw [hαc, h m hm]; simp
    · push Not at hm; gcongr
  linarith

lemma pairOf_add {φ ψ : E n → ℝ} (h1 : ContDiff ℝ (⊤ : ℕ∞) φ) (h2 : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    pairOf a h1 + pairOf a h2 = pairOf a (h1.add h2) := by
  have hg : ∀ x, gradient (φ + ψ) x = gradient φ x + gradient ψ x := by
    intro x
    unfold gradient
    rw [fderiv_add (h1.differentiable (by simp) x) (h2.differentiable (by simp) x), map_add]
  apply Prod.ext
  · apply Lp.ext
    filter_upwards [pairOf_fst a h1, pairOf_fst a h2, pairOf_fst a (h1.add h2),
      Lp.coeFn_add (pairOf a h1).1 (pairOf a h2).1] with x e1 e2 e3 e4
    rw [Prod.fst_add, e4, e3, Pi.add_apply, e1, e2]
  · apply Lp.ext
    filter_upwards [pairOf_snd a h1, pairOf_snd a h2, pairOf_snd a (h1.add h2),
      Lp.coeFn_add (pairOf a h1).2 (pairOf a h2).2] with x e1 e2 e3 e4
    rw [Prod.snd_add, e4, e3, Pi.add_apply, e1, e2]; exact (hg x).symm

lemma pairOf_smul (r : ℝ) {φ : E n → ℝ} (h1 : ContDiff ℝ (⊤ : ℕ∞) φ) :
    r • pairOf a h1 = pairOf a (h1.const_smul r) := by
  have hg : ∀ x, gradient (r • φ) x = r • gradient φ x := by
    intro x
    unfold gradient
    rw [fderiv_const_smul (h1.differentiable (by simp) x)]
    simp
  apply Prod.ext
  · apply Lp.ext
    filter_upwards [pairOf_fst a h1, pairOf_fst a (h1.const_smul r),
      Lp.coeFn_smul r (pairOf a h1).1] with x e1 e3 e4
    rw [Prod.smul_fst, e4, e3, Pi.smul_apply, e1]
  · apply Lp.ext
    filter_upwards [pairOf_snd a h1, pairOf_snd a (h1.const_smul r),
      Lp.coeFn_smul r (pairOf a h1).2] with x e1 e3 e4
    rw [Prod.smul_snd, e4, e3, Pi.smul_apply, e1]; exact (hg x).symm

lemma pairOf_congr {φ ψ : E n → ℝ} (h1 : ContDiff ℝ (⊤ : ℕ∞) φ) (h2 : ContDiff ℝ (⊤ : ℕ∞) ψ) (e : φ = ψ) :
    pairOf a h1 = pairOf a h2 := by subst e; rfl

lemma pairOf_zero : pairOf a (φ := fun _ => 0) contDiff_const = 0 := by
  have h := pairOf_smul a 0 (φ := fun _ => 0) contDiff_const
  rw [zero_smul] at h
  exact (pairOf_congr a _ _ (by ext; simp)).trans h.symm

/-- the test functions with their gradients form a subspace -/
def tests : Submodule ℝ (Pairs (openBox a)) where
  carrier := {w | ∃ φ : E n → ℝ, IsTest (openBox a) φ ∧
    w.1 =ᵐ[volume.restrict (openBox a)] φ ∧ w.2 =ᵐ[volume.restrict (openBox a)] gradient φ}
  add_mem' := by
    rintro w v ⟨φ, h1, h2, h3⟩ ⟨ψ, k1, k2, k3⟩
    have ew : w = pairOf a h1.smooth := Prod.ext (Lp.ext (h2.trans (pairOf_fst a _).symm)) (Lp.ext (h3.trans (pairOf_snd a _).symm))
    have ev : v = pairOf a k1.smooth := Prod.ext (Lp.ext (k2.trans (pairOf_fst a _).symm)) (Lp.ext (k3.trans (pairOf_snd a _).symm))
    refine ⟨φ + ψ, ⟨h1.smooth.add k1.smooth, h1.compact.add k1.compact, ?_⟩, ?_, ?_⟩
    · exact (tsupport_add φ ψ).trans (Set.union_subset h1.inside k1.inside)
    · rw [ew, ev, pairOf_add]; exact pairOf_fst a _
    · rw [ew, ev, pairOf_add]; exact pairOf_snd a _
  zero_mem' := by
    refine ⟨fun _ => 0, ⟨contDiff_const, HasCompactSupport.zero, ?_⟩, ?_, ?_⟩
    · have : tsupport (fun _ : E n => (0:ℝ)) = ∅ := tsupport_eq_empty_iff.2 rfl
      rw [this]; exact Set.empty_subset _
    · rw [← pairOf_zero a]; exact pairOf_fst a _
    · rw [← pairOf_zero a]; exact pairOf_snd a _
  smul_mem' := by
    rintro r w ⟨φ, h1, h2, h3⟩
    have ew : w = pairOf a h1.smooth := Prod.ext (Lp.ext (h2.trans (pairOf_fst a _).symm)) (Lp.ext (h3.trans (pairOf_snd a _).symm))
    have hs : tsupport (r • φ) ⊆ tsupport φ := closure_mono (Function.support_const_smul_subset r φ)
    refine ⟨r • φ, ⟨h1.smooth.const_smul r, h1.compact.of_isClosed_subset (isClosed_tsupport _) hs, hs.trans h1.inside⟩, ?_, ?_⟩
    · rw [ew, pairOf_smul]; exact pairOf_fst a _
    · rw [ew, pairOf_smul]; exact pairOf_snd a _

lemma H10_eq : H10 (openBox a) = ((tests a).topologicalClosure : Set (Pairs (openBox a))) := rfl

/-- the span of sine modes -/
noncomputable def sSp (S : Finset (Fin n → ℕ)) : Submodule ℝ (Pairs (openBox a)) :=
  Submodule.span ℝ (Set.range fun m : S => sM a m)

lemma sSp_H10 (ha : ∀ i, 0 < a i) (S : Finset (Fin n → ℕ)) : (sSp a S : Set (Pairs (openBox a))) ⊆ H10 (openBox a) := by
  rw [H10_eq]
  have : sSp a S ≤ (tests a).topologicalClosure := by
    apply Submodule.span_le.2
    rintro _ ⟨m, rfl⟩
    exact sM_H10 a ha m
  exact this

lemma sSp_H1 (S : Finset (Fin n → ℕ)) : (sSp a S : Set (Pairs (openBox a))) ⊆ H1 (openBox a) := by
  intro w hw
  have : ∃ (φ : E n → ℝ) (h : ContDiff ℝ (⊤ : ℕ∞) φ), w = pairOf a h := by
    induction hw using Submodule.span_induction with
    | mem x hx => obtain ⟨m, rfl⟩ := hx; exact ⟨_, _, rfl⟩
    | zero => exact ⟨_, _, (pairOf_zero a).symm⟩
    | add x y _ _ h1 h2 =>
      obtain ⟨φ, h, rfl⟩ := h1
      obtain ⟨ψ, k, rfl⟩ := h2
      exact ⟨_, _, pairOf_add a h k⟩
    | smul r x _ h1 =>
      obtain ⟨φ, h, rfl⟩ := h1
      exact ⟨_, _, pairOf_smul a r h⟩
  obtain ⟨φ, h, rfl⟩ := this
  exact smooth_H1 a h

lemma sSp_rank (ha : ∀ i, 0 < a i) (S : Finset (Fin n → ℕ)) (hS : ∀ m ∈ S, ∀ i, 1 ≤ m i) :
    Module.finrank ℝ (sSp a S) = S.card := by
  have h1 : LinearIndependent ℝ (fun m : S => (sM a m).1) := by
    apply linearIndependent_of_ne_zero_of_inner_eq_zero (𝕜 := ℝ)
    · intro m h0
      have := sM_pos a ha m (hS m m.2)
      rw [h0, inner_zero_left] at this
      exact lt_irrefl _ this
    · intro m l h
      exact sM_orth a ha (hS m m.2) (fun h' => h (Subtype.ext h'))
  have h2 : LinearIndependent ℝ (fun m : S => sM a m) :=
    LinearIndependent.of_comp (LinearMap.fst ℝ _ _) h1
  rw [sSp, finrank_span_eq_card h2, Fintype.card_coe]

lemma sSp_ray (ha : ∀ i, 0 < a i) (S : Finset (Fin n → ℕ)) (hS : ∀ m ∈ S, ∀ i, 1 ≤ m i) (s : ℝ)
    (hs : ∀ m ∈ S, En (kap a) m ≤ s) : ∀ w ∈ sSp a S, ‖w.2‖^2 ≤ s * ‖w.1‖^2 := by
  intro w hw
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hw
  have o1 : ∀ m ∈ (Finset.univ : Finset S), ∀ l ∈ (Finset.univ : Finset S), m ≠ l →
      inner ℝ (sM a m).1 (sM a l).1 = 0 := fun m _ l _ h =>
    sM_orth a ha (hS m m.2) (fun h' => h (Subtype.ext h'))
  have o2 : ∀ m ∈ (Finset.univ : Finset S), ∀ l ∈ (Finset.univ : Finset S), m ≠ l →
      inner ℝ (sM a m).2 (sM a l).2 = 0 := fun m hm l hl h => by
    rw [sM_weak a l (sM_H10 a ha m), o1 m hm l hl h, mul_zero]
  have e1 : (∑ m : S, c m • sM a m).1 = ∑ m : S, c m • (sM a m).1 := by
    simp [Prod.fst_sum]
  have e2 : (∑ m : S, c m • sM a m).2 = ∑ m : S, c m • (sM a m).2 := by
    simp [Prod.snd_sum]
  rw [e1, e2, sum_orth _ _ _ o1, sum_orth _ _ _ o2, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro m _
  rw [sM_weak a m (sM_H10 a ha m)]
  have h1 := sM_pos a ha m (hS m m.2)
  have h2 := hs m m.2
  have h3 : En (kap a) m * inner ℝ (sM a m).1 (sM a m).1 ≤ s * inner ℝ (sM a m).1 (sM a m).1 := by gcongr
  nlinarith [sq_nonneg (c m)]

lemma cand_nonneg {Ω : Set (E n)} {W : Set (Pairs Ω)} {k : ℕ} (hk : 1 ≤ k) {t : ℝ}
    (h : ∃ V : Submodule ℝ (Pairs Ω), (V : Set (Pairs Ω)) ⊆ W ∧
    Module.finrank ℝ V = k ∧ ∀ w ∈ V, ‖w.2‖ ^ 2 ≤ t * ‖w.1‖ ^ 2) : 0 ≤ t := by
  obtain ⟨V, _, h2, h3⟩ := h
  have : V ≠ ⊥ := by
    rintro rfl
    rw [finrank_bot] at h2; omega
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot this
  have h4 := h3 w hw
  by_contra hc
  push Not at hc
  have h5 : ‖w.2‖^2 = 0 := by nlinarith [sq_nonneg ‖w.2‖, sq_nonneg ‖w.1‖]
  have h6 : ‖w.1‖^2 = 0 := by nlinarith [sq_nonneg ‖w.2‖, sq_nonneg ‖w.1‖]
  exact hw0 (Prod.ext (norm_eq_zero.1 (pow_eq_zero_iff (by norm_num) |>.1 h6))
    (norm_eq_zero.1 (pow_eq_zero_iff (by norm_num) |>.1 h5)))

lemma dir_nonneg {k : ℕ} (hk : 1 ≤ k) : 0 ≤ dirichletEigenvalue (openBox a) k :=
  Real.sInf_nonneg fun _ h => cand_nonneg hk h

/-- upper bound for the Dirichlet eigenvalues -/
lemma dir_le (ha : ∀ i, 0 < a i) {k : ℕ} (hk : 1 ≤ k) (S : Finset (Fin n → ℕ)) (hc : S.card = k)
    (hS : ∀ m ∈ S, ∀ i, 1 ≤ m i) (s : ℝ) (hs : ∀ m ∈ S, En (kap a) m ≤ s) :
    dirichletEigenvalue (openBox a) k ≤ s :=
  csInf_le ⟨0, fun _ h => cand_nonneg hk h⟩
    ⟨sSp a S, sSp_H10 a ha S, (sSp_rank a ha S hS).trans hc, sSp_ray a ha S hS s hs⟩

lemma low_finite (ha : ∀ i, 0 < a i) (t : ℝ) : {m : Fin n → ℕ | En (kap a) m ≤ t}.Finite := by
  have hκ : ∀ i, 0 < kap a i := fun i => div_pos Real.pi_pos (ha i)
  apply (Set.Finite.pi (t := fun i => Set.Iic ⌊√t / kap a i⌋₊) (fun i => Set.finite_Iic _)).subset
  intro m hm i _
  apply Nat.le_floor
  rw [le_div_iff₀ (hκ i), mul_comm]
  exact Real.le_sqrt_of_sq_le ((En_coord_le _ m i).trans hm)

/-- lower bound for the Neumann eigenvalues -/
lemma neu_low (hn : 1 ≤ n) (ha : ∀ i, 0 < a i) {K : ℕ} (hK : 1 ≤ K) {t : ℝ}
    (h : neumannEigenvalue (openBox a) K ≤ t) :
    ∃ T : Finset (Fin n → ℕ), (∀ m ∈ T, En (kap a) m ≤ t) ∧ K ≤ T.card := by
  classical
  refine ⟨(low_finite a ha t).toFinset, fun m hm => (Set.Finite.mem_toFinset (low_finite a ha t)).1 hm, ?_⟩
  by_contra hc
  push Not at hc
  set N := (low_finite a ha t).toFinset with hN
  -- the next energy
  obtain ⟨t', ht', hgap⟩ : ∃ t' > t, ∀ m, En (kap a) m < t' → m ∈ N := by
    set F := insert (t+1) (((low_finite a ha (t+1)).toFinset \ N).image (En (kap a))) with hF
    have hne : F.Nonempty := Finset.insert_nonempty _ _
    refine ⟨F.min' hne, ?_, ?_⟩
    · have h0 : ∀ y ∈ F, t < y := by
        intro y hy
        rw [hF, Finset.mem_insert, Finset.mem_image] at hy
        rcases hy with e | ⟨m, hm, e⟩
        · rw [e]; linarith
        · rw [← e]
          have h2 := (Finset.mem_sdiff.1 hm).2
          rw [hN, Set.Finite.mem_toFinset] at h2
          exact not_le.1 h2
      exact h0 _ (F.min'_mem hne)
    · intro m hm
      by_contra hmN
      have h1 : En (kap a) m < t + 1 := hm.trans_le (F.min'_le _ (Finset.mem_insert_self _ _))
      have h2 : En (kap a) m ∈ F := by
        apply Finset.mem_insert_of_mem
        apply Finset.mem_image_of_mem
        rw [Finset.mem_sdiff, Set.Finite.mem_toFinset]
        exact ⟨h1.le, hmN⟩
      exact absurd (F.min'_le _ h2) (not_le.2 hm)
  have hlow : t' ≤ neumannEigenvalue (openBox a) K := by
    apply le_csInf
    · -- some subspace of dimension `K`
      set S : Finset (Fin n → ℕ) := (Finset.range K).image (fun j _ => j+1) with hS
      have hSc : S.card = K := by
        rw [hS, Finset.card_image_of_injective, Finset.card_range]
        intro i j hij
        have := congrFun hij ⟨0, hn⟩
        simpa using this
      have hS1 : ∀ m ∈ S, ∀ i, 1 ≤ m i := by
        intro m hm i
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hm
        exact Nat.le_add_left 1 j
      refine ⟨∑ m ∈ S, En (kap a) m, sSp a S, sSp_H1 a S, (sSp_rank a ha S hS1).trans hSc, sSp_ray a ha S hS1 _ ?_⟩
      intro m hm
      exact Finset.single_le_sum (f := En (kap a)) (fun l _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hm
    · rintro s ⟨V, hV1, hV2, hV3⟩
      have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
      set L : V →ₗ[ℝ] (N → ℝ) := LinearMap.pi fun m =>
        ((innerSL ℝ (cM a m).1).toLinearMap ∘ₗ LinearMap.fst ℝ _ _) ∘ₗ V.subtype with hL
      have hker : LinearMap.ker L ≠ ⊥ := by
        apply LinearMap.ker_ne_bot_of_finrank_lt
        rw [hV2, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
        exact hc
      obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
      have hw2 : ∀ m, En (kap a) m < t' → inner ℝ w.1.1 (cM a m).1 = 0 := by
        intro m hm
        have := congrFun (LinearMap.mem_ker.1 hw) ⟨m, hgap m hm⟩
        rw [real_inner_comm]
        simpa [hL] using this
      have h1 := rayleigh_lower a ha (hV1 w.2) t' hw2
      have h2 := hV3 w.1 w.2
      have h3 : 0 < ‖w.1.1‖^2 := by
        rcases (sq_nonneg ‖w.1.1‖).eq_or_lt with e | e
        · exfalso
          rw [← e, mul_zero] at h2
          apply hw0
          apply Subtype.ext
          exact Prod.ext (norm_eq_zero.1 (pow_eq_zero_iff (by norm_num) |>.1 e.symm))
            (norm_eq_zero.1 (pow_eq_zero_iff (by norm_num) |>.1 (le_antisymm h2 (sq_nonneg _))))
        · exact e
      exact le_of_mul_le_mul_right (h1.trans h2) h3
  linarith

end minmax

end OMA.P_arxiv_2405_18079_c2

open MeasureTheory Filter Asymptotics OMA.S_arxiv_2405_18079_c2 OMA.P_arxiv_2405_18079_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2405_18079_c2.main := by
  intro n hn 𝒟 _ ⟨a, ha, haD⟩ p hp
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨C, hC⟩ := count_bound (kap a) (fun i => div_pos Real.pi_pos (ha i))
  apply IsBigO.of_bound C
  filter_upwards [hp _ haD, eventually_ge_atTop 1] with k hk hk1
  have h := hC (dirichletEigenvalue (openBox a) k) (dir_nonneg a hk1) k (k + p k) hk1 ?_
    (neu_low a hn ha (by omega) hk)
  · rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
    push_cast at h ⊢
    linarith
  · intro S hS
    by_contra hc
    push Not at hc
    obtain ⟨S', hS', hcard⟩ := Finset.exists_subset_card_eq hc
    have hne : S'.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨m0, hm0, hmax⟩ := S'.exists_max_image (En (kap a)) hne
    have h1 := dir_le a ha hk1 S' hcard (fun m hm => (hS m (hS' hm)).1) _ hmax
    exact absurd (hS m0 (hS' hm0)).2 (not_lt.2 h1)
