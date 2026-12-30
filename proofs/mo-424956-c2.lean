import OMAStatements.S_mo_424956_c2
import Mathlib

namespace OMA.P_mo_424956_c2

open Filter Topology NNReal ENNReal OMA.S_mo_424956_c2
open scoped UniformConvergence ContDiff

lemma smooth_g : ContDiff ℝ ∞ (deriv Real.smoothTransition) :=
  (contDiff_infty_iff_deriv.1 (Real.smoothTransition.contDiff (n := ⊤))).2

lemma supp_g : HasCompactSupport (deriv Real.smoothTransition) := by
  refine HasCompactSupport.intro (isCompact_Icc (a := (0:ℝ)) (b := 1)) ?_
  intro x hx
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
  rcases hx with hx | hx
  · have : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      exact Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
    rw [this.deriv_eq]; simp
  · have : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact Real.smoothTransition.one_of_one_le (le_of_lt hy)
    rw [this.deriv_eq]; simp

lemma bound_g (j : ℕ) : ∃ C : ℝ, ∀ x, ‖iteratedDeriv j (deriv Real.smoothTransition) x‖ ≤ C := by
  have hs : HasCompactSupport (iteratedDeriv j (deriv Real.smoothTransition)) := by
    induction j with
    | zero => simpa using supp_g
    | succ j ih => rw [iteratedDeriv_succ]; exact ih.deriv
  exact hs.exists_bound_of_continuous
    (smooth_g.continuous_iteratedDeriv j (by exact_mod_cast le_top))

lemma iter_scale (c a : ℝ) (j : ℕ) :
    iteratedDeriv j (fun x => c * deriv Real.smoothTransition (c * (x - a))) =
      fun x => c ^ (j + 1) * iteratedDeriv j (deriv Real.smoothTransition) (c * (x - a)) := by
  induction j with
  | zero => ext x; simp
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    ext x
    have hd : Differentiable ℝ (iteratedDeriv j (deriv Real.smoothTransition)) :=
      smooth_g.differentiable_iteratedDeriv j (by exact_mod_cast WithTop.coe_lt_top _)
    have h1 : HasDerivAt (fun x : ℝ => c * (x - a)) c x := by
      simpa using ((hasDerivAt_id x).sub_const a).const_mul c
    have h2 := ((hd (c * (x - a))).hasDerivAt.comp x h1).const_mul (c ^ (j + 1))
    have h3 := h2.deriv
    simp only [Function.comp_def] at h3
    rw [h3, iteratedDeriv_succ]
    ring

lemma family (m : ℕ) : ∃ s : ℝ, 0 < s ∧ ∀ a : ℝ, ∃ F ∈ smoothCDF m,
    (∀ x, x ≤ a → F x = 0) ∧ ∀ x, a + s ≤ x → F x = 1 := by
  choose C hC using bound_g
  have hC0 : ∀ j, 0 ≤ C j := fun j => (norm_nonneg _).trans (hC j 0)
  have hS0 : 0 ≤ ∑ j ∈ Finset.range (m + 1), C j := Finset.sum_nonneg fun j _ => hC0 j
  set s : ℝ := 1 + ∑ j ∈ Finset.range (m + 1), C j with hs
  have hs1 : 1 ≤ s := by linarith
  have hs0 : 0 < s := by linarith
  have hc0 : 0 < s⁻¹ := inv_pos.2 hs0
  have hc1 : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs1
  refine ⟨s, hs0, fun a => ⟨fun x => Real.smoothTransition (s⁻¹ * (x - a)), ?_, ?_, ?_⟩⟩
  rotate_left
  · intro x hx
    exact Real.smoothTransition.zero_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos hc0.le (by linarith))
  · intro x hx
    apply Real.smoothTransition.one_of_one_le
    rw [inv_mul_eq_div, one_le_div hs0]; linarith
  refine ⟨?_, ?_, ?_, fun x => s⁻¹ * deriv Real.smoothTransition (s⁻¹ * (x - a)), ?_, ?_, ?_⟩
  · intro x y hxy
    exact Real.smoothTransition.monotone (by gcongr)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_le_atBot a] with x hx
    exact (Real.smoothTransition.zero_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos hc0.le (by linarith))).symm
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (a + s)] with x hx
    symm
    apply Real.smoothTransition.one_of_one_le
    rw [inv_mul_eq_div, one_le_div hs0]; linarith
  · intro x
    have h1 : HasDerivAt (fun x : ℝ => s⁻¹ * (x - a)) s⁻¹ x := by
      simpa using ((hasDerivAt_id x).sub_const a).const_mul s⁻¹
    have hd : Differentiable ℝ Real.smoothTransition :=
      (Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num)
    have h2 := (hd (s⁻¹ * (x - a))).hasDerivAt.comp x h1
    exact h2.congr_deriv (mul_comm _ _)
  · have : ContDiff ℝ m (deriv Real.smoothTransition) :=
      smooth_g.of_le (by exact_mod_cast le_top)
    exact contDiff_const.mul (this.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)))
  · calc _ ≤ ∑ j ∈ Finset.range (m + 1), ENNReal.ofReal (s⁻¹ * C j) := by
          refine Finset.sum_le_sum fun j _ => iSup_le fun x => ?_
          rw [iter_scale, ← ofReal_norm]
          apply ENNReal.ofReal_le_ofReal
          rw [norm_mul, Real.norm_of_nonneg (by positivity)]
          have : s⁻¹ ^ (j + 1) ≤ s⁻¹ := pow_le_of_le_one hc0.le hc1 (by omega)
          exact mul_le_mul this (hC _ _) (norm_nonneg _) hc0.le
      _ = ENNReal.ofReal (s⁻¹ * ∑ j ∈ Finset.range (m + 1), C j) := by
          rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg]
          intro j _; exact mul_nonneg hc0.le (hC0 j)
      _ ≤ 1 := by
          rw [← ENNReal.ofReal_one]
          apply ENNReal.ofReal_le_ofReal
          rw [inv_mul_eq_div, div_le_one hs0]; linarith

lemma pigeon (m : ℕ) {ι : Type*} [Finite ι] (P : ι → (ℝ → ℝ) → Prop)
    (h : ∀ F ∈ smoothCDF m, ∃ k, P k F) :
    ∃ k F G x, P k F ∧ P k G ∧ F x = 1 ∧ G x = 0 := by
  obtain ⟨s, hs, hF⟩ := family m
  choose F hFm hF0 hF1 using hF
  choose k hk using fun n : ℕ => h (F (n * s)) (hFm _)
  obtain ⟨i, j, hij, he⟩ := Finite.exists_ne_map_eq_of_infinite k
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm he.symm (by omega)
  refine ⟨k i, F (i * s), F (j * s), j * s, hk i, he ▸ hk j, ?_, hF0 _ _ le_rfl⟩
  apply hF1
  have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hlt
  nlinarith

lemma mem_unit {m : ℕ} {F : ℝ → ℝ} (hF : F ∈ smoothCDF m) (x : ℝ) : 0 ≤ F x ∧ F x ≤ 1 :=
  ⟨hF.1.le_of_tendsto hF.2.1 x, hF.1.ge_of_tendsto hF.2.2.1 x⟩

lemma edist_le_iff (F G : ℝ →ᵤ ℝ) (ε : ℝ≥0) :
    edist F G ≤ ε ↔ ∀ x, |UniformFun.toFun F x - UniformFun.toFun G x| ≤ ε := by
  rw [UniformFun.edist_def, iSup_le_iff]
  refine forall_congr' fun x => ?_
  rw [edist_dist, Real.dist_eq, ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top,
    ENNReal.coe_toReal]

lemma bracket_top (m : ℕ) (ε : ℝ≥0) (h : ε < 1) : bracketingNumber ε (smoothCDF m) = ⊤ := by
  have h' : (ε : ℝ) < 1 := by exact_mod_cast h
  unfold bracketingNumber
  rw [sInf_eq_top]
  rintro _ ⟨n, -, l, u, hlu, hc⟩
  exfalso
  obtain ⟨k, F, G, x, hF, hG, h1, h0⟩ :=
    pigeon m (fun k F => ∀ x, l k x ≤ F x ∧ F x ≤ u k x) hc
  have a1 := (hF x).2
  have a2 := (hG x).1
  have a3 := (abs_le.1 (hlu k x)).2
  linarith

lemma bracket_one (m : ℕ) (ε : ℝ≥0) (h : 1 ≤ ε) : bracketingNumber ε (smoothCDF m) = 1 := by
  have h' : (1 : ℝ) ≤ ε := by exact_mod_cast h
  unfold bracketingNumber
  apply le_antisymm
  · apply sInf_le
    refine ⟨1, by simp, fun _ _ => 0, fun _ _ => 1, by simpa using h', fun F hF => ⟨0, mem_unit hF⟩⟩
  · apply le_sInf
    rintro _ ⟨n, rfl, l, u, hlu, hc⟩
    obtain ⟨s, -, hF⟩ := family m
    obtain ⟨F, hF, -⟩ := hF 0
    obtain ⟨k, -⟩ := hc F hF
    have := k.pos
    exact_mod_cast this

lemma nonempty (m : ℕ) : (UniformFun.toFun ⁻¹' smoothCDF m : Set (ℝ →ᵤ ℝ)).Nonempty := by
  obtain ⟨s, -, hF⟩ := family m
  obtain ⟨F, hF, -⟩ := hF 0
  exact ⟨UniformFun.ofFun F, hF⟩

lemma ext_top (m : ℕ) (ε : ℝ≥0) (h : ε < 1 / 2) :
    Metric.externalCoveringNumber ε (UniformFun.toFun ⁻¹' smoothCDF m : Set (ℝ →ᵤ ℝ)) = ⊤ := by
  have h' : (ε : ℝ) < 1 / 2 := by exact_mod_cast h
  unfold Metric.externalCoveringNumber
  simp only [iInf_eq_top]
  intro C hC
  rw [Set.encard_eq_top_iff]
  intro hfin
  have := hfin.to_subtype
  obtain ⟨k, F, G, x, hF, hG, h1, h0⟩ :=
    pigeon m (fun (k : C) F => edist (UniformFun.ofFun F) (k : ℝ →ᵤ ℝ) ≤ ε) (by
      intro F hF
      obtain ⟨y, hy, hd⟩ := hC (x := UniformFun.ofFun F) hF
      exact ⟨⟨y, hy⟩, hd⟩)
  have a1 := abs_le.1 ((edist_le_iff _ _ _).1 hF x)
  have a2 := abs_le.1 ((edist_le_iff _ _ _).1 hG x)
  simp only [UniformFun.toFun_ofFun, h1, h0] at a1 a2
  linarith [a1.2, a2.1]

lemma ext_one (m : ℕ) (ε : ℝ≥0) (h : 1 / 2 ≤ ε) :
    Metric.externalCoveringNumber ε (UniformFun.toFun ⁻¹' smoothCDF m : Set (ℝ →ᵤ ℝ)) = 1 := by
  have h' : (1 / 2 : ℝ) ≤ ε := by exact_mod_cast h
  apply le_antisymm
  · have hc : Metric.IsCover ε (UniformFun.toFun ⁻¹' smoothCDF m : Set (ℝ →ᵤ ℝ))
        {UniformFun.ofFun fun _ => 1 / 2} := by
      intro F hF
      refine ⟨_, rfl, (edist_le_iff _ _ _).2 fun x => ?_⟩
      have : 0 ≤ UniformFun.toFun F x ∧ UniformFun.toFun F x ≤ 1 := mem_unit hF x
      rw [UniformFun.toFun_ofFun, abs_le]
      constructor <;> linarith [this.1, this.2]
    simpa using hc.externalCoveringNumber_le_encard
  · exact Order.one_le_iff_pos.2 (Metric.externalCoveringNumber_pos_iff.2 (nonempty m))

lemma int_top (m : ℕ) (ε : ℝ≥0) (h : ε < 1) :
    Metric.coveringNumber ε (UniformFun.toFun ⁻¹' smoothCDF m : Set (ℝ →ᵤ ℝ)) = ⊤ := by
  have h' : (ε : ℝ) < 1 := by exact_mod_cast h
  unfold Metric.coveringNumber
  simp only [iInf_eq_top]
  intro C hCs hC
  rw [Set.encard_eq_top_iff]
  intro hfin
  have hev : ∀ᶠ x in atBot, ∀ G ∈ C, UniformFun.toFun G x < 1 - ε := by
    rw [hfin.eventually_all]
    intro G hG
    exact (hCs hG).2.1.eventually_lt_const (by linarith)
  obtain ⟨M, hM⟩ := hev.exists
  obtain ⟨s, -, hF⟩ := family m
  obtain ⟨F, hF, -, hF1⟩ := hF (M - s)
  obtain ⟨G, hG, hd⟩ := hC (x := UniformFun.ofFun F) hF
  have a1 := abs_le.1 ((edist_le_iff _ _ _).1 hd M)
  rw [UniformFun.toFun_ofFun, hF1 M (by linarith)] at a1
  linarith [hM G hG, a1.2]

lemma int_one (m : ℕ) (ε : ℝ≥0) (h : 1 ≤ ε) :
    Metric.coveringNumber ε (UniformFun.toFun ⁻¹' smoothCDF m : Set (ℝ →ᵤ ℝ)) = 1 := by
  have h' : (1 : ℝ) ≤ ε := by exact_mod_cast h
  refine Metric.coveringNumber_eq_one_of_ediam_le (nonempty m) (Metric.ediam_le ?_)
  intro F hF G hG
  refine (edist_le_iff _ _ _).2 fun x => ?_
  have h1 : 0 ≤ UniformFun.toFun F x ∧ UniformFun.toFun F x ≤ 1 := mem_unit hF x
  have h2 : 0 ≤ UniformFun.toFun G x ∧ UniformFun.toFun G x ≤ 1 := mem_unit hG x
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

end OMA.P_mo_424956_c2

open OMA.P_mo_424956_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_424956_c2.main := by
  intro m ε
  refine ⟨?_, ?_, ?_⟩
  · split_ifs with h
    · exact bracket_top m ε h
    · exact bracket_one m ε (not_lt.1 h)
  · split_ifs with h
    · exact ext_top m ε h
    · exact ext_one m ε (not_lt.1 h)
  · split_ifs with h
    · exact int_top m ε h
    · exact int_one m ε (not_lt.1 h)
