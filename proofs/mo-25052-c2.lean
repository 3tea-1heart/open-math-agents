import OMAStatements.S_mo_25052_c2

namespace OMA.P_mo_25052_c2

open scoped Pointwise
open MeasureTheory ProbabilityTheory OMA.S_mo_25052_c2 Module

/-- Supporting functional at a point outside a convex set, in finite dimension. -/
lemma support {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {C : Set V} (hC : Convex ℝ C) (hne : C.Nonempty) (h0 : (0 : V) ∉ C) :
    ∃ l : V →L[ℝ] ℝ, l ≠ 0 ∧ ∀ c ∈ C, l c ≤ 0 := by
  by_cases hi : (interior C).Nonempty
  · obtain ⟨l, hl, h⟩ := geometric_hahn_banach_of_nonempty_interior_point (x := (0 : V)) hC
      (fun h => h0 (interior_subset h)) hi
    exact ⟨l, hl, fun c hc => by simpa using h c hc⟩
  · rw [hC.interior_nonempty_iff_affineSpan_eq_top] at hi
    obtain ⟨c0, hc0⟩ := hne
    have hd : (affineSpan ℝ C).direction < ⊤ := by
      rw [lt_top_iff_ne_top]
      intro h
      exact hi ((AffineSubspace.direction_eq_top_iff_of_nonempty
        ⟨c0, subset_affineSpan ℝ C hc0⟩).1 h)
    obtain ⟨g, hg, hk⟩ := Submodule.exists_le_ker_of_lt_top _ hd
    have hgl : g.toContinuousLinearMap ≠ 0 := by
      intro h
      apply hg
      ext v
      simpa using congrArg (fun q : V →L[ℝ] ℝ => q v) h
    have hconst : ∀ c ∈ C, g c = g c0 := by
      intro c hc
      have h1 : c -ᵥ c0 ∈ (affineSpan ℝ C).direction :=
        AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ C hc) (subset_affineSpan ℝ C hc0)
      have h2 := hk h1
      rw [LinearMap.mem_ker, vsub_eq_sub, map_sub] at h2
      linarith
    rcases le_total (g c0) 0 with h | h
    · refine ⟨g.toContinuousLinearMap, hgl, fun c hc => ?_⟩
      simpa [hconst c hc] using h
    · refine ⟨-g.toContinuousLinearMap, neg_ne_zero.2 hgl, fun c hc => ?_⟩
      simpa [hconst c hc] using h

/-- The barycenter lies in the convex hull itself (no closure needed in finite dimension). -/
lemma bary (μ : Measure ℝ) [IsProbabilityMeasure μ] : ∀ (n : ℕ) (V : Type) [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V], finrank ℝ V = n → ∀ (S : Set ℝ) (F : ℝ → V),
    (∀ᵐ x ∂μ, x ∈ S) → Integrable F μ → ∫ x, F x ∂μ = 0 → (0 : V) ∈ convexHull ℝ (F '' S) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V _ _ _ hn S F hS hF h0
    by_contra hcon
    have hSne : S.Nonempty := hS.exists
    obtain ⟨l, hl, hle⟩ := support (convex_convexHull ℝ (F '' S))
      ((hSne.image F).mono (subset_convexHull ℝ _)) hcon
    have hle' : ∀ x ∈ S, l (F x) ≤ 0 := fun x hx =>
      hle _ (subset_convexHull ℝ _ (Set.mem_image_of_mem F hx))
    have hint : ∫ x, -(l (F x)) ∂μ = 0 := by
      rw [integral_neg, l.integral_comp_comm hF, h0]; simp
    have hae : ∀ᵐ x ∂μ, l (F x) = 0 := by
      have h1 : (0 : ℝ → ℝ) ≤ᵐ[μ] fun x => -(l (F x)) := by
        filter_upwards [hS] with x hx
        simpa using hle' x hx
      have h2 := (integral_eq_zero_iff_of_nonneg_ae h1 (l.integrable_comp hF).neg).1 hint
      filter_upwards [h2] with x hx
      simpa using hx
    let K : Submodule ℝ V := LinearMap.ker (l : V →ₗ[ℝ] ℝ)
    have hKlt : finrank ℝ K < n := by
      rw [← hn]
      apply Submodule.finrank_lt
      intro h
      apply hl
      ext v
      have : v ∈ K := by rw [h]; trivial
      simpa [K] using this
    obtain ⟨p, hp⟩ := LinearMap.exists_leftInverse_of_injective K.subtype
      (by simp)
    have hp' : ∀ v (hv : v ∈ K), p v = ⟨v, hv⟩ := fun v hv => by
      simpa using congrArg (fun q : K →ₗ[ℝ] K => q ⟨v, hv⟩) hp
    have key := ih _ hKlt K rfl (S ∩ {x | l (F x) = 0}) (fun x => p.toContinuousLinearMap (F x))
      (by filter_upwards [hS, hae] with x h1 h2 using ⟨h1, h2⟩)
      (p.toContinuousLinearMap.integrable_comp hF)
      (by rw [ContinuousLinearMap.integral_comp_comm _ hF, h0]; simp)
    have h3 := Set.mem_image_of_mem K.subtype key
    rw [LinearMap.image_convexHull] at h3
    apply hcon
    refine convexHull_mono ?_ (by simpa using h3)
    rintro _ ⟨_, ⟨x, ⟨hx, hx0⟩, rfl⟩, rfl⟩
    refine ⟨x, hx, ?_⟩
    have := hp' (F x) (by simpa [K] using hx0)
    simp [this]

/-- Collecting an indexed convex combination into a finite set of atoms. -/
lemma pack {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (T : Finset ι) (x : ι → ℝ) (w : ι → ℝ)
    (hw : ∀ i ∈ T, 0 ≤ w i) (h1 : ∑ i ∈ T, w i = 1) (μ : Measure ℝ) (f : Fin m → ℝ → ℝ)
    (h : ∀ k, ∫ t, f k t ∂μ = ∑ i ∈ T, w i * f k (x i)) :
    ∃ (s : Finset ℝ) (w : ℝ → ℝ), s.card ≤ T.card ∧ Matches μ f s w := by
  refine ⟨T.image x, fun z => ∑ i ∈ T with x i = z, w i, Finset.card_image_le, ?_, ?_, ?_⟩
  · intro z _
    exact Finset.sum_nonneg fun i hi => hw i (Finset.mem_filter.1 hi).1
  · rw [← h1]
    exact Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem x hi) w
  · intro k
    rw [h k, ← Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem x hi)]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [(Finset.mem_filter.1 hi).2]

lemma upper {m : ℕ} (hm : 1 ≤ m) (μ : Measure ℝ) [IsProbabilityMeasure μ] (f : Fin m → ℝ → ℝ)
    (hc : ∀ k, Continuous (f k)) (hi : ∀ k, Integrable (f k) μ) :
    ∃ (s : Finset ℝ) (w : ℝ → ℝ), s.card ≤ m ∧ Matches μ f s w := by
  classical
  let P : Fin m → ℝ := fun k => ∫ t, f k t ∂μ
  let F : ℝ → Fin m → ℝ := fun t k => f k t
  have hFc : Continuous F := continuous_pi hc
  have hFi : Integrable F μ := Integrable.of_eval hi
  have hFP : ∫ t, F t ∂μ = P := by
    ext k
    rw [eval_integral hi]
  have hmem : P ∈ convexHull ℝ (Set.range F) := by
    have h := bary μ _ (Fin m → ℝ) rfl Set.univ (fun t => F t - P) (by simp)
      (hFi.sub (integrable_const P)) (by
        rw [integral_sub hFi (integrable_const P), hFP]; simp)
    have h2 : (fun t => F t - P) '' Set.univ = (-P) +ᵥ Set.range F := by
      ext v
      simp [Set.mem_vadd_set, sub_eq_neg_add]
    rw [h2, convexHull_vadd, Set.mem_vadd_set] at h
    obtain ⟨y, hy, hy2⟩ := h
    have : y = P := by
      simpa [neg_add_eq_zero, eq_comm] using hy2
    rwa [← this]
  obtain ⟨ι, _, z, w, hz, hind, hw, hw1, hsum⟩ := eq_pos_convex_span_of_mem_convexHull hmem
  choose x hx using fun i => hz (Set.mem_range_self i)
  have hsumk : ∀ k, P k = ∑ i, w i * f k (x i) := by
    intro k
    rw [← hsum]
    simp [← hx, F]
  have hcard : Fintype.card ι ≤ m + 1 := by
    have h1 := hind.card_le_finrank_succ
    have h2 := Submodule.finrank_le (vectorSpan ℝ (Set.range z))
    simp at h2
    omega
  rcases Nat.lt_or_ge m (Fintype.card ι) with hlt | hle
  swap
  · obtain ⟨s, w', h1, h2⟩ := pack Finset.univ x w (fun i _ => (hw i).le) hw1 μ f hsumk
    exact ⟨s, w', h1.trans hle, h2⟩
  have hcard' : Fintype.card ι = m + 1 := by omega
  let b : AffineBasis ι ℝ (Fin m → ℝ) := ⟨z, hind, by
    rw [hind.affineSpan_eq_top_iff_card_eq_finrank_add_one]; simpa using hcard'⟩
  have hbz : ∀ i, b i = z i := fun i => rfl
  have : Nontrivial ι := by
    rw [← Fintype.one_lt_card_iff_nontrivial]; omega
  obtain ⟨i0, i1, h01⟩ := exists_pair_ne ι
  let r : ι → ℝ → ℝ := fun i t => b.coord i (F t) / w i
  have hrc : ∀ i, Continuous (r i) := fun i =>
    ((continuous_barycentric_coord b i).comp hFc).div_const _
  have hr : ∀ i j, r i (x j) = if i = j then 1 / w i else 0 := by
    intro i j
    simp only [r, hx, ← hbz, AffineBasis.coord_apply]
    split_ifs <;> simp
  have hne : (Finset.univ.erase i0).Nonempty := ⟨i1, by simp [h01.symm]⟩
  let g : ℝ → ℝ := fun t => r i0 t - (Finset.univ.erase i0).sup' hne (fun i => r i t)
  have hgc : Continuous g :=
    (hrc i0).sub (Continuous.finset_sup'_apply hne fun i _ => hrc i)
  have hg0 : 0 ≤ g (x i0) := by
    simp only [g, sub_nonneg]
    refine Finset.sup'_le _ _ fun i hi => ?_
    rw [hr, hr, if_neg (Finset.ne_of_mem_erase hi), if_pos rfl]
    exact (one_div_pos.2 (hw i0)).le
  have hg1 : g (x i1) ≤ 0 := by
    simp only [g, sub_nonpos]
    refine le_trans ?_ (Finset.le_sup' (fun i => r i (x i1)) (b := i1) (by simp [h01.symm]))
    simp only [hr, if_neg h01, if_true]
    exact (one_div_pos.2 (hw i1)).le
  obtain ⟨y, hy⟩ : ∃ y, g y = 0 := mem_range_of_exists_le_of_exists_ge hgc ⟨_, hg1⟩ ⟨_, hg0⟩
  obtain ⟨j, hj, hjs⟩ := Finset.exists_mem_eq_sup' hne (fun i => r i y)
  have hj0 : j ≠ i0 := Finset.ne_of_mem_erase hj
  set M := r i0 y with hM
  have hjM : r j y = M := by
    simp only [g] at hy
    rw [← hjs]; linarith
  have hleM : ∀ i, r i y ≤ M := by
    intro i
    by_cases h : i = i0
    · rw [h]
    · simp only [g] at hy
      have := Finset.le_sup' (fun i => r i y) (b := i) (s := Finset.univ.erase i0) (by simp [h])
      linarith
  have hco : ∀ i, b.coord i (F y) = w i * r i y := fun i => by
    simp only [r]; field_simp [(hw i).ne']
  have hs1 : ∑ i, w i * r i y = 1 := by
    simp only [← hco]; exact b.sum_coord_apply_eq_one _
  have hM1 : 1 ≤ M := by
    calc 1 = ∑ i, w i * r i y := hs1.symm
      _ ≤ ∑ i, w i * M := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hleM i) (hw i).le
      _ = M := by rw [← Finset.sum_mul, hw1, one_mul]
  have hM0 : 0 < M := by linarith
  have hyk : ∀ k, f k y = ∑ i, w i * r i y * f k (x i) := by
    intro k
    have h := congrFun (b.linear_combination_coord_eq_self (F y)) k
    simp only [hco, hbz, ← hx] at h
    simpa [F] using h.symm
  let v : ι → ℝ := fun i => w i * (1 - r i y / M)
  have hv : ∀ i, 0 ≤ v i := fun i => mul_nonneg (hw i).le (by
    rw [sub_nonneg, div_le_one hM0]; exact hleM i)
  have hv0 : v i0 = 0 := by simp [v, ← hM, hM0.ne']
  have hvj : v j = 0 := by simp [v, hjM, hM0.ne']
  -- the general identity: a sum over v plus the new point
  have hgen : ∀ q : ι → ℝ, ∀ Q : ℝ, Q = ∑ i, w i * r i y * q i →
      ∑ i ∈ Finset.univ.erase j, (if i = i0 then 1 / M else v i) * (if i = i0 then Q else q i)
        = ∑ i, w i * q i := by
    intro q Q hQ
    have e1 : ∑ i ∈ Finset.univ.erase j,
        (if i = i0 then 1 / M else v i) * (if i = i0 then Q else q i)
        = ∑ i, (if i = j then 0 else
          (if i = i0 then 1 / M else v i) * (if i = i0 then Q else q i)) := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j), if_pos rfl, add_zero]
      exact Finset.sum_congr rfl fun i hi => by rw [if_neg (Finset.ne_of_mem_erase hi)]
    have e2 : ∀ i, (if i = j then 0 else
          (if i = i0 then 1 / M else v i) * (if i = i0 then Q else q i))
        = v i * q i + if i = i0 then 1 / M * Q else 0 := by
      intro i
      by_cases h : i = i0
      · subst h; simp [hj0.symm, hv0]
      · by_cases h' : i = j
        · subst h'; simp [h, hvj]
        · simp [h, h']
    rw [e1, Finset.sum_congr rfl fun i _ => e2 i, Finset.sum_add_distrib, Finset.sum_ite_eq',
      if_pos (Finset.mem_univ _), hQ, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [v]; field_simp; ring
  obtain ⟨s, w', h1, h2⟩ := pack (Finset.univ.erase j) (fun i => if i = i0 then y else x i)
    (fun i => if i = i0 then 1 / M else v i)
    (fun i _ => by
      split_ifs
      · exact (one_div_pos.2 hM0).le
      · exact hv i)
    (by
      have := hgen (fun _ => 1) 1 (by simpa using hs1.symm)
      simpa [hw1] using this) μ f
    (fun k => by
      have := hgen (fun i => f k (x i)) (f k y) (hyk k)
      rw [show ∫ t, f k t ∂μ = P k from rfl, hsumk k, ← this]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> rfl)
  refine ⟨s, w', h1.trans ?_, h2⟩
  rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, hcard']
  simp

/-- A tent of height `1/2` around the integer `k`. -/
noncomputable def tent (k : ℕ) (t : ℝ) : ℝ := max 0 (1 / 2 - |t - k|)

lemma tent_cont (k : ℕ) : Continuous (tent k) := by unfold tent; fun_prop

lemma tent_int (k : ℕ) : Integrable (tent k) (gaussianReal 0 1) := by
  refine Integrable.of_bound (tent_cont k).aestronglyMeasurable (1 / 2)
    (Filter.Eventually.of_forall fun t => ?_)
  have h := abs_nonneg (t - (k : ℝ))
  unfold tent
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
  exact max_le (by norm_num) (by linarith)

lemma tent_pos (k : ℕ) : 0 < ∫ t, tent k t ∂(gaussianReal 0 1) := by
  have : (gaussianReal 0 1).IsOpenPosMeasure :=
    (gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure
  have h0 : 0 ≤ tent k := fun t => le_max_left _ _
  rw [integral_pos_iff_support_of_nonneg h0 (tent_int k)]
  exact (tent_cont k).isOpen_support.measure_pos _ ⟨(k : ℝ), by simp [tent]⟩

lemma tent_disj {j k : ℕ} {t : ℝ} (hj : tent j t ≠ 0) (hk : tent k t ≠ 0) : j = k := by
  have h : ∀ i : ℕ, tent i t ≠ 0 → |t - i| < 1 / 2 := by
    intro i hi
    by_contra hcon
    exact hi (max_eq_left (by linarith))
  have h1 := abs_lt.1 (h j hj)
  have h2 := abs_lt.1 (h k hk)
  have h3 : (j : ℝ) < k + 1 := by linarith [h1.1, h1.2, h2.1, h2.2]
  have h4 : (k : ℝ) < j + 1 := by linarith [h1.1, h1.2, h2.1, h2.2]
  have h5 : j < k + 1 := by exact_mod_cast h3
  have h6 : k < j + 1 := by exact_mod_cast h4
  omega

end OMA.P_mo_25052_c2

open OMA.P_mo_25052_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_25052_c2.main := by
  intro m hm
  refine ⟨fun μ f hμ hc hi => upper hm μ f hc hi, fun k => tent k, fun k => tent_cont k,
    fun k => tent_int k, ?_⟩
  rintro s w ⟨-, -, h⟩
  have hex : ∀ k : Fin m, ∃ z ∈ s, tent k z ≠ 0 := by
    intro k
    by_contra hcon
    push Not at hcon
    have h1 : ∫ x, tent k x ∂ProbabilityTheory.gaussianReal 0 1 = ∑ z ∈ s, w z * tent k z := h k
    rw [Finset.sum_eq_zero fun z hz => by rw [hcon z hz, mul_zero]] at h1
    exact (tent_pos k).ne' h1
  choose z hz hz' using hex
  have hinj : Function.Injective z := by
    intro i j hij
    have := hz' j
    rw [← hij] at this
    exact Fin.ext (tent_disj (hz' i) this)
  calc m = (Finset.univ.image z).card := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    _ ≤ s.card := Finset.card_le_card (by
        intro t ht
        obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 ht
        exact hz k)
