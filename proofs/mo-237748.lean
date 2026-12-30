import OMAStatements.S_mo_237748

open Real Filter Topology Set OMA.S_mo_237748

namespace OMA.P_mo_237748

variable {M : Type*} [MetricSpace M]

lemma tc_cont {lam : ℝ → ℝ} {δ : ℝ} (hl : TimeChangeWithin lam δ) :
    ContinuousOn lam (Ici 0) :=
  LipschitzOnWith.continuousOn (K := toNNReal (exp δ)) <| LipschitzOnWith.of_dist_le' fun a ha b hb => by
    rw [Real.dist_eq, Real.dist_eq]
    have key : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → |lam v - lam u| ≤ exp δ * |v - u| := fun {u v} hu huv => by
      have h := hl.2 v u hu huv
      have h0 : 0 ≤ exp (-δ) * (v - u) := mul_nonneg (exp_pos _).le (sub_nonneg.2 huv)
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (sub_nonneg.2 huv)]
      exact h.2
    rcases le_total a b with h | h
    · simpa [abs_sub_comm] using key ha h
    · exact key hb h

lemma bdd {C : ℝ} (hC : ∀ a b : M, dist a b ≤ C) (α : Cadlag M) :
    BddAbove (range fun t : Ici (0 : ℝ) => exp (-(t : ℝ)) * jump α t) :=
  ⟨C, by
    rintro _ ⟨t, rfl⟩
    have h1 : exp (-(t : ℝ)) ≤ 1 := exp_le_one_iff.2 (by linarith [t.2.out])
    dsimp only; unfold jump
    nlinarith [hC (α.toFun t) (Function.leftLim α.toFun t), dist_nonneg (x := α.toFun t) (y := Function.leftLim α.toFun t), exp_pos (-(t : ℝ))]⟩

lemma le_G {C : ℝ} (hC : ∀ a b : M, dist a b ≤ C) (α : Cadlag M) {t : ℝ} (ht : 0 ≤ t) :
    exp (-t) * jump α t ≤ G α :=
  le_ciSup (f := fun s : Ici (0 : ℝ) => exp (-(s : ℝ)) * jump α s) (bdd hC α) ⟨t, ht⟩

lemma G_le (α : Cadlag M) {c : ℝ} (h : ∀ t : ℝ, 0 ≤ t → exp (-t) * jump α t ≤ c) : G α ≤ c :=
  haveI : Nonempty (Ici (0 : ℝ)) := ⟨⟨0, Set.mem_Ici.2 le_rfl⟩⟩
  ciSup_le fun t => h t t.2

lemma exp_neg_le {a b : ℝ} (ha : 0 ≤ a) : exp (-a) ≤ exp (-b) + |a - b| := by
  rcases le_total a b with h | h
  · have e1 : exp (-b) = exp (-a) * exp (a - b) := by rw [← exp_add]; ring_nf
    rw [e1, abs_of_nonpos (by linarith)]
    nlinarith [add_one_le_exp (a - b), exp_le_one_iff.2 (show -a ≤ 0 by linarith),
      exp_le_one_iff.2 (show a - b ≤ 0 by linarith), exp_pos (-a)]
  · linarith [exp_le_exp.2 (show -a ≤ -b by linarith), abs_nonneg (a - b)]

lemma term_le {a b j₁ j₂ C e₁ e₂ : ℝ} (ha : 0 ≤ a) (hj₂ : 0 ≤ j₂) (hC : j₂ ≤ C)
    (hab : |a - b| ≤ e₁) (hj : j₁ - j₂ ≤ e₂) (he₁ : 0 ≤ e₁) (he₂ : 0 ≤ e₂) :
    exp (-a) * j₁ ≤ exp (-b) * j₂ + e₁ * C + e₂ := by
  have he : exp (-a) ≤ exp (-b) + e₁ := (exp_neg_le ha).trans (by linarith)
  have h1 : exp (-a) ≤ 1 := exp_le_one_iff.2 (by linarith)
  have hp := exp_pos (-a)
  nlinarith [mul_le_mul_of_nonneg_left (show j₁ ≤ j₂ + e₂ by linarith) hp.le,
    mul_le_mul_of_nonneg_right he hj₂,
    mul_le_mul_of_nonneg_left hC he₁,
    mul_le_mul_of_nonneg_right h1 he₂]

lemma tc_close {lam : ℝ → ℝ} {δ t : ℝ} (hl : TimeChangeWithin lam δ) (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1) (ht : 0 ≤ t) : |lam t - t| ≤ 2 * δ * t := by
  have h := hl.2 t 0 le_rfl ht
  rw [hl.1, sub_zero, sub_zero] at h
  have e2 := (abs_le.1 (abs_exp_sub_one_le (x := δ) (by rwa [abs_of_nonneg hδ0]))).2
  rw [abs_of_nonneg hδ0] at e2
  exact abs_le.2 ⟨by nlinarith [add_one_le_exp (-δ)], by nlinarith⟩

lemma jump_close (α β : Cadlag M) {lam : ℝ → ℝ} {δ η T t : ℝ} (hl : TimeChangeWithin lam δ)
    (hclose : ∀ s ∈ Icc (0 : ℝ) T, dist (β.toFun s) (α.toFun (lam s)) < η) (ht : t ∈ Icc (0 : ℝ) T) :
    |jump β t - jump α (lam t)| ≤ 2 * η := by
  have hη : 0 < η := lt_of_le_of_lt dist_nonneg (hclose t ht)
  rcases eq_or_lt_of_le ht.1 with rfl | hpos
  · have lz (γ : Cadlag M) : Function.leftLim γ.toFun 0 = γ.toFun 0 :=
      leftLim_eq_of_tendsto <| tendsto_const_nhds.congr' <| by
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact (γ.const_nonpos s (le_of_lt hs)).symm
    simp only [jump, hl.1, lz, dist_self, sub_zero, abs_zero]
    linarith
  · have hlt : 0 < lam t := by
      have h := (hl.2 t 0 le_rfl ht.1).1
      rw [hl.1, sub_zero, sub_zero] at h
      exact lt_of_lt_of_le (mul_pos (exp_pos _) hpos) h
    have tll (γ : Cadlag M) {u : ℝ} (hu : 0 < u) :
        Tendsto γ.toFun (𝓝[<] u) (𝓝 (Function.leftLim γ.toFun u)) := by
      obtain ⟨y, hy⟩ := γ.left_lim u hu
      rwa [leftLim_eq_of_tendsto hy]
    have hlam : Tendsto lam (𝓝[<] t) (𝓝[<] (lam t)) :=
      tendsto_nhdsWithin_iff.2
        ⟨((tc_cont hl).continuousAt (Ici_mem_nhds hpos)).tendsto.mono_left nhdsWithin_le_nhds,
         by
           filter_upwards [Ioo_mem_nhdsLT hpos] with s hs
           change lam s < lam t
           have h := (hl.2 t s hs.1.le hs.2.le).1
           linarith [mul_pos (exp_pos (-δ)) (sub_pos.2 hs.2)]⟩
    have h1 : dist (Function.leftLim β.toFun t) (Function.leftLim α.toFun (lam t)) ≤ η :=
      le_of_tendsto ((tll β hpos).dist ((tll α hlt).comp hlam)) <| by
        filter_upwards [Ioo_mem_nhdsLT hpos] with s hs
        exact (hclose s ⟨hs.1.le, hs.2.le.trans ht.2⟩).le
    have h2 := dist_dist_dist_le (β.toFun t) (Function.leftLim β.toFun t) (α.toFun (lam t))
      (Function.leftLim α.toFun (lam t))
    rw [Real.dist_eq] at h2
    unfold jump
    linarith [hclose t ht]

lemma key {C : ℝ} (hC : ∀ a b : M, dist a b ≤ C) (α β : Cadlag M) (lam : ℝ → ℝ)
    {δ η T : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hT : 0 < T) (hl : TimeChangeWithin lam δ)
    (hclose : ∀ t ∈ Icc (0 : ℝ) T, dist (β.toFun t) (α.toFun (lam t)) < η) :
    |G β - G α| ≤ 2 * δ * T * C + 2 * η + exp (-(T / 2)) * C := by
  have hC0 : 0 ≤ C := dist_nonneg.trans (hC (α.toFun 0) (α.toFun 0))
  have hη : 0 < η := lt_of_le_of_lt dist_nonneg (hclose 0 ⟨le_rfl, hT.le⟩)
  have hE : 0 ≤ exp (-(T / 2)) * C := by positivity
  have hδT : 0 ≤ 2 * δ * T := by positivity
  have lam_nn {t : ℝ} (ht : 0 ≤ t) : 0 ≤ lam t := by
    have h := (hl.2 t 0 le_rfl ht).1
    rw [hl.1, sub_zero, sub_zero] at h
    exact (mul_nonneg (exp_pos _).le ht).trans h
  have tail {γ : Cadlag M} {u : ℝ} (h : T / 2 ≤ u) :
      exp (-u) * jump γ u ≤ exp (-(T / 2)) * C :=
    mul_le_mul (exp_le_exp.2 (by linarith)) (hC _ _) dist_nonneg (exp_pos _).le
  have err_nn : 0 ≤ 2 * δ * T * C + 2 * η := by positivity
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add']
    apply G_le; intro t ht
    by_cases htT : t ≤ T
    · have htI : t ∈ Icc 0 T := ⟨ht, htT⟩
      have jc := (abs_le.1 (jump_close α β hl hclose htI)).2
      have hc := (tc_close hl hδ0.le (by linarith) ht).trans
        (mul_le_mul_of_nonneg_left htT (by positivity))
      rw [abs_sub_comm] at hc
      have tl := term_le (j₁ := jump β t) (j₂ := jump α (lam t)) ht dist_nonneg (hC _ _) hc jc hδT (by positivity)
      linarith [le_G hC α (lam_nn ht)]
    · have hG : 0 ≤ G α := (mul_nonneg (exp_pos _).le dist_nonneg).trans (le_G hC α le_rfl)
      linarith [tail (γ := β) (u := t) (by linarith)]
  · rw [sub_le_iff_le_add']
    apply G_le; intro u hu
    by_cases huT : u ≤ lam T
    · obtain ⟨t, htI, rfl⟩ := intermediate_value_Icc hT.le
        ((tc_cont hl).mono Icc_subset_Ici_self) ⟨by rw [hl.1]; exact hu, huT⟩
      have jc : jump α (lam t) - jump β t ≤ 2 * η := by linarith [(abs_le.1 (jump_close α β hl hclose htI)).1]
      have hc := (tc_close hl hδ0.le (by linarith) htI.1).trans
        (mul_le_mul_of_nonneg_left htI.2 (by positivity))
      have tl := term_le (j₁ := jump α (lam t)) (j₂ := jump β t) (lam_nn htI.1) dist_nonneg (hC _ _) hc jc hδT (by positivity)
      linarith [le_G hC β htI.1]
    · have hG : 0 ≤ G β := (mul_nonneg (exp_pos _).le dist_nonneg).trans (le_G hC β le_rfl)
      have hlT := (hl.2 T 0 le_rfl hT.le).1
      rw [hl.1, sub_zero, sub_zero] at hlT
      have hhalf : T / 2 ≤ lam T := by nlinarith [add_one_le_exp (-δ)]
      linarith [tail (γ := α) (u := u) (by linarith)]

end OMA.P_mo_237748

theorem OMA.solution : type_of% @OMA.S_mo_237748.main := by
  intro M _ C hC x y ⟨lam, _, hγ, hsup⟩
  have hC0 : 0 ≤ C := dist_nonneg.trans (hC (y.toFun 0) (y.toFun 0))
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 <|
    (by simpa [mul_zero] using tendsto_exp_neg_atTop_nhds_zero.const_mul C :
      Tendsto (fun s => C * exp (-s)) atTop (𝓝 0)).eventually (gt_mem_nhds (by linarith : 0 < ε / 4))
  set T := 2 * max T₀ 1
  have hTpos : 0 < T := by positivity
  have hTexp : exp (-(T / 2)) * C < ε / 4 := by
    rw [show T / 2 = max T₀ 1 by dsimp [T]; ring, mul_comm]
    exact hT₀ _ (le_max_left _ _)
  set δ := min (1 / 2 : ℝ) (ε / (16 * T * (C + 1)))
  have hδpos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ2 : δ * (16 * T * (C + 1)) ≤ ε :=
    (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  have hδTC : 2 * δ * T * C ≤ ε / 8 := by nlinarith [mul_nonneg hδpos.le hTpos.le]
  filter_upwards [hγ δ hδpos, hsup T hTpos (ε / 16) (by positivity)] with n hn1 hn2
  rw [Real.dist_eq]
  linarith [OMA.P_mo_237748.key hC y (x n) (lam n) hδpos (min_le_left _ _) hTpos hn1 hn2]
