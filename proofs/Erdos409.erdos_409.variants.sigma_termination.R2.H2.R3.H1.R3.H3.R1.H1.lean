import OMAReductions.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R3_H1_R3_H3_R1

-- Step Erdos409.erdos_409.variants.sigma_termination.R2.H2.R3.H1.R3.H3.R1.H1: hypothesis H1 of reduction Erdos409.erdos_409.variants.sigma_termination.R2.H2.R3.H1.R3.H3.R1
-- Credit: @Whiteoak789

open Finset

private lemma greedy_cover_bound (Y a b : ℕ → ℝ) (H D : ℝ) (hD : 0 < D)
    (n : ℕ) :
    ∀ (B : Finset ℕ) (u v : ℝ),
      B.card ≤ n →
      0 ≤ u → u ≤ v → v ≤ 2 * H →
      (∀ i ∈ B, u ≤ a i ∧ a i ≤ Y i ∧ Y i ≤ b i ∧ b i ≤ 2 * H) →
      (∀ i ∈ B, v ≤ Y i) →
      (∀ i ∈ B, 2 * D * ((B.filter (fun j => a i ≤ Y j ∧ Y j ≤ b i)).card : ℝ) < b i - a i) →
      2 * D * (B.card : ℝ) ≤ (2 * H - u) + (2 * H - v) := by
  classical
  induction n with
  | zero =>
    intro B u v hcard _ _ hv _ _ _
    have hB : B = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    subst hB
    simp
    linarith
  | succ n ih =>
    intro B u v hcard hu huv hv hab hvY hbad
    by_cases hne : B.Nonempty
    · obtain ⟨i0, hi0, hmin⟩ := Finset.exists_min_image B Y hne
      set x1 := Y i0
      have hvx1 : v ≤ x1 := hvY i0 hi0
      set C := B.filter (fun i => a i ≤ x1)
      have hCne : C.Nonempty := ⟨i0, Finset.mem_filter.mpr ⟨hi0, (hab i0 hi0).2.1⟩⟩
      obtain ⟨i1, hi1C, hmax⟩ := Finset.exists_max_image C b hCne
      have hi1 : i1 ∈ B := (Finset.mem_filter.mp hi1C).1
      have ha1 : a i1 ≤ x1 := (Finset.mem_filter.mp hi1C).2
      have h1prop := hab i1 hi1
      have hx1b1 : x1 ≤ b i1 := le_trans (hab i0 hi0).2.2.1 (hmax i0 (Finset.mem_filter.mpr ⟨hi0, (hab i0 hi0).2.1⟩))
      set B1 := B.filter (fun j => b i1 < Y j)
      have hsub : B1 ⊆ B := Finset.filter_subset _ _
      have hi0_not : i0 ∉ B1 := by
        simp [B1, x1, not_lt.mpr hx1b1]
      have hB1lt : B1.card < B.card := Finset.card_lt_card ⟨hsub, fun h => hi0_not (h hi0)⟩
      have hB1le : B1.card ≤ n := by omega
      have hcover : B \ B1 ⊆ B.filter (fun j => a i1 ≤ Y j ∧ Y j ≤ b i1) := by
        intro j hj
        rw [Finset.mem_sdiff] at hj
        rw [Finset.mem_filter]
        refine ⟨hj.1, le_trans ha1 (hmin j hj.1), ?_⟩
        by_contra hlt
        exact hj.2 (Finset.mem_filter.mpr ⟨hj.1, lt_of_not_ge hlt⟩)
      have hstep : 2 * D * ((B \ B1).card : ℝ) ≤ b i1 - u := by
        have h1 : ((B \ B1).card : ℝ) ≤ ((B.filter (fun j => a i1 ≤ Y j ∧ Y j ≤ b i1)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hcover
        have h2 := hbad i1 hi1
        have h3 : 2 * D * ((B \ B1).card : ℝ) ≤ 2 * D * ((B.filter (fun j => a i1 ≤ Y j ∧ Y j ≤ b i1)).card : ℝ) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        linarith [h1prop.1]
      have hih : 2 * D * (B1.card : ℝ) ≤ (2 * H - x1) + (2 * H - b i1) := by
        apply ih B1 x1 (b i1) hB1le (by linarith) hx1b1 h1prop.2.2.2
        · intro i hi
          have hiB : i ∈ B := hsub hi
          have hbi : b i1 < Y i := (Finset.mem_filter.mp hi).2
          have hxa : x1 < a i := by
            by_contra hle
            have hiC : i ∈ C := Finset.mem_filter.mpr ⟨hiB, le_of_not_gt hle⟩
            have hble := hmax i hiC
            linarith [(hab i hiB).2.2.1]
          exact ⟨hxa.le, (hab i hiB).2.1, (hab i hiB).2.2.1, (hab i hiB).2.2.2⟩
        · intro i hi
          exact ((Finset.mem_filter.mp hi).2).le
        · intro i hi
          have hiB : i ∈ B := hsub hi
          have hle : ((B1.filter (fun j => a i ≤ Y j ∧ Y j ≤ b i)).card : ℝ) ≤
              ((B.filter (fun j => a i ≤ Y j ∧ Y j ≤ b i)).card : ℝ) := by
            exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hsub)
          have hmul : 2 * D * ((B1.filter (fun j => a i ≤ Y j ∧ Y j ≤ b i)).card : ℝ) ≤
              2 * D * ((B.filter (fun j => a i ≤ Y j ∧ Y j ≤ b i)).card : ℝ) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
          linarith [hbad i hiB]
      have hsplit : (B.card : ℝ) = ((B \ B1).card : ℝ) + (B1.card : ℝ) := by
        have h := Finset.card_sdiff_add_card_eq_card hsub
        exact_mod_cast h.symm
      rw [hsplit, mul_add]
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      simp
      linarith

theorem OMA.solution : OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R3_H1_R3_H3_R1.H1 := by
  classical
  intro S F Y k H D hH hD hk hY
  dsimp only
  set V := S.filter fun i => ∀ a b : ℝ, 0 ≤ a → a ≤ Y i → Y i ≤ b → b ≤ 2 * H →
    b - a ≤ 2 * D * (((S.filter fun j => a ≤ Y j ∧ Y j ≤ b ∧ F j = F i).card) : ℝ)
  have hVS : V ⊆ S := Finset.filter_subset _ _
  have hdiff : (S.card : ℝ) - (V.card : ℝ) = ((S \ V).card : ℝ) := by
    have h := Finset.card_sdiff_add_card_eq_card hVS
    have hR : ((S \ V).card : ℝ) + (V.card : ℝ) = (S.card : ℝ) := by exact_mod_cast h
    linarith
  have hfiber : ((S \ V).card : ℝ) = ∑ c ∈ S.image F, (((S \ V).filter (fun i => F i = c)).card : ℝ) := by
    have h := Finset.card_eq_sum_card_fiberwise (f := F) (s := S \ V) (t := S.image F)
      (fun i hi => Finset.mem_image_of_mem F (Finset.mem_sdiff.mp hi).1)
    exact_mod_cast h
  have hper : ∀ c ∈ S.image F, (((S \ V).filter (fun i => F i = c)).card : ℝ) ≤ 4 * H / D := by
    intro c _
    set B := (S \ V).filter (fun i => F i = c)
    have hB_bad : ∀ i ∈ B, ∃ a b : ℝ, 0 ≤ a ∧ a ≤ Y i ∧ Y i ≤ b ∧ b ≤ 2 * H ∧
        2 * D * ((B.filter (fun j => a ≤ Y j ∧ Y j ≤ b)).card : ℝ) < b - a := by
      intro i hi
      have hiSV : i ∈ S \ V := (Finset.mem_filter.mp hi).1
      have hFi : F i = c := (Finset.mem_filter.mp hi).2
      have hiS : i ∈ S := (Finset.mem_sdiff.mp hiSV).1
      have hiV : i ∉ V := (Finset.mem_sdiff.mp hiSV).2
      have hnot : ¬ ∀ a b : ℝ, 0 ≤ a → a ≤ Y i → Y i ≤ b → b ≤ 2 * H →
          b - a ≤ 2 * D * (((S.filter fun j => a ≤ Y j ∧ Y j ≤ b ∧ F j = F i).card) : ℝ) := by
        intro hall
        exact hiV (Finset.mem_filter.mpr ⟨hiS, hall⟩)
      push Not at hnot
      obtain ⟨a, b, ha, haY, hYb, hb, hlt⟩ := hnot
      refine ⟨a, b, ha, haY, hYb, hb, ?_⟩
      have hsubB : B.filter (fun j => a ≤ Y j ∧ Y j ≤ b) ⊆
          S.filter (fun j => a ≤ Y j ∧ Y j ≤ b ∧ F j = F i) := by
        intro j hj
        rw [Finset.mem_filter] at hj ⊢
        have hjSV : j ∈ S \ V := (Finset.mem_filter.mp hj.1).1
        have hFj : F j = c := (Finset.mem_filter.mp hj.1).2
        exact ⟨(Finset.mem_sdiff.mp hjSV).1, hj.2.1, hj.2.2, by rw [hFj, hFi]⟩
      have hcle : ((B.filter (fun j => a ≤ Y j ∧ Y j ≤ b)).card : ℝ) ≤
          ((S.filter (fun j => a ≤ Y j ∧ Y j ≤ b ∧ F j = F i)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsubB
      have hmul : 2 * D * ((B.filter (fun j => a ≤ Y j ∧ Y j ≤ b)).card : ℝ) ≤
          2 * D * ((S.filter (fun j => a ≤ Y j ∧ Y j ≤ b ∧ F j = F i)).card : ℝ) :=
        mul_le_mul_of_nonneg_left hcle (by positivity)
      linarith
    choose a b hab using hB_bad
    have hbound := greedy_cover_bound Y (fun i => if h : i ∈ B then a i h else 0)
      (fun i => if h : i ∈ B then b i h else 0) H D hD B.card B 0 0 le_rfl le_rfl le_rfl (by linarith)
      (by
        intro i hi
        simp only [dif_pos hi]
        exact ⟨(hab i hi).1, (hab i hi).2.1, (hab i hi).2.2.1, (hab i hi).2.2.2.1⟩)
      (by
        intro i hi
        exact (hY i (Finset.mem_sdiff.mp (Finset.mem_filter.mp hi).1).1).1)
      (by
        intro i hi
        simp only [dif_pos hi]
        exact (hab i hi).2.2.2.2)
    rw [le_div_iff₀ hD]
    linarith
  have hsum : ((S \ V).card : ℝ) ≤ ((S.image F).card : ℝ) * (4 * H / D) := by
    rw [hfiber]
    calc ∑ c ∈ S.image F, (((S \ V).filter (fun i => F i = c)).card : ℝ)
        ≤ ∑ _c ∈ S.image F, (4 * H / D) := Finset.sum_le_sum hper
      _ = ((S.image F).card : ℝ) * (4 * H / D) := by simp [Finset.sum_const, nsmul_eq_mul]
  have hkR : ((S.image F).card : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h4HD : 0 ≤ 4 * H / D := by positivity
  have hmul : ((S.image F).card : ℝ) * (4 * H / D) ≤ (k : ℝ) * (4 * H / D) :=
    mul_le_mul_of_nonneg_right hkR h4HD
  have heq : (k : ℝ) * (4 * H / D) = 4 * (k : ℝ) * H / D := by ring
  linarith
