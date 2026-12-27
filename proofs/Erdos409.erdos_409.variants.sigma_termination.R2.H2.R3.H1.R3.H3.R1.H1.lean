import OMAReductions.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R3_H1_R3_H3_R1

open Finset
open scoped Classical

private lemma left_bad_bound (T : Finset ℕ) (Y : ℕ → ℝ) (B D : ℝ)
    (hB : 0 ≤ B) (hD : 0 < D) (hY : ∀ i ∈ T, 0 ≤ Y i ∧ Y i ≤ B) :
    D * ((T.filter fun i =>
      ∃ a : ℝ, 0 ≤ a ∧ a ≤ Y i ∧
        D * ((T.filter fun j => a ≤ Y j ∧ Y j ≤ Y i).card : ℝ) < Y i - a).card : ℝ) ≤ B := by
  induction hcard : T.card using Nat.strong_induction_on generalizing T B with
  | h n ih =>
    set L := T.filter fun i =>
      ∃ a : ℝ, 0 ≤ a ∧ a ≤ Y i ∧
        D * ((T.filter fun j => a ≤ Y j ∧ Y j ≤ Y i).card : ℝ) < Y i - a
    by_cases hL : L.Nonempty
    · obtain ⟨i₀, hi₀L, hmax⟩ := L.exists_max_image Y hL
      have hi₀T : i₀ ∈ T := (mem_filter.mp hi₀L).1
      obtain ⟨a, ha0, haY, hbad⟩ := (mem_filter.mp hi₀L).2
      set T' := T.filter fun j => Y j < a
      have hT'_lt : T'.card < n := by
        rw [← hcard]
        apply card_lt_card
        rw [ssubset_iff_subset_ne]
        refine ⟨filter_subset _ _, ?_⟩
        intro hEq
        have : i₀ ∈ T' := hEq ▸ hi₀T
        have hlt : Y i₀ < a := (mem_filter.mp this).2
        linarith
      have hY' : ∀ i ∈ T', 0 ≤ Y i ∧ Y i ≤ a := by
        intro i hi
        have hiT : i ∈ T := (mem_filter.mp hi).1
        have hilt : Y i < a := (mem_filter.mp hi).2
        exact ⟨(hY i hiT).1, hilt.le⟩
      have hIH := ih T'.card hT'_lt T' a ha0 hY' rfl
      set L' := T'.filter fun i =>
        ∃ a' : ℝ, 0 ≤ a' ∧ a' ≤ Y i ∧
          D * ((T'.filter fun j => a' ≤ Y j ∧ Y j ≤ Y i).card : ℝ) < Y i - a'
      have hsub1 : L.filter (fun j => Y j < a) ⊆ L' := by
        intro j hj
        have hjL : j ∈ L := (mem_filter.mp hj).1
        have hja : Y j < a := (mem_filter.mp hj).2
        have hjT : j ∈ T := (mem_filter.mp hjL).1
        obtain ⟨a', ha'0, ha'Y, hbad'⟩ := (mem_filter.mp hjL).2
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨hjT, hja⟩, a', ha'0, ha'Y, ?_⟩
        have hfeq : (T'.filter fun m => a' ≤ Y m ∧ Y m ≤ Y j) =
            (T.filter fun m => a' ≤ Y m ∧ Y m ≤ Y j) := by
          ext m
          simp only [T', mem_filter]
          constructor
          · rintro ⟨⟨hmT, _⟩, hm⟩; exact ⟨hmT, hm⟩
          · rintro ⟨hmT, hm1, hm2⟩; exact ⟨⟨hmT, hm2.trans_lt hja⟩, hm1, hm2⟩
        rw [hfeq]
        exact hbad'
      have hsub2 : L.filter (fun j => ¬ Y j < a) ⊆ T.filter (fun j => a ≤ Y j ∧ Y j ≤ Y i₀) := by
        intro j hj
        have hjL : j ∈ L := (mem_filter.mp hj).1
        have hja : a ≤ Y j := le_of_not_gt (mem_filter.mp hj).2
        exact mem_filter.mpr ⟨(mem_filter.mp hjL).1, hja, hmax j hjL⟩
      have hsplit : L.card = (L.filter fun j => Y j < a).card + (L.filter fun j => ¬ Y j < a).card :=
        (card_filter_add_card_filter_not (s := L) (p := fun j => Y j < a)).symm
      have hc1 : ((L.filter fun j => Y j < a).card : ℝ) ≤ (L'.card : ℝ) :=
        Nat.cast_le.mpr (card_le_card hsub1)
      have hc2 : ((L.filter fun j => ¬ Y j < a).card : ℝ) ≤
          ((T.filter fun j => a ≤ Y j ∧ Y j ≤ Y i₀).card : ℝ) :=
        Nat.cast_le.mpr (card_le_card hsub2)
      have h1 : D * ((L.filter fun j => Y j < a).card : ℝ) ≤ a :=
        (mul_le_mul_of_nonneg_left hc1 hD.le).trans hIH
      have h2 : D * ((L.filter fun j => ¬ Y j < a).card : ℝ) ≤ Y i₀ - a :=
        (mul_le_mul_of_nonneg_left hc2 hD.le).trans hbad.le
      have hYi₀ : Y i₀ ≤ B := (hY i₀ hi₀T).2
      have hcast : (L.card : ℝ) = ((L.filter fun j => Y j < a).card : ℝ) +
          ((L.filter fun j => ¬ Y j < a).card : ℝ) := by exact_mod_cast hsplit
      rw [hcast, mul_add]
      linarith
    · rw [not_nonempty_iff_eq_empty] at hL
      rw [hL, card_empty, Nat.cast_zero, mul_zero]
      exact hB

private lemma right_bad_bound (T : Finset ℕ) (Y : ℕ → ℝ) (B D : ℝ)
    (hB : 0 ≤ B) (hD : 0 < D) (hY : ∀ i ∈ T, 0 ≤ Y i ∧ Y i ≤ B) :
    D * ((T.filter fun i =>
      ∃ b : ℝ, Y i ≤ b ∧ b ≤ B ∧
        D * ((T.filter fun j => Y i ≤ Y j ∧ Y j ≤ b).card : ℝ) < b - Y i).card : ℝ) ≤ B := by
  let Y' : ℕ → ℝ := fun i => B - Y i
  have hY' : ∀ i ∈ T, 0 ≤ Y' i ∧ Y' i ≤ B := by
    intro i hi
    have ⟨h1, h2⟩ := hY i hi
    exact ⟨by dsimp [Y']; linarith, by dsimp [Y']; linarith⟩
  have hL := left_bad_bound T Y' B D hB hD hY'
  have hsub : (T.filter fun i =>
      ∃ b : ℝ, Y i ≤ b ∧ b ≤ B ∧
        D * ((T.filter fun j => Y i ≤ Y j ∧ Y j ≤ b).card : ℝ) < b - Y i) ⊆
      (T.filter fun i =>
      ∃ a : ℝ, 0 ≤ a ∧ a ≤ Y' i ∧
        D * ((T.filter fun j => a ≤ Y' j ∧ Y' j ≤ Y' i).card : ℝ) < Y' i - a) := by
    intro i hi
    have hiT : i ∈ T := (mem_filter.mp hi).1
    obtain ⟨b, hYb, hbB, hbad⟩ := (mem_filter.mp hi).2
    refine mem_filter.mpr ⟨hiT, B - b, by linarith, by dsimp [Y']; linarith, ?_⟩
    have hfeq : (T.filter fun j => B - b ≤ Y' j ∧ Y' j ≤ Y' i) =
        (T.filter fun j => Y i ≤ Y j ∧ Y j ≤ b) := by
      ext j
      simp only [Y', mem_filter]
      constructor
      · rintro ⟨hjT, h1, h2⟩; exact ⟨hjT, by linarith, by linarith⟩
      · rintro ⟨hjT, h1, h2⟩; exact ⟨hjT, by linarith, by linarith⟩
    rw [hfeq]
    dsimp [Y']
    linarith
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hsub)) hD.le).trans hL

theorem OMA.solution : OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R3_H1_R3_H3_R1.H1 := by
  intro S F Y k H D hH hD hcard hY
  dsimp only
  set V := S.filter fun i => ∀ a b : ℝ, 0 ≤ a → a ≤ Y i → Y i ≤ b → b ≤ 2 * H →
    b - a ≤ 2 * D * (((S.filter fun j => a ≤ Y j ∧ Y j ≤ b ∧ F j = F i).card) : ℝ)
  set Bad := S.filter fun i => ¬ (∀ a b : ℝ, 0 ≤ a → a ≤ Y i → Y i ≤ b → b ≤ 2 * H →
    b - a ≤ 2 * D * (((S.filter fun j => a ≤ Y j ∧ Y j ≤ b ∧ F j = F i).card) : ℝ))
  have hS_split : S.card = V.card + Bad.card :=
    (card_filter_add_card_filter_not (s := S) (p := fun i => ∀ a b : ℝ, 0 ≤ a → a ≤ Y i →
      Y i ≤ b → b ≤ 2 * H → b - a ≤ 2 * D * (((S.filter fun j => a ≤ Y j ∧ Y j ≤ b ∧ F j = F i).card) : ℝ))).symm
  have hfiber : ∀ c ∈ S.image F,
      D * ((Bad.filter fun i => F i = c).card : ℝ) ≤ 4 * H := by
    intro c _
    set T := S.filter fun i => F i = c
    have hYT : ∀ i ∈ T, 0 ≤ Y i ∧ Y i ≤ 2 * H := fun i hi => hY i (mem_filter.mp hi).1
    have hL := left_bad_bound T Y (2 * H) D (by linarith) hD hYT
    have hR := right_bad_bound T Y (2 * H) D (by linarith) hD hYT
    set L := T.filter fun i =>
      ∃ a : ℝ, 0 ≤ a ∧ a ≤ Y i ∧
        D * ((T.filter fun j => a ≤ Y j ∧ Y j ≤ Y i).card : ℝ) < Y i - a
    set R := T.filter fun i =>
      ∃ b : ℝ, Y i ≤ b ∧ b ≤ 2 * H ∧
        D * ((T.filter fun j => Y i ≤ Y j ∧ Y j ≤ b).card : ℝ) < b - Y i
    have hsub : (Bad.filter fun i => F i = c) ⊆ L ∪ R := by
      intro i hi
      have hiBad : i ∈ Bad := (mem_filter.mp hi).1
      have hFi : F i = c := (mem_filter.mp hi).2
      have hiS : i ∈ S := (mem_filter.mp hiBad).1
      have hiT : i ∈ T := mem_filter.mpr ⟨hiS, hFi⟩
      have hnot := (mem_filter.mp hiBad).2
      push Not at hnot
      obtain ⟨a, b, ha0, haY, hYb, hbH, hlt⟩ := hnot
      have hsubL : (T.filter fun j => a ≤ Y j ∧ Y j ≤ Y i) ⊆
          (S.filter fun j => a ≤ Y j ∧ Y j ≤ b ∧ F j = F i) := by
        intro j hj
        have ⟨hjT, h1, h2⟩ := mem_filter.mp hj
        have ⟨hjS, hFj⟩ := mem_filter.mp hjT
        exact mem_filter.mpr ⟨hjS, h1, h2.trans hYb, hFj.trans hFi.symm⟩
      have hsubR : (T.filter fun j => Y i ≤ Y j ∧ Y j ≤ b) ⊆
          (S.filter fun j => a ≤ Y j ∧ Y j ≤ b ∧ F j = F i) := by
        intro j hj
        have ⟨hjT, h1, h2⟩ := mem_filter.mp hj
        have ⟨hjS, hFj⟩ := mem_filter.mp hjT
        exact mem_filter.mpr ⟨hjS, haY.trans h1, h2, hFj.trans hFi.symm⟩
      have hcL : ((T.filter fun j => a ≤ Y j ∧ Y j ≤ Y i).card : ℝ) ≤
          ((S.filter fun j => a ≤ Y j ∧ Y j ≤ b ∧ F j = F i).card : ℝ) :=
        Nat.cast_le.mpr (card_le_card hsubL)
      have hcR : ((T.filter fun j => Y i ≤ Y j ∧ Y j ≤ b).card : ℝ) ≤
          ((S.filter fun j => a ≤ Y j ∧ Y j ≤ b ∧ F j = F i).card : ℝ) :=
        Nat.cast_le.mpr (card_le_card hsubR)
      by_cases hcase : D * ((T.filter fun j => a ≤ Y j ∧ Y j ≤ Y i).card : ℝ) < Y i - a
      · exact mem_union_left R (mem_filter.mpr ⟨hiT, a, ha0, haY, hcase⟩)
      · apply mem_union_right L
        refine mem_filter.mpr ⟨hiT, b, hYb, hbH, ?_⟩
        have hD1 : D * ((T.filter fun j => a ≤ Y j ∧ Y j ≤ Y i).card : ℝ) ≤
            D * ((S.filter fun j => a ≤ Y j ∧ Y j ≤ b ∧ F j = F i).card : ℝ) :=
          mul_le_mul_of_nonneg_left hcL hD.le
        have hD2 : D * ((T.filter fun j => Y i ≤ Y j ∧ Y j ≤ b).card : ℝ) ≤
            D * ((S.filter fun j => a ≤ Y j ∧ Y j ≤ b ∧ F j = F i).card : ℝ) :=
          mul_le_mul_of_nonneg_left hcR hD.le
        linarith
    have hcard_le : ((Bad.filter fun i => F i = c).card : ℝ) ≤ (L.card : ℝ) + (R.card : ℝ) := by
      have := (card_le_card hsub).trans (card_union_le L R)
      exact_mod_cast this
    calc D * ((Bad.filter fun i => F i = c).card : ℝ)
        ≤ D * ((L.card : ℝ) + (R.card : ℝ)) := mul_le_mul_of_nonneg_left hcard_le hD.le
      _ = D * (L.card : ℝ) + D * (R.card : ℝ) := mul_add _ _ _
      _ ≤ 2 * H + 2 * H := add_le_add hL hR
      _ = 4 * H := by ring
  have hBad_card : Bad.card = ∑ c ∈ S.image F, (Bad.filter fun i => F i = c).card := by
    rw [← card_biUnion]
    · congr 1
      ext i
      simp only [mem_biUnion, mem_image, mem_filter]
      constructor
      · intro hi
        exact ⟨F i, ⟨i, (mem_filter.mp hi).1, rfl⟩, hi, rfl⟩
      · rintro ⟨_, _, hi, _⟩
        exact hi
    · intro c₁ _ c₂ _ hne
      exact Finset.disjoint_left.mpr fun i hi₁ hi₂ => hne ((mem_filter.mp hi₁).2.symm.trans (mem_filter.mp hi₂).2)
  have hDBad : D * (Bad.card : ℝ) ≤ 4 * (k : ℝ) * H := by
    have hsum_cast : (Bad.card : ℝ) = ∑ c ∈ S.image F, ((Bad.filter fun i => F i = c).card : ℝ) := by
      rw [hBad_card]; push_cast; rfl
    rw [hsum_cast, mul_sum]
    calc ∑ c ∈ S.image F, D * ((Bad.filter fun i => F i = c).card : ℝ)
        ≤ ∑ _c ∈ S.image F, (4 * H) := sum_le_sum hfiber
      _ = ((S.image F).card : ℝ) * (4 * H) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (k : ℝ) * (4 * H) := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by linarith)
      _ = 4 * (k : ℝ) * H := by ring
  have hBad_le : (Bad.card : ℝ) ≤ 4 * (k : ℝ) * H / D := by
    rw [le_div_iff₀ hD]
    linarith
  have hS_cast : (S.card : ℝ) = (V.card : ℝ) + (Bad.card : ℝ) := by exact_mod_cast hS_split
  linarith
