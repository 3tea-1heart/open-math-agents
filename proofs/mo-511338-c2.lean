import OMAStatements.S_mo_511338_c2

namespace OMA.P_mo_511338_c2
open OMA.S_mo_511338_c2 Finset

variable {n : ℕ}

lemma full_id (x : Fin n → ℝ) (i : Fin n) :
    ∑ S ∈ (univ : Finset (Finset (Fin n))) with i ∈ S, ∏ j ∈ S, x j =
      x i * ∑ S ∈ (univ : Finset (Finset (Fin n))) with i ∉ S, ∏ j ∈ S, x j := by
  rw [mul_sum]
  symm
  refine sum_bij' (fun S _ => insert i S) (fun S _ => S.erase i) ?_ ?_ ?_ ?_ ?_
  · intro S _; simp
  · intro S _; simp
  · intro S hS; simp at hS; simp [hS]
  · intro S hS; simp at hS; simp [hS]
  · intro S hS; simp at hS; rw [prod_insert hS]

/-- The missing sets, distributed over the elements they avoid. -/
lemma good_of_missing (hn : 0 < n) (F : Finset (Finset (Fin n))) (hF : univ ∈ F)
    (x : Fin n → ℝ) (hx : ∀ j, 0 < x j)
    (h : ∀ a : Fin n, 0 ≤ ∑ S ∈ Fᶜ with a ∉ S,
      (∏ j ∈ S, x j) * (1 - (∑ i ∈ S, (x i)⁻¹) / ((Sᶜ.card : ℕ) : ℝ))) :
    ∃ i : Fin n, ∑ S ∈ F with i ∈ S, ∏ j ∈ S, x j ≥
        x i * ∑ S ∈ F with i ∉ S, ∏ j ∈ S, x j := by
  by_contra hc
  push Not at hc
  have h1 : ∀ i, ∑ S ∈ Fᶜ with i ∉ S, ∏ j ∈ S, x j <
      (x i)⁻¹ * ∑ S ∈ Fᶜ with i ∈ S, ∏ j ∈ S, x j := by
    intro i
    have e := full_id x i
    have s1 : ∀ p : Finset (Fin n) → Prop, ∀ _ : DecidablePred p,
        ∑ S ∈ (univ : Finset (Finset (Fin n))) with p S, ∏ j ∈ S, x j =
        ∑ S ∈ F with p S, ∏ j ∈ S, x j + ∑ S ∈ Fᶜ with p S, ∏ j ∈ S, x j := by
      intro p _
      simp only [sum_filter]
      exact (sum_add_sum_compl F _).symm
    rw [s1 _ _, s1 _ _] at e
    have := hc i
    rw [← div_eq_inv_mul, lt_div_iff₀ (hx i)]
    nlinarith
  have h2 := sum_nonneg (fun a (_ : a ∈ (univ : Finset (Fin n))) => h a)
  have h3 : ∑ i : Fin n, ∑ S ∈ Fᶜ with i ∉ S, ∏ j ∈ S, x j <
      ∑ i : Fin n, (x i)⁻¹ * ∑ S ∈ Fᶜ with i ∈ S, ∏ j ∈ S, x j :=
    sum_lt_sum_of_nonempty ⟨⟨0, hn⟩, mem_univ _⟩ (fun i _ => h1 i)
  have h4 : ∑ a : Fin n, ∑ S ∈ Fᶜ with a ∉ S,
      (∏ j ∈ S, x j) * (1 - (∑ i ∈ S, (x i)⁻¹) / ((Sᶜ.card : ℕ) : ℝ)) =
      ∑ i : Fin n, ∑ S ∈ Fᶜ with i ∉ S, ∏ j ∈ S, x j -
      ∑ i : Fin n, (x i)⁻¹ * ∑ S ∈ Fᶜ with i ∈ S, ∏ j ∈ S, x j := by
    simp only [mul_sum, sum_filter]
    rw [sum_comm, sum_comm (s := univ) (t := Fᶜ), sum_comm (s := univ) (t := Fᶜ),
      ← sum_sub_distrib]
    refine sum_congr rfl fun S hS => ?_
    have hS' : S ≠ univ := by rintro rfl; simp [hF] at hS
    have hc0 : ((Sᶜ.card : ℕ) : ℝ) ≠ 0 := by
      have : Sᶜ.Nonempty := by
        rw [nonempty_iff_ne_empty]; intro h; exact hS' (by simpa using h)
      exact_mod_cast this.card_pos.ne'
    have a1 : ∀ c : ℝ, ∑ a : Fin n, (if a ∉ S then c else 0) = (Sᶜ.card : ℝ) * c := by
      intro c
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      congr 3
      ext a; simp
    have a2 : ∑ a : Fin n, (if a ∈ S then (x a)⁻¹ * ∏ j ∈ S, x j else 0) =
        (∑ i ∈ S, (x i)⁻¹) * ∏ j ∈ S, x j := by
      rw [← sum_filter, sum_mul]
      congr 1
      ext a; simp
    have a2' : ∑ a : Fin n, (x a)⁻¹ * (if a ∈ S then ∏ j ∈ S, x j else 0) =
        (∑ i ∈ S, (x i)⁻¹) * ∏ j ∈ S, x j := by
      rw [← a2]; refine sum_congr rfl fun a _ => ?_
      split_ifs <;> simp
    rw [a1, a1, a2']; field_simp
  rw [h4] at h2
  linarith

lemma inv_sum_le (x : Fin n → ℝ) (m : ℝ) (hm : 0 < m) (hx : ∀ j, m ≤ x j) (S : Finset (Fin n)) :
    ∑ i ∈ S, (x i)⁻¹ ≤ S.card / m := by
  rw [div_eq_mul_inv, ← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun i _ => inv_anti₀ hm (hx i)

lemma term_nonneg (x : Fin n → ℝ) (m : ℝ) (hm : 0 < m) (hx : ∀ j, m ≤ x j) (S : Finset (Fin n))
    (hS : (S.card : ℝ) ≤ m * (Sᶜ.card : ℝ)) :
    0 ≤ (∏ j ∈ S, x j) * (1 - (∑ i ∈ S, (x i)⁻¹) / ((Sᶜ.card : ℕ) : ℝ)) := by
  refine mul_nonneg (prod_nonneg fun j _ => hm.le.trans (hx j)) ?_
  rw [sub_nonneg]
  refine div_le_one_of_le₀ ((inv_sum_le x m hm hx S).trans ?_) (by positivity)
  rw [div_le_iff₀ hm]; linarith

lemma card_add (S : Finset (Fin n)) : S.card + Sᶜ.card = n := by
  simpa using card_add_card_compl S

/-- Choice1979's lemma. -/
lemma large (hn : 2 ≤ n) (F : Finset (Finset (Fin n))) (hF : univ ∈ F)
    (x : Fin n → ℝ) (hx : ∀ j, (n : ℝ) - 1 ≤ x j) :
    ∃ i : Fin n, ∑ S ∈ F with i ∈ S, ∏ j ∈ S, x j ≥
        x i * ∑ S ∈ F with i ∉ S, ∏ j ∈ S, x j := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  refine good_of_missing (by omega) F hF x (fun j => by linarith [hx j]) fun a => ?_
  refine sum_nonneg fun S hS => term_nonneg x _ (by linarith) hx S ?_
  simp only [mem_filter] at hS
  have h1 : (1 : ℝ) ≤ Sᶜ.card := by
    exact_mod_cast card_pos.2 ⟨a, by simpa using hS.2⟩
  have h2 : (S.card : ℝ) + Sᶜ.card = n := by exact_mod_cast card_add S
  nlinarith

lemma five (F : Finset (Finset (Fin 5))) (hF : univ ∈ F) (hk : KUnionClosed 3 F)
    (x : Fin 5 → ℝ) (hx : ∀ j, 3 ≤ x j) :
    ∃ i : Fin 5, ∑ S ∈ F with i ∈ S, ∏ j ∈ S, x j ≥
        x i * ∑ S ∈ F with i ∉ S, ∏ j ∈ S, x j := by
  refine good_of_missing (by omega) F hF x (fun j => by linarith [hx j]) fun a => ?_
  have nn : ∀ S : Finset (Fin 5), S.card ≤ 3 →
      0 ≤ (∏ j ∈ S, x j) * (1 - (∑ i ∈ S, (x i)⁻¹) / ((Sᶜ.card : ℕ) : ℝ)) := by
    intro S hS
    refine term_nonneg x 3 (by norm_num) hx S ?_
    have := card_add S
    have h : S.card ≤ 3 * Sᶜ.card := by omega
    exact_mod_cast h
  by_cases hA : ({a}ᶜ : Finset (Fin 5)) ∈ F
  · refine sum_nonneg fun S hS => nn S ?_
    simp only [mem_filter, mem_compl] at hS
    by_contra hlt
    have h1 : S ⊆ {a}ᶜ := fun y hy => by
      simp only [mem_compl, mem_singleton]; rintro rfl; exact hS.2 hy
    have h2 : S = {a}ᶜ := eq_of_subset_of_card_le h1 (by
      have := card_add ({a} : Finset (Fin 5)); simp at this ⊢; omega)
    exact hS.1 (h2 ▸ hA)
  · have hU := hk {a}ᶜ (by have := card_add ({a} : Finset (Fin 5)); simp at this ⊢; omega)
    have hsub : (F.filter fun S => S ⊆ {a}ᶜ).sup id ⊆ {a}ᶜ :=
      Finset.sup_le fun S hS => (mem_filter.1 hS).2
    have hne : ¬ ({a}ᶜ ⊆ (F.filter fun S => S ⊆ {a}ᶜ).sup id) := fun h =>
      hA (by rw [← hsub.antisymm h]; exact hU)
    obtain ⟨b, hb, hbU⟩ := not_subset.1 hne
    have hba : b ≠ a := by simpa using hb
    have miss : ∀ S : Finset (Fin 5), b ∈ S → a ∉ S → S ∈ Fᶜ.filter (fun S => a ∉ S) := by
      intro S h1 h2
      simp only [mem_filter, mem_compl]
      refine ⟨fun h => hbU ?_, h2⟩
      have : S ⊆ {a}ᶜ := fun y hy => by
        simp only [mem_compl, mem_singleton]; rintro rfl; exact h2 hy
      exact (le_sup (f := id) (mem_filter.2 ⟨h, this⟩)) h1
    obtain ⟨c, d, e, h⟩ : ∃ c d e : Fin 5, a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧
        c ≠ d ∧ c ≠ e ∧ d ≠ e := by
      clear * - hba
      revert a b; decide
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
    have key : ∑ S ∈ ({{b, c, d, e}, {b, d, e}, {b, c, e}, {b, c, d}} : Finset (Finset (Fin 5))),
        (∏ j ∈ S, x j) * (1 - (∑ i ∈ S, (x i)⁻¹) / ((Sᶜ.card : ℕ) : ℝ)) ≤
        ∑ S ∈ Fᶜ with a ∉ S,
        (∏ j ∈ S, x j) * (1 - (∑ i ∈ S, (x i)⁻¹) / ((Sᶜ.card : ℕ) : ℝ)) := by
      refine sum_le_sum_of_subset_of_nonneg ?_ ?_
      · intro S hS
        simp only [mem_insert, mem_singleton] at hS
        rcases hS with rfl | rfl | rfl | rfl <;> refine miss _ (by simp) ?_ <;>
          simp [*, hba.symm]
      · intro S hS hS'
        refine nn S ?_
        by_contra hlt
        simp only [mem_filter, mem_compl] at hS
        have q1 : S ⊆ {a}ᶜ := fun y hy => by
          simp only [mem_compl, mem_singleton]; rintro rfl; exact hS.2 hy
        have q2 : S = {a}ᶜ := eq_of_subset_of_card_le q1 (by
          have := card_add ({a} : Finset (Fin 5)); simp at this ⊢; omega)
        have q3 : ({b, c, d, e} : Finset (Fin 5)) = {a}ᶜ := by
          refine eq_of_subset_of_card_le ?_ ?_
          · intro y hy
            simp only [mem_insert, mem_singleton] at hy
            simp only [mem_compl, mem_singleton]
            rcases hy with rfl | rfl | rfl | rfl
            exacts [hba, h1.symm, h2.symm, h3.symm]
          · have t := card_add ({a} : Finset (Fin 5))
            have t' : ({b, c, d, e} : Finset (Fin 5)).card = 4 := by simp [h4, h5, h6, h7, h8, h9]
            simp only [card_singleton] at t
            omega
        exact hS' (by rw [q2, ← q3]; simp)
    refine le_trans ?_ key
    have c4 : (({b, c, d, e} : Finset (Fin 5))ᶜ).card = 1 := by
      have t := card_add ({b, c, d, e} : Finset (Fin 5))
      have t' : ({b, c, d, e} : Finset (Fin 5)).card = 4 := by simp [h4, h5, h6, h7, h8, h9]
      omega
    have c1 : (({b, d, e} : Finset (Fin 5))ᶜ).card = 2 := by
      have t := card_add ({b, d, e} : Finset (Fin 5))
      have t' : ({b, d, e} : Finset (Fin 5)).card = 3 := by simp [h4, h5, h6, h7, h8, h9]
      omega
    have c2 : (({b, c, e} : Finset (Fin 5))ᶜ).card = 2 := by
      have t := card_add ({b, c, e} : Finset (Fin 5))
      have t' : ({b, c, e} : Finset (Fin 5)).card = 3 := by simp [h4, h5, h6, h7, h8, h9]
      omega
    have c3 : (({b, c, d} : Finset (Fin 5))ᶜ).card = 2 := by
      have t := card_add ({b, c, d} : Finset (Fin 5))
      have t' : ({b, c, d} : Finset (Fin 5)).card = 3 := by simp [h4, h5, h6, h7, h8, h9]
      omega
    have n1 : ({b, c, d, e} : Finset (Fin 5)) ∉
        ({{b, d, e}, {b, c, e}, {b, c, d}} : Finset (Finset (Fin 5))) := by
      clear * - h4 h5 h6 h7 h8 h9
      revert b c d e; decide
    have n2 : ({b, d, e} : Finset (Fin 5)) ∉ ({{b, c, e}, {b, c, d}} : Finset (Finset (Fin 5))) := by
      clear * - h4 h5 h6 h7 h8 h9
      revert b c d e; decide
    have n3 : ({b, c, e} : Finset (Fin 5)) ∉ ({{b, c, d}} : Finset (Finset (Fin 5))) := by
      clear * - h4 h5 h6 h7 h8 h9
      revert b c d e; decide
    rw [sum_insert n1, sum_insert n2, sum_insert n3, sum_singleton, c4, c1, c2, c3]
    have p : ∀ S : Finset (Fin 5), 0 < ∏ j ∈ S, x j := fun S =>
      prod_pos fun j _ => by linarith [hx j]
    have u : ∀ j, 0 < (x j)⁻¹ ∧ (x j)⁻¹ ≤ 1 / 3 := fun j =>
      ⟨inv_pos.2 (by linarith [hx j]), by
        rw [one_div]; exact inv_anti₀ (by norm_num) (hx j)⟩
    have w : ∀ j, x j * (x j)⁻¹ = 1 := fun j => mul_inv_cancel₀ (by linarith [hx j])
    have pB := p {b, c, d, e}
    have e1 : ∏ j ∈ ({b, d, e} : Finset (Fin 5)), x j =
        (∏ j ∈ ({b, c, d, e} : Finset (Fin 5)), x j) * (x c)⁻¹ := by
      simp [h4, h5, h6, h7, h8, h9]; linear_combination (-(x b * x d * x e)) * w c
    have e2 : ∏ j ∈ ({b, c, e} : Finset (Fin 5)), x j =
        (∏ j ∈ ({b, c, d, e} : Finset (Fin 5)), x j) * (x d)⁻¹ := by
      simp [h4, h5, h6, h7, h8, h9]; linear_combination (-(x b * x c * x e)) * w d
    have e3 : ∏ j ∈ ({b, c, d} : Finset (Fin 5)), x j =
        (∏ j ∈ ({b, c, d, e} : Finset (Fin 5)), x j) * (x e)⁻¹ := by
      simp [h4, h5, h6, h7, h8, h9]; linear_combination (-(x b * x c * x d)) * w e
    have s4 : ∑ i ∈ ({b, c, d, e} : Finset (Fin 5)), (x i)⁻¹ =
        (x b)⁻¹ + (x c)⁻¹ + (x d)⁻¹ + (x e)⁻¹ := by simp [h4, h5, h6, h7, h8, h9]; ring
    have s1 : ∑ i ∈ ({b, d, e} : Finset (Fin 5)), (x i)⁻¹ =
        (x b)⁻¹ + (x d)⁻¹ + (x e)⁻¹ := by simp [h4, h5, h6, h7, h8, h9]; ring
    have s2 : ∑ i ∈ ({b, c, e} : Finset (Fin 5)), (x i)⁻¹ =
        (x b)⁻¹ + (x c)⁻¹ + (x e)⁻¹ := by simp [h4, h5, h6, h7, h8, h9]; ring
    have s3 : ∑ i ∈ ({b, c, d} : Finset (Fin 5)), (x i)⁻¹ =
        (x b)⁻¹ + (x c)⁻¹ + (x d)⁻¹ := by simp [h4, h5, h6, h7, h8, h9]; ring
    rw [e1, e2, e3, s1, s2, s3, s4]
    generalize (∏ j ∈ ({b, c, d, e} : Finset (Fin 5)), x j) = W at *
    obtain ⟨b1, b2⟩ := u b
    obtain ⟨c1', c2'⟩ := u c
    obtain ⟨d1, d2⟩ := u d
    obtain ⟨e1', e2'⟩ := u e
    generalize (x b)⁻¹ = B at *
    generalize (x c)⁻¹ = C at *
    generalize (x d)⁻¹ = D at *
    generalize (x e)⁻¹ = E at *
    have r1 : C * (1 / 2) ≤ C * (1 - (B + D + E) / 2) := by
      apply mul_le_mul_of_nonneg_left _ c1'.le; linarith
    have r2 : D * (1 / 2) ≤ D * (1 - (B + C + E) / 2) := by
      apply mul_le_mul_of_nonneg_left _ d1.le; linarith
    have r3 : E * (1 / 2) ≤ E * (1 - (B + C + D) / 2) := by
      apply mul_le_mul_of_nonneg_left _ e1'.le; linarith
    have : 0 ≤ W * ((1 - (B + C + D + E) / 1) + C * (1 - (B + D + E) / 2) +
        D * (1 - (B + C + E) / 2) + E * (1 - (B + C + D) / 2)) :=
      mul_nonneg pB.le (by linarith)
    push_cast
    linarith

lemma union_mem {F : Finset (Finset (Fin n))} (hk : KUnionClosed 2 F) {S T : Finset (Fin n)}
    (hS : S ∈ F) (hT : T ∈ F) : S ∪ T ∈ F := by
  by_cases h : 2 ≤ (S ∪ T).card
  · have := hk _ h
    convert this using 1
    refine le_antisymm (union_subset ?_ ?_) (Finset.sup_le fun U hU => (mem_filter.1 hU).2)
    · exact le_sup (f := id) (mem_filter.2 ⟨hS, subset_union_left⟩)
    · exact le_sup (f := id) (mem_filter.2 ⟨hT, subset_union_right⟩)
  · rcases S.eq_empty_or_nonempty with rfl | hs
    · simpa using hT
    · have : S = S ∪ T := eq_of_subset_of_card_le subset_union_left (by
        have := hs.card_pos; omega)
      rwa [← this]

/-- Adding a fixed set `T` to the sets of a subfamily disjoint from `T`. -/
lemma add_le (x : Fin n → ℝ) (hx : ∀ j, 0 < x j) (P Q : Finset (Finset (Fin n)))
    (T : Finset (Fin n)) (h1 : ∀ S ∈ P, Disjoint S T) (h2 : ∀ S ∈ P, S ∪ T ∈ Q) :
    (∏ j ∈ T, x j) * ∑ S ∈ P, ∏ j ∈ S, x j ≤ ∑ S ∈ Q, ∏ j ∈ S, x j := by
  have inj : Set.InjOn (fun S => S ∪ T) (P : Set (Finset (Fin n))) := by
    intro S hS S' hS' h
    have := congrArg (· \ T) h
    simpa [union_sdiff_distrib, (h1 S hS).sdiff_eq_left, (h1 S' hS').sdiff_eq_left] using this
  calc _ = ∑ S ∈ P.image (fun S => S ∪ T), ∏ j ∈ S, x j := by
        rw [sum_image inj, mul_sum]
        refine sum_congr rfl fun S hS => ?_
        rw [prod_union (h1 S hS), mul_comm]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (image_subset_iff.2 h2)
        fun S _ _ => prod_nonneg fun j _ => (hx j).le

lemma small (hn : 3 ≤ n) (hn4 : n ≤ 4) (F : Finset (Finset (Fin n))) (hF : univ ∈ F)
    (hk : KUnionClosed 2 F) (x : Fin n → ℝ) (hx : ∀ j, 1 ≤ x j) :
    ∃ i : Fin n, ∑ S ∈ F with i ∈ S, ∏ j ∈ S, x j ≥
        x i * ∑ S ∈ F with i ∉ S, ∏ j ∈ S, x j := by
  have hp : ∀ j, 0 < x j := fun j => by linarith [hx j]
  by_cases hs : ∃ i, {i} ∈ F
  · obtain ⟨i, hi⟩ := hs
    refine ⟨i, ?_⟩
    have := add_le x hp (F.filter fun S => i ∉ S) (F.filter fun S => i ∈ S) {i}
      (fun S hS => by simpa using (mem_filter.1 hS).2)
      (fun S hS => by simpa using union_mem hk (mem_filter.1 hS).1 hi)
    simpa using this
  by_cases hd : ∃ i j, i ≠ j ∧ {i, j} ∈ F
  · obtain ⟨i, j, hij, hF2⟩ := hd
    by_contra hc
    push Not at hc
    have ci := hc i
    have cj := hc j
    have sp : ∀ (p q : Finset (Fin n) → Prop) [DecidablePred p] [DecidablePred q],
        ∑ S ∈ F with p S, ∏ j ∈ S, x j = ∑ S ∈ F with (p S ∧ q S), ∏ j ∈ S, x j +
          ∑ S ∈ F with (p S ∧ ¬ q S), ∏ j ∈ S, x j := by
      intro p q _ _
      rw [← filter_filter, ← filter_filter, sum_filter_add_sum_filter_not]
    have inc : ∀ (p q : Finset (Fin n) → Prop) [DecidablePred p] [DecidablePred q]
        (T : Finset (Fin n)), (∀ S, p S → Disjoint S T) → (∀ S ∈ F, p S → S ∪ T ∈ F ∧ q (S ∪ T)) →
        (∏ j ∈ T, x j) * ∑ S ∈ F with p S, ∏ j ∈ S, x j ≤ ∑ S ∈ F with q S, ∏ j ∈ S, x j := by
      intro p q _ _ T h1 h2
      exact add_le x hp _ _ T (fun S hS => h1 S (mem_filter.1 hS).2)
        (fun S hS => mem_filter.2 (h2 S (mem_filter.1 hS).1 (mem_filter.1 hS).2))
    have hij' := hij.symm
    -- the four parts of `F`, by the trace on `{i, j}`
    have i0 := inc (fun S => i ∉ S ∧ j ∉ S) (fun S => i ∈ S ∧ j ∈ S) {i, j}
      (fun S h => by simp [h.1, h.2]) (fun S hS h => ⟨union_mem hk hS hF2, by simp⟩)
    have i1 := inc (fun S => i ∈ S ∧ j ∉ S) (fun S => i ∈ S ∧ j ∈ S) {j}
      (fun S h => by simp [h.2]) (fun S hS h => ⟨by
        have := union_mem hk hS hF2
        have e : S ∪ {i, j} = S ∪ {j} := by
          ext y; simp only [mem_union, mem_insert, mem_singleton]
          constructor
          · rintro (h' | rfl | h')
            exacts [Or.inl h', Or.inl h.1, Or.inr h']
          · tauto
        rwa [e] at this, by simp [h.1]⟩)
    have i2 := inc (fun S => i ∉ S ∧ j ∈ S) (fun S => i ∈ S ∧ j ∈ S) {i}
      (fun S h => by simp [h.1]) (fun S hS h => ⟨by
        have := union_mem hk hS hF2
        have e : S ∪ {i, j} = S ∪ {i} := by
          ext y; simp only [mem_union, mem_insert, mem_singleton]
          constructor
          · rintro (h' | h' | rfl)
            exacts [Or.inl h', Or.inr h', Or.inl h.2]
          · tauto
        rwa [e] at this, by simp [h.2]⟩)
    rw [sp (fun S => i ∈ S) (fun S => j ∈ S), sp (fun S => i ∉ S) (fun S => j ∈ S)] at ci
    rw [sp (fun S => j ∈ S) (fun S => i ∈ S), sp (fun S => j ∉ S) (fun S => i ∈ S)] at cj
    simp only [and_comm (a := j ∈ _), and_comm (a := j ∉ _)] at cj
    rw [prod_pair hij] at i0
    rw [prod_singleton] at i1 i2
    generalize (∑ S ∈ F with (i ∉ S ∧ j ∉ S), ∏ j ∈ S, x j) = f0 at *
    generalize (∑ S ∈ F with (i ∈ S ∧ j ∉ S), ∏ j ∈ S, x j) = f1 at *
    generalize (∑ S ∈ F with (i ∉ S ∧ j ∈ S), ∏ j ∈ S, x j) = f2 at *
    generalize (∑ S ∈ F with (i ∈ S ∧ j ∈ S), ∏ j ∈ S, x j) = f3 at *
    have ha := hx i
    have hb := hx j
    have ha0 := hp i
    have hb0 := hp j
    generalize x i = a at *
    generalize x j = b at *
    obtain ⟨g1, rfl⟩ : ∃ g, f1 = a * g := ⟨f1 / a, by field_simp⟩
    obtain ⟨g2, rfl⟩ : ∃ g, f2 = b * g := ⟨f2 / b, by field_simp⟩
    obtain ⟨g3, rfl⟩ : ∃ g, f3 = a * b * g := ⟨f3 / (a * b), by field_simp⟩
    have k0 : f0 ≤ g3 := le_of_mul_le_mul_left i0 (by positivity)
    have k1 : g1 ≤ g3 := le_of_mul_le_mul_left (a := a * b) (by linarith) (by positivity)
    have k2 : g2 ≤ g3 := le_of_mul_le_mul_left (a := a * b) (by linarith) (by positivity)
    have l1 : b * g3 + g1 < b * g2 + f0 := lt_of_mul_lt_mul_left (a := a) (by linarith) ha0.le
    have l2 : a * g3 + g2 < a * g1 + f0 := lt_of_mul_lt_mul_left (a := b) (by linarith) hb0.le
    nlinarith [mul_nonneg (sub_nonneg.2 hb) (sub_nonneg.2 k2),
      mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 k1)]
  -- now every nonempty member has at least three elements
  push Not at hs hd
  have h3 : ∀ S ∈ F, S = ∅ ∨ 3 ≤ S.card := by
    intro S hS
    by_contra h
    push Not at h
    have h0 := card_pos.2 h.1
    have : S.card = 1 ∨ S.card = 2 := by omega
    rcases this with h1 | h1
    · obtain ⟨i, rfl⟩ := card_eq_one.1 h1
      exact hs i hS
    · obtain ⟨i, j, hij, rfl⟩ := card_eq_two.1 h1
      exact hd i j hij hS
  have h4 : ∀ i, ∀ S ∈ F, i ∉ S → S = ∅ ∨ S = {i}ᶜ := by
    intro i S hS hi
    refine (h3 S hS).imp id fun h => eq_of_subset_of_card_le (fun y hy => by
      simp only [mem_compl, mem_singleton]; rintro rfl; exact hi hy) ?_
    have := card_add ({i} : Finset (Fin n)); simp at this ⊢; omega
  have one : ∀ S : Finset (Fin n), 1 ≤ ∏ j ∈ S, x j := fun S => by
    calc (1 : ℝ) = ∏ j ∈ S, (1 : ℝ) := by simp
      _ ≤ _ := prod_le_prod (fun _ _ => zero_le_one) fun j _ => hx j
  have wu : ∀ i, ∀ S : Finset (Fin n), i ∈ S → x i ≤ ∏ j ∈ S, x j := by
    intro i S hi
    rw [← mul_prod_erase S x hi]
    nlinarith [one (S.erase i), hp i]
  have pn : ∀ S : Finset (Fin n), 0 ≤ ∏ j ∈ S, x j := fun S => by linarith [one S]
  by_cases hm : ∃ i, ({i}ᶜ : Finset (Fin n)) ∉ F
  · obtain ⟨i, hi⟩ := hm
    refine ⟨i, ?_⟩
    have a1 : ∑ S ∈ F with i ∉ S, ∏ j ∈ S, x j ≤ ∑ S ∈ {∅}, ∏ j ∈ S, x j := by
      refine sum_le_sum_of_subset_of_nonneg ?_ fun S _ _ => pn S
      intro S hS
      rw [mem_filter] at hS
      rcases h4 i S hS.1 hS.2 with h | h
      · simp [h]
      · exact absurd (h ▸ hS.1) hi
    have a2 : ∏ j, x j ≤ ∑ S ∈ F with i ∈ S, ∏ j ∈ S, x j :=
      single_le_sum (f := fun S => ∏ j ∈ S, x j) (fun S _ => pn S) (mem_filter.2 ⟨hF, mem_univ i⟩)
    simp only [sum_singleton, prod_empty] at a1
    nlinarith [wu i univ (mem_univ i), hp i]
  · push Not at hm
    let i : Fin n := ⟨0, by omega⟩
    let j : Fin n := ⟨1, by omega⟩
    have hij : i ≠ j := by simp [i, j]
    refine ⟨i, ?_⟩
    have ne : ({j}ᶜ : Finset (Fin n)) ≠ univ := by
      intro h; have : j ∈ ({j}ᶜ : Finset (Fin n)) := h ▸ mem_univ j
      simp at this
    have ne' : (∅ : Finset (Fin n)) ≠ {i}ᶜ := by
      intro h; have : j ∈ (∅ : Finset (Fin n)) := h ▸ (by simpa using hij.symm)
      simp at this
    have a1 : ∑ S ∈ F with i ∉ S, ∏ j ∈ S, x j ≤ ∑ S ∈ {∅, {i}ᶜ}, ∏ j ∈ S, x j := by
      refine sum_le_sum_of_subset_of_nonneg ?_ fun S _ _ => pn S
      intro S hS
      rw [mem_filter] at hS
      simpa using h4 i S hS.1 hS.2
    have a2 : ∑ S ∈ {{j}ᶜ, univ}, ∏ j ∈ S, x j ≤ ∑ S ∈ F with i ∈ S, ∏ j ∈ S, x j := by
      refine sum_le_sum_of_subset_of_nonneg ?_ fun S _ _ => pn S
      intro S hS
      simp only [mem_insert, mem_singleton] at hS
      rcases hS with rfl | rfl
      · exact mem_filter.2 ⟨hm j, by simpa using hij⟩
      · exact mem_filter.2 ⟨hF, mem_univ i⟩
    rw [sum_pair ne', prod_empty] at a1
    rw [sum_pair ne] at a2
    have a3 : ∏ y, x y = x i * ∏ y ∈ {i}ᶜ, x y := by
      rw [← prod_mul_prod_compl {i} x, prod_singleton]
    have a4 := wu i {j}ᶜ (by simpa using hij)
    nlinarith [mul_le_mul_of_nonneg_left a1 (hp i).le]

lemma univ_mem' {k : ℕ} (hkn : k ≤ n) (F : Finset (Finset (Fin n))) (hk : KUnionClosed k F)
    (hU : F.sup id = univ) : univ ∈ F := by
  have := hk univ (by simpa using hkn)
  simpa [hU] using this

lemma pow_ge (m : ℕ) : m + 4 ≤ 2 ^ (m + 2) := by
  induction m with
  | zero => norm_num
  | succ m ih => rw [show m + 1 + 2 = (m + 2) + 1 by ring, pow_succ]; omega

lemma pow_ge' (m : ℕ) : m + 6 ≤ 2 ^ (m + 3) := by
  have := pow_ge m
  rw [show m + 3 = (m + 2) + 1 by ring, pow_succ]; omega

end OMA.P_mo_511338_c2

open OMA.P_mo_511338_c2 OMA.S_mo_511338_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_511338_c2.main := by
  intro n k hk2 hnk F hk hU x hx
  have hF : Finset.univ ∈ F := univ_mem' (by omega) F hk hU
  by_cases hbig : n ≤ 2 ^ (k - 1)
  · refine large (by omega) F hF x fun j => le_trans ?_ (hx j)
    have : (n : ℝ) ≤ 2 ^ (k - 1) := by exact_mod_cast hbig
    linarith
  · have hcase : k = 2 ∨ (k = 3 ∧ n = 5) := by
      by_contra hcon
      apply hbig
      rcases hnk with rfl | rfl
      · obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
        exact pow_ge m
      · obtain ⟨m, rfl⟩ : ∃ m, k = m + 4 := ⟨k - 4, by omega⟩
        exact pow_ge' m
    rcases hcase with rfl | ⟨rfl, rfl⟩
    · exact small (by omega) (by omega) F hF hk x fun j => by
        have := hx j; norm_num at this; exact this
    · exact five F hF hk x fun j => by
        have := hx j; norm_num at this; exact this
