import OMAStatements.S_mo_284287_c2

namespace OMA.P_mo_284287_c2

open Finset

/-- every set is in `F` or arises from a member of `F` by adding one element -/
def Cov {α : Type*} [DecidableEq α] (F : Finset (Finset α)) : Prop :=
  ∀ B : Finset α, B ∈ F ∨ ∃ x ∈ B, B.erase x ∈ F

lemma sum_ite_card (m : ℕ) [NeZero m] :
    2 * ∑ V : Finset (ZMod m), Vᶜ.card = m * 2 ^ m := by
  have h : ∑ V : Finset (ZMod m), Vᶜ.card = ∑ V : Finset (ZMod m), V.card :=
    Fintype.sum_bijective compl compl_bijective _ _ (fun V => rfl)
  have h2 : ∑ V : Finset (ZMod m), (Vᶜ.card + V.card) = m * 2 ^ m := by
    have : ∀ V : Finset (ZMod m), Vᶜ.card + V.card = m := fun V => by
      rw [Finset.card_compl_add_card, ZMod.card]
    simp only [this]
    simp [ZMod.card, mul_comm]
  rw [Finset.sum_add_distrib] at h2
  omega

lemma step {α : Type*} [Fintype α] [DecidableEq α] (C : Finset (Finset α)) (hC : Cov C)
    (m : ℕ) [NeZero m] :
    ∃ F : Finset (Finset (α ⊕ ZMod m)), Cov F ∧
      2 * m * F.card ≤ 2 * (2 ^ Fintype.card α * 2 ^ m) + C.card * (m * 2 ^ m) := by
  let s : Finset (ZMod m) → ZMod m := fun V => ∑ x ∈ V, x
  let G : ZMod m → Finset (Finset (ZMod m)) := fun t => univ.filter fun V => s V = t
  let U : ZMod m → Finset (Finset (ZMod m)) := fun t => univ.filter fun V => s V - t ∈ Vᶜ
  let F : ZMod m → Finset (Finset (α ⊕ ZMod m)) := fun t =>
    ((univ : Finset (Finset α)) ×ˢ G t ∪ C ×ˢ U t).image fun p => p.1.disjSum p.2
  have hF : ∀ (t : ZMod m) (A : Finset α) (V : Finset (ZMod m)), (s V = t ∨ (A ∈ C ∧ s V - t ∉ V)) → A.disjSum V ∈ F t := by
    intro t A V h
    refine mem_image.2 ⟨(A, V), ?_, rfl⟩
    simpa [G, U] using h
  have hcov : ∀ t, Cov (F t) := by
    intro t B
    obtain ⟨A, V, rfl⟩ : ∃ (A : Finset α) (V : Finset (ZMod m)), B = A.disjSum V := ⟨_, _, toLeft_disjSum_toRight.symm⟩
    by_cases h1 : s V = t
    · exact Or.inl (hF _ _ _ (Or.inl h1))
    by_cases h2 : s V - t ∈ V
    · refine Or.inr ⟨Sum.inr (s V - t), by simpa using h2, ?_⟩
      have : (A.disjSum V).erase (Sum.inr (s V - t)) = A.disjSum (V.erase (s V - t)) := by
        ext x; cases x <;> simp
      rw [this]
      refine hF _ _ _ (Or.inl ?_)
      have := Finset.sum_erase_add V (fun x => x) h2
      change ∑ x ∈ V.erase (s V - t), x = t
      have h3 : s V = ∑ x ∈ V, x := rfl
      rw [← h3] at this
      linear_combination this
    · rcases hC A with h | ⟨x, hx, h⟩
      · exact Or.inl (hF _ _ _ (Or.inr ⟨h, h2⟩))
      · refine Or.inr ⟨Sum.inl x, by simpa using hx, ?_⟩
        have : (A.disjSum V).erase (Sum.inl x) = (A.erase x).disjSum V := by
          ext y; cases y <;> simp
        rw [this]
        exact hF _ _ _ (Or.inr ⟨h, h2⟩)
  have hcard : ∀ t, (F t).card ≤ 2 ^ Fintype.card α * (G t).card + C.card * (U t).card := by
    intro t
    refine card_image_le.trans ((card_union_le _ _).trans ?_)
    simp [card_product]
  have hG : ∑ t, (G t).card = 2 ^ m := by
    have := Finset.card_eq_sum_card_fiberwise (f := s) (s := univ) (t := univ) (by simp)
    rw [← this]; simp [ZMod.card]
  have hU : ∑ t, (U t).card = ∑ V : Finset (ZMod m), Vᶜ.card := by
    simp only [U, card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun V _ => ?_
    rw [← Finset.card_filter]
    refine Finset.card_bij (fun t _ => s V - t) ?_ ?_ ?_
    · intro t ht; exact (mem_filter.1 ht).2
    · intro a _ b _ h; exact sub_right_injective h
    · intro b hb
      exact ⟨s V - b, by simpa using hb, by simp⟩
  have hsum : ∑ t, 2 * (F t).card ≤
      2 * (2 ^ Fintype.card α * 2 ^ m) + C.card * (m * 2 ^ m) := by
    calc ∑ t, 2 * (F t).card
        ≤ ∑ t, 2 * (2 ^ Fintype.card α * (G t).card + C.card * (U t).card) :=
          Finset.sum_le_sum fun t _ => Nat.mul_le_mul_left _ (hcard t)
      _ = _ := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            hG, hU, ← sum_ite_card m]
          ring
  obtain ⟨t, -, ht⟩ := Finset.exists_min_image (univ : Finset (ZMod m)) (fun t => (F t).card)
    univ_nonempty
  refine ⟨F t, hcov t, le_trans ?_ hsum⟩
  have := Finset.card_nsmul_le_sum (univ : Finset (ZMod m)) (fun t => 2 * (F t).card)
    (2 * (F t).card) (fun x hx => Nat.mul_le_mul_left _ (ht x hx))
  simp only [card_univ, ZMod.card, smul_eq_mul] at this
  calc 2 * m * (F t).card = m * (2 * (F t).card) := by ring
    _ ≤ _ := this

lemma transport {α β : Type*} [DecidableEq α] [DecidableEq β] (e : α ≃ β)
    (F : Finset (Finset α)) (hF : Cov F) :
    ∃ F' : Finset (Finset β), Cov F' ∧ F'.card = F.card := by
  refine ⟨F.map e.finsetCongr.toEmbedding, ?_, card_map _⟩
  intro B
  obtain ⟨A, rfl⟩ := e.finsetCongr.surjective B
  rcases hF A with h | ⟨x, hx, h⟩
  · exact Or.inl (mem_map_of_mem _ h)
  · refine Or.inr ⟨e x, by simpa using hx, ?_⟩
    have : (e.finsetCongr A).erase (e x) = e.finsetCongr (A.erase x) := by
      simp [Finset.map_erase]
    rw [this]
    exact mem_map_of_mem _ h

lemma exists_cov (n : ℕ) :
    ∃ F : Finset (Finset (Fin n)), Cov F ∧ n * F.card ≤ 20 * 2 ^ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < 3
    · refine ⟨univ, fun B => Or.inl (mem_univ _), ?_⟩
      simp only [card_univ, Fintype.card_finset, Fintype.card_fin]
      exact Nat.mul_le_mul_right _ (by omega)
    obtain ⟨m, p, hm, hp, h1, h2, h3⟩ : ∃ m p, 0 < m ∧ 0 < p ∧ n = p + m ∧ n ≤ 5 * m ∧
        2 * n ≤ 3 * p := ⟨n / 3, n - n / 3, by omega, by omega, by omega, by omega, by omega⟩
    obtain ⟨C, hC, hCc⟩ := ih p (by omega)
    have : NeZero m := ⟨hm.ne'⟩
    obtain ⟨F, hF, hFc⟩ := step C hC m
    obtain ⟨F', hF', hc⟩ := transport
      (Fintype.equivFinOfCardEq (n := n) (by simp [ZMod.card, h1])) F hF
    refine ⟨F', hF', ?_⟩
    rw [hc]
    simp only [Fintype.card_fin] at hFc
    have hN : 2 ^ n = 2 ^ p * 2 ^ m := by rw [h1, pow_add]
    rw [hN]
    generalize 2 ^ p = P at *
    generalize 2 ^ m = M at *
    have key : (2 * m * p) * (n * F.card) ≤ (2 * m * p) * (20 * (P * M)) := by
      calc (2 * m * p) * (n * F.card) = n * p * (2 * m * F.card) := by ring
        _ ≤ n * p * (2 * (P * M) + C.card * (m * M)) := Nat.mul_le_mul_left _ hFc
        _ = n * (2 * p * (P * M)) + n * m * M * (p * C.card) := by ring
        _ ≤ n * (2 * p * (P * M)) + n * m * M * (20 * P) := by gcongr
        _ = (n * (2 * p) + (2 * n) * (10 * m)) * (P * M) := by ring
        _ ≤ ((5 * m) * (2 * p) + (3 * p) * (10 * m)) * (P * M) := by gcongr
        _ = (2 * m * p) * (20 * (P * M)) := by ring
    exact Nat.le_of_mul_le_mul_left key (by positivity)

lemma upper {n : ℕ} (F : Finset (Finset (Fin n))) :
    (n + 1) * (upShadow F \ F).card ≤ n * 2 ^ n := by
  have h1 : (upShadow F \ F).card + F.card ≤ 2 ^ n := by
    rw [card_sdiff_add_card]
    simpa using card_le_univ (upShadow F ∪ F)
  have h2 : (upShadow F \ F).card ≤ F.card * n := by
    refine (card_le_card sdiff_subset).trans ?_
    have : upShadow F ⊆ F.biUnion fun s => sᶜ.image fun a => insert a s := by
      intro B hB
      obtain ⟨s, hs, a, ha, rfl⟩ := mem_upShadow_iff.1 hB
      exact mem_biUnion.2 ⟨s, hs, mem_image.2 ⟨a, by simpa using ha, rfl⟩⟩
    refine (card_le_card this).trans (card_biUnion_le_card_mul _ _ _ fun s _ => ?_)
    refine card_image_le.trans ?_
    simpa using card_le_univ sᶜ
  nlinarith

end OMA.P_mo_284287_c2

open OMA.P_mo_284287_c2 OMA.S_mo_284287_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_284287_c2.main := by
  refine ⟨20, fun n hn => ⟨?_, ?_⟩⟩
  · obtain ⟨F, hF, hc⟩ := exists_cov n
    have hle : (Finset.upShadow F \ F).card ≤ maxNew n :=
      Finset.le_sup (f := fun F : Finset (Finset (Fin n)) => (Finset.upShadow F \ F).card)
        (Finset.mem_univ F)
    have hsub : Finset.univ \ F ⊆ Finset.upShadow F \ F := by
      intro B hB
      have hB' : B ∉ F := (Finset.mem_sdiff.1 hB).2
      refine Finset.mem_sdiff.2 ⟨?_, hB'⟩
      rcases hF B with h | ⟨x, hx, h⟩
      · exact absurd h hB'
      · exact Finset.mem_upShadow_iff.2 ⟨_, h, x, by simp, Finset.insert_erase hx⟩
    have h1 := Finset.card_le_card hsub
    have h2 : (Finset.univ \ F).card + F.card = 2 ^ n := by
      rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ F)]; simp
    have h3 : 2 ^ n ≤ maxNew n + F.card := by omega
    have h3' : (2 : ℝ) ^ n ≤ maxNew n + F.card := by exact_mod_cast h3
    have hc' : (n : ℝ) * F.card ≤ 20 * 2 ^ n := by exact_mod_cast hc
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h4 : (F.card : ℝ) ≤ 20 / n * 2 ^ n := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hn']; linarith
    linarith
  · obtain ⟨F, -, hF⟩ := Finset.exists_mem_eq_sup
      (Finset.univ : Finset (Finset (Finset (Fin n)))) Finset.univ_nonempty
      (fun F => (Finset.upShadow F \ F).card)
    have h := upper F
    have h' : (n + 1) * maxNew n ≤ n * 2 ^ n := by
      unfold maxNew; rw [hF]; exact h
    have h'' : ((n : ℝ) + 1) * maxNew n ≤ n * 2 ^ n := by exact_mod_cast h'
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have e : (1 - 1 / ((n : ℝ) + 1)) * 2 ^ n = n * 2 ^ n / (n + 1) := by field_simp; ring
    rw [e, le_div_iff₀ hpos]; linarith
