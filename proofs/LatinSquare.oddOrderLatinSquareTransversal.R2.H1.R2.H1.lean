import OMAReductions.R_LatinSquare_oddOrderLatinSquareTransversal_R2_H1_R2

/-!
Proof of `LatinSquare.oddOrderLatinSquareTransversal.R2.H1.R2.H1` via Ryser's permanent formula
(column inclusion-exclusion) applied to the indicator matrix of symbols outside `T`.
-/

open Finset
open scoped Classical

private lemma ryser {m : ℕ} (A : Fin m → Fin m → ℤ) :
    ∑ U ∈ (univ : Finset (Fin m)).powerset,
      (-1 : ℤ) ^ (m - U.card) * ∏ i : Fin m, ∑ j ∈ U, A i j =
    ∑ π : Equiv.Perm (Fin m), ∏ i : Fin m, A i (π i) := by
  have h1 (U : Finset (Fin m)) :
      ∏ i : Fin m, ∑ j ∈ U, A i j =
      ∑ f : Fin m → Fin m, if univ.image f ⊆ U then ∏ i : Fin m, A i (f i) else 0 := by
    have hU (i : Fin m) : ∑ j ∈ U, A i j = ∑ j : Fin m, if j ∈ U then A i j else 0 := by
      rw [← sum_filter, filter_mem_eq_inter, univ_inter]
    simp_rw [hU]
    rw [Fintype.prod_sum]
    refine sum_congr rfl fun f _ => ?_
    by_cases hf : univ.image f ⊆ U
    · rw [if_pos hf]
      refine prod_congr rfl fun i _ => ?_
      rw [if_pos (hf (mem_image.mpr ⟨i, mem_univ i, rfl⟩))]
    · rw [if_neg hf]
      obtain ⟨x, hx, hxU⟩ := Finset.not_subset.mp hf
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      exact prod_eq_zero (mem_univ i) (if_neg hxU)
  simp_rw [h1, mul_sum]
  rw [sum_comm]
  have hinner (f : Fin m → Fin m) :
      ∑ U ∈ (univ : Finset (Fin m)).powerset,
        (-1 : ℤ) ^ (m - U.card) *
          (if univ.image f ⊆ U then ∏ i : Fin m, A i (f i) else 0) =
      if Function.Bijective f then ∏ i : Fin m, A i (f i) else 0 := by
    set P := ∏ i : Fin m, A i (f i)
    have hpull :
        ∑ U ∈ (univ : Finset (Fin m)).powerset,
          (-1 : ℤ) ^ (m - U.card) * (if univ.image f ⊆ U then P else 0) =
        (∑ U ∈ (univ : Finset (Fin m)).powerset.filter (fun U => univ.image f ⊆ U),
          (-1 : ℤ) ^ (m - U.card)) * P := by
      rw [sum_mul, sum_filter]
      refine sum_congr rfl fun U _ => ?_
      split_ifs <;> simp
    rw [hpull]
    set I := univ.image f
    set W := Iᶜ
    have hbij :
        ∑ U ∈ (univ : Finset (Fin m)).powerset.filter (fun U => I ⊆ U),
          (-1 : ℤ) ^ (m - U.card) =
        ∑ S ∈ W.powerset, (-1 : ℤ) ^ (W.card - S.card) := by
      refine sum_nbij (fun U => U \ I) ?_ ?_ ?_ ?_
      · intro U hU
        rw [mem_powerset]
        intro x hx
        rw [mem_sdiff] at hx
        exact mem_compl.mpr hx.2
      · intro U₁ hU₁ U₂ hU₂ heq
        simp only [mem_coe, mem_filter, mem_powerset] at hU₁ hU₂
        dsimp only at heq
        have h1' : I ∪ (U₁ \ I) = U₁ := union_sdiff_of_subset hU₁.2
        have h2' : I ∪ (U₂ \ I) = U₂ := union_sdiff_of_subset hU₂.2
        rw [← h1', ← h2', heq]
      · intro S hS
        simp only [mem_coe, mem_powerset] at hS
        refine ⟨I ∪ S, ?_, ?_⟩
        · simp only [mem_coe, mem_filter, mem_powerset]
          exact ⟨subset_univ _, subset_union_left⟩
        · have hd : Disjoint I S := disjoint_compl_right.mono_right hS
          exact union_sdiff_cancel_left hd
      · intro U hU
        simp only [mem_filter, mem_powerset] at hU
        have hW : W.card = m - I.card := by
          simp [W, card_compl, Fintype.card_fin]
        have hUcard : U.card = I.card + (U \ I).card := by
          have := card_sdiff_add_card_eq_card hU.2
          omega
        congr 1
        omega
    rw [hbij]
    have hpow :
        ∑ S ∈ W.powerset, (-1 : ℤ) ^ (W.card - S.card) =
        if W = ∅ then 1 else 0 := by
      rw [sum_powerset_apply_card (f := fun k => (-1 : ℤ) ^ (W.card - k))]
      have hbin : ∑ k ∈ range (W.card + 1),
          W.card.choose k • (-1 : ℤ) ^ (W.card - k) = (1 + (-1 : ℤ)) ^ W.card := by
        rw [add_pow]
        refine sum_congr rfl fun k _ => ?_
        simp
        ring
      rw [hbin]
      by_cases hW : W = ∅
      · rw [if_pos hW, hW]
        simp
      · have hpos : W.card ≠ 0 := by simpa [card_eq_zero] using hW
        rw [if_neg hW]
        simp [zero_pow hpos]
    rw [hpow]
    have hWiff : W = ∅ ↔ Function.Bijective f := by
      rw [show W = Iᶜ from rfl, compl_eq_empty_iff]
      have hsurj : I = univ ↔ Function.Surjective f := by
        simp [I, eq_univ_iff_forall, Function.Surjective]
      rw [hsurj]
      exact ⟨fun hs => ⟨Finite.injective_iff_surjective.mpr hs, hs⟩, fun hb => hb.2⟩
    by_cases hf : Function.Bijective f
    · rw [if_pos (hWiff.mpr hf), if_pos hf, one_mul]
    · have hWne : W ≠ ∅ := mt hWiff.mp hf
      rw [if_neg hWne, if_neg hf, zero_mul]
  simp_rw [hinner]
  rw [← sum_filter]
  symm
  refine sum_nbij (fun π : Equiv.Perm (Fin m) => (π : Fin m → Fin m)) ?_ ?_ ?_ ?_
  · intro π _
    exact mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, π.bijective⟩)
  · intro π₁ _ π₂ _ h
    exact DFunLike.coe_injective h
  · intro f hf
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hf
    exact ⟨Equiv.ofBijective f hf, mem_coe.mpr (mem_univ _), rfl⟩
  · intro _ _
    rfl

theorem OMA.solution : OMA.R_LatinSquare_oddOrderLatinSquareTransversal_R2_H1_R2.H1 := by
  intro n L r c N T
  dsimp only [N]
  have hcard (U : Finset (Fin (n - 1))) (i : Fin (n - 1)) :
      ((U.filter fun j => L.mat (r i) (c j) ∉ T).card : ℤ) =
      ∑ j ∈ U, if L.mat (r i) (c j) ∉ T then (1 : ℤ) else 0 := by
    rw [card_filter, Nat.cast_sum]
    refine sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  simp_rw [hcard]
  rw [ryser (fun i j => if L.mat (r i) (c j) ∉ T then (1 : ℤ) else 0)]
  rw [mul_sum]
  refine sum_congr rfl fun π _ => ?_
  by_cases h : ∃ x ∈ T, ∃ i : Fin (n - 1), L.mat (r i) (c (π i)) = x
  · obtain ⟨x, hx, i, hi⟩ := h
    have hl : (∏ i' : Fin (n - 1), if L.mat (r i') (c (π i')) ∉ T then (1 : ℤ) else 0) = 0 :=
      prod_eq_zero (mem_univ i) (by simp [hi, hx])
    have hr : (∏ x' ∈ T, if ∃ i', L.mat (r i') (c (π i')) = x' then (0 : ℤ) else -1) = 0 :=
      prod_eq_zero hx (by simp [show ∃ i', L.mat (r i') (c (π i')) = x from ⟨i, hi⟩])
    rw [hl, hr, mul_zero]
  · push Not at h
    have hl : (∏ i' : Fin (n - 1), if L.mat (r i') (c (π i')) ∉ T then (1 : ℤ) else 0) = 1 :=
      prod_eq_one fun i' _ => by
        have hnot : L.mat (r i') (c (π i')) ∉ T := fun hm => h _ hm i' rfl
        simp [hnot]
    have hr : (∏ x' ∈ T, if ∃ i', L.mat (r i') (c (π i')) = x' then (0 : ℤ) else -1) =
        (-1 : ℤ) ^ T.card := by
      have : ∀ x' ∈ T, (if ∃ i', L.mat (r i') (c (π i')) = x' then (0 : ℤ) else -1) = -1 := by
        intro x' hx'
        simp [show ¬ ∃ i', L.mat (r i') (c (π i')) = x' from by rintro ⟨i', hi'⟩; exact h x' hx' i' hi']
      rw [prod_congr rfl this, prod_const]
    rw [hl, hr, mul_one]
