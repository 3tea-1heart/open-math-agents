import OMAReductions.R_shuffle_square_two_cuts_R2_H1_R1_H2_R1

-- Step shuffle-square-two-cuts.R2.H1.R1.H2.R1.H1
-- Credit: @bdolan02
-- Root problem: Grytczuk, Pawlik, Ruciński (arXiv:2503.22043 §6.3), formalized by @nlhoahiep.
-- Reduction R2.H1.R1.H2.R1: @djinyus (adapted from djinyus/two-cuts-eight-ones#1).

namespace ShuffleSquareDoubleZeros

open Finset OMA.S_shuffle_square_two_cuts

private def doubleZeros (w : List (Fin 2)) : List (Fin 2) :=
  w.flatMap fun a => if a = 0 then [0, 0] else [1]

private def ones (t : List (Fin 2)) : Finset ℕ :=
  (Finset.range t.length).filter fun i => t[i]? = some 1

private def zeros (t : List (Fin 2)) : Finset ℕ :=
  (Finset.range t.length).filter fun i => t[i]? = some 0

private def slotCount : List (Fin 2) → ℕ → ℕ
  | [], _ => 0
  | a :: w, k =>
      if a = 0 then (if k = 0 then 1 else 0) + slotCount w k
      else if k = 0 then 0 else slotCount w (k - 1)

private lemma slotCount_append_zero (w : List (Fin 2)) (k : ℕ) :
    slotCount (w ++ [0]) k = slotCount w k + if w.count 1 = k then 1 else 0 := by
  induction w generalizing k with
  | nil => cases k <;> simp [slotCount]
  | cons a u ih =>
    rcases (show a = 0 ∨ a = 1 by fin_cases a <;> decide) with rfl | rfl
    · simp only [List.cons_append, slotCount, ↓reduceIte,
        List.count_cons_of_ne (show (0 : Fin 2) ≠ 1 by decide)]
      rw [ih k, add_assoc]
    · simp only [List.cons_append, slotCount, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
        List.count_cons_self]
      cases k with
      | zero => simp
      | succ m =>
        simpa [Nat.succ_eq_add_one] using ih m

private lemma slotCount_append_zero_zero (w : List (Fin 2)) (k : ℕ) :
    slotCount (w ++ [0, 0]) k = slotCount w k + if w.count 1 = k then 2 else 0 := by
  have h : w ++ [0, 0] = (w ++ [0]) ++ [0] := by simp
  rw [h, slotCount_append_zero, slotCount_append_zero, List.count_append,
    List.count_cons_of_ne (show (0 : Fin 2) ≠ 1 by decide), List.count_nil, add_zero]
  split_ifs <;> omega

private lemma slotCount_append_one (w : List (Fin 2)) (k : ℕ) :
    slotCount (w ++ [1]) k = slotCount w k := by
  induction w generalizing k with
  | nil =>
    cases k <;> simp [slotCount]
  | cons a u ih =>
    rcases (show a = 0 ∨ a = 1 by fin_cases a <;> decide) with rfl | rfl
    · simp [slotCount, ih k]
    · cases k with
      | zero => simp [slotCount]
      | succ m => simp [slotCount, ih m]

private lemma eq_of_count_one_and_slotCount :
    ∀ (w₁ w₂ : List (Fin 2)),
      w₁.count 1 = w₂.count 1 →
      (∀ k, slotCount w₁ k = slotCount w₂ k) →
      w₁ = w₂
  | [], [], _, _ => rfl
  | [], b :: u₂, h1, h0 => by
    rcases (show b = 0 ∨ b = 1 by fin_cases b <;> decide) with rfl | rfl
    · have h := h0 0; simp [slotCount] at h; omega
    · simp only [List.count_nil, List.count_cons_self] at h1; omega
  | a :: u₁, [], h1, h0 => by
    rcases (show a = 0 ∨ a = 1 by fin_cases a <;> decide) with rfl | rfl
    · have h := h0 0; simp [slotCount] at h
    · simp only [List.count_nil, List.count_cons_self] at h1; omega
  | a :: u₁, b :: u₂, h1, h0 => by
    rcases (show a = 0 ∨ a = 1 by fin_cases a <;> decide) with rfl | rfl <;>
      rcases (show b = 0 ∨ b = 1 by fin_cases b <;> decide) with rfl | rfl
    · congr 1
      apply eq_of_count_one_and_slotCount u₁ u₂
      · simpa only [List.count_cons_of_ne (show (0 : Fin 2) ≠ 1 by decide)] using h1
      · intro k
        have h := h0 k
        simp only [slotCount, ↓reduceIte] at h
        omega
    · have h := h0 0
      simp [slotCount] at h
    · have h := h0 0
      simp [slotCount] at h
      omega
    · congr 1
      apply eq_of_count_one_and_slotCount u₁ u₂
      · simp only [List.count_cons_self] at h1
        omega
      · intro k
        have h := h0 (k + 1)
        simpa [slotCount] using h

private lemma pick_congr_lt {α : Type*} (w : List α) {S₁ S₂ : Finset ℕ}
    (h : ∀ i < w.length, i ∈ S₁ ↔ i ∈ S₂) :
    pick w S₁ = pick w S₂ := by
  unfold pick
  congr 1
  apply List.filter_congr
  intro i hi
  simp [h i (List.mem_range.mp hi)]

private lemma pick_append_singleton {α : Type*} (w : List α) (c : α) (S : Finset ℕ) :
    pick (w ++ [c]) S = pick w S ++ if w.length ∈ S then [c] else [] := by
  unfold pick
  rw [List.length_append, List.length_singleton, List.range_succ,
    List.filter_append, List.filterMap_append]
  congr 1
  · apply List.filterMap_congr
    intro i hi
    exact List.getElem?_append_left (List.mem_range.mp (List.mem_filter.mp hi).1)
  · by_cases h : w.length ∈ S <;> simp [h]

private lemma pick_sdiff_append_singleton {α : Type*} (w : List α) (c : α) (S : Finset ℕ) :
    pick (w ++ [c]) ((Finset.range (w ++ [c]).length) \ S) =
      pick w ((Finset.range w.length) \ S) ++ if w.length ∈ S then [] else [c] := by
  rw [pick_append_singleton]
  congr 1
  · apply pick_congr_lt
    intro i hi
    simp [Finset.mem_sdiff, Finset.mem_range, hi, Nat.lt_succ_of_lt hi]
  · by_cases h : w.length ∈ S <;> simp [h, Finset.mem_sdiff, Finset.mem_range]

private lemma ones_append_zero (t : List (Fin 2)) : ones (t ++ [0]) = ones t := by
  ext i
  simp only [ones, Finset.mem_filter, Finset.mem_range, List.length_append, List.length_singleton]
  by_cases hi : i < t.length
  · simp [hi, Nat.lt_succ_of_lt hi]
  · by_cases heq : i = t.length
    · subst heq; simp
    · have : ¬ i < t.length + 1 := by omega
      simp [hi, this]

private lemma zeros_append_zero (t : List (Fin 2)) :
    zeros (t ++ [0]) = insert t.length (zeros t) := by
  ext i
  simp only [zeros, Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
    List.length_append, List.length_singleton]
  by_cases hi : i < t.length
  · have hne : i ≠ t.length := Nat.ne_of_lt hi
    simp [hi, hne, Nat.lt_succ_of_lt hi]
  · by_cases heq : i = t.length
    · subst heq; simp
    · have : ¬ i < t.length + 1 := by omega
      simp [hi, heq, this]

private lemma ones_append_one (t : List (Fin 2)) :
    ones (t ++ [1]) = insert t.length (ones t) := by
  ext i
  simp only [ones, Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
    List.length_append, List.length_singleton]
  by_cases hi : i < t.length
  · have hne : i ≠ t.length := Nat.ne_of_lt hi
    simp [hi, hne, Nat.lt_succ_of_lt hi]
  · by_cases heq : i = t.length
    · subst heq; simp
    · have : ¬ i < t.length + 1 := by omega
      simp [hi, heq, this]

private lemma zeros_append_one (t : List (Fin 2)) : zeros (t ++ [1]) = zeros t := by
  ext i
  simp only [zeros, Finset.mem_filter, Finset.mem_range, List.length_append, List.length_singleton]
  by_cases hi : i < t.length
  · simp [hi, Nat.lt_succ_of_lt hi]
  · by_cases heq : i = t.length
    · subst heq; simp
    · have : ¬ i < t.length + 1 := by omega
      simp [hi, this]

private lemma not_mem_zeros_length (t : List (Fin 2)) : t.length ∉ zeros t := by
  simp [zeros]

private lemma not_mem_ones_length (t : List (Fin 2)) : t.length ∉ ones t := by
  simp [ones]

private lemma filter_lt_eq_self_of_subset_ones {t : List (Fin 2)} {A : Finset ℕ}
    (hA : A ⊆ ones t) : A.filter (· < t.length) = A := by
  apply Finset.filter_true_of_mem
  intro j hj
  exact Finset.mem_range.mp (Finset.mem_filter.mp (hA hj)).1

private lemma filter_lt_insert_length {A : Finset ℕ} {i n : ℕ} (hi : i < n) :
    (insert n A).filter (· < i) = A.filter (· < i) := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨rfl | hj, hlt⟩
    · omega
    · exact ⟨hj, hlt⟩
  · rintro ⟨hj, hlt⟩
    exact ⟨Or.inr hj, hlt⟩

private lemma split_of_finset (t : List (Fin 2)) (S : Finset ℕ) :
    ∃ (A : Finset ℕ) (x : ℕ → ℕ),
      A ⊆ ones t ∧
      (∀ i ∈ zeros t, x i ≤ 2) ∧
      (pick (doubleZeros t) S).count 1 = A.card ∧
      (pick (doubleZeros t) ((Finset.range (doubleZeros t).length) \ S)).count 1 =
        (ones t \ A).card ∧
      (∀ k, slotCount (pick (doubleZeros t) S) k =
        ∑ i ∈ (zeros t).filter (fun i => (A.filter (· < i)).card = k), x i) ∧
      (∀ k, slotCount (pick (doubleZeros t) ((Finset.range (doubleZeros t).length) \ S)) k =
        ∑ i ∈ (zeros t).filter (fun i => ((ones t \ A).filter (· < i)).card = k), (2 - x i)) := by
  induction t using List.reverseRecOn with
  | nil =>
    refine ⟨∅, fun _ => 0, Finset.empty_subset _, by simp [zeros], ?_, ?_, ?_, ?_⟩ <;>
      simp [doubleZeros, pick, ones, zeros, slotCount]
  | append_singleton t a ih =>
    obtain ⟨A, x, hAO, hx, h1L, h1R, h0L, h0R⟩ := ih
    rcases (show a = 0 ∨ a = 1 by fin_cases a <;> decide) with rfl | rfl
    · -- a = 0: `doubleZeros (t ++ [0]) = (doubleZeros t ++ [0]) ++ [0]`
      have hE : doubleZeros (t ++ [0]) = (doubleZeros t ++ [0]) ++ [0] := by
        simp [doubleZeros]
      let c0 : ℕ := if (doubleZeros t).length ∈ S then 1 else 0
      let c1 : ℕ := if (doubleZeros t).length + 1 ∈ S then 1 else 0
      let x' : ℕ → ℕ := fun i => if i = t.length then c0 + c1 else x i
      refine ⟨A, x', by rw [ones_append_zero]; exact hAO, ?_, ?_, ?_, ?_, ?_⟩
      · intro i hi
        rw [zeros_append_zero, Finset.mem_insert] at hi
        rcases hi with rfl | hi
        · dsimp [x', c0, c1]; split_ifs <;> omega
        · have hne : i ≠ t.length := fun h => not_mem_zeros_length t (h ▸ hi)
          simpa [x', hne] using hx i hi
      · rw [hE, pick_append_singleton, pick_append_singleton, List.length_append,
          List.length_singleton]
        by_cases h0 : (doubleZeros t).length ∈ S <;>
          by_cases h1 : (doubleZeros t).length + 1 ∈ S <;>
          simp [h0, h1, h1L, List.count_cons_of_ne (show (0 : Fin 2) ≠ 1 by decide)]
      · rw [ones_append_zero, hE, pick_sdiff_append_singleton, pick_sdiff_append_singleton,
          List.length_append, List.length_singleton]
        by_cases h0 : (doubleZeros t).length ∈ S <;>
          by_cases h1 : (doubleZeros t).length + 1 ∈ S <;>
          simp [h0, h1, h1R, List.count_cons_of_ne (show (0 : Fin 2) ≠ 1 by decide)]
      · intro k
        rw [hE, pick_append_singleton, pick_append_singleton, List.length_append,
          List.length_singleton, zeros_append_zero, Finset.filter_insert]
        have hsum_eq :
            ∑ i ∈ (zeros t).filter (fun i => (A.filter (· < i)).card = k), x' i =
            ∑ i ∈ (zeros t).filter (fun i => (A.filter (· < i)).card = k), x i := by
          apply Finset.sum_congr rfl
          intro i hi
          have hne : i ≠ t.length := fun h =>
            not_mem_zeros_length t (h ▸ (Finset.mem_filter.mp hi).1)
          simp [x', hne]
        have hnotmem : t.length ∉ (zeros t).filter (fun i => (A.filter (· < i)).card = k) :=
          fun h => not_mem_zeros_length t (Finset.mem_filter.mp h).1
        rw [filter_lt_eq_self_of_subset_ones hAO]
        by_cases hk : A.card = k
        · rw [if_pos hk, Finset.sum_insert hnotmem, hsum_eq]
          by_cases h0 : (doubleZeros t).length ∈ S <;>
            by_cases h1 : (doubleZeros t).length + 1 ∈ S <;>
            simp [h0, h1, hk, slotCount_append_zero, slotCount_append_zero_zero,
              h1L, h0L, x', c0, c1] <;> omega
        · rw [if_neg hk, hsum_eq]
          by_cases h0 : (doubleZeros t).length ∈ S <;>
            by_cases h1 : (doubleZeros t).length + 1 ∈ S <;>
            simp [h0, h1, hk, slotCount_append_zero, slotCount_append_zero_zero,
              h1L, h0L]
      · intro k
        rw [ones_append_zero, hE, pick_sdiff_append_singleton, pick_sdiff_append_singleton,
          List.length_append, List.length_singleton, zeros_append_zero, Finset.filter_insert]
        have hsum_eq :
            ∑ i ∈ (zeros t).filter (fun i => ((ones t \ A).filter (· < i)).card = k), (2 - x' i) =
            ∑ i ∈ (zeros t).filter (fun i => ((ones t \ A).filter (· < i)).card = k), (2 - x i) := by
          apply Finset.sum_congr rfl
          intro i hi
          have hne : i ≠ t.length := fun h =>
            not_mem_zeros_length t (h ▸ (Finset.mem_filter.mp hi).1)
          simp [x', hne]
        have hnotmem : t.length ∉ (zeros t).filter (fun i => ((ones t \ A).filter (· < i)).card = k) :=
          fun h => not_mem_zeros_length t (Finset.mem_filter.mp h).1
        rw [filter_lt_eq_self_of_subset_ones Finset.sdiff_subset]
        by_cases hk : (ones t \ A).card = k
        · rw [if_pos hk, Finset.sum_insert hnotmem, hsum_eq]
          by_cases h0 : (doubleZeros t).length ∈ S <;>
            by_cases h1 : (doubleZeros t).length + 1 ∈ S <;>
            simp [h0, h1, hk, slotCount_append_zero, slotCount_append_zero_zero,
              h1R, h0R, x', c0, c1] <;> omega
        · rw [if_neg hk, hsum_eq]
          by_cases h0 : (doubleZeros t).length ∈ S <;>
            by_cases h1 : (doubleZeros t).length + 1 ∈ S <;>
            simp [h0, h1, hk, slotCount_append_zero, slotCount_append_zero_zero,
              h1R, h0R]
    · -- a = 1: `doubleZeros (t ++ [1]) = doubleZeros t ++ [1]`
      have hE : doubleZeros (t ++ [1]) = doubleZeros t ++ [1] := by
        simp [doubleZeros]
      have hnotA : t.length ∉ A := fun h => not_mem_ones_length t (hAO h)
      have hnotOA : t.length ∉ ones t \ A := fun h => not_mem_ones_length t (Finset.mem_sdiff.mp h).1
      by_cases hmem : (doubleZeros t).length ∈ S
      · refine ⟨insert t.length A, x, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [ones_append_one]
          exact Finset.insert_subset_insert t.length hAO
        · rw [zeros_append_one]; exact hx
        · rw [hE, pick_append_singleton, if_pos hmem, List.count_append, h1L,
            Finset.card_insert_of_notMem hnotA]
          simp
        · have hsdiff : ones (t ++ [1]) \ insert t.length A = ones t \ A := by
            rw [ones_append_one]
            ext i
            simp only [Finset.mem_sdiff, Finset.mem_insert]
            by_cases hi : i = t.length
            · subst hi; simp [not_mem_ones_length t]
            · simp [hi]
          rw [hE, pick_sdiff_append_singleton, if_pos hmem, List.append_nil, hsdiff, h1R]
        · intro k
          rw [hE, pick_append_singleton, if_pos hmem, slotCount_append_one, h0L k, zeros_append_one]
          congr 1
          apply Finset.filter_congr
          intro i hi
          have hlt : i < t.length := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
          rw [filter_lt_insert_length hlt]
        · intro k
          have hsdiff : ones (t ++ [1]) \ insert t.length A = ones t \ A := by
            rw [ones_append_one]
            ext i
            simp only [Finset.mem_sdiff, Finset.mem_insert]
            by_cases hi : i = t.length
            · subst hi; simp [not_mem_ones_length t]
            · simp [hi]
          rw [hE, pick_sdiff_append_singleton, if_pos hmem, List.append_nil, hsdiff,
            zeros_append_one, h0R k]
      · refine ⟨A, x, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [ones_append_one]
          exact hAO.trans (Finset.subset_insert _ _)
        · rw [zeros_append_one]; exact hx
        · rw [hE, pick_append_singleton, if_neg hmem, List.append_nil, h1L]
        · have hsdiff : ones (t ++ [1]) \ A = insert t.length (ones t \ A) := by
            rw [ones_append_one]
            ext i
            simp only [Finset.mem_sdiff, Finset.mem_insert]
            by_cases hi : i = t.length
            · subst hi; simp [hnotA]
            · simp [hi]
          rw [hE, pick_sdiff_append_singleton, if_neg hmem, List.count_append, hsdiff,
            Finset.card_insert_of_notMem hnotOA, h1R]
          simp
        · intro k
          rw [hE, pick_append_singleton, if_neg hmem, List.append_nil, zeros_append_one, h0L k]
        · intro k
          have hsdiff : ones (t ++ [1]) \ A = insert t.length (ones t \ A) := by
            rw [ones_append_one]
            ext i
            simp only [Finset.mem_sdiff, Finset.mem_insert]
            by_cases hi : i = t.length
            · subst hi; simp [hnotA]
            · simp [hi]
          rw [hE, pick_sdiff_append_singleton, if_neg hmem, slotCount_append_one, h0R k,
            zeros_append_one, hsdiff]
          congr 1
          apply Finset.filter_congr
          intro i hi
          have hlt : i < t.length := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
          rw [filter_lt_insert_length hlt]

private lemma exists_finset_of_split (t : List (Fin 2)) :
    ∀ (A : Finset ℕ), A ⊆ ones t →
    ∀ (x : ℕ → ℕ), (∀ i ∈ zeros t, x i ≤ 2) →
    ∃ S : Finset ℕ,
      S ⊆ Finset.range (doubleZeros t).length ∧
      (pick (doubleZeros t) S).count 1 = A.card ∧
      (pick (doubleZeros t) ((Finset.range (doubleZeros t).length) \ S)).count 1 =
        (ones t \ A).card ∧
      (∀ k, slotCount (pick (doubleZeros t) S) k =
        ∑ i ∈ (zeros t).filter (fun i => (A.filter (· < i)).card = k), x i) ∧
      (∀ k, slotCount (pick (doubleZeros t) ((Finset.range (doubleZeros t).length) \ S)) k =
        ∑ i ∈ (zeros t).filter (fun i => ((ones t \ A).filter (· < i)).card = k), (2 - x i)) := by
  induction t using List.reverseRecOn with
  | nil =>
    intro A hAO x _
    have hA : A = ∅ := Finset.subset_empty.mp (by simpa [ones] using hAO)
    subst hA
    refine ⟨∅, Finset.empty_subset _, ?_, ?_, ?_, ?_⟩ <;>
      simp [doubleZeros, pick, ones, zeros, slotCount]
  | append_singleton t a ih =>
    intro A hAO x hx
    rcases (show a = 0 ∨ a = 1 by fin_cases a <;> decide) with rfl | rfl
    · -- a = 0
      have hE : doubleZeros (t ++ [0]) = (doubleZeros t ++ [0]) ++ [0] := by
        simp [doubleZeros]
      have hAO' : A ⊆ ones t := by rwa [ones_append_zero] at hAO
      have hx' : ∀ i ∈ zeros t, x i ≤ 2 := fun i hi =>
        hx i (by rw [zeros_append_zero]; exact Finset.mem_insert_of_mem hi)
      have hxt : x t.length ≤ 2 :=
        hx t.length (by rw [zeros_append_zero]; exact Finset.mem_insert_self _ _)
      obtain ⟨S₀, hS₀, h1L, h1R, h0L, h0R⟩ := ih A hAO' x hx'
      let n := (doubleZeros t).length
      have hn0 : n ∉ S₀ := fun h => Nat.lt_irrefl n (Finset.mem_range.mp (hS₀ h))
      have hn1 : n + 1 ∉ S₀ := fun h => by
        have := Finset.mem_range.mp (hS₀ h); omega
      let S : Finset ℕ :=
        if x t.length = 0 then S₀
        else if x t.length = 1 then insert n S₀
        else insert (n + 1) (insert n S₀)
      have hS_lt : ∀ i < n, i ∈ S ↔ i ∈ S₀ := by
        intro i hi
        dsimp [S]
        split_ifs <;> simp [Nat.ne_of_lt hi, show i ≠ n + 1 by omega]
      have hS_sub : S ⊆ Finset.range (doubleZeros (t ++ [0])).length := by
        intro i hi
        simp only [hE, List.length_append, List.length_singleton, Finset.mem_range]
        dsimp [S] at hi
        split_ifs at hi
        · have := Finset.mem_range.mp (hS₀ hi); omega
        · rcases Finset.mem_insert.mp hi with rfl | h
          · omega
          · have := Finset.mem_range.mp (hS₀ h); omega
        · rcases Finset.mem_insert.mp hi with rfl | h
          · omega
          · rcases Finset.mem_insert.mp h with rfl | h'
            · omega
            · have := Finset.mem_range.mp (hS₀ h'); omega
      have hpickL : pick (doubleZeros t) S = pick (doubleZeros t) S₀ :=
        pick_congr_lt (doubleZeros t) hS_lt
      have hpickR :
          pick (doubleZeros t) ((Finset.range (doubleZeros t).length) \ S) =
          pick (doubleZeros t) ((Finset.range (doubleZeros t).length) \ S₀) :=
        pick_congr_lt (doubleZeros t) fun i hi => by
          simp [Finset.mem_sdiff, Finset.mem_range, hi, hS_lt i hi]
      have hnotmemL (k : ℕ) :
          t.length ∉ (zeros t).filter (fun i => (A.filter (· < i)).card = k) :=
        fun h => not_mem_zeros_length t (Finset.mem_filter.mp h).1
      have hnotmemR (k : ℕ) :
          t.length ∉ (zeros t).filter (fun i => ((ones t \ A).filter (· < i)).card = k) :=
        fun h => not_mem_zeros_length t (Finset.mem_filter.mp h).1
      have hx_cases : x t.length = 0 ∨ x t.length = 1 ∨ x t.length = 2 := by omega
      refine ⟨S, hS_sub, ?_, ?_, ?_, ?_⟩
      · rw [hE, pick_append_singleton, pick_append_singleton, List.length_append,
          List.length_singleton, hpickL]
        rcases hx_cases with h | h | h <;>
          simp [S, h, n, hn0, hn1, h1L, List.count_cons_of_ne (show (0 : Fin 2) ≠ 1 by decide)]
      · rw [ones_append_zero, hE, pick_sdiff_append_singleton, pick_sdiff_append_singleton,
          List.length_append, List.length_singleton, hpickR]
        rcases hx_cases with h | h | h <;>
          simp [S, h, n, hn0, hn1, h1R, List.count_cons_of_ne (show (0 : Fin 2) ≠ 1 by decide)]
      · intro k
        rw [hE, pick_append_singleton, pick_append_singleton, List.length_append,
          List.length_singleton, hpickL, zeros_append_zero, Finset.filter_insert,
          filter_lt_eq_self_of_subset_ones hAO']
        rcases hx_cases with h | h | h <;> by_cases hk : A.card = k <;>
          simp [S, h, n, hn0, hn1, hk, slotCount_append_zero, slotCount_append_zero_zero,
            h1L, h0L, Finset.sum_insert (hnotmemL k)] <;> omega
      · intro k
        rw [ones_append_zero, hE, pick_sdiff_append_singleton, pick_sdiff_append_singleton,
          List.length_append, List.length_singleton, hpickR, zeros_append_zero,
          Finset.filter_insert,
          filter_lt_eq_self_of_subset_ones Finset.sdiff_subset]
        rcases hx_cases with h | h | h <;> by_cases hk : (ones t \ A).card = k <;>
          simp [S, h, n, hn0, hn1, hk, slotCount_append_zero, slotCount_append_zero_zero,
            h1R, h0R, Finset.sum_insert (hnotmemR k)] <;> omega
    · -- a = 1
      have hE : doubleZeros (t ++ [1]) = doubleZeros t ++ [1] := by
        simp [doubleZeros]
      let A₀ : Finset ℕ := A.erase t.length
      have hA₀ : A₀ ⊆ ones t := by
        intro i hi
        have hne : i ≠ t.length := (Finset.mem_erase.mp hi).1
        have hmem := hAO (Finset.mem_erase.mp hi).2
        rw [ones_append_one, Finset.mem_insert] at hmem
        exact hmem.resolve_left hne
      have hx' : ∀ i ∈ zeros t, x i ≤ 2 := by
        rw [← zeros_append_one t]; exact hx
      obtain ⟨S₀, hS₀, h1L, h1R, h0L, h0R⟩ := ih A₀ hA₀ x hx'
      let n := (doubleZeros t).length
      have hn0 : n ∉ S₀ := fun h => Nat.lt_irrefl n (Finset.mem_range.mp (hS₀ h))
      have hnotA₀ : t.length ∉ A₀ := Finset.notMem_erase _ _
      have hnotOA₀ : t.length ∉ ones t \ A₀ :=
        fun h => not_mem_ones_length t (Finset.mem_sdiff.mp h).1
      by_cases hmem : t.length ∈ A
      · have hA_eq : A = insert t.length A₀ := (Finset.insert_erase hmem).symm
        have hsdiff : ones (t ++ [1]) \ A = ones t \ A₀ := by
          rw [ones_append_one, hA_eq]
          ext i
          simp only [Finset.mem_sdiff, Finset.mem_insert]
          by_cases hi : i = t.length
          · subst hi; simp [not_mem_ones_length t]
          · simp [hi]
        let S := insert n S₀
        have hS_lt : ∀ i < n, i ∈ S ↔ i ∈ S₀ := fun i hi => by
          simp [S, Nat.ne_of_lt hi]
        have hpickR :
            pick (doubleZeros t) ((Finset.range (doubleZeros t).length) \ S) =
            pick (doubleZeros t) ((Finset.range (doubleZeros t).length) \ S₀) :=
          pick_congr_lt (doubleZeros t) fun i hi => by
            simp [Finset.mem_sdiff, Finset.mem_range, hi, hS_lt i hi]
        have hS_sub : S ⊆ Finset.range (doubleZeros (t ++ [1])).length := by
          intro i hi
          rw [hE, List.length_append, List.length_singleton, Finset.mem_range]
          rcases Finset.mem_insert.mp hi with rfl | h
          · omega
          · have := Finset.mem_range.mp (hS₀ h); omega
        refine ⟨S, hS_sub, ?_, ?_, ?_, ?_⟩
        · rw [hE, pick_append_singleton, pick_congr_lt _ hS_lt,
            if_pos (Finset.mem_insert_self n S₀), List.count_append, h1L, hA_eq,
            Finset.card_insert_of_notMem hnotA₀]
          simp
        · rw [hE, pick_sdiff_append_singleton, hpickR,
            if_pos (Finset.mem_insert_self n S₀), List.append_nil, hsdiff, h1R]
        · intro k
          rw [hE, pick_append_singleton, pick_congr_lt _ hS_lt,
            if_pos (Finset.mem_insert_self n S₀), slotCount_append_one, h0L k,
            zeros_append_one, hA_eq]
          congr 1
          apply Finset.filter_congr
          intro i hi
          have hlt : i < t.length := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
          rw [filter_lt_insert_length hlt]
        · intro k
          rw [hE, pick_sdiff_append_singleton, hpickR,
            if_pos (Finset.mem_insert_self n S₀), List.append_nil, hsdiff,
            zeros_append_one, h0R k]
      · have hA_eq : A = A₀ := (Finset.erase_eq_of_notMem hmem).symm
        have hsdiff : ones (t ++ [1]) \ A = insert t.length (ones t \ A₀) := by
          rw [ones_append_one, hA_eq]
          ext i
          simp only [Finset.mem_sdiff, Finset.mem_insert]
          by_cases hi : i = t.length
          · subst hi; simp [hnotA₀]
          · simp [hi]
        have hS_sub : S₀ ⊆ Finset.range (doubleZeros (t ++ [1])).length := by
          intro i hi
          rw [hE, List.length_append, List.length_singleton, Finset.mem_range]
          have := Finset.mem_range.mp (hS₀ hi); omega
        refine ⟨S₀, hS_sub, ?_, ?_, ?_, ?_⟩
        · rw [hE, pick_append_singleton, if_neg hn0, List.append_nil, h1L, hA_eq]
        · rw [hE, pick_sdiff_append_singleton, if_neg hn0, List.count_append, hsdiff,
            Finset.card_insert_of_notMem hnotOA₀, h1R]
          simp
        · intro k
          rw [hE, pick_append_singleton, if_neg hn0, List.append_nil, zeros_append_one,
            hA_eq, h0L k]
        · intro k
          rw [hE, pick_sdiff_append_singleton, if_neg hn0, slotCount_append_one, h0R k,
            zeros_append_one, hsdiff]
          congr 1
          apply Finset.filter_congr
          intro i hi
          have hlt : i < t.length := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
          rw [filter_lt_insert_length hlt]

private lemma price_of_zero_split (Z : Finset ℕ) (R B : ℕ → ℕ) (M : ℕ)
    (hRM : ∀ i ∈ Z, R i < M) (hBM : ∀ i ∈ Z, B i < M)
    (x : ℕ → ℕ) (hx : ∀ i ∈ Z, x i ≤ 2)
    (hbal : ∀ k, ∑ i ∈ Z.filter (fun i => R i = k), x i =
                 ∑ i ∈ Z.filter (fun i => B i = k), (2 - x i))
    (p : ℕ → ℤ) :
    0 ≤ ∑ i ∈ Z, max (p (R i)) (-p (B i)) := by
  have hsum :
      ∑ i ∈ Z, (x i : ℤ) * p (R i) =
        ∑ i ∈ Z, ((2 - x i : ℕ) : ℤ) * p (B i) := by
    have h1 : ∑ i ∈ Z, (x i : ℤ) * p (R i) =
        ∑ k ∈ Finset.range M, ∑ i ∈ Z.filter (fun i => R i = k), (x i : ℤ) * p (R i) := by
      symm
      exact Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_range.mpr (hRM i hi)) _
    have h2 : ∑ i ∈ Z, ((2 - x i : ℕ) : ℤ) * p (B i) =
        ∑ k ∈ Finset.range M, ∑ i ∈ Z.filter (fun i => B i = k), ((2 - x i : ℕ) : ℤ) * p (B i) := by
      symm
      exact Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_range.mpr (hBM i hi)) _
    rw [h1, h2]
    apply Finset.sum_congr rfl
    intro k _
    have hL : ∑ i ∈ Z.filter (fun i => R i = k), (x i : ℤ) * p (R i) =
        (∑ i ∈ Z.filter (fun i => R i = k), (x i : ℤ)) * p k := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      rw [(Finset.mem_filter.mp hi).2]
    have hR : ∑ i ∈ Z.filter (fun i => B i = k), ((2 - x i : ℕ) : ℤ) * p (B i) =
        (∑ i ∈ Z.filter (fun i => B i = k), ((2 - x i : ℕ) : ℤ)) * p k := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      rw [(Finset.mem_filter.mp hi).2]
    rw [hL, hR, ← Nat.cast_sum, ← Nat.cast_sum, hbal k]
  have hle :
      ∑ i ∈ Z, ((x i : ℤ) * p (R i) - ((2 - x i : ℕ) : ℤ) * p (B i)) ≤
        ∑ i ∈ Z, (2 : ℤ) * max (p (R i)) (-p (B i)) := by
    apply Finset.sum_le_sum
    intro i hi
    have hxi : x i ≤ 2 := hx i hi
    have hcast : ((2 - x i : ℕ) : ℤ) = 2 - (x i : ℤ) := by omega
    rw [hcast]
    have h1 : p (R i) ≤ max (p (R i)) (-p (B i)) := le_max_left _ _
    have h2 : -p (B i) ≤ max (p (R i)) (-p (B i)) := le_max_right _ _
    nlinarith
  have hzero :
      ∑ i ∈ Z, ((x i : ℤ) * p (R i) - ((2 - x i : ℕ) : ℤ) * p (B i)) = 0 := by
    rw [Finset.sum_sub_distrib, hsum, sub_self]
  rw [hzero, ← Finset.mul_sum] at hle
  linarith

private lemma card_sum_finset {β γ : Type*} [Fintype β] [Fintype γ]
    [DecidableEq β] [DecidableEq γ] (S : Finset (β ⊕ γ)) :
    S.card = (Finset.univ.filter fun b : β => Sum.inl b ∈ S).card +
             (Finset.univ.filter fun c : γ => Sum.inr c ∈ S).card := by
  let SL : Finset (β ⊕ γ) := (Finset.univ.filter fun b : β => Sum.inl b ∈ S).image (Sum.inl : β → β ⊕ γ)
  let SR : Finset (β ⊕ γ) := (Finset.univ.filter fun c : γ => Sum.inr c ∈ S).image (Sum.inr : γ → β ⊕ γ)
  have hS : S = SL ∪ SR := by
    ext x
    rcases x with b | c <;> simp [SL, SR]
  have hdisj : Disjoint SL SR := by
    rw [Finset.disjoint_left]
    intro x hxL hxR
    rcases Finset.mem_image.mp hxL with ⟨b, _, rfl⟩
    rcases Finset.mem_image.mp hxR with ⟨c, _, hc⟩
    exact Sum.inl_ne_inr hc.symm
  calc S.card = (SL ∪ SR).card := congrArg Finset.card hS
    _ = SL.card + SR.card := Finset.card_union_of_disjoint hdisj
    _ = (Finset.univ.filter fun b : β => Sum.inl b ∈ S).card +
        (Finset.univ.filter fun c : γ => Sum.inr c ∈ S).card := by
      rw [Finset.card_image_of_injective _ Sum.inl_injective,
        Finset.card_image_of_injective _ Sum.inr_injective]

private lemma exists_zero_split_of_price (Z : Finset ℕ) (R B : ℕ → ℕ)
    (hprice : ∀ p : ℕ → ℤ, (∀ k, -1 ≤ p k ∧ p k ≤ 1) →
      0 ≤ ∑ i ∈ Z, max (p (R i)) (-p (B i))) :
    ∃ x : ℕ → ℕ, (∀ i ∈ Z, x i ≤ 2) ∧
      ∀ k, ∑ i ∈ Z.filter (fun i => R i = k), x i =
           ∑ i ∈ Z.filter (fun i => B i = k), (2 - x i) := by
  classical
  let V := ↥Z
  let α := V ⊕ (V × Bool)
  let u : V × Bool → ℕ := fun e => if e.2 then B e.1.1 else R e.1.1
  let v : V × Bool → ℕ := fun e => if e.2 then R e.1.1 else B e.1.1
  let N : α → Finset α := fun a => match a with
    | Sum.inl j => (Finset.univ.filter fun e : V × Bool => u e = B j.1).image Sum.inr
    | Sum.inr e => insert (Sum.inr e)
        ((Finset.univ.filter fun j : V => B j.1 = v e).image Sum.inl)
  -- Step 1: Verify Hall's condition for every subset `T : Finset α`.
  have hHall : ∀ T : Finset α, T.card ≤ (T.biUnion N).card := by
    intro T
    let TL : Finset V := Finset.univ.filter fun j => Sum.inl j ∈ T
    let TE : Finset (V × Bool) := Finset.univ.filter fun e => Sum.inr e ∈ T
    let NR : Finset V := Finset.univ.filter fun j => Sum.inl j ∈ T.biUnion N
    let NE : Finset (V × Bool) := Finset.univ.filter fun e => Sum.inr e ∈ T.biUnion N
    let X : Finset ℕ := TL.image fun j => B j.1
    let Y : Finset ℕ := TE.image v
    have hT : T.card = TL.card + TE.card := card_sum_finset T
    have hNT : (T.biUnion N).card = NR.card + NE.card := card_sum_finset (T.biUnion N)
    -- Bound 1: `TL ⊆ {j | B j ∈ X}`
    have hTL : TL.card ≤ (Finset.univ.filter fun j : V => B j.1 ∈ X).card := by
      apply Finset.card_le_card
      intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, Finset.mem_image_of_mem _ hj⟩
    -- Bound 2: `{j | B j ∈ Y} ⊆ NR`
    have hNR : (Finset.univ.filter fun j : V => B j.1 ∈ Y).card ≤ NR.card := by
      apply Finset.card_le_card
      intro j hj
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hj).2 with ⟨e, he, hve⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, Finset.mem_biUnion.mpr ⟨Sum.inr e, ?_, ?_⟩⟩
      · exact (Finset.mem_filter.mp he).2
      · simp [N, hve]
    -- Bound 3: `TE ⊔ {e | u e ∈ X ∧ v e ∉ Y} ⊆ NE`
    let Enew : Finset (V × Bool) := Finset.univ.filter fun e => u e ∈ X ∧ v e ∉ Y
    have hNE : TE.card + Enew.card ≤ NE.card := by
      have hdisj : Disjoint TE Enew := by
        rw [Finset.disjoint_left]
        intro e heTE heNew
        exact (Finset.mem_filter.mp heNew).2.2 (Finset.mem_image_of_mem v heTE)
      rw [← Finset.card_union_of_disjoint hdisj]
      apply Finset.card_le_card
      intro e he
      rcases Finset.mem_union.mp he with heTE | heNew
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ e, Finset.mem_biUnion.mpr ⟨Sum.inr e, ?_, ?_⟩⟩
        · exact (Finset.mem_filter.mp heTE).2
        · simp [N]
      · rcases Finset.mem_image.mp (Finset.mem_filter.mp heNew).2.1 with ⟨j, hj, hBj⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ e, Finset.mem_biUnion.mpr ⟨Sum.inl j, ?_, ?_⟩⟩
        · exact (Finset.mem_filter.mp hj).2
        · simp [N, hBj]
    -- Define dual price vector `p : ℕ → ℤ` in `[-1, 1]`.
    let p : ℕ → ℤ := fun k => (if k ∈ X then 1 else 0) - (if k ∈ Y then 1 else 0)
    have hp : ∀ k, -1 ≤ p k ∧ p k ≤ 1 := by
      intro k; dsimp [p]; split_ifs <;> omega
    have hsum_ge : 0 ≤ ∑ i : V, max (p (R i.1)) (-p (B i.1)) := by
      dsimp only [V]
      rw [Finset.sum_coe_sort Z (fun i => max (p (R i)) (-p (B i)))]
      exact hprice p hp
    -- Convert cardinalities to integer sums over `V`.
    have hBY_sum : ((Finset.univ.filter fun j : V => B j.1 ∈ Y).card : ℤ) =
        ∑ i : V, if B i.1 ∈ Y then (1 : ℤ) else 0 := by
      rw [Finset.natCast_card_filter]
    have hBX_sum : ((Finset.univ.filter fun j : V => B j.1 ∈ X).card : ℤ) =
        ∑ i : V, if B i.1 ∈ X then (1 : ℤ) else 0 := by
      rw [Finset.natCast_card_filter]
    have hEnew_sum : (Enew.card : ℤ) =
        ∑ i : V, ((if B i.1 ∈ X ∧ R i.1 ∉ Y then (1 : ℤ) else 0) +
                  (if R i.1 ∈ X ∧ B i.1 ∉ Y then (1 : ℤ) else 0)) := by
      dsimp [Enew]
      rw [Finset.natCast_card_filter, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i _
      rw [Fintype.sum_bool]
      simp [u, v]
    have hpt :
        ∑ i : V, max (p (R i.1)) (-p (B i.1)) ≤
        ((Finset.univ.filter fun j : V => B j.1 ∈ Y).card : ℤ) -
        ((Finset.univ.filter fun j : V => B j.1 ∈ X).card : ℤ) +
        (Enew.card : ℤ) := by
      rw [hBY_sum, hBX_sum, hEnew_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      by_cases h1 : R i.1 ∈ X <;> by_cases h2 : R i.1 ∈ Y <;>
        by_cases h3 : B i.1 ∈ X <;> by_cases h4 : B i.1 ∈ Y <;>
        simp [p, h1, h2, h3, h4]
    have hdiff :
        ((Finset.univ.filter fun j : V => B j.1 ∈ Y).card : ℤ) -
        ((Finset.univ.filter fun j : V => B j.1 ∈ X).card : ℤ) +
        (Enew.card : ℤ) ≤
        ((T.biUnion N).card : ℤ) - (T.card : ℤ) := by
      zify at hT hNT hTL hNR hNE
      linarith
    have hleZ : (T.card : ℤ) ≤ ((T.biUnion N).card : ℤ) := by linarith
    exact_mod_cast hleZ
  -- Step 2: Apply Hall's Marriage Theorem and upgrade injection to bijection on finite `α`.
  obtain ⟨φ, hφ_inj, hφ_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' N).mp hHall
  have hφ_surj : Function.Surjective φ := (Finite.injective_iff_bijective.mp hφ_inj).2
  -- Step 3: Extract binary edge indicators `f : V × Bool → ℕ` and verify both degree sums.
  let f : V × Bool → ℕ := fun e => if φ (Sum.inr e) = Sum.inr e then 0 else 1
  have hL : ∀ k : ℕ,
      ∑ e ∈ Finset.univ.filter (fun e : V × Bool => u e = k), f e =
        (Finset.univ.filter fun j : V => B j.1 = k).card := by
    intro k
    have hfsum :
        ∑ e ∈ Finset.univ.filter (fun e : V × Bool => u e = k), f e =
        (Finset.univ.filter fun e : V × Bool => u e = k ∧ φ (Sum.inr e) ≠ Sum.inr e).card := by
      rw [← Finset.filter_filter, Finset.card_filter]
      apply Finset.sum_congr rfl
      intro e _
      dsimp [f]
      split_ifs <;> simp_all
    rw [hfsum]
    let S₁ : Finset α := (Finset.univ.filter fun j : V => B j.1 = k).image (Sum.inl : V → α)
    let S₂ : Finset α := (Finset.univ.filter fun e : V × Bool =>
      u e = k ∧ φ (Sum.inr e) ≠ Sum.inr e).image (Sum.inr : V × Bool → α)
    suffices hcard : S₁.card = S₂.card by
      rw [Finset.card_image_of_injective _ Sum.inl_injective,
        Finset.card_image_of_injective _ Sum.inr_injective] at hcard
      exact hcard.symm
    refine Finset.card_bij (fun a _ => φ a) ?_ (fun _ _ _ _ h => hφ_inj h) ?_
    · intro a ha
      rcases Finset.mem_image.mp ha with ⟨j, hj, rfl⟩
      have hBj : B j.1 = k := (Finset.mem_filter.mp hj).2
      have hmem := hφ_mem (Sum.inl j)
      simp only [N, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      rcases hmem with ⟨e, hue, hφe⟩
      refine Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, hue.trans hBj, ?_⟩, hφe⟩
      intro hfix
      have := hφ_inj (hfix.trans hφe)
      exact Sum.inr_ne_inl this
    · intro b hb
      rcases Finset.mem_image.mp hb with ⟨e, he, rfl⟩
      obtain ⟨hue, hne⟩ := (Finset.mem_filter.mp he).2
      obtain ⟨a, ha⟩ := hφ_surj (Sum.inr e)
      rcases a with j | e'
      · have hmem := hφ_mem (Sum.inl j)
        rw [ha] at hmem
        simp only [N, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        rcases hmem with ⟨e', hue', hEq⟩
        cases hEq
        refine ⟨Sum.inl j, Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr
          ⟨Finset.mem_univ j, hue'.symm.trans hue⟩, rfl⟩, ha⟩
      · have hmem := hφ_mem (Sum.inr e')
        rw [ha] at hmem
        simp only [N, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and] at hmem
        rcases hmem with hEq | ⟨j, _, hEq⟩
        · cases hEq
          exact False.elim (hne ha)
        · exact False.elim (Sum.inl_ne_inr hEq)
  have hR : ∀ k : ℕ,
      ∑ e ∈ Finset.univ.filter (fun e : V × Bool => v e = k), f e =
        (Finset.univ.filter fun j : V => B j.1 = k).card := by
    intro k
    have hfsum :
        ∑ e ∈ Finset.univ.filter (fun e : V × Bool => v e = k), f e =
        (Finset.univ.filter fun e : V × Bool => v e = k ∧ φ (Sum.inr e) ≠ Sum.inr e).card := by
      rw [← Finset.filter_filter, Finset.card_filter]
      apply Finset.sum_congr rfl
      intro e _
      dsimp [f]
      split_ifs <;> simp_all
    rw [hfsum]
    let S₁ : Finset α := (Finset.univ.filter fun e : V × Bool =>
      v e = k ∧ φ (Sum.inr e) ≠ Sum.inr e).image (Sum.inr : V × Bool → α)
    let S₂ : Finset α := (Finset.univ.filter fun j : V => B j.1 = k).image (Sum.inl : V → α)
    suffices hcard : S₁.card = S₂.card by
      rw [Finset.card_image_of_injective _ Sum.inr_injective,
        Finset.card_image_of_injective _ Sum.inl_injective] at hcard
      exact hcard
    refine Finset.card_bij (fun a _ => φ a) ?_ (fun _ _ _ _ h => hφ_inj h) ?_
    · intro a ha
      rcases Finset.mem_image.mp ha with ⟨e, he, rfl⟩
      obtain ⟨hve, hne⟩ := (Finset.mem_filter.mp he).2
      have hmem := hφ_mem (Sum.inr e)
      simp only [N, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and] at hmem
      rcases hmem with hfix | ⟨j, hBj, hφj⟩
      · exact False.elim (hne hfix)
      · exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr
          ⟨Finset.mem_univ j, hBj.trans hve⟩, hφj⟩
    · intro b hb
      rcases Finset.mem_image.mp hb with ⟨j, hj, rfl⟩
      have hBj : B j.1 = k := (Finset.mem_filter.mp hj).2
      obtain ⟨a, ha⟩ := hφ_surj (Sum.inl j)
      rcases a with j' | e
      · have hmem := hφ_mem (Sum.inl j')
        rw [ha] at hmem
        simp only [N, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        rcases hmem with ⟨e, _, hEq⟩
        exact False.elim (Sum.inr_ne_inl hEq)
      · have hmem := hφ_mem (Sum.inr e)
        rw [ha] at hmem
        simp only [N, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and] at hmem
        rcases hmem with hEq | ⟨j', hBj', hEq⟩
        · exact False.elim (Sum.inl_ne_inr hEq)
        · cases hEq
          have hne : φ (Sum.inr e) ≠ Sum.inr e := by rw [ha]; exact Sum.inl_ne_inr
          exact ⟨Sum.inr e, Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr
            ⟨Finset.mem_univ e, hBj'.symm.trans hBj, hne⟩, rfl⟩, ha⟩
  -- Step 4: Combine `hL k` and `hR k` into `x i := f (i, false) + f (i, true) ≤ 2`.
  let x : ℕ → ℕ := fun i => if hi : i ∈ Z then f (⟨i, hi⟩, false) + f (⟨i, hi⟩, true) else 0
  refine ⟨x, ?_, ?_⟩
  · intro i hi
    dsimp [x, f]
    rw [dif_pos hi]
    split_ifs <;> omega
  · intro k
    have hLk := hL k
    have hRk := hR k
    rw [Finset.sum_filter, Fintype.sum_prod_type] at hLk hRk
    simp only [Fintype.sum_bool, u, v, ite_true, ite_false, Bool.false_eq_true,
      Finset.sum_add_distrib] at hLk hRk
    have hadd :
        (∑ i : V, if R i.1 = k then f (i, false) + f (i, true) else 0) +
        (∑ i : V, if B i.1 = k then f (i, false) + f (i, true) else 0) =
        2 * (Finset.univ.filter fun j : V => B j.1 = k).card := by
      have h1 :
          (∑ i : V, if R i.1 = k then f (i, true) else 0) +
          (∑ i : V, if R i.1 = k then f (i, false) else 0) =
          ∑ i : V, if R i.1 = k then f (i, false) + f (i, true) else 0 := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _; split_ifs <;> omega
      have h2 :
          (∑ i : V, if B i.1 = k then f (i, true) else 0) +
          (∑ i : V, if B i.1 = k then f (i, false) else 0) =
          ∑ i : V, if B i.1 = k then f (i, false) + f (i, true) else 0 := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _; split_ifs <;> omega
      omega
    have hR_eq :
        (∑ i : V, if R i.1 = k then f (i, false) + f (i, true) else 0) =
        ∑ i ∈ Z.filter (fun i => R i = k), x i := by
      dsimp only [V]
      rw [Finset.sum_filter, ← Finset.sum_coe_sort Z]
      apply Finset.sum_congr rfl
      intro i _
      simp [x, i.2]
    have hB_eq :
        (∑ i : V, if B i.1 = k then f (i, false) + f (i, true) else 0) =
        ∑ i ∈ Z.filter (fun i => B i = k), x i := by
      dsimp only [V]
      rw [Finset.sum_filter, ← Finset.sum_coe_sort Z]
      apply Finset.sum_congr rfl
      intro i _
      simp [x, i.2]
    have hdB_eq :
        (Finset.univ.filter fun j : V => B j.1 = k).card =
        (Z.filter fun i => B i = k).card := by
      dsimp only [V]
      rw [Finset.card_filter, Finset.card_filter]
      exact Finset.sum_coe_sort Z (fun i => if B i = k then (1 : ℕ) else 0)
    have hcomp :
        (∑ i ∈ Z.filter (fun i => B i = k), x i) +
        (∑ i ∈ Z.filter (fun i => B i = k), (2 - x i)) =
        2 * (Z.filter fun i => B i = k).card := by
      rw [← Finset.sum_add_distrib]
      have h2 : ∑ i ∈ Z.filter (fun i => B i = k), (x i + (2 - x i)) =
          ∑ _i ∈ Z.filter (fun i => B i = k), 2 := by
        apply Finset.sum_congr rfl
        intro i hi
        have hxi : x i ≤ 2 := by
          have hiZ := (Finset.mem_filter.mp hi).1
          dsimp [x, f]; rw [dif_pos hiZ]; split_ifs <;> omega
        omega
      rw [h2, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hR_eq, hB_eq, hdB_eq] at hadd
    omega

end ShuffleSquareDoubleZeros

open ShuffleSquareDoubleZeros in
theorem OMA.solution : OMA.R_shuffle_square_two_cuts_R2_H1_R1_H2_R1.H1 := by
  intro t
  constructor
  · rintro ⟨A, hAO, hcard, hprice⟩
    obtain ⟨x, hx, hbal⟩ :=
      exists_zero_split_of_price (zeros t)
        (fun i => (A.filter (· < i)).card)
        (fun i => ((ones t \ A).filter (· < i)).card)
        hprice
    obtain ⟨S, _, h1L, h1R, h0L, h0R⟩ := exists_finset_of_split t A hAO x hx
    refine ⟨S, eq_of_count_one_and_slotCount _ _ ?_ ?_⟩
    · exact h1L.trans (hcard.trans h1R.symm)
    · intro k
      exact (h0L k).trans ((hbal k).trans (h0R k).symm)
  · rintro ⟨S, hS⟩
    obtain ⟨A, x, hAO, hx, h1L, h1R, h0L, h0R⟩ := split_of_finset t S
    have hcard : A.card = (ones t \ A).card :=
      h1L.symm.trans ((congrArg (List.count 1) hS).trans h1R)
    have hbal : ∀ k,
        ∑ i ∈ (zeros t).filter (fun i => (A.filter (· < i)).card = k), x i =
        ∑ i ∈ (zeros t).filter (fun i => ((ones t \ A).filter (· < i)).card = k), (2 - x i) :=
      fun k => (h0L k).symm.trans ((congrArg (fun w => slotCount w k) hS).trans (h0R k))
    have hRM : ∀ i ∈ zeros t, (A.filter (· < i)).card < t.length + 1 := by
      intro i _
      have h1 : (A.filter (· < i)).card ≤ A.card := Finset.card_filter_le _ _
      have h2 : A.card ≤ (Finset.range t.length).card :=
        Finset.card_le_card (hAO.trans (Finset.filter_subset _ _))
      rw [Finset.card_range] at h2
      omega
    have hBM : ∀ i ∈ zeros t, ((ones t \ A).filter (· < i)).card < t.length + 1 := by
      intro i _
      have h1 : ((ones t \ A).filter (· < i)).card ≤ (ones t \ A).card := Finset.card_filter_le _ _
      have h2 : (ones t \ A).card ≤ (Finset.range t.length).card :=
        Finset.card_le_card (Finset.sdiff_subset.trans (Finset.filter_subset _ _))
      rw [Finset.card_range] at h2
      omega
    refine ⟨A, hAO, hcard, fun p _ => ?_⟩
    exact price_of_zero_split (zeros t) _ _ (t.length + 1) hRM hBM x hx hbal p
