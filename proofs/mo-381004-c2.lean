import OMAStatements.S_mo_381004_c2
import Mathlib

namespace OMA.P_mo_381004_c2

open Finset Nat OMA.S_mo_381004_c2

/-- Pointwise form of `Surrounds`. -/
def Sur (Y X : Finset ℕ) : Prop := ∀ y ∈ Y, (∀ x ∈ X, y < x) ∨ (∀ x ∈ X, x < y)

lemma sur_iff (Y X : Finset ℕ) : Surrounds Y X ↔ Sur Y X := by
  classical
  constructor
  · rintro ⟨Y', Y'', _, rfl, h1, h2⟩ y hy
    rcases mem_union.1 hy with h | h
    · exact Or.inl fun x hx => h1 y h x hx
    · exact Or.inr fun x hx => h2 x hx y h
  · intro h
    refine ⟨Y.filter (fun y => ∀ x ∈ X, y < x), Y.filter (fun y => ¬ ∀ x ∈ X, y < x),
      disjoint_filter_filter_not _ _ _, filter_union_filter_not_eq _ _, ?_, ?_⟩
    · intro a ha b hb
      exact (mem_filter.1 ha).2 b hb
    · intro a ha b hb
      have hb' := mem_filter.1 hb
      exact ((h b hb'.1).resolve_left hb'.2) a ha

lemma ws_iff (I J : Finset ℕ) :
    WeaklySeparated I J ↔ Sur (J \ I) (I \ J) ∨ Sur (I \ J) (J \ I) := by
  unfold WeaklySeparated
  rw [sur_iff, sur_iff]

lemma conv (m : ℕ) (A : Finset ℕ) (hA : A.Nonempty) (hm : A ⊆ range m)
    (h : Sur (range m \ A) A) : ∃ i, A = Ico i (i + #A) ∧ i + #A ≤ m := by
  have e : A = Icc (A.min' hA) (A.max' hA) := by
    ext x
    rw [mem_Icc]
    constructor
    · intro hx
      exact ⟨A.min'_le x hx, A.le_max' x hx⟩
    · rintro ⟨h1, h2⟩
      by_contra hx
      have hmx := mem_range.1 (hm (A.max'_mem hA))
      rcases h x (mem_sdiff.2 ⟨mem_range.2 (by omega), hx⟩) with h3 | h3
      · have := h3 _ (A.min'_mem hA); omega
      · have := h3 _ (A.max'_mem hA); omega
  have hmx := mem_range.1 (hm (A.max'_mem hA))
  have hle := A.min'_le _ (A.max'_mem hA)
  have hc : #A = A.max' hA + 1 - A.min' hA := by
    conv_lhs => rw [e]
    simp
  refine ⟨A.min' hA, ?_, by omega⟩
  conv_lhs => rw [e]
  ext x
  rw [mem_Icc, mem_Ico]
  omega

open scoped Classical in
lemma base (s : ℕ) (hs : 1 ≤ s) :
    #((powersetCard s (range (2 * s))).filter
      fun A => Sur (range (2 * s) \ A) A ∨ Sur A (range (2 * s) \ A)) = 2 * s := by
  have key : (powersetCard s (range (2 * s))).filter
      (fun A => Sur (range (2 * s) \ A) A ∨ Sur A (range (2 * s) \ A)) =
      (range (s + 1)).image (fun i => Ico i (i + s)) ∪
        (Ioo 0 s).image (fun i => range (2 * s) \ Ico i (i + s)) := by
    ext A
    simp only [mem_filter, mem_powersetCard, mem_union, mem_image, mem_range, mem_Ioo]
    constructor
    · rintro ⟨⟨hA, hc⟩, h | h⟩
      · obtain ⟨i, hi, hi2⟩ := conv _ A (card_pos.1 (by omega)) hA h
        rw [hc] at hi hi2
        exact Or.inl ⟨i, by omega, hi.symm⟩
      · have hB : #(range (2 * s) \ A) = s := by
          rw [card_sdiff_of_subset hA, card_range, hc]; omega
        have hAA : range (2 * s) \ (range (2 * s) \ A) = A := by
          rw [Finset.sdiff_sdiff_eq_self hA]
        obtain ⟨i, hi, hi2⟩ := conv (2 * s) (range (2 * s) \ A) (card_pos.1 (by omega))
          sdiff_subset (by rw [hAA]; exact h)
        rw [hB] at hi hi2
        rw [hi] at hAA
        by_cases h0 : i = 0
        · left
          refine ⟨s, by omega, ?_⟩
          rw [← hAA]
          ext x
          simp only [mem_Ico, mem_sdiff, mem_range]
          omega
        by_cases h1 : i = s
        · left
          refine ⟨0, by omega, ?_⟩
          rw [← hAA]
          ext x
          simp only [mem_Ico, mem_sdiff, mem_range]
          omega
        · exact Or.inr ⟨i, by omega, hAA⟩
    · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
      · refine ⟨⟨fun x hx => ?_, by simp⟩, Or.inl fun y hy => ?_⟩
        · rw [mem_Ico] at hx; rw [mem_range]; omega
        · rw [mem_sdiff, mem_Ico] at hy
          by_cases hyi : y < i
          · left; intro x hx; rw [mem_Ico] at hx; omega
          · right; intro x hx; rw [mem_Ico] at hx; omega
      · have hsub : Ico i (i + s) ⊆ range (2 * s) := by
          intro x hx; rw [mem_Ico] at hx; rw [mem_range]; omega
        refine ⟨⟨sdiff_subset, ?_⟩, Or.inr fun y hy => ?_⟩
        · rw [card_sdiff_of_subset hsub, card_range, Nat.card_Ico]; omega
        · rw [Finset.sdiff_sdiff_eq_self hsub]
          rw [mem_sdiff, mem_Ico] at hy
          by_cases hyi : y < i
          · left; intro x hx; rw [mem_Ico] at hx; omega
          · right; intro x hx; rw [mem_Ico] at hx; omega
  rw [key, Finset.card_union_of_disjoint, Finset.card_image_of_injOn, Finset.card_image_of_injOn, card_range,
    Nat.card_Ioo]
  · omega
  · intro i hi j hj hij
    simp only [coe_Ioo, Set.mem_Ioo] at hi hj
    have hij' : range (2 * s) \ Ico i (i + s) = range (2 * s) \ Ico j (j + s) := hij
    have h1 := Finset.ext_iff.1 hij' i
    have h2 := Finset.ext_iff.1 hij' j
    simp only [mem_sdiff, mem_range, mem_Ico] at h1 h2
    omega
  · intro i hi j hj hij
    have hij' : Ico i (i + s) = Ico j (j + s) := hij
    have h1 := Finset.ext_iff.1 hij' i
    have h2 := Finset.ext_iff.1 hij' j
    simp only [mem_Ico] at h1 h2
    omega
  · rw [Finset.disjoint_left]
    rintro A hA hB
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hA
    obtain ⟨j, hj, hij⟩ := mem_image.1 hB
    rw [mem_Ioo] at hj
    rw [mem_range] at hi
    have h1 := Finset.ext_iff.1 hij 0
    have h2 := Finset.ext_iff.1 hij (2 * s - 1)
    simp only [mem_sdiff, mem_range, mem_Ico] at h1 h2
    omega

open scoped Classical in
lemma good (s : ℕ) (hs : 1 ≤ s) (U : Finset ℕ) (hU : #U = 2 * s) :
    #((powersetCard s U).filter fun A => Sur (U \ A) A ∨ Sur A (U \ A)) = 2 * s := by
  obtain ⟨f, hf, hfU⟩ : ∃ f : ℕ → ℕ, (∀ i j, i < 2 * s → j < 2 * s → (f i < f j ↔ i < j)) ∧
      (range (2 * s)).image f = U := by
    refine ⟨fun i => if h : i < 2 * s then U.orderEmbOfFin hU ⟨i, h⟩ else 0, ?_, ?_⟩
    · intro i j hi hj
      simp [hi, hj]
    · ext x
      have := U.range_orderEmbOfFin hU
      have hx : x ∈ (U : Set ℕ) ↔ x ∈ Set.range (U.orderEmbOfFin hU) := by rw [this]
      rw [mem_coe] at hx
      rw [hx, mem_image]
      constructor
      · rintro ⟨i, hi, rfl⟩
        rw [mem_range] at hi
        exact ⟨⟨i, hi⟩, by simp [hi]⟩
      · rintro ⟨i, rfl⟩
        exact ⟨i, mem_range.2 i.2, by simp⟩
  have hinj : ∀ i j, i < 2 * s → j < 2 * s → f i = f j → i = j := by
    intro i j hi hj h
    have h1 := hf i j hi hj
    have h2 := hf j i hj hi
    omega
  have hmem : ∀ A ⊆ range (2 * s), ∀ x < 2 * s, (f x ∈ A.image f ↔ x ∈ A) := by
    intro A hA x hx
    rw [mem_image]
    constructor
    · rintro ⟨y, hy, hyx⟩
      rwa [← hinj y x (mem_range.1 (hA hy)) hx hyx]
    · intro h; exact ⟨x, h, rfl⟩
  have hsd : ∀ A ⊆ range (2 * s), U \ A.image f = (range (2 * s) \ A).image f := by
    intro A hA
    ext y
    rw [mem_sdiff, ← hfU]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨x, hx, rfl⟩ := mem_image.1 h1
      rw [hmem A hA x (mem_range.1 hx)] at h2
      exact mem_image_of_mem f (mem_sdiff.2 ⟨hx, h2⟩)
    · intro h
      obtain ⟨x, hx, rfl⟩ := mem_image.1 h
      rw [mem_sdiff] at hx
      exact ⟨mem_image_of_mem f hx.1, by rw [hmem A hA x (mem_range.1 hx.1)]; exact hx.2⟩
  have hsur : ∀ A ⊆ range (2 * s), ∀ B ⊆ range (2 * s),
      (Sur (A.image f) (B.image f) ↔ Sur A B) := by
    intro A hA B hB
    unfold Sur
    simp only [forall_mem_image]
    refine forall₂_congr fun y hy => or_congr (forall₂_congr fun x hx => ?_)
      (forall₂_congr fun x hx => ?_)
    · exact hf _ _ (mem_range.1 (hA hy)) (mem_range.1 (hB hx))
    · exact hf _ _ (mem_range.1 (hB hx)) (mem_range.1 (hA hy))
  rw [← base s hs]
  symm
  apply Finset.card_bij (fun A _ => A.image f)
  · intro A hA
    rw [mem_filter, mem_powersetCard] at hA ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := hA
    refine ⟨⟨hfU ▸ image_subset_image h1, ?_⟩, ?_⟩
    · rw [Finset.card_image_of_injOn, h2]
      intro x hx y hy h
      exact hinj x y (mem_range.1 (h1 hx)) (mem_range.1 (h1 hy)) h
    · rw [hsd A h1, hsur _ sdiff_subset _ h1, hsur _ h1 _ sdiff_subset]
      exact h3
  · intro A hA B hB h
    rw [mem_filter, mem_powersetCard] at hA hB
    ext x
    by_cases hx : x < 2 * s
    · rw [← hmem A hA.1.1 x hx, ← hmem B hB.1.1 x hx]
      exact Finset.ext_iff.1 h (f x)
    · constructor
      · intro h; exact absurd (mem_range.1 (hA.1.1 h)) hx
      · intro h; exact absurd (mem_range.1 (hB.1.1 h)) hx
  · intro A hA
    rw [mem_filter, mem_powersetCard] at hA
    obtain ⟨⟨h1, h2⟩, h3⟩ := hA
    have hB : (range (2 * s)).filter (fun i => f i ∈ A) ⊆ range (2 * s) := filter_subset _ _
    have e : ((range (2 * s)).filter (fun i => f i ∈ A)).image f = A := by
      ext y
      rw [mem_image]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact (mem_filter.1 hx).2
      · intro hy
        have := h1 hy
        rw [← hfU] at this
        obtain ⟨x, hx, rfl⟩ := mem_image.1 this
        exact ⟨x, mem_filter.2 ⟨hx, hy⟩, rfl⟩
    refine ⟨_, ?_, e⟩
    rw [mem_filter, mem_powersetCard]
    refine ⟨⟨hB, ?_⟩, ?_⟩
    · refine Eq.trans ?_ ((congrArg Finset.card e).trans h2)
      symm
      apply Finset.card_image_of_injOn
      intro x hx y hy h
      exact hinj x y (mem_range.1 (hB hx)) (mem_range.1 (hB hy)) h
    · rw [← e, hsd _ hB, hsur _ sdiff_subset _ hB, hsur _ hB _ sdiff_subset] at h3
      exact h3

open scoped Classical in
lemma layer (S : Finset ℕ) (k s : ℕ) (hs : 1 ≤ s) (hk : s ≤ k) :
    #((powersetCard k S ×ˢ powersetCard k S).filter
      fun p => #(p.1 \ p.2) = s ∧ WeaklySeparated p.1 p.2) =
      (#S).choose (2 * s) * ((#S - 2 * s).choose (k - s) * (2 * s)) := by
  have hT : #((powersetCard (2 * s) S).sigma fun U =>
      (powersetCard (k - s) (S \ U)) ×ˢ
        ((powersetCard s U).filter fun A => Sur (U \ A) A ∨ Sur A (U \ A))) =
      (#S).choose (2 * s) * ((#S - 2 * s).choose (k - s) * (2 * s)) := by
    rw [card_sigma, sum_const_nat (m := (#S - 2 * s).choose (k - s) * (2 * s)),
      card_powersetCard]
    intro U hU
    rw [mem_powersetCard] at hU
    rw [card_product, good s hs U hU.2, card_powersetCard, card_sdiff_of_subset hU.1, hU.2]
  rw [← hT]
  refine Finset.card_bij' (fun p _ => ⟨(p.1 \ p.2) ∪ (p.2 \ p.1), (p.1 ∩ p.2, p.1 \ p.2)⟩)
    (fun q _ => (q.2.1 ∪ q.2.2, q.2.1 ∪ (q.1 \ q.2.2))) ?_ ?_ ?_ ?_
  · rintro ⟨I, J⟩ h
    simp only [mem_filter, mem_product, mem_powersetCard] at h
    obtain ⟨⟨⟨hI, hIk⟩, hJ, hJk⟩, h1, h2⟩ := h
    have hd : Disjoint (I \ J) (J \ I) := disjoint_sdiff_sdiff
    have c1 := card_sdiff_add_card_inter I J
    have c2 := card_sdiff_add_card_inter J I
    rw [inter_comm] at c2
    have e : ((I \ J) ∪ (J \ I)) \ (I \ J) = J \ I := by
      rw [union_sdiff_left, sdiff_eq_self_of_disjoint hd.symm]
    simp only [mem_sigma, mem_product, mem_filter, mem_powersetCard]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨subset_union_left, h1⟩, ?_⟩
    · exact union_subset (sdiff_subset.trans hI) (sdiff_subset.trans hJ)
    · rw [Finset.card_union_of_disjoint hd]; omega
    · intro x hx
      have := hI (mem_inter.1 hx).1
      simp only [mem_inter, mem_sdiff, mem_union] at hx ⊢
      tauto
    · omega
    · rw [e]; exact (ws_iff I J).1 h2
  · rintro ⟨U, C, A⟩ h
    simp only [mem_sigma, mem_product, mem_filter, mem_powersetCard] at h
    obtain ⟨⟨hU, hU2⟩, ⟨hC, hCk⟩, ⟨hA, hAs⟩, h3⟩ := h
    have hCU : ∀ x ∈ C, x ∈ S ∧ x ∉ U := fun x hx => mem_sdiff.1 (hC hx)
    have e1 : (C ∪ A) \ (C ∪ (U \ A)) = A := by
      ext x
      have := hCU x
      have := @hA x
      simp only [mem_sdiff, mem_union]
      grind
    have e2 : (C ∪ (U \ A)) \ (C ∪ A) = U \ A := by
      ext x
      have := hCU x
      have := @hA x
      simp only [mem_sdiff, mem_union]
      grind
    have d1 : Disjoint C A := by
      rw [Finset.disjoint_left]; intro x hx hx2; exact (hCU x hx).2 (hA hx2)
    have d2 : Disjoint C (U \ A) := by
      rw [Finset.disjoint_left]; intro x hx hx2; exact (hCU x hx).2 (mem_sdiff.1 hx2).1
    simp only [mem_filter, mem_product, mem_powersetCard]
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩
    · exact union_subset (fun x hx => (hCU x hx).1) (hA.trans hU)
    · rw [Finset.card_union_of_disjoint d1]; omega
    · exact union_subset (fun x hx => (hCU x hx).1) (sdiff_subset.trans hU)
    · rw [Finset.card_union_of_disjoint d2, card_sdiff_of_subset hA]; omega
    · rw [e1, hAs]
    · rw [ws_iff, e1, e2]; exact h3
  · rintro ⟨I, J⟩ h
    ext x
    · simp only [mem_union, mem_inter, mem_sdiff]; tauto
    · simp only [mem_union, mem_inter, mem_sdiff]; tauto
  · rintro ⟨U, C, A⟩ h
    simp only [mem_sigma, mem_product, mem_filter, mem_powersetCard] at h
    obtain ⟨⟨hU, hU2⟩, ⟨hC, hCk⟩, ⟨hA, hAs⟩, h3⟩ := h
    have hCU : ∀ x ∈ C, x ∈ S ∧ x ∉ U := fun x hx => mem_sdiff.1 (hC hx)
    have e1 : (C ∪ A) \ (C ∪ (U \ A)) = A := by
      ext x
      have := hCU x
      have := @hA x
      simp only [mem_sdiff, mem_union]
      grind
    have e2 : (C ∪ (U \ A)) \ (C ∪ A) = U \ A := by
      ext x
      have := hCU x
      have := @hA x
      simp only [mem_sdiff, mem_union]
      grind
    have e3 : (C ∪ A) ∩ (C ∪ (U \ A)) = C := by
      ext x
      simp only [mem_sdiff, mem_union, mem_inter]
      tauto
    simp only [e1, e2, e3, union_sdiff_of_subset hA]

lemma multi (n k s : ℕ) (hk : s ≤ k) (hn : k + s ≤ n) :
    n ! / ((k - s)! * (2 * s)! * (n - k - s)!) =
      n.choose (2 * s) * (n - 2 * s).choose (k - s) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show 2 * s ≤ n by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial (show k - s ≤ n - 2 * s by omega)
  rw [show n - 2 * s - (k - s) = n - k - s by omega] at h2
  apply Nat.div_eq_of_eq_mul_left (by positivity)
  rw [← h1, ← h2]
  ring

end OMA.P_mo_381004_c2

namespace OMA.P_mo_381004_c2

open Finset Nat OMA.S_mo_381004_c2

/-- The arc of `k` cyclically consecutive elements that starts at `a + 1`. -/
def arc (n k a : ℕ) : Finset ℕ := (range k).image fun i => (a + i) % n + 1

lemma mem_arc (n k a : ℕ) (hk : k < n) (ha : a < n) (x : ℕ) :
    x ∈ arc n k a ↔ 1 ≤ x ∧ x ≤ n ∧ (a + 1 ≤ x ∧ x ≤ a + k ∨ x + n ≤ a + k) := by
  unfold arc
  rw [mem_image]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [mem_range] at hi
    by_cases h : a + i < n
    · rw [Nat.mod_eq_of_lt h]; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  · rintro ⟨h1, h2, h | h⟩
    · refine ⟨x - 1 - a, mem_range.2 (by omega), ?_⟩
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    · refine ⟨x - 1 + n - a, mem_range.2 (by omega), ?_⟩
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega

lemma cyc_iff (n k : ℕ) (hk : k < n) (I : Finset ℕ) :
    IsCyclicInterval n k I ↔ ∃ a < n, arc n k a = I := by
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨a % n, Nat.mod_lt _ (by omega), ?_⟩
    unfold arc
    simp only [Nat.mod_add_mod]
  · rintro ⟨a, _, rfl⟩
    exact ⟨a, rfl⟩

lemma arc_inj (n k a b : ℕ) (hk1 : 1 ≤ k) (hk : k < n) (hb : b < n) (hab : a < b) :
    arc n k a ≠ arc n k b := by
  intro h
  have h1 := Finset.ext_iff.1 h b
  have h2 := Finset.ext_iff.1 h (b + 1)
  rw [mem_arc n k a hk (by omega), mem_arc n k b hk hb] at h1 h2
  omega

lemma arc_card (n k a : ℕ) (hk : k < n) : #(arc n k a) = k := by
  unfold arc
  rw [Finset.card_image_of_injOn, card_range]
  intro i hi j hj hij
  rw [mem_coe, mem_range] at hi hj
  have hij' : (a + i) % n + 1 = (a + j) % n + 1 := hij
  have h2 : (a + i) ≡ (a + j) [MOD n] := by
    unfold Nat.ModEq; omega
  have h3 := Nat.ModEq.add_left_cancel' a h2
  unfold Nat.ModEq at h3
  rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h3

lemma ws_comm (I J : Finset ℕ) : WeaklySeparated I J ↔ WeaklySeparated J I := by
  unfold WeaklySeparated
  exact or_comm

lemma arc_ws (n k a : ℕ) (hk : k < n) (ha : a < n) (J : Finset ℕ) (hJ : J ⊆ Icc 1 n) :
    WeaklySeparated (arc n k a) J := by
  rw [ws_iff]
  have hm := mem_arc n k a hk ha
  by_cases h : a + k ≤ n
  · left
    intro y hy
    rw [mem_sdiff, hm] at hy
    have hy1 := mem_Icc.1 (hJ hy.1)
    by_cases hya : y < a + 1
    · left; intro x hx
      rw [mem_sdiff, hm] at hx
      omega
    · right; intro x hx
      rw [mem_sdiff, hm] at hx
      omega
  · right
    intro y hy
    rw [mem_sdiff, hm] at hy
    by_cases hya : y < a + 1
    · left; intro x hx
      rw [mem_sdiff, hm] at hx
      have := mem_Icc.1 (hJ hx.1)
      omega
    · right; intro x hx
      rw [mem_sdiff, hm] at hx
      have := mem_Icc.1 (hJ hx.1)
      omega

open scoped Classical in
lemma card_cyc (n k : ℕ) (hk1 : 1 ≤ k) (hk : k < n) :
    #((powersetCard k (Icc 1 n)).filter fun I => IsCyclicInterval n k I) = n := by
  have e : (powersetCard k (Icc 1 n)).filter (fun I => IsCyclicInterval n k I) =
      (range n).image (arc n k) := by
    ext I
    rw [mem_filter, mem_powersetCard, cyc_iff n k hk, mem_image]
    constructor
    · rintro ⟨_, a, ha, h⟩
      exact ⟨a, mem_range.2 ha, h⟩
    · rintro ⟨a, ha, rfl⟩
      rw [mem_range] at ha
      refine ⟨⟨?_, arc_card n k a hk⟩, a, ha, rfl⟩
      intro x hx
      rw [mem_arc n k a hk ha] at hx
      rw [mem_Icc]; omega
  rw [e, Finset.card_image_of_injOn, card_range]
  intro a ha b hb hab
  rw [mem_coe, mem_range] at ha hb
  rcases lt_trichotomy a b with h | h | h
  · exact absurd hab (arc_inj n k a b hk1 hk hb h)
  · exact h
  · exact absurd hab.symm (arc_inj n k b a hk1 hk ha h)

open scoped Classical in
lemma total (n k : ℕ) (hk : k < n) :
    #((powersetCard k (Icc 1 n) ×ˢ powersetCard k (Icc 1 n)).filter
      fun p => p.1 ≠ p.2 ∧ WeaklySeparated p.1 p.2) =
      2 * ∑ s ∈ Icc 1 (min k (n - k)), s * (n ! / ((k - s)! * (2 * s)! * (n - k - s)!)) := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun p : Finset ℕ × Finset ℕ => #(p.1 \ p.2))
    (t := Icc 1 (min k (n - k)))]
  · rw [mul_sum]
    apply sum_congr rfl
    intro s hs
    rw [mem_Icc] at hs
    have hs2 : s ≤ k ∧ s ≤ n - k := le_min_iff.1 hs.2
    have h := layer (Icc 1 n) k s hs.1 hs2.1
    rw [Nat.card_Icc, Nat.add_sub_cancel] at h
    rw [multi n k s hs2.1 (by omega)]
    rw [filter_filter]
    have e : (powersetCard k (Icc 1 n) ×ˢ powersetCard k (Icc 1 n)).filter
        (fun p => (p.1 ≠ p.2 ∧ WeaklySeparated p.1 p.2) ∧ #(p.1 \ p.2) = s) =
        (powersetCard k (Icc 1 n) ×ˢ powersetCard k (Icc 1 n)).filter
        (fun p => #(p.1 \ p.2) = s ∧ WeaklySeparated p.1 p.2) := by
      apply filter_congr
      rintro ⟨I, J⟩ _
      constructor
      · rintro ⟨⟨_, h1⟩, h2⟩; exact ⟨h2, h1⟩
      · rintro ⟨h2, h1⟩
        refine ⟨⟨?_, h1⟩, h2⟩
        rintro h3
        have h3' : I = J := h3
        subst h3'
        simp at h2
        omega
    rw [e, h]
    ring
  · rintro ⟨I, J⟩ h
    simp only [coe_filter, mem_product, mem_powersetCard, Set.mem_ofPred_eq] at h
    obtain ⟨⟨⟨hI, hIk⟩, hJ, hJk⟩, h1, _⟩ := h
    have c0 : #(I \ J) ≠ 0 := by
      intro h0
      rw [Finset.card_eq_zero, sdiff_eq_empty_iff_subset] at h0
      exact h1 (eq_of_subset_of_card_le h0 (by omega))
    have c1 := card_sdiff_add_card_inter I J
    have c2 : #((I \ J) ∪ J) = #(I \ J) + #J := Finset.card_union_of_disjoint sdiff_disjoint
    have c3 := card_le_card (union_subset (sdiff_subset.trans hI) hJ : (I \ J) ∪ J ⊆ Icc 1 n)
    rw [Nat.card_Icc] at c3
    simp only [coe_Icc, Set.mem_Icc]
    refine ⟨by omega, le_min (by omega) (by omega)⟩

open scoped Classical in
lemma pairs (n k : ℕ) :
    2 * pairCount n k = #((((powersetCard k (Icc 1 n)).filter fun I => ¬ IsCyclicInterval n k I) ×ˢ
      ((powersetCard k (Icc 1 n)).filter fun I => ¬ IsCyclicInterval n k I)).filter
      fun p => p.1 ≠ p.2 ∧ WeaklySeparated p.1 p.2) := by
  set P := (((powersetCard k (Icc 1 n)).filter fun I => ¬ IsCyclicInterval n k I) ×ˢ
      ((powersetCard k (Icc 1 n)).filter fun I => ¬ IsCyclicInterval n k I)).filter
      fun p => p.1 ≠ p.2 ∧ WeaklySeparated p.1 p.2 with hP
  have hmem : ∀ I J, (I, J) ∈ P ↔ I ≠ J ∧ Admissible n k I ∧ Admissible n k J ∧
      WeaklySeparated I J := by
    intro I J
    simp only [hP, mem_filter, mem_product, mem_powersetCard, Admissible]
    tauto
  have e : pairCount n k = #(P.image fun p => s(p.1, p.2)) := by
    unfold pairCount
    rw [← Set.ncard_coe_finset]
    congr 1
    ext p
    simp only [Set.mem_ofPred_eq, coe_image, Set.mem_image, mem_coe]
    constructor
    · rintro ⟨I, J, rfl, h⟩
      exact ⟨(I, J), (hmem I J).2 h, rfl⟩
    · rintro ⟨⟨I, J⟩, h, rfl⟩
      exact ⟨I, J, rfl, (hmem I J).1 h⟩
  rw [e, Finset.card_eq_sum_card_image (fun p : Finset ℕ × Finset ℕ => s(p.1, p.2)) P,
    sum_const_nat (m := 2)]
  · ring
  · intro q hq
    obtain ⟨⟨I, J⟩, h, rfl⟩ := mem_image.1 hq
    have h' := (hmem I J).1 h
    have e2 : P.filter (fun p => s(p.1, p.2) = s(I, J)) = {(I, J), (J, I)} := by
      ext ⟨A, B⟩
      simp only [mem_filter, mem_insert, mem_singleton, Sym2.eq_iff, Prod.mk.injEq]
      constructor
      · exact fun h => h.2
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨h, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨(hmem _ _).2 ⟨h'.1.symm, h'.2.2.1, h'.2.1, (ws_comm _ _).1 h'.2.2.2⟩,
            Or.inr ⟨rfl, rfl⟩⟩
    rw [e2, card_pair]
    intro h3
    exact h'.1 (Prod.mk.inj h3).1

open scoped Classical in
lemma final (n k : ℕ) (hk1 : 1 ≤ k) (hk : k < n) :
    (pairCount n k : ℤ) =
      ((∑ s ∈ Icc 1 (min k (n - k)), s * (n ! / ((k - s)! * (2 * s)! * (n - k - s)!)) : ℕ) : ℤ)
        - (n.choose 2 : ℤ) - (n : ℤ) * (n.choose k : ℤ) + (n : ℤ) ^ 2 := by
  have hp := pairs n k
  have ht := total n k hk
  have hc := card_cyc n k hk1 hk
  set K := powersetCard k (Icc 1 n) with hK
  set M := K.filter fun I => ¬ IsCyclicInterval n k I with hM
  have hKc : #K = n.choose k := by rw [hK, card_powersetCard, Nat.card_Icc, Nat.add_sub_cancel]
  have hMc : n + #M = #K := by
    rw [← hc]; exact card_filter_add_card_filter_not _
  have hMK : M ⊆ K := filter_subset _ _
  set T := (K ×ˢ K).filter fun p => p.1 ≠ p.2 ∧ WeaklySeparated p.1 p.2 with hT
  set P := (M ×ˢ M).filter fun p => p.1 ≠ p.2 ∧ WeaklySeparated p.1 p.2 with hP
  have hPT : P ⊆ T := filter_subset_filter _ (product_subset_product hMK hMK)
  have hO : M.offDiag ⊆ K.offDiag := offDiag_mono hMK
  have hws : ∀ I ∈ K, ∀ J ∈ K, I ∉ M → WeaklySeparated I J := by
    intro I hI J hJ hIM
    have h1 : IsCyclicInterval n k I := by
      by_contra h
      exact hIM (mem_filter.2 ⟨hI, h⟩)
    obtain ⟨a, ha, rfl⟩ := (cyc_iff n k hk I).1 h1
    exact arc_ws n k a hk ha J (mem_powersetCard.1 hJ).1
  have hd : T \ P = K.offDiag \ M.offDiag := by
    ext ⟨I, J⟩
    simp only [hT, hP, mem_sdiff, mem_filter, mem_product, mem_offDiag]
    constructor
    · tauto
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      have : WeaklySeparated I J := by
        by_cases hI : I ∈ M
        · by_cases hJ : J ∈ M
          · exact absurd ⟨hI, hJ, h3⟩ h4
          · exact (ws_comm _ _).1 (hws J h2 I h1 hJ)
        · exact hws I h1 J h2 hI
      tauto
  have c1 := card_sdiff_add_card_eq_card hPT
  have c2 := card_sdiff_add_card_eq_card hO
  rw [hd] at c1
  have o1 : #K.offDiag + #K = #K * #K := by
    rw [offDiag_card]; exact Nat.sub_add_cancel (Nat.le_mul_self _)
  have o2 : #M.offDiag + #M = #M * #M := by
    rw [offDiag_card]; exact Nat.sub_add_cancel (Nat.le_mul_self _)
  have hch : 2 * n.choose 2 + n = n * n := by
    rw [Nat.choose_two_right]
    have h2 : 2 * (n * (n - 1) / 2) = n * (n - 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
    rw [h2]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring
  rw [ht] at c1
  rw [← hp] at c1
  rw [← hKc]
  generalize (∑ s ∈ Icc 1 (min k (n - k)), s * (n ! / ((k - s)! * (2 * s)! * (n - k - s)!))) = Q at *
  zify at *
  rw [← hMc] at o1 ⊢
  have h2 : 2 * (pairCount n k : ℤ) =
      2 * ((Q : ℤ) - (n.choose 2 : ℤ) - (n : ℤ) * ((n : ℤ) + (#M : ℤ)) + (n : ℤ) ^ 2) := by
    linear_combination c1 - c2 - o1 + o2 + hch
  exact mul_left_cancel₀ two_ne_zero h2

end OMA.P_mo_381004_c2

theorem OMA.solution : type_of% @OMA.S_mo_381004_c2.main := by
  intro n k h1 h2
  exact OMA.P_mo_381004_c2.final n k h1 h2
