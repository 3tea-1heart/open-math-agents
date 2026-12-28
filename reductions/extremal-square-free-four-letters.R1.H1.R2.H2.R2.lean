import OMAReductions.R_extremal_square_free_four_letters_R1_H1_R2

/-!
# Counting one half of the square, in windows of 1024 gaps

Reduction extremal-square-free-four-letters.R1.H1.R2.H2.R2 of step
extremal-square-free-four-letters.R1.H1.R2.H2
Credit: @mklcnr

The target allows 1011 pairs (gap, letter) in 4096 gaps which complete no square of half-length at
most 32 but complete one of half-length `l` in `(32, 32768]`.

* `H1` (open): in a word of at most 4096 letters, a window of 1024 gaps has at most 79 such pairs
  with `l ≤ 1024` and the inserted letter in the FIRST half of the square.
* `H2`: at most 372 pairs in 4096 gaps are completed by some `l` in `(1024, 32768]`. This is proved
  below (`tail`), so the step can be closed with this lemma.

Reversing the word exchanges the two halves of a square (`rev_at`), so `H1` also bounds the pairs
with the inserted letter in the second half. In total `2 * 4 * 79 + 372 = 1004 ≤ 1011`.

Why this form. Reduction R1 of the same step bounds both halves together by 19 in windows of 128
gaps, and this is false: a word with 3675 letters has 20 such pairs (issue 393488). Short windows
suffer from end effects: for one half and 128 gaps the constant needed here would be 9, and a
search finds 11. For 1024 gaps the largest number found by the same kind of search is 53, with 79
allowed (30 with 39 allowed for 512 gaps). The search is heuristic and had not converged, so this
is evidence for `H1` and not a proof.

The bound 372, the tiling lemma and the lemmas on slices (`tilesUpper` to `sliceInsertGet`) are
taken from reduction R1, by @bigdegenenergy.
-/

namespace OMA.R_extremal_square_free_four_letters_R1_H1_R2_H2_R2

open OMA.S_extremal_square_free_four_letters (SquareFree)
open OMA.R_extremal_square_free_four_letters_R1 (sq_iff ins_get)
open OMA.R_extremal_square_free_four_letters_R1_H1_R2 (kill)

/-- First half, half-lengths in `(32, 1024]`: at most 79 pairs in 1024 consecutive gaps. -/
def H1 : Prop := ∀ w : List (Fin 4), SquareFree w → w.length ≤ 4096 →
  ∀ a : ℕ, a + 1024 ≤ w.length + 1 → ∀ S : Finset (ℕ × Fin 4),
    (∀ p ∈ S, a ≤ p.1 ∧ p.1 < a + 1024 ∧ (∀ l i : ℕ, 1 ≤ l → l ≤ 32 → ¬ (i + 2 * l ≤ w.length + 1 ∧ ∀ t, t < l →
      (w.take p.1 ++ p.2 :: w.drop p.1)[i + t]? = (w.take p.1 ++ p.2 :: w.drop p.1)[i + l + t]?)) ∧
    ∃ l i : ℕ, 32 < l ∧ l ≤ 1024 ∧ i ≤ p.1 ∧ p.1 < i + l ∧ (i + 2 * l ≤ w.length + 1 ∧ ∀ t, t < l →
      (w.take p.1 ++ p.2 :: w.drop p.1)[i + t]? = (w.take p.1 ++ p.2 :: w.drop p.1)[i + l + t]?)) → S.card ≤ 79

/-- Half-lengths in `(1024, 32768]`: at most 372 pairs in 4096 consecutive gaps. -/
def H2 : Prop := ∀ w : List (Fin 4), SquareFree w →
  ∀ a : ℕ, a + 4096 ≤ w.length + 1 → ∀ S : Finset (ℕ × Fin 4),
    (∀ p ∈ S, a ≤ p.1 ∧ p.1 < a + 4096 ∧ ∃ l i : ℕ, 1024 < l ∧ l ≤ 32768 ∧ (i + 2 * l ≤ w.length + 1 ∧ ∀ t, t < l →
      (w.take p.1 ++ p.2 :: w.drop p.1)[i + t]? = (w.take p.1 ++ p.2 :: w.drop p.1)[i + l + t]?)) → S.card ≤ 372

lemma tilesUpper (S : Finset (ℕ × Fin 4)) (a width k cap : ℕ)
    (hS : ∀ p ∈ S, a ≤ p.1 ∧ p.1 < a + k * width)
    (hcap : ∀ j < k,
      (S.filter fun p => a + j * width ≤ p.1 ∧ p.1 < a + (j + 1) * width).card ≤ cap) :
    S.card ≤ k * cap := by
  classical
  induction k generalizing S with
  | zero =>
    have h : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p hp => by
      have := hS p hp
      omega
    simp [h]
  | succ k ih =>
    let left := S.filter fun p => p.1 < a + k * width
    let right := S.filter fun p => a + k * width ≤ p.1
    have hsub (j : ℕ) (hj : j < k) :
        (left.filter fun p => a + j * width ≤ p.1 ∧
          p.1 < a + (j + 1) * width).card ≤ cap :=
      (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))).trans
        (hcap j (by omega))
    have hl := ih left (fun p hp =>
      ⟨(hS p (Finset.mem_filter.mp hp).1).1, (Finset.mem_filter.mp hp).2⟩) hsub
    have hr : right.card ≤ cap := by
      apply le_trans (Finset.card_le_card ?_) (hcap k (by omega))
      intro p hp
      obtain ⟨hpS, hpL⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨hpS, hpL, (hS p hpS).2⟩
    have hcover : S ⊆ left ∪ right := by
      intro p hp
      by_cases h : p.1 < a + k * width
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, by omega⟩)
    have hsum := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
    rw [Nat.succ_mul]
    omega

lemma avoidSquare (w : List (Fin 4)) (hw : SquareFree w) (i l : ℕ)
    (hl : 1 ≤ l) (hi : i + 2 * l ≤ w.length) :
    ¬ (∀ t, t < l → w[i + t]? = w[i + l + t]?) :=
  fun hs => hw i (Finset.mem_range.mpr (by omega)) l
    (Finset.mem_Icc.mpr ⟨hl, by omega⟩) hi ((sq_iff w i l).mpr hs)

lemma hitContains (w : List (Fin 4)) (hw : SquareFree w) (b : ℕ) (c : Fin 4)
    (hb : b ≤ w.length) (i l : ℕ) (hl : 1 ≤ l) (hi : i + 2 * l ≤ w.length + 1)
    (hs : ∀ t, t < l → (w.take b ++ c :: w.drop b)[i + t]? =
      (w.take b ++ c :: w.drop b)[i + l + t]?) :
    i ≤ b ∧ b < i + 2 * l := by
  constructor
  · by_contra! h
    apply avoidSquare w hw (i - 1) l hl (by omega)
    intro t ht
    have e := hs t ht
    rw [ins_get w b c hb, ins_get w b c hb, if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega)] at e
    convert e using 2 <;> omega
  · by_contra! h
    apply avoidSquare w hw i l hl (by omega)
    intro t ht
    have e := hs t ht
    rwa [ins_get w b c hb, ins_get w b c hb, if_pos (by omega), if_pos (by omega)] at e

lemma sliceGet (w : List (Fin 4)) (o size j : ℕ) (hj : j < size) :
    ((w.drop o).take size)[j]? = w[o + j]? := by
  rw [List.getElem?_take_of_lt hj, List.getElem?_drop]

lemma sliceFree (w : List (Fin 4)) (hw : SquareFree w) (o size : ℕ) :
    SquareFree ((w.drop o).take size) := by
  intro i _ l hl hi hs
  have hlen : ((w.drop o).take size).length = min size (w.length - o) := by simp
  have hpos := (Finset.mem_Icc.mp hl).1
  apply avoidSquare w hw (o + i) l hpos (by omega)
  intro t ht
  have e := (sq_iff _ _ _).mp hs t ht
  rw [sliceGet w o size _ (by omega), sliceGet w o size _ (by omega)] at e
  simpa [Nat.add_assoc] using e

lemma sliceInsertGet (w : List (Fin 4)) (o size b : ℕ) (c : Fin 4)
    (hlo : o ≤ b) (hhi : b ≤ w.length)
    (hb : b - o ≤ ((w.drop o).take size).length)
    (j : ℕ) (hj : j ≤ ((w.drop o).take size).length) :
    (((w.drop o).take size).take (b - o) ++
      c :: ((w.drop o).take size).drop (b - o))[j]? =
    (w.take b ++ c :: w.drop b)[o + j]? := by
  have hlen : ((w.drop o).take size).length ≤ size := by simp
  rw [ins_get _ _ _ hb, ins_get _ _ _ hhi]
  by_cases h₁ : j < b - o
  · rw [if_pos h₁, if_pos (by omega), sliceGet w o size j (by omega)]
  have h₁' : ¬ o + j < b := by omega
  rw [if_neg h₁, if_neg h₁']
  by_cases h₂ : j = b - o
  · have h₂' : o + j = b := by omega
    rw [if_pos h₂, if_pos h₂']
  · have h₂' : o + j ≠ b := by omega
    rw [if_neg h₂, if_neg h₂',
      sliceGet w o size _ (by omega), show o + (j - 1) = o + j - 1 by omega]

lemma localStep (h : H1) (w : List (Fin 4)) (hw : SquareFree w) (a : ℕ)
    (ha : a + 1024 ≤ w.length + 1) (S : Finset (ℕ × Fin 4))
    (hS : ∀ p ∈ S, a ≤ p.1 ∧ p.1 < a + 1024 ∧ (∀ l i : ℕ, 1 ≤ l → l ≤ 32 → ¬ (i + 2 * l ≤ w.length + 1 ∧ ∀ t, t < l →
      (w.take p.1 ++ p.2 :: w.drop p.1)[i + t]? = (w.take p.1 ++ p.2 :: w.drop p.1)[i + l + t]?)) ∧
    ∃ l i : ℕ, 32 < l ∧ l ≤ 1024 ∧ i ≤ p.1 ∧ p.1 < i + l ∧ (i + 2 * l ≤ w.length + 1 ∧ ∀ t, t < l →
      (w.take p.1 ++ p.2 :: w.drop p.1)[i + t]? = (w.take p.1 ++ p.2 :: w.drop p.1)[i + l + t]?)) : S.card ≤ 79 := by
  classical
  obtain ⟨o, ho⟩ : ∃ o, o = a - 1024 := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = (w.drop o).take 4096 := ⟨_, rfl⟩
  have hlen : v.length = min 4096 (w.length - o) := by simp [hv]
  have inj : Set.InjOn (fun p : ℕ × Fin 4 => (p.1 - o, p.2)) S := by
    intro p hp q hq e
    have h1 := (hS p hp).1
    have h2 := (hS q hq).1
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    exact Prod.ext (by omega) e2
  rw [← Finset.card_image_of_injOn inj]
  refine h v (hv ▸ sliceFree w hw o 4096) (by omega) (a - o) (by omega) _ fun q hq => ?_
  obtain ⟨⟨b, c⟩, hp, rfl⟩ := Finset.mem_image.1 hq
  obtain ⟨h1, h2, h3, l, i, h4, h5, h6, h7, h8, h9⟩ := hS _ hp
  simp only at h1 h2 h6 h7
  have e (j : ℕ) (hj : j ≤ v.length) : (v.take (b - o) ++ c :: v.drop (b - o))[j]? =
      (w.take b ++ c :: w.drop b)[o + j]? := by
    subst hv
    exact sliceInsertGet w o 4096 b c (by omega) (by omega) (by omega) j hj
  refine ⟨by simp only; omega, by simp only; omega, ?_, l, i - o, h4, h5, by simp only; omega,
    by simp only; omega, by omega, fun t ht => ?_⟩
  · rintro m j hm hm' ⟨hj, he⟩
    refine h3 m (o + j) hm hm' ⟨by omega, fun t ht => ?_⟩
    have := he t ht
    simp only at this ⊢
    rw [e _ (by omega), e _ (by omega)] at this
    simpa [Nat.add_assoc] using this
  · have := h9 t ht
    simp only at this ⊢
    rw [e _ (by omega), e _ (by omega), show o + (i - o + t) = i + t by omega,
      show o + (i - o + l + t) = i + l + t by omega]
    exact this

lemma wide (h : H1) (w : List (Fin 4)) (hw : SquareFree w) (a : ℕ)
    (ha : a + 4096 ≤ w.length + 1) (S : Finset (ℕ × Fin 4))
    (hS : ∀ p ∈ S, a ≤ p.1 ∧ p.1 < a + 4096 ∧ (∀ l i : ℕ, 1 ≤ l → l ≤ 32 → ¬ (i + 2 * l ≤ w.length + 1 ∧ ∀ t, t < l →
      (w.take p.1 ++ p.2 :: w.drop p.1)[i + t]? = (w.take p.1 ++ p.2 :: w.drop p.1)[i + l + t]?)) ∧
    ∃ l i : ℕ, 32 < l ∧ l ≤ 1024 ∧ i ≤ p.1 ∧ p.1 < i + l ∧ (i + 2 * l ≤ w.length + 1 ∧ ∀ t, t < l →
      (w.take p.1 ++ p.2 :: w.drop p.1)[i + t]? = (w.take p.1 ++ p.2 :: w.drop p.1)[i + l + t]?)) : S.card ≤ 316 := by
  have := tilesUpper S a 1024 4 79 (fun p hp => ⟨(hS p hp).1, (hS p hp).2.1⟩) fun j hj => by
    refine localStep h w hw (a + j * 1024) (by omega) _ fun p hp => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
    exact ⟨h2.1, by omega, (hS p h1).2.2⟩
  omega

lemma rev_get (w : List (Fin 4)) {j : ℕ} (hj : j < w.length) :
    w.reverse[j]? = w[w.length - 1 - j]? := List.getElem?_reverse hj

lemma rev_free (w : List (Fin 4)) (hw : SquareFree w) : SquareFree w.reverse := by
  intro i _ l hl hi hs
  rw [List.length_reverse] at hi
  have hpos := (Finset.mem_Icc.1 hl).1
  refine avoidSquare w hw (w.length - i - 2 * l) l hpos (by omega) fun t ht => ?_
  have e := (sq_iff _ _ _).1 hs (l - 1 - t) (by omega)
  rw [rev_get w (by omega), rev_get w (by omega)] at e
  rw [show w.length - 1 - (i + (l - 1 - t)) = w.length - i - 2 * l + l + t by omega,
    show w.length - 1 - (i + l + (l - 1 - t)) = w.length - i - 2 * l + t by omega] at e
  exact e.symm

lemma rev_ins (w : List (Fin 4)) {g : ℕ} (hg : g ≤ w.length) (c : Fin 4) {j : ℕ}
    (hj : j ≤ w.length) :
    (w.reverse.take (w.length - g) ++ c :: w.reverse.drop (w.length - g))[j]? =
      (w.take g ++ c :: w.drop g)[w.length - j]? := by
  rw [ins_get _ _ _ (by rw [List.length_reverse]; omega), ins_get _ _ _ hg]
  rcases Nat.lt_trichotomy j (w.length - g) with h | h | h
  · rw [if_pos h, if_neg (by omega), if_neg (by omega), rev_get w (by omega)]
    congr 1
    omega
  · rw [if_neg (by omega), if_pos h, if_neg (by omega), if_pos (by omega)]
  · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), rev_get w (by omega)]
    congr 1
    omega

lemma rev_at (w : List (Fin 4)) {g : ℕ} (hg : g ≤ w.length) (c : Fin 4) {l i : ℕ}
    (hi : i + 2 * l ≤ w.length + 1) :
    ((w.length + 1 - i - 2 * l) + 2 * l ≤ w.reverse.length + 1 ∧ ∀ t, t < l →
      (w.reverse.take (w.length - g) ++ c :: w.reverse.drop (w.length - g))[(w.length + 1 - i - 2 * l) + t]? = (w.reverse.take (w.length - g) ++ c :: w.reverse.drop (w.length - g))[(w.length + 1 - i - 2 * l) + l + t]?) ↔ (i + 2 * l ≤ w.length + 1 ∧ ∀ t, t < l →
      (w.take g ++ c :: w.drop g)[i + t]? = (w.take g ++ c :: w.drop g)[i + l + t]?) := by
  constructor
  · rintro ⟨-, h⟩
    refine ⟨hi, fun t ht => ?_⟩
    have e := h (l - 1 - t) (by omega)
    rw [rev_ins w hg c (by omega), rev_ins w hg c (by omega)] at e
    rw [show w.length - (w.length + 1 - i - 2 * l + (l - 1 - t)) = i + l + t by omega,
      show w.length - (w.length + 1 - i - 2 * l + l + (l - 1 - t)) = i + t by omega] at e
    exact e.symm
  · rintro ⟨-, h⟩
    refine ⟨by rw [List.length_reverse]; omega, fun t ht => ?_⟩
    have e := h (l - 1 - t) (by omega)
    rw [rev_ins w hg c (by omega), rev_ins w hg c (by omega),
      show w.length - (w.length + 1 - i - 2 * l + t) = i + l + (l - 1 - t) by omega,
      show w.length - (w.length + 1 - i - 2 * l + l + t) = i + (l - 1 - t) by omega]
    exact e.symm

/-- The same bound when the inserted letter is in the second half. -/
lemma wideRight (h : H1) (w : List (Fin 4)) (hw : SquareFree w) (a : ℕ)
    (ha : a + 4096 ≤ w.length + 1) (S : Finset (ℕ × Fin 4))
    (hS : ∀ p ∈ S, a ≤ p.1 ∧ p.1 < a + 4096 ∧ (∀ l i, 1 ≤ l → l ≤ 32 → ¬ (i + 2 * l ≤ w.length + 1 ∧ ∀ t, t < l →
      (w.take p.1 ++ p.2 :: w.drop p.1)[i + t]? = (w.take p.1 ++ p.2 :: w.drop p.1)[i + l + t]?)) ∧
      ∃ l i, 32 < l ∧ l ≤ 1024 ∧ i + l ≤ p.1 ∧ p.1 < i + 2 * l ∧ (i + 2 * l ≤ w.length + 1 ∧ ∀ t, t < l →
      (w.take p.1 ++ p.2 :: w.drop p.1)[i + t]? = (w.take p.1 ++ p.2 :: w.drop p.1)[i + l + t]?)) :
    S.card ≤ 316 := by
  classical
  have inj : Set.InjOn (fun p : ℕ × Fin 4 => (w.length - p.1, p.2)) S := by
    intro p hp q hq e
    have h1 := (hS p hp).2.1
    have h2 := (hS q hq).2.1
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    exact Prod.ext (by omega) e2
  rw [← Finset.card_image_of_injOn inj]
  refine wide h w.reverse (rev_free w hw) (w.length + 1 - a - 4096)
    (by rw [List.length_reverse]; omega) _ fun q hq => ?_
  obtain ⟨⟨g, c⟩, hp, rfl⟩ := Finset.mem_image.1 hq
  obtain ⟨h1, h2, h3, l, i, h4, h5, h6, h7, h8⟩ := hS _ hp
  simp only at h1 h2 h6 h7
  have hi := h8.1
  refine ⟨by simp only; omega, by simp only; omega, ?_, l, w.length + 1 - i - 2 * l, h4, h5,
    by simp only; omega, by simp only; omega, (rev_at w (by omega) c hi).2 h8⟩
  intro m j hm hm' hj
  have hj' := hj.1
  rw [List.length_reverse] at hj'
  refine h3 m (w.length + 1 - j - 2 * m) hm hm' ((rev_at w (by omega) c (by omega)).1 ?_)
  rwa [show w.length + 1 - (w.length + 1 - j - 2 * m) - 2 * m = j by omega]

/-- One dyadic scale on 4096 gaps. -/
lemma dyadic (w : List (Fin 4)) (hw : SquareFree w) (a m k : ℕ) (hm : 1 ≤ m)
    (hk : k * (2 * m) = 4096) (ha : a + 4096 ≤ w.length + 1) (S : Finset (ℕ × Fin 4))
    (hS : ∀ p ∈ S, a ≤ p.1 ∧ p.1 < a + 4096 ∧ ∃ l i : ℕ, 8 * m < l ∧ l ≤ 16 * m ∧ (i + 2 * l ≤ w.length + 1 ∧ ∀ t, t < l →
      (w.take p.1 ++ p.2 :: w.drop p.1)[i + t]? = (w.take p.1 ++ p.2 :: w.drop p.1)[i + l + t]?)) :
    S.card ≤ k * 12 := by
  refine tilesUpper S a (2 * m) k 12 (fun p hp => ?_) fun j hj => ?_
  · rw [hk]
    exact ⟨(hS p hp).1, (hS p hp).2.1⟩
  · have hj' : (j + 1) * (2 * m) ≤ 4096 := hk ▸ Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, one_mul] at hj' ⊢
    refine kill w hw (a + j * (2 * m)) m hm (by omega) _ fun p hp => ?_
    obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hp
    obtain ⟨-, -, l, i, h4, h5, h6, h7⟩ := hS p h1
    exact ⟨h2, by omega, i, l, h4, h5, h6, h7⟩

/-- The second hypothesis holds. -/
lemma tail : H2 := by
  classical
  intro w hw a ha S hS
  let F : ℕ → Finset (ℕ × Fin 4) := fun m => S.filter fun p =>
    ∃ l i : ℕ, 8 * m < l ∧ l ≤ 16 * m ∧ (i + 2 * l ≤ w.length + 1 ∧ ∀ t, t < l →
      (w.take p.1 ++ p.2 :: w.drop p.1)[i + t]? = (w.take p.1 ++ p.2 :: w.drop p.1)[i + l + t]?)
  have hF (m k : ℕ) (hm : 1 ≤ m) (hk : k * (2 * m) = 4096) : (F m).card ≤ k * 12 := by
    refine dyadic w hw a m k hm hk ha (F m) fun p hp => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
    exact ⟨(hS p h1).1, (hS p h1).2.1, h2⟩
  have cover : S ⊆ F 128 ∪ F 256 ∪ F 512 ∪ F 1024 ∪ F 2048 := by
    intro p hp
    obtain ⟨-, -, l, i, h1, h2, h3⟩ := hS p hp
    have key (m : ℕ) (h4 : 8 * m < l) (h5 : l ≤ 16 * m) : p ∈ F m :=
      Finset.mem_filter.2 ⟨hp, l, i, h4, h5, h3⟩
    simp only [Finset.mem_union]
    rcases Nat.lt_or_ge 2048 l with g1 | g1
    · rcases Nat.lt_or_ge 4096 l with g2 | g2
      · rcases Nat.lt_or_ge 8192 l with g3 | g3
        · rcases Nat.lt_or_ge 16384 l with g4 | g4
          · exact Or.inr (key 2048 (by omega) (by omega))
          · exact Or.inl (Or.inr (key 1024 (by omega) (by omega)))
        · exact Or.inl (Or.inl (Or.inr (key 512 (by omega) (by omega))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr (key 256 (by omega) (by omega)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (key 128 (by omega) (by omega)))))
  have b1 := hF 128 16 (by norm_num) (by norm_num)
  have b2 := hF 256 8 (by norm_num) (by norm_num)
  have b3 := hF 512 4 (by norm_num) (by norm_num)
  have b4 := hF 1024 2 (by norm_num) (by norm_num)
  have b5 := hF 2048 1 (by norm_num) (by norm_num)
  have u0 := Finset.card_le_card cover
  have u1 := Finset.card_union_le (F 128 ∪ F 256 ∪ F 512 ∪ F 1024) (F 2048)
  have u2 := Finset.card_union_le (F 128 ∪ F 256 ∪ F 512) (F 1024)
  have u3 := Finset.card_union_le (F 128 ∪ F 256) (F 512)
  have u4 := Finset.card_union_le (F 128) (F 256)
  omega

theorem main : H1 → H2 → OMA.R_extremal_square_free_four_letters_R1_H1_R2.H2 := by
  classical
  intro h h2 w hw a ha
  suffices key : ∀ G : Finset (ℕ × Fin 4), (∀ p ∈ G, p.1 ≤ w.length ∧ a ≤ p.1 ∧ p.1 < a + 4096 ∧
      (∀ l i, 1 ≤ l → l ≤ 32 → ¬ (i + 2 * l ≤ w.length + 1 ∧ ∀ t, t < l →
      (w.take p.1 ++ p.2 :: w.drop p.1)[i + t]? = (w.take p.1 ++ p.2 :: w.drop p.1)[i + l + t]?)) ∧ ∃ l i, 32 < l ∧ l ≤ 32768 ∧ (i + 2 * l ≤ w.length + 1 ∧ ∀ t, t < l →
      (w.take p.1 ++ p.2 :: w.drop p.1)[i + t]? = (w.take p.1 ++ p.2 :: w.drop p.1)[i + l + t]?)) →
      G.card ≤ 1004 by
    refine (key _ fun p hp => ?_).trans (by norm_num)
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    obtain ⟨⟨h1, -⟩, h2, h3, h4, i, l, h5, h6, h7, h8⟩ := hp
    exact ⟨by omega, h2, h3, fun l i hl hl' e => h4 i l hl hl' e.1 e.2, l, i, h5, h6, h7, h8⟩
  intro G mem
  let A := G.filter fun p => ∃ l i, 32 < l ∧ l ≤ 1024 ∧ i ≤ p.1 ∧ p.1 < i + l ∧ (i + 2 * l ≤ w.length + 1 ∧ ∀ t, t < l →
      (w.take p.1 ++ p.2 :: w.drop p.1)[i + t]? = (w.take p.1 ++ p.2 :: w.drop p.1)[i + l + t]?)
  let B := G.filter fun p => ∃ l i, 32 < l ∧ l ≤ 1024 ∧ i + l ≤ p.1 ∧ p.1 < i + 2 * l ∧ (i + 2 * l ≤ w.length + 1 ∧ ∀ t, t < l →
      (w.take p.1 ++ p.2 :: w.drop p.1)[i + t]? = (w.take p.1 ++ p.2 :: w.drop p.1)[i + l + t]?)
  let T := G.filter fun p => ∃ l i, 1024 < l ∧ l ≤ 32768 ∧ (i + 2 * l ≤ w.length + 1 ∧ ∀ t, t < l →
      (w.take p.1 ++ p.2 :: w.drop p.1)[i + t]? = (w.take p.1 ++ p.2 :: w.drop p.1)[i + l + t]?)
  have hA : A.card ≤ 316 := wide h w hw a ha A fun p hp => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
    obtain ⟨-, m1, m2, m3, -⟩ := mem p h1
    exact ⟨m1, m2, m3, h2⟩
  have hB : B.card ≤ 316 := wideRight h w hw a ha B fun p hp => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
    obtain ⟨-, m1, m2, m3, -⟩ := mem p h1
    exact ⟨m1, m2, m3, h2⟩
  have hT : T.card ≤ 372 := h2 w hw a ha T fun p hp => by
    obtain ⟨h1, h3⟩ := Finset.mem_filter.1 hp
    obtain ⟨-, m1, m2, -, -⟩ := mem p h1
    exact ⟨m1, m2, h3⟩
  have cover : G ⊆ A ∪ B ∪ T := by
    intro p hp
    obtain ⟨m0, -, -, -, l, i, h1, h2, h3⟩ := mem p hp
    obtain ⟨h4, h5⟩ := hitContains w hw p.1 p.2 m0 i l (by omega) h3.1 h3.2
    simp only [Finset.mem_union]
    rcases Nat.lt_or_ge 1024 l with h6 | h6
    · exact Or.inr (Finset.mem_filter.2 ⟨hp, l, i, h6, h2, h3⟩)
    · rcases Nat.lt_or_ge p.1 (i + l) with h7 | h7
      · exact Or.inl (Or.inl (Finset.mem_filter.2 ⟨hp, l, i, h1, h6, h4, h7, h3⟩))
      · exact Or.inl (Or.inr (Finset.mem_filter.2 ⟨hp, l, i, h1, h6, h7, h5, h3⟩))
  have u1 := Finset.card_le_card cover
  have u2 := Finset.card_union_le (A ∪ B) T
  have u3 := Finset.card_union_le A B
  omega

end OMA.R_extremal_square_free_four_letters_R1_H1_R2_H2_R2
