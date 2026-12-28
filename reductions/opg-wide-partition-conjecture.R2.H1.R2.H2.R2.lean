import OMAReductions.R_opg_wide_partition_conjecture_R2_H1_R2
import Mathlib

-- Credit: @kumagi
-- Source: reductions/opg-wide-partition-conjecture.R2.lean (Hall counting method)
-- Credit: @Air-crypto
/-!
# Extending a Latin diagram by one largest row

The common forbidden symbols for a set of columns form a rectangle.
Two separate row counts bound its dimensions. This generalizes the Hall
counting method in the ancestor reduction opg-wide-partition-conjecture.R2
from its repeated minimum staircase to an arbitrary lower diagram.
-/

namespace OMA.R_opg_wide_partition_conjecture_R2_H1_R2_H2_R2

open OMA.S_opg_wide_partition_conjecture Finset

lemma decreasing (m : Multiset ℕ) : Antitone (rowLen m) := by
  intro i j hij
  let l := sortedParts m
  have hp : l.Pairwise (· ≥ ·) := Multiset.pairwise_sort _ _
  change l.getD j 0 ≤ l.getD i 0
  by_cases hj : j < l.length
  · have hi := lt_of_le_of_lt hij hj
    rw [List.getD_eq_get _ _ ⟨j,hj⟩, List.getD_eq_get _ _ ⟨i,hi⟩]
    exact hp.rel_get_of_le (show (⟨i, hi⟩ : Fin l.length) ≤ ⟨j, hj⟩ from hij)
  · rw [List.getD_eq_default _ _ (by omega : l.length ≤ j)]
    exact Nat.zero_le _

/-- An injection into rows reaching height a forces the last required row to reach a. -/
lemma row_bound {α : Type} {s : Finset α} (hs : s.Nonempty)
    {m : Multiset ℕ} {a : ℕ} (f : α → ℕ)
    (hi : Set.InjOn f s) (hf : ∀ x ∈ s, a ≤ rowLen m (f x)) :
    a ≤ rowLen m (s.card - 1) := by
  by_contra! h
  have hsub : Set.MapsTo f s (range (s.card - 1)) := by
    intro x hx
    apply mem_range.mpr
    by_contra! hx'
    exact h.not_ge ((hf x hx).trans (decreasing m hx'))
  have hle := card_le_card_of_injOn f hsub hi
  rw [card_range] at hle
  have := card_pos.mpr hs
  omega

/-- Each completely occupied rectangle simultaneously forces two conjugate bounds. -/
lemma cross {m : Multiset ℕ} {w : ℕ} {T : ℕ → ℕ → ℕ}
    (hr : (∀ i : ℕ, (∀ j < rowLen m i, T i j ∈ Icc 1 (rowLen m i)) ∧
      Set.InjOn (T i) (Set.Iio (rowLen m i))))
    {J : Finset (Fin w)} {B : Finset ℕ} (hj : J.Nonempty) (hb : B.Nonempty)
    (hB : B ⊆ Icc 1 w)
    (h : ∀ j ∈ J, ∀ b ∈ B, ∃ i, j.val < rowLen m i ∧ T i j.val = b) :
    B.card ≤ rowLen m (J.card - 1) ∧ J.card ≤ rowLen m (B.card - 1) := by
  classical
  let b := B.max' hb
  let j := J.max' hj
  have hbc : B.card ≤ b := by
    have hsub : B ⊆ Icc 1 b := fun a ha =>
      mem_Icc.mpr ⟨(mem_Icc.mp (hB ha)).1, le_max' _ _ ha⟩
    simpa using card_le_card hsub
  have hjc : J.card ≤ j.val + 1 := by
    have hsub : Set.MapsTo (Fin.val : Fin w → ℕ) J (range (j.val + 1)) := by
      intro x hx
      exact mem_range.mpr (Nat.lt_succ_of_le (show x ≤ j from le_max' _ _ hx))
    simpa using card_le_card_of_injOn Fin.val hsub Fin.val_injective.injOn
  constructor
  · choose! f hf he using fun x hx => h x hx b (max'_mem _ hb)
    refine row_bound hj f ?_ (fun x hx => hbc.trans ?_)
    · intro x hx y hy hxy
      have hy' := hf y hy
      have he' := he y hy
      rw [← hxy] at hy' he'
      exact Fin.ext ((hr _).2 (hf x hx) hy' ((he x hx).trans he'.symm))
    · exact (he x hx) ▸ (mem_Icc.mp ((hr _).1 _ (hf x hx))).2
  · choose! f hf he using fun a ha => h j (max'_mem _ hj) a ha
    refine row_bound hb f ?_ (fun a ha => hjc.trans (hf a ha))
    intro x hx y hy heq
    exact (he x hx).symm.trans (by rw [heq]; exact he y hy)

/-- The common complement of usable symbols controls the Hall deficit. -/
lemma hall_bound {m : Multiset ℕ} {w e : ℕ} {T : ℕ → ℕ → ℕ}
    (bound : ∀ (J : Finset (Fin w)) (B : Finset ℕ), B ⊆ Icc 1 w →
        (∀ j ∈ J, ∀ b ∈ B, ∃ i, j.val < rowLen m i ∧ T i j.val = b) →
        J.card + B.card ≤ w + e)
    (A : Fin w → Finset ℕ)
    (ha : ∀ j b, b ∈ A j ↔ b ∈ Icc 1 w ∧ ∀ i, j.val < rowLen m i → T i j.val ≠ b)
    (J : Finset (Fin w)) : J.card ≤ (J.biUnion A).card + e := by
  let B := Icc 1 w \ J.biUnion A
  have hsub : J.biUnion A ⊆ Icc 1 w := by
    intro b hb
    obtain ⟨j, _, h⟩ := mem_biUnion.mp hb
    exact ((ha j b).mp h).1
  have hb : B.card = w - (J.biUnion A).card := by
    simp [B, card_sdiff_of_subset hsub]
  have block : ∀ j ∈ J, ∀ b ∈ B, ∃ i, j.val < rowLen m i ∧ T i j.val = b := by
    intro j hj b hB
    obtain ⟨hp, hn⟩ := mem_sdiff.mp hB
    by_contra! hbad
    exact hn (mem_biUnion.mpr ⟨j, hj, (ha j b).mpr ⟨hp, hbad⟩⟩)
  have h := bound J B sdiff_subset block
  omega

/-- Shrink a rectangle to the first forbidden sum. This test no longer refers
to a particular filling. -/
lemma shape_test {m : Multiset ℕ} {w e : ℕ} {T : ℕ → ℕ → ℕ}
    (hr : (∀ i : ℕ, (∀ j < rowLen m i, T i j ∈ Icc 1 (rowLen m i)) ∧
      Set.InjOn (T i) (Set.Iio (rowLen m i))))
    (no : ¬ ∃ c d : ℕ, 0 < c ∧ 0 < d ∧ c + d = w + e + 1 ∧
      d ≤ rowLen m (c - 1) ∧ c ≤ rowLen m (d - 1)) :
    ∀ (J : Finset (Fin w)) (B : Finset ℕ), B ⊆ Icc 1 w →
        (∀ j ∈ J, ∀ b ∈ B, ∃ i, j.val < rowLen m i ∧ T i j.val = b) →
        J.card + B.card ≤ w + e := by
  intro J B hb h
  have hb' : B.card ≤ w := by simpa using card_le_card hb
  have hj' : J.card ≤ w := by simpa using card_le_univ J
  by_contra! hgt
  have hjn : J.Nonempty := card_pos.mp (by omega)
  have hbn : B.Nonempty := card_pos.mp (by omega)
  obtain ⟨h₁, h₂⟩ := cross hr hjn hbn hb h
  apply no
  refine ⟨w + e + 1 - B.card, B.card, by omega, by omega, by omega,
    h₁.trans (decreasing m (by omega)), ?_⟩
  omega

/-- A cap of w+1 permits a single dummy symbol 0. Injectivity makes it
available to at most one column, even though every column may request it. -/
lemma near_row {m : Multiset ℕ} {w : ℕ} {T : ℕ → ℕ → ℕ}
    (bound : ∀ (J : Finset (Fin w)) (B : Finset ℕ), B ⊆ Icc 1 w →
        (∀ j ∈ J, ∀ b ∈ B, ∃ i, j.val < rowLen m i ∧ T i j.val = b) →
        J.card + B.card ≤ w + 1) :
    ∃ f : Fin w → ℕ, Function.Injective f ∧
      ∀ j, f j ≤ w ∧ (f j ≠ 0 → ∀ i, j.val < rowLen m i → T i j.val ≠ f j) := by
  classical
  let A (j : Fin w) := (Icc 1 w).filter (fun b => ∀ i, j.val < rowLen m i → T i j.val ≠ b)
  let D (j : Fin w) := insert 0 (A j)
  have hall : ∀ J : Finset (Fin w), J.card ≤ (J.biUnion D).card := by
    intro J
    by_cases hn : J.Nonempty
    · have h := hall_bound (e := 1) bound A (fun _ _ => mem_filter) J
      have hzero : 0 ∉ J.biUnion A := by
        intro hz
        obtain ⟨j, _, hj⟩ := mem_biUnion.mp hz
        have := (mem_Icc.mp (mem_filter.mp hj).1).1
        omega
      have hsub' : insert 0 (J.biUnion A) ⊆ J.biUnion D := by
        intro b hn'
        rcases mem_insert.mp hn' with rfl | hr
        · obtain ⟨j, hj⟩ := hn
          exact mem_biUnion.mpr ⟨j, hj, mem_insert_self _ _⟩
        · obtain ⟨j, hj, hbj⟩ := mem_biUnion.mp hr
          exact mem_biUnion.mpr ⟨j, hj, mem_insert_of_mem hbj⟩
      have hle := card_le_card hsub'
      rw [card_insert_of_notMem hzero] at hle
      omega
    · simp [not_nonempty_iff_eq_empty.mp hn]
  obtain ⟨f, hi, hf⟩ := (all_card_le_biUnion_card_iff_existsInjective' D).mp hall
  refine ⟨f, hi, fun j => ?_⟩
  rcases mem_insert.mp (hf j) with hz | ha
  · simp [hz]
  · exact ⟨(mem_Icc.mp (mem_filter.mp ha).1).2, fun _ => (mem_filter.mp ha).2⟩

lemma glue {m : Multiset ℕ} {w : ℕ} (hw : ∀ a ∈ m, a ≤ w) (T : ℕ → ℕ → ℕ)
    (hr : (∀ i : ℕ, (∀ j < rowLen m i, T i j ∈ Icc 1 (rowLen m i)) ∧
      Set.InjOn (T i) (Set.Iio (rowLen m i))))
    (hc : (∀ i i' j : ℕ, i ≠ i' → j < rowLen m i → j < rowLen m i' → T i j ≠ T i' j))
    (f : Fin w → ℕ) (hf : Function.Injective f)
    (ha : ∀ j, f j ∈ Icc 1 w ∧ ∀ i, j.val < rowLen m i → T i j.val ≠ f j) :
    IsLatin (w ::ₘ m) := by
  have hs : sortedParts (w ::ₘ m) = w :: sortedParts m :=
    Multiset.sort_cons _ _ _ hw
  have hzero : rowLen (w ::ₘ m) 0 = w := by simp [rowLen, hs]
  have hsucc (i : ℕ) : rowLen (w ::ₘ m) (i+1) = rowLen m i := by
    simp only [rowLen, hs, List.getD_cons_succ]
  let g (j : ℕ) := if h : j < w then f ⟨j,h⟩ else 0
  have havoid (i j : ℕ) (hj : j < w) (hi : j < rowLen m i) : T i j ≠ g j := by
    dsimp [g]
    rw [dif_pos hj]
    exact (ha ⟨j,hj⟩).2 i hi
  refine ⟨fun i => Nat.casesOn i g T, ?_, ?_⟩
  · rintro (_ | i)
    · rw [hzero]
      constructor
      · intro j hj
        change g j ∈ _
        simp only [g, dif_pos hj]
        exact (ha ⟨j,hj⟩).1
      · intro j hj k hk he
        change g j = g k at he
        simp only [g, dif_pos (show j < w from hj), dif_pos (show k < w from hk)] at he
        exact congrArg Fin.val (hf he)
    · rw [hsucc]
      exact hr i
  · rintro (_ | i) (_ | k) j hne hj hk
    · exact (hne rfl).elim
    · rw [hzero] at hj
      rw [hsucc] at hk
      exact (havoid k j hj hk).symm
    · rw [hsucc] at hj
      rw [hzero] at hk
      exact havoid i j hk hj
    · rw [hsucc] at hj hk
      exact hc i k j (by omega) hj hk

/-- Hall's theorem for an additional row, with the lower tableau kept intact. -/
lemma extend {m : Multiset ℕ} {w : ℕ} (hw : ∀ a ∈ m, a ≤ w) (T : ℕ → ℕ → ℕ)
    (hr : (∀ i : ℕ, (∀ j < rowLen m i, T i j ∈ Icc 1 (rowLen m i)) ∧
      Set.InjOn (T i) (Set.Iio (rowLen m i))))
    (hc : (∀ i i' j : ℕ, i ≠ i' → j < rowLen m i → j < rowLen m i' → T i j ≠ T i' j))
    (bound : ∀ (J : Finset (Fin w)) (B : Finset ℕ), B ⊆ Icc 1 w →
        (∀ j ∈ J, ∀ b ∈ B, ∃ i, j.val < rowLen m i ∧ T i j.val = b) →
        J.card + B.card ≤ w) : IsLatin (w ::ₘ m) := by
  classical
  let A (j : Fin w) := (Icc 1 w).filter (fun b => ∀ i, j.val < rowLen m i → T i j.val ≠ b)
  have hall : ∀ J : Finset (Fin w), J.card ≤ (J.biUnion A).card := by
    intro J
    simpa using hall_bound (e := 0) bound A (fun _ _ => mem_filter) J
  obtain ⟨f, hf, ha⟩ := (all_card_le_biUnion_card_iff_existsInjective' A).mp hall
  exact glue hw T hr hc f hf (fun j => mem_filter.mp (ha j))

/-- Free the unused symbol in the hole's column by one transposition in a
lower row. Its old symbol moves into the hole's column, and the unused
symbol cannot interfere with any already matched column of the new row. -/
lemma swap_finish {m : Multiset ℕ} {w : ℕ} (hw : ∀ a ∈ m, a ≤ w)
    (T : ℕ → ℕ → ℕ) (hr : (∀ i : ℕ, (∀ j < rowLen m i, T i j ∈ Icc 1 (rowLen m i)) ∧
      Set.InjOn (T i) (Set.Iio (rowLen m i))))
    (hc : (∀ i i' j : ℕ, i ≠ i' → j < rowLen m i → j < rowLen m i' → T i j ≠ T i' j))
    (f : Fin w → ℕ) (hf : Function.Injective f)
    (ha : ∀ j, f j ≤ w ∧ (f j ≠ 0 → ∀ i, j.val < rowLen m i → T i j.val ≠ f j))
    (j : Fin w) (hz : f j = 0) (b : ℕ) (hb : b ∈ Icc 1 w) (hmiss : ∀ x, f x ≠ b)
    (i k : ℕ) (hj : j.val < rowLen m i) (hk : k < rowLen m i)
    (hne : k ≠ j.val) (he : T i j.val = b)
    (h1 : ∀ r, r ≠ i → j.val < rowLen m r → T r j.val ≠ T i k)
    (h2 : ∀ r, r ≠ i → k < rowLen m r → T r k ≠ b) :
    IsLatin (w ::ₘ m) := by
  let s := Equiv.swap j.val k
  have hs (x : ℕ) (hx : x < rowLen m i) : s x < rowLen m i := by
    by_cases h : x = j.val
    · simpa [h, s] using hk
    by_cases h' : x = k
    · simpa [h', s] using hj
    rwa [show s x = x from Equiv.swap_apply_of_ne_of_ne h h']
  let U (r x : ℕ) := if r = i then T i (s x) else T r x
  let g (x : Fin w) := if x = j then b else f x
  have col (r x : ℕ) (hr' : r ≠ i) (hi : x < rowLen m i) (hx : x < rowLen m r) :
      T r x ≠ T i (s x) := by
    by_cases h : x = j.val
    · simpa [h, s] using h1 r hr' (h ▸ hx)
    by_cases h' : x = k
    · simpa [h', s, he] using h2 r hr' (h' ▸ hx)
    rw [show s x = x from Equiv.swap_apply_of_ne_of_ne h h']
    exact hc _ _ _ hr' hx hi
  refine glue hw U ?_ ?_ g ?_ ?_
  · intro r
    by_cases h : r = i
    · subst r
      simp only [U, if_true]
      refine ⟨fun x hx => (hr i).1 _ (hs x hx), ?_⟩
      intro x hx y hy hxy
      exact s.injective ((hr i).2 (hs x hx) (hs y hy) hxy)
    · simpa [U, h] using hr r
  · intro r t x hrt hx hy
    by_cases h : r = i
    · subst r
      simpa [U, hrt.symm] using (col t x hrt.symm hx hy).symm
    by_cases h' : t = i
    · subst t
      simpa [U, h] using col r x h hy hx
    simpa [U, h, h'] using hc r t x hrt hx hy
  · intro x y hxy
    by_cases h : x = j <;> by_cases h' : y = j
    · exact h.trans h'.symm
    · exact ((hmiss y) (by simpa [g, h, h'] using hxy.symm)).elim
    · exact ((hmiss x) (by simpa [g, h, h'] using hxy)).elim
    · exact hf (by simpa [g, h, h'] using hxy)
  · intro x
    by_cases h : x = j
    · subst x
      refine ⟨by simpa [g] using hb, ?_⟩
      intro r hx
      by_cases h : r = i
      · have hn : T i k ≠ T i j.val := fun eq => hne ((hr i).2 hk hj eq)
        simpa [U, h, g, s, he] using hn
      · simpa [U, h, g, he] using hc _ _ _ h hx hj
    have hn : f x ≠ 0 := fun h0 => h (hf (h0.trans hz.symm))
    simp only [g, if_neg h]
    refine ⟨mem_Icc.mpr ⟨by omega, (ha x).1⟩, ?_⟩
    intro r hx
    by_cases hr' : r = i
    · subst r
      by_cases hv : x.val = k
      · simpa [U, s, hv, he] using (hmiss x).symm
      have eq : s x.val = x.val := Equiv.swap_apply_of_ne_of_ne (fun e => h (Fin.ext e)) hv
      simpa [U, eq] using (ha x).2 hn i hx
    simpa [U, hr'] using (ha x).2 hn r hx

/-- Work up the sorted list so that each step only adds one largest row. -/
lemma grow (lam : Multiset ℕ)
    (step : ∀ w m, (w ::ₘ m) ≤ lam → (∀ a ∈ m, a ≤ w) →
      IsLatin m → IsLatin (w ::ₘ m)) : IsLatin lam := by
  suffices h : ∀ l : List ℕ, l.Pairwise (· ≥ ·) → (l : Multiset ℕ) ≤ lam →
      IsLatin (l : Multiset ℕ) by
    have hs : (sortedParts lam : Multiset ℕ) = lam := Multiset.sort_eq _ _
    exact hs ▸ h (sortedParts lam) (Multiset.pairwise_sort _ _) hs.le
  intro l
  induction l with
  | nil =>
    intro _ _
    refine ⟨fun _ _ => 0, ?_, ?_⟩
    · intro i
      simp [rowLen, sortedParts, Set.InjOn, List.getD]
    · simp [rowLen, sortedParts, List.getD]
  | cons w l ih =>
    intro hsort hsub
    obtain ⟨hw, hl⟩ := List.pairwise_cons.mp hsort
    apply step w l hsub (by simpa using hw)
    exact ih hl ((Multiset.le_cons_self _ _).trans hsub)

/-- Tightness pins the dummy column and missing symbol inside the rectangle. -/
lemma locate {w : ℕ} {J : Finset (Fin w)} {B : Finset ℕ} (hb : B ⊆ Icc 1 w)
    (ht : J.card + B.card = w + 1) (f : Fin w → ℕ) (hf : Function.Injective f)
    (hbound : ∀ j, f j ≤ w) (hdis : ∀ j ∈ J, f j ∉ B) :
    (∃ j ∈ J, f j = 0) ∧ ∃ b ∈ B, ∀ x, f x ≠ b := by
  have hb' : B.card ≤ w := by simpa using card_le_card hb
  have hj' : J.card ≤ w := by simpa using card_le_univ J
  constructor
  · by_contra! h
    have hsub : Set.MapsTo f J (Icc 1 w \ B : Finset ℕ) := by
      intro j hj
      have := h j hj
      exact mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by omega, hbound j⟩, hdis j hj⟩
    have hle := card_le_card_of_injOn f hsub hf.injOn
    rw [card_sdiff_of_subset hb, Nat.card_Icc] at hle
    omega
  · by_contra! h
    have hsub : B ⊆ (univ \ J).image f := by
      intro b hB
      obtain ⟨x, rfl⟩ := h b hB
      exact mem_image.mpr ⟨x, mem_sdiff.mpr ⟨mem_univ _, fun hx => hdis x hx hB⟩, rfl⟩
    have hle := (card_le_card hsub).trans card_image_le
    rw [card_sdiff_of_subset (subset_univ J), card_univ, Fintype.card_fin] at hle
    omega

/-- Achieve defect at most one where the numerical profile allows defect two. -/
def H1 : Prop :=
  ∀ (n : ℕ) (lam : Nat.Partition n),
    (∃ a b, a ≠ b ∧ 2 ≤ lam.parts.count a ∧ 2 ≤ lam.parts.count b) →
    IsWide lam.parts →
    ∀ (w : ℕ) (m : Multiset ℕ), (w ::ₘ m) ≤ lam.parts → (∀ a ∈ m, a ≤ w) →
      IsLatin m →
      (∃ c d : ℕ, 0 < c ∧ 0 < d ∧ c + d = w + 2 ∧
        d ≤ rowLen m (c - 1) ∧ c ≤ rowLen m (d - 1)) →
      ∃ T : ℕ → ℕ → ℕ,
        (∀ i : ℕ, (∀ j < rowLen m i, T i j ∈ Icc 1 (rowLen m i)) ∧
          Set.InjOn (T i) (Set.Iio (rowLen m i))) ∧
        (∀ i i' j : ℕ, i ≠ i' → j < rowLen m i → j < rowLen m i' → T i j ≠ T i' j) ∧
        ∀ (J : Finset (Fin w)) (B : Finset ℕ), B ⊆ Icc 1 w →
          (∀ j ∈ J, ∀ b ∈ B, ∃ i, j.val < rowLen m i ∧ T i j.val = b) →
          J.card + B.card ≤ w + 1

/-- Repair the last hole when a tight rectangle blocks the given lower filling.
The missing symbol cannot be freed by a single transposition in its blocking row.
The repair may change any rows. -/
def H2 : Prop :=
  ∀ (n : ℕ) (lam : Nat.Partition n),
    (∃ a b, a ≠ b ∧ 2 ≤ lam.parts.count a ∧ 2 ≤ lam.parts.count b) →
    IsWide lam.parts →
    ∀ (w : ℕ) (m : Multiset ℕ), (w ::ₘ m) ≤ lam.parts → (∀ a ∈ m, a ≤ w) →
      ∀ T : ℕ → ℕ → ℕ,
        (∀ i : ℕ, (∀ j < rowLen m i, T i j ∈ Icc 1 (rowLen m i)) ∧
          Set.InjOn (T i) (Set.Iio (rowLen m i))) →
        (∀ i i' j : ℕ, i ≠ i' → j < rowLen m i → j < rowLen m i' → T i j ≠ T i' j) →
        ∀ f : Fin w → ℕ, Function.Injective f →
        (∀ j, f j ≤ w ∧ (f j ≠ 0 → ∀ i, j.val < rowLen m i → T i j.val ≠ f j)) →
        ∀ (J : Finset (Fin w)) (B : Finset ℕ), B ⊆ Icc 1 w →
          J.card + B.card = w + 1 → B.card ≤ rowLen m (J.card - 1) →
          J.card ≤ rowLen m (B.card - 1) →
          (∀ j ∈ J, ∀ b ∈ B, ∃ i, j.val < rowLen m i ∧ T i j.val = b) →
          ∀ j ∈ J, f j = 0 → ∀ b ∈ B, (∀ x, f x ≠ b) →
          ∀ i, j.val < rowLen m i → T i j.val = b →
            (∀ k < rowLen m i, k ≠ j.val →
              (∃ r, r ≠ i ∧ j.val < rowLen m r ∧ T r j.val = T i k) ∨
              (∃ r, r ≠ i ∧ k < rowLen m r ∧ T r k = b)) →
            IsLatin (w ::ₘ m)

theorem main : H1 → H2 → OMA.R_opg_wide_partition_conjecture_R2_H1_R2.H2 := by
  intro one repair n lam hd wide
  apply grow
  intro w m hsub hw hm
  have near : ∃ T : ℕ → ℕ → ℕ,
      (∀ i : ℕ, (∀ j < rowLen m i, T i j ∈ Icc 1 (rowLen m i)) ∧
          Set.InjOn (T i) (Set.Iio (rowLen m i))) ∧
      (∀ i i' j : ℕ, i ≠ i' → j < rowLen m i → j < rowLen m i' → T i j ≠ T i' j) ∧
      ∀ (J : Finset (Fin w)) (B : Finset ℕ), B ⊆ Icc 1 w →
        (∀ j ∈ J, ∀ b ∈ B, ∃ i, j.val < rowLen m i ∧ T i j.val = b) →
        J.card + B.card ≤ w + 1 := by
    by_cases hn : ∃ c d : ℕ, 0 < c ∧ 0 < d ∧ c + d = w + 2 ∧
        d ≤ rowLen m (c - 1) ∧ c ≤ rowLen m (d - 1)
    · exact one n lam hd wide w m hsub hw hm hn
    · obtain ⟨T, hr, hc⟩ := hm
      exact ⟨T, hr, hc, shape_test (e := 1) hr hn⟩
  obtain ⟨T, hr, hc, bound⟩ := near
  by_cases hall : ∀ (J : Finset (Fin w)) (B : Finset ℕ), B ⊆ Icc 1 w →
        (∀ j ∈ J, ∀ b ∈ B, ∃ i, j.val < rowLen m i ∧ T i j.val = b) →
        J.card + B.card ≤ w
  · exact extend hw T hr hc hall
  · push Not at hall
    obtain ⟨J, B, hb, block, hgt⟩ := hall
    have hle := bound J B hb block
    have hb' : B.card ≤ w := by simpa using card_le_card hb
    have hj' : J.card ≤ w := by simpa using card_le_univ J
    have hjn : J.Nonempty := card_pos.mp (by omega)
    have hbn : B.Nonempty := card_pos.mp (by omega)
    obtain ⟨h₁, h₂⟩ := cross hr hjn hbn hb block
    obtain ⟨f, hf, ha⟩ := near_row bound
    have dis : ∀ j ∈ J, f j ∉ B := by
      intro j hj hjb
      have := (mem_Icc.mp (hb hjb)).1
      obtain ⟨r, hrj, he⟩ := block j hj (f j) hjb
      exact (ha j).2 (by omega) r hrj he
    have ht : J.card + B.card = w + 1 := by omega
    obtain ⟨⟨j, hj, hz⟩, b, hB, hmiss⟩ := locate hb ht f hf (fun x => (ha x).1) dis
    obtain ⟨i, hi, he⟩ := block j hj b hB
    by_contra bad
    apply bad
    apply repair n lam hd wide w m hsub hw T hr hc f hf ha J B hb ht h₁ h₂ block
      j hj hz b hB hmiss i hi he
    intro k hk hne
    by_contra! h
    exact bad (swap_finish hw T hr hc f hf ha j hz b (hb hB) hmiss i k hi hk hne he h.1 h.2)

end OMA.R_opg_wide_partition_conjecture_R2_H1_R2_H2_R2
