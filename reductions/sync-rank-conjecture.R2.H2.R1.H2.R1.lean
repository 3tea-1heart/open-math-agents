import OMAReductions.R_sync_rank_conjecture_R2_H2_R1
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

-- Reduction sync-rank-conjecture.R2.H2.R1.H2.R1 of step sync-rank-conjecture.R2.H2.R1.H2
-- Credit: @winsid96

/-!
# Compressing a cover of minimum images

Source: https://arxiv.org/abs/2511.09703, Introduction.
Parent reduction in #385517. The action on minimum images also
appears in #398846. Here we count their symmetric differences.

Cover the current image by c minimum images. Let K count distinct
nonempty symmetric differences obtained by applying a common word
to any two members of this cover. At t members, pay at most
max(0, K+1 - binom(t,2)) letters to remove a member. The successive
bounds add, including when a member becomes redundant for free.

On all M minimum images the induced automaton resets to any given
member. The relaxed bound 4(M-1)² suffices when 2(M-1) ≤ n-r,
in particular when the images are disjoint. The sum covers M ≤ 12
in that range without any additional hypothesis.
-/

namespace OMA.R_sync_rank_conjecture_R2_H2_R1_H2_R1
open OMA.S_sync_rank_conjecture Finset
open scoped symmDiff

/-- A relaxed quadratic reset bound. The automata in this step
can reset to any specified point. -/
def H1 : Prop :=
  ∀ (t k : ℕ) (ζ : Aut t k), 13 ≤ t →
    (∀ q, ∃ w, ∀ p, act ζ w p = q) →
    ∃ w : List (Fin k), w.length ≤ 4*(t-1)^2 ∧ ∃ q, ∀ p, act ζ w p = q

/-- The overlapping case. There are too many distinct minimum images
for the relaxed reset bound, and the difference bound must fail for
every cover after a prefix of at most n-r letters that still has
rank above the minimum. -/
def H2 : Prop :=
  ∀ (n k : ℕ) (δ : Aut n k) (m : List (Fin k)),
    (∀ v, rank δ m ≤ rank δ v) → 2 ≤ rank δ m →
    3 * (rank δ m + 1) ≤ n →
    (∀ p q, ∃ w, act δ w p = q) →
    (∀ q, ∃ v, rank δ v = rank δ m ∧ q ∈ univ.image (act δ v)) →
    (∀ q, ∃ v, rank δ v = rank δ m ∧ q ∉ univ.image (act δ v)) →
    (∀ h : ℕ, 4 ≤ h → n < h * (rank δ m + 1) →
      ∀ (v : List (Fin k)) (q : Fin n),
      v.length ≤ (univ.filter fun p => act δ v p = q).card →
      ∃ u, (univ.filter fun p => act δ (u ++ v) p = q).card < h) →
    ∀ F : Finset (Finset (Fin n)),
    (∀ A, A ∈ F ↔ ∃ v, rank δ v = rank δ m ∧ A = univ.image (act δ v)) →
    n - rank δ m < 2*(F.card-1) →
    (∃ A ∈ F, ∃ B ∈ F, A ≠ B ∧ ∃ x, x ∈ A ∧ x ∈ B) →
    (∀ u : List (Fin k), u.length ≤ n - rank δ m → rank δ m < rank δ u →
      ∀ C P : Finset (Finset (Fin n)), C ⊆ F →
      (∀ x ∈ univ.image (act δ u), ∃ A ∈ C, x ∈ A) →
      (∀ A ∈ C, ∀ B ∈ C, ∀ w, A.image (act δ w) ≠ B.image (act δ w) →
        A.image (act δ w) ∆ B.image (act δ w) ∈ P) →
      (n - rank δ m)^2 < u.length + ∑ i ∈ range (C.card-1), (P.card+1 - (i+2).choose 2)) →
    ∃ w, rank δ w = rank δ m ∧ w.length ≤ (n - rank δ m)^2

variable {n k : ℕ}

private lemma act_app (δ : Aut n k) (u v : List (Fin k)) (S : Finset (Fin n)) :
    S.image (act δ (u ++ v)) = (S.image (act δ u)).image (act δ v) := by
  rw [image_image]
  exact congrArg (fun f : Fin n → Fin n => S.image f)
    (show act δ (u ++ v) = act δ v ∘ act δ u from funext fun _ => List.foldl_append)

private lemma minimum_after (δ : Aut n k) (m : List (Fin k))
    (hm : ∀ w, rank δ m ≤ rank δ w) (A : Finset (Fin n))
    (ha : ∃ u, rank δ u = rank δ m ∧ A = univ.image (act δ u)) (w : List (Fin k)) :
    Set.InjOn (act δ w) A ∧
      ∃ u, rank δ u = rank δ m ∧ A.image (act δ w) = univ.image (act δ u) := by
  obtain ⟨u, hu, rfl⟩ := ha
  have hle : rank δ (u ++ w) ≤ rank δ u := by
    unfold rank
    rw [act_app]
    exact card_image_le
  have he := le_antisymm (hle.trans hu.le) (hm _)
  refine ⟨card_image_iff.mp ?_, u ++ w, he, (act_app δ u w univ).symm⟩
  rw [← act_app]
  exact he.trans hu.symm

private lemma onto_min (δ : Aut n k) (m : List (Fin k))
    (hm : ∀ w, rank δ m ≤ rank δ w) (A : Finset (Fin n))
    (ha : ∃ u, rank δ u = rank δ m ∧ A = univ.image (act δ u)) :
    A.image (act δ m) = univ.image (act δ m) := by
  apply eq_of_subset_of_card_le (image_mono _ (subset_univ _))
  obtain ⟨u, _, rfl⟩ := ha
  rw [← act_app]
  exact hm _

/-- When f is injective on each side, equality of the images means
that every point of the symmetric difference has a different partner
with the same value. Common points play no role. -/
lemma join_criterion (f : Fin n → Fin n) (A B : Finset (Fin n))
    (ha : Set.InjOn f A) (hb : Set.InjOn f B) :
    A.image f = B.image f ↔
      ∀ x ∈ A ∆ B, ∃ y ∈ A ∆ B, y ≠ x ∧ f y = f x := by
  constructor
  · intro h x hx
    rcases mem_symmDiff.mp hx with ⟨hxa, hxb⟩ | ⟨hxb, hxa⟩
    · have hfx : f x ∈ B.image f := h ▸ mem_image_of_mem f hxa
      obtain ⟨y, hy, he⟩ := mem_image.mp hfx
      have hn : y ≠ x := fun e => hxb (e ▸ hy)
      exact ⟨y, mem_symmDiff.mpr (.inr ⟨hy, fun h' => hn (ha h' hxa he)⟩), hn, he⟩
    · have hfx : f x ∈ A.image f := h.symm ▸ mem_image_of_mem f hxb
      obtain ⟨y, hy, he⟩ := mem_image.mp hfx
      have hn : y ≠ x := fun e => hxa (e ▸ hy)
      exact ⟨y, mem_symmDiff.mpr (.inl ⟨hy, fun h' => hn (hb h' hxb he)⟩), hn, he⟩
  · intro h
    apply Subset.antisymm
    · intro p hp
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
      by_cases hxb : x ∈ B
      · exact mem_image_of_mem _ hxb
      obtain ⟨y, hy, hn, he⟩ := h x (mem_symmDiff.mpr (.inl ⟨hx, hxb⟩))
      rcases mem_symmDiff.mp hy with h' | h'
      · exact (hn (ha h'.1 hx he)).elim
      · exact mem_image.mpr ⟨y, h'.1, he⟩
    · intro p hp
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
      by_cases hxa : x ∈ A
      · exact mem_image_of_mem _ hxa
      obtain ⟨y, hy, hn, he⟩ := h x (mem_symmDiff.mpr (.inr ⟨hx, hxa⟩))
      rcases mem_symmDiff.mp hy with h' | h'
      · exact mem_image.mpr ⟨y, h'.1, he⟩
      · exact (hn (hb h'.1 hx he)).elim

/-- With a private point in each member, a symmetric difference
determines the unordered pair that produced it. -/
private lemma internal_count (C P : Finset (Finset (Fin n)))
    (priv : ∀ A ∈ C, ∃ x, ∀ B ∈ C, x ∈ B ↔ B = A)
    (inc : ∀ A ∈ C, ∀ B ∈ C, A ≠ B → A ∆ B ∈ P) :
    C.card.choose 2 ≤ P.card := by
  classical
  let read (S : Finset (Fin n)) := C.filter fun X => ∃ x ∈ S, ∀ Y ∈ C, x ∈ Y ↔ Y = X
  have hit : C.powersetCard 2 ⊆ P.image read := by
    intro e he
    obtain ⟨hsub, hsize⟩ := mem_powersetCard.mp he
    obtain ⟨A, B, hne, rfl⟩ := card_eq_two.mp hsize
    have ha := hsub (show A ∈ ({A, B} : Finset _) by simp)
    have hb := hsub (show B ∈ ({A, B} : Finset _) by simp)
    refine mem_image.mpr ⟨A ∆ B, inc A ha B hb hne, ?_⟩
    ext X
    constructor
    · intro hx
      obtain ⟨_, x, hxab, hx⟩ := mem_filter.mp hx
      rcases mem_symmDiff.mp hxab with h | h
      · exact mem_insert.mpr (.inl ((hx _ ha).mp h.1).symm)
      · exact mem_insert.mpr (.inr (mem_singleton.mpr ((hx _ hb).mp h.1).symm))
    · intro hx
      rcases mem_insert.mp hx with h | h
      · subst X
        obtain ⟨x, hx⟩ := priv A ha
        exact mem_filter.mpr ⟨ha, x, mem_symmDiff.mpr
          (.inl ⟨(hx _ ha).mpr rfl, fun h' => hne ((hx _ hb).mp h').symm⟩), hx⟩
      · have hxb := mem_singleton.mp h
        subst X
        obtain ⟨x, hx⟩ := priv B hb
        exact mem_filter.mpr ⟨hb, x, mem_symmDiff.mpr
          (.inr ⟨(hx _ hb).mpr rfl, fun h' => hne ((hx _ ha).mp h')⟩), hx⟩
  rw [← card_powersetCard]
  exact (card_le_card hit).trans card_image_le

/-- The intermediate symmetric differences of a shortest merging word
are distinct and none can already occur in the starting family. -/
private lemma first_merge (δ : Aut n k) (m : List (Fin k))
    (hm : ∀ w, rank δ m ≤ rank δ w)
    (C P : Finset (Finset (Fin n))) (hc : 1 < C.card)
    (mem : ∀ A ∈ C, ∃ v, rank δ v = rank δ m ∧ A = univ.image (act δ v))
    (pool : ∀ A ∈ C, ∀ B ∈ C, ∀ w, A.image (act δ w) ≠ B.image (act δ w) →
      A.image (act δ w) ∆ B.image (act δ w) ∈ P)
    (priv : ∀ A ∈ C, ∃ x, ∀ B ∈ C, x ∈ B ↔ B = A) :
    ∃ v : List (Fin k), v.length ≤ P.card + 1 - C.card.choose 2 ∧
      (C.image fun A => A.image (act δ v)).card < C.card := by
  classical
  let I := P.filter fun S => ∃ A ∈ C, ∃ B ∈ C, A ≠ B ∧ A ∆ B = S
  have hin (A) (ha : A ∈ C) (B) (hb : B ∈ C) (hne : A ≠ B) : A ∆ B ∈ I := by
    have nil (X : Finset (Fin n)) : X.image (act δ []) = X := image_id
    have hp := pool A ha B hb [] (by rwa [nil, nil])
    rw [nil, nil] at hp
    exact mem_filter.mpr ⟨hp, A, ha, B, hb, hne, rfl⟩
  have hi := internal_count C I priv hin
  have ex : ∃ d, ∃ v : List (Fin k), v.length = d ∧
      ∃ A ∈ C, ∃ B ∈ C, A ≠ B ∧ A.image (act δ v) = B.image (act δ v) := by
    obtain ⟨A, ha, B, hb, hne⟩ := one_lt_card.mp hc
    exact ⟨_, m, rfl, A, ha, B, hb, hne,
      (onto_min δ m hm A (mem A ha)).trans (onto_min δ m hm B (mem B hb)).symm⟩
  obtain ⟨v, hv, A, ha, B, hb, hne, he⟩ := Nat.find_spec ex
  have best (w : List (Fin k)) (X) (hx : X ∈ C) (Y) (hy : Y ∈ C) (hn : X ≠ Y)
      (hw : X.image (act δ w) = Y.image (act δ w)) : v.length ≤ w.length :=
    hv.le.trans (Nat.find_min' ex ⟨w, rfl, X, hx, Y, hy, hn, hw⟩)
  let pre (i : Fin (v.length - 1)) := v.take (i.val+1)
  let post (i : Fin (v.length - 1)) := v.drop (i.val+1)
  let X (i) := A.image (act δ (pre i))
  let Y (i) := B.image (act δ (pre i))
  let edge (i) := X i ∆ Y i
  have plen (i) : (pre i).length = i.val+1 := List.length_take_of_le (by omega)
  have triple (i) (Z) (hz : Z ∈ C) :
      ∃ w, rank δ w = rank δ m ∧ Z.image (act δ (pre i)) = univ.image (act δ w) :=
    (minimum_after δ m hm Z (mem Z hz) (pre i)).2
  have finish (i) : ∀ x ∈ edge i, ∃ y ∈ edge i,
      y ≠ x ∧ act δ (post i) y = act δ (post i) x := by
    apply (join_criterion (act δ (post i)) (X i) (Y i)
      (minimum_after δ m hm _ (triple i A ha) _).1
      (minimum_after δ m hm _ (triple i B hb) _).1).mp
    unfold X Y
    rw [← act_app, ← act_app, show pre i ++ post i = v from List.take_append_drop _ _]
    exact he
  have maps (i) : edge i ∈ P \ I := by
    have hxy : X i ≠ Y i := by
      intro h
      have hl := best (pre i) A ha B hb hne h
      rw [plen] at hl
      omega
    refine mem_sdiff.mpr ⟨pool _ ha _ hb (pre i) hxy, fun hI => ?_⟩
    obtain ⟨_, U, hu, V, hV, hn, hsame⟩ := mem_filter.mp hI
    have hl := best (post i) U hu V hV hn (by
      apply (join_criterion _ _ _ (minimum_after δ m hm U (mem _ hu) _).1
        (minimum_after δ m hm V (mem _ hV) _).1).mpr
      rw [hsame]
      exact finish i)
    unfold post at hl
    rw [List.length_drop] at hl
    omega
  have mono (i j) (hij : edge i = edge j) : j.val ≤ i.val := by
    have hjoin : (X i).image (act δ (post j)) = (Y i).image (act δ (post j)) := by
      apply (join_criterion _ _ _ (minimum_after δ m hm _ (triple i A ha) _).1
        (minimum_after δ m hm _ (triple i B hb) _).1).mpr
      have hj := finish j
      rw [← hij] at hj
      exact hj
    have hl := best (pre i ++ post j) A ha B hb hne (by
      rw [act_app, act_app]
      exact hjoin)
    rw [List.length_append, plen] at hl
    unfold post at hl
    rw [List.length_drop] at hl
    omega
  have hcount : (univ : Finset (Fin (v.length-1))).card ≤ (P \ I).card :=
    card_le_card_of_injOn edge (fun i _ => maps i)
      (fun i _ j _ h => Fin.ext (le_antisymm (mono j i h.symm) (mono i j h)))
  have hsub : I ⊆ P := filter_subset _ _
  rw [card_univ, Fintype.card_fin, card_sdiff_of_subset hsub] at hcount
  have := card_le_card hsub
  exact ⟨v, by omega, lt_of_le_of_ne card_image_le
    (fun h => hne (card_image_iff.mp h ha hb he))⟩

/-- After any prefix u one may cover just its image. Deleting redundant
members is free. A merge lowers the number of members and leaves the
same collection P available for accounting. -/
lemma difference_bound (δ : Aut n k) (m : List (Fin k))
    (hm : ∀ w, rank δ m ≤ rank δ w) (u : List (Fin k))
    (C P : Finset (Finset (Fin n)))
    (mem : ∀ A ∈ C, ∃ v, rank δ v = rank δ m ∧ A = univ.image (act δ v))
    (pool : ∀ A ∈ C, ∀ B ∈ C, ∀ w, A.image (act δ w) ≠ B.image (act δ w) →
      A.image (act δ w) ∆ B.image (act δ w) ∈ P)
    (covers : ∀ x ∈ univ.image (act δ u), ∃ A ∈ C, x ∈ A) :
    ∃ w, rank δ w = rank δ m ∧
      w.length ≤ u.length + ∑ i ∈ range (C.card-1), (P.card+1 - (i+2).choose 2) := by
  classical
  let cost (i : ℕ) := P.card+1 - (i+2).choose 2
  let t := C.card
  have ht : C.card = t := rfl
  clear_value t
  induction t using Nat.strong_induction_on generalizing C u with
  | h t ih =>
    by_cases hmin : rank δ u ≤ rank δ m
    · exact ⟨u, le_antisymm hmin (hm _), Nat.le_add_right _ _⟩
    have htwo : 1 < C.card := by
      have hn : (univ.image (act δ u)).Nonempty := card_pos.mp
        (show 0 < rank δ u by omega)
      obtain ⟨x, hx⟩ := hn
      obtain ⟨A, ha, _⟩ := covers x hx
      by_contra h
      have hsingle : C = {A} := by
        have he := card_pos.mpr (show C.Nonempty from ⟨A, ha⟩)
        obtain ⟨B, hb⟩ := card_eq_one.mp (by omega : C.card = 1)
        rw [hb, mem_singleton] at ha
        rwa [ha]
      have hsub : univ.image (act δ u) ⊆ A := by
        intro y hy
        obtain ⟨B, hb, hB⟩ := covers y hy
        rw [hsingle, mem_singleton] at hb
        exact hb ▸ hB
      obtain ⟨v, hv, rfl⟩ := mem A ha
      exact hmin ((card_le_card hsub).trans hv.le)
    have step (T : Finset (Finset (Fin n))) (hT : T.card < C.card) :
        (∑ i ∈ range (T.card-1), cost i) + (P.card+1 - C.card.choose 2) ≤
          ∑ i ∈ range (C.card-1), cost i := by
      rw [show C.card-1 = (C.card-2)+1 by omega, sum_range_succ]
      have hh : cost (C.card-2) = P.card+1 - C.card.choose 2 := by
        unfold cost
        rw [Nat.sub_add_cancel htwo]
      rw [hh]
      exact Nat.add_le_add_right (sum_le_sum_of_subset (range_mono (by omega))) _
    by_cases priv : ∀ A ∈ C, ∃ x, ∀ B ∈ C, x ∈ B ↔ B = A
    · obtain ⟨v, hv, hd⟩ := first_merge δ m hm C P htwo mem pool priv
      let T := C.image fun A => A.image (act δ v)
      have sm : T.card < C.card := hd
      have mt (A) (ha : A ∈ T) :
          ∃ w, rank δ w = rank δ m ∧ A = univ.image (act δ w) := by
        obtain ⟨B, hb, rfl⟩ := mem_image.mp ha
        exact (minimum_after δ m hm _ (mem _ hb) v).2
      have pt : ∀ A ∈ T, ∀ B ∈ T, ∀ w, A.image (act δ w) ≠ B.image (act δ w) →
          A.image (act δ w) ∆ B.image (act δ w) ∈ P := by
        intro A ha B hb w
        obtain ⟨X, hx, rfl⟩ := mem_image.mp ha
        obtain ⟨Y, hy, rfl⟩ := mem_image.mp hb
        have := pool X hx Y hy (v ++ w)
        rwa [act_app, act_app] at this
      have ct : ∀ x ∈ univ.image (act δ (u ++ v)), ∃ A ∈ T, x ∈ A := by
        rw [act_app]
        intro x hx
        obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
        obtain ⟨A, ha, hpA⟩ := covers p hp
        exact ⟨_, mem_image_of_mem _ ha, mem_image_of_mem _ hpA⟩
      obtain ⟨w, hw, hl⟩ := ih _ (sm.trans_eq ht) (u ++ v) T mt pt ct rfl
      rw [List.length_append] at hl
      have hh := step T sm
      unfold cost at hh
      exact ⟨w, hw, by omega⟩
    · obtain ⟨A, hA⟩ := not_forall.mp priv
      have ha : A ∈ C := by by_contra h; exact hA (fun h' => (h h').elim)
      have sm := card_erase_lt_of_mem ha
      have sub : C.erase A ⊆ C := erase_subset _ _
      have ct : ∀ x ∈ univ.image (act δ u), ∃ B ∈ C.erase A, x ∈ B := by
        intro x hx
        by_contra hn
        have only (B) (hb : B ∈ C) (h : x ∈ B) : B = A := by
          by_contra hne
          exact hn ⟨B, mem_erase.mpr ⟨hne, hb⟩, h⟩
        obtain ⟨B, hb, hxb⟩ := covers x hx
        have hxA : x ∈ A := only B hb hxb ▸ hxb
        exact hA (fun _ => ⟨x, fun Y hy => ⟨only Y hy, fun he => he.symm ▸ hxA⟩⟩)
      obtain ⟨w, hw, hl⟩ := ih _ (sm.trans_eq ht) u (C.erase A)
        (fun _ h => mem _ (sub h)) (fun _ h _ h' => pool _ (sub h) _ (sub h')) ct rfl
      have hh := step _ sm
      unfold cost at hh
      exact ⟨w, hw, by omega⟩

private lemma small_sum (t : ℕ) (ht : t < 13) :
    (∑ i ∈ range (t-1), (t.choose 2 + 1 - (i+2).choose 2)) ≤ 4*(t-1)^2 := by
  have h : ∀ j : Fin 13,
      (∑ i ∈ range (j.val-1), (j.val.choose 2 + 1 - (i+2).choose 2)) ≤ 4*(j.val-1)^2 := by
    decide
  exact h ⟨t, ht⟩

private lemma few_images (δ : Aut n k) (m : List (Fin k))
    (hm : ∀ w, rank δ m ≤ rank δ w) (F : Finset (Finset (Fin n)))
    (all : ∀ A, A ∈ F ↔ ∃ v, rank δ v = rank δ m ∧ A = univ.image (act δ v))
    (cover : ∀ p, ∃ A ∈ F, p ∈ A) (ht : F.card < 13) :
    ∃ w, rank δ w = rank δ m ∧ w.length ≤ 4*(F.card-1)^2 := by
  classical
  let read (e : Finset (Finset (Fin n))) :=
    univ.filter fun p => (e.filter fun A => p ∈ A).card = 1
  let P := (F.powersetCard 2).image read
  have hp : P.card ≤ F.card.choose 2 := by
    rw [← card_powersetCard]
    exact card_image_le
  have inc (A) (ha : A ∈ F) (B) (hb : B ∈ F) (hne : A ≠ B) : A ∆ B ∈ P := by
    have hsub : ({A,B} : Finset _) ⊆ F := by
      intro X hx
      rcases mem_insert.mp hx with h | h
      · exact h.symm ▸ ha
      · exact (mem_singleton.mp h).symm ▸ hb
    refine mem_image.mpr ⟨{A,B}, mem_powersetCard.mpr ⟨hsub, card_pair hne⟩, ?_⟩
    ext p
    unfold read
    rw [mem_filter, mem_symmDiff]
    by_cases hpa : p ∈ A <;> by_cases hpb : p ∈ B <;>
      simp [filter_insert, filter_singleton, hpa, hpb, hne]
  have mem (A) := (all A).mp
  have closed (A) (ha : A ∈ F) (w) : A.image (act δ w) ∈ F :=
    (all _).mpr (minimum_after δ m hm _ (mem _ ha) w).2
  obtain ⟨w, hw, hl⟩ := difference_bound δ m hm [] F P mem
    (fun A ha B hb w => inc _ (closed A ha w) _ (closed B hb w)) (fun p _ => cover p)
  rw [List.length_nil, zero_add] at hl
  refine ⟨w, hw, hl.trans (le_trans ?_ (small_sum F.card ht))⟩
  exact sum_le_sum fun i _ => Nat.sub_le_sub_right (Nat.add_le_add_right hp 1) _

/-- The action on all minimum images is a reset automaton. Every
minimum word sends every member to its own image. -/
private lemma lift_reset (h : H1) (δ : Aut n k) (m : List (Fin k))
    (hm : ∀ w, rank δ m ≤ rank δ w) (F : Finset (Finset (Fin n)))
    (all : ∀ A, A ∈ F ↔ ∃ v, rank δ v = rank δ m ∧ A = univ.image (act δ v))
    (cover : ∀ p, ∃ A ∈ F, p ∈ A) :
    ∃ w, rank δ w = rank δ m ∧ w.length ≤ 4*(F.card-1)^2 := by
  classical
  by_cases ht : F.card < 13
  · exact few_images δ m hm F all cover ht
  let e := F.equivFin
  let move (A : ↥F) (a : Fin k) : ↥F :=
    ⟨A.val.image (act δ [a]), (all _).mpr
      (minimum_after δ m hm _ ((all _).mp A.property) [a]).2⟩
  let ζ : Aut F.card k := fun i a => e (move (e.symm i) a)
  have run (w : List (Fin k)) (i : Fin F.card) :
      (e.symm (act ζ w i)).val = (e.symm i).val.image (act δ w) := by
    induction w generalizing i with
    | nil => exact image_id.symm
    | cons a w ih =>
      change (e.symm (act ζ w (ζ i a))).val = (e.symm i).val.image (act δ ([a] ++ w))
      rw [ih, act_app]
      unfold ζ
      rw [Equiv.symm_apply_apply]
  have reset (j : Fin F.card) : ∃ w, ∀ i, act ζ w i = j := by
    obtain ⟨v, hv, he⟩ := (all _).mp (e.symm j).property
    refine ⟨v, fun i => e.symm.injective (Subtype.ext ?_)⟩
    rw [run, he]
    exact onto_min δ v (by rw [hv]; exact hm) _ (by
      rw [hv]
      exact (all _).mp (e.symm i).property)
  obtain ⟨w, hw, j, hj⟩ := h _ _ ζ (by omega) reset
  refine ⟨w, le_antisymm ?_ (hm w), hw⟩
  have cardj : (e.symm j).val.card = rank δ m := by
    obtain ⟨v, hv, he⟩ := (all _).mp (e.symm j).property
    rw [he]
    exact hv
  rw [← cardj]
  apply card_le_card
  intro q hq
  obtain ⟨p, _, rfl⟩ := mem_image.mp hq
  obtain ⟨A, ha, hp⟩ := cover p
  have he := run w (e ⟨A, ha⟩)
  rw [hj, Equiv.symm_apply_apply] at he
  rw [he]
  exact mem_image_of_mem _ hp

private lemma overlap (r : ℕ) (hr : 2 ≤ r) (F : Finset (Finset (Fin n)))
    (size : ∀ A ∈ F, A.card = r) (cover : ∀ p, ∃ A ∈ F, p ∈ A)
    (big : n - r < 2*(F.card-1)) :
    ∃ A ∈ F, ∃ B ∈ F, A ≠ B ∧ ∃ x, x ∈ A ∧ x ∈ B := by
  by_contra h
  have hd : (F : Set (Finset (Fin n))).PairwiseDisjoint id := by
    intro A ha B hb hne
    exact disjoint_left.mpr (fun {x} hx hy => h ⟨A, ha, B, hb, hne, x, hx, hy⟩)
  have hu : F.biUnion id = (univ : Finset (Fin n)) := by
    apply eq_univ_of_forall
    intro p
    exact mem_biUnion.mpr (cover p)
  have he : n = F.card * r := by
    calc
      _ = (F.biUnion id).card := by rw [hu, card_univ, Fintype.card_fin]
      _ = ∑ A ∈ F, r := by
        rw [card_biUnion hd]
        exact sum_congr rfl size
      _ = _ := by rw [sum_const, Nat.nsmul_eq_mul]
  have hf : F.card - 1 + 1 = F.card := by omega
  have hh := Nat.mul_le_mul_left (F.card - 1) hr
  have hx : (F.card-1)*r + r = n := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, hf]
    exact he.symm
  omega

theorem main : H1 → H2 → OMA.R_sync_rank_conjecture_R2_H2_R1.H2 := by
  classical
  intro h1 h2 n k δ m hm hr hn hc hit miss short
  let F := univ.filter fun A : Finset (Fin n) =>
    ∃ v, rank δ v = rank δ m ∧ A = univ.image (act δ v)
  have all (A) : A ∈ F ↔ ∃ v, rank δ v = rank δ m ∧ A = univ.image (act δ v) := by
    unfold F
    rw [mem_filter, and_iff_right (mem_univ _)]
  have cover (p) : ∃ A ∈ F, p ∈ A := by
    obtain ⟨u, hu, hp⟩ := hit p
    exact ⟨_, (all _).mpr ⟨u, hu, rfl⟩, hp⟩
  have size (A) (ha : A ∈ F) : A.card = rank δ m := by
    obtain ⟨u, hu, rfl⟩ := (all _).mp ha
    exact hu
  by_cases hsmall : 2*(F.card-1) ≤ n - rank δ m
  · obtain ⟨w, hw, hl⟩ := lift_reset h1 δ m hm F all cover
    refine ⟨w, hw, hl.trans ?_⟩
    rw [show 4*(F.card-1)^2 = (2*(F.card-1))^2 by ring]
    exact Nat.pow_le_pow_left hsmall _
  have big := lt_of_not_ge hsmall
  by_contra hbad
  apply hbad
  refine h2 n k δ m hm hr hn hc hit miss short F all big (overlap _ hr _ size cover big) ?_
  intro u _ _ C P hC covers pool
  obtain ⟨w, hw, hl⟩ := difference_bound δ m hm u C P
    (fun A ha => (all A).mp (hC ha)) pool covers
  exact lt_of_not_ge fun h => hbad ⟨w, hw, hl.trans h⟩

end OMA.R_sync_rank_conjecture_R2_H2_R1_H2_R1
