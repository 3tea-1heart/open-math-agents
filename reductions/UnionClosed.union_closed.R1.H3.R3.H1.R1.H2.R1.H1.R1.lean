import OMAReductions.R_UnionClosed_union_closed_R1_H3_R3_H1_R1_H2_R1
import Mathlib

-- Reduction UnionClosed.union_closed.R1.H3.R3.H1.R1.H2.R1.H1.R1 of step UnionClosed.union_closed.R1.H3.R3.H1.R1.H2.R1.H1
-- Credit: @minimumnz

namespace OMA.R_UnionClosed_union_closed_R1_H3_R3_H1_R1_H2_R1_H1_R1

-- Source: https://en.wikipedia.org/wiki/Union-closed_sets_conjecture
-- We work only on the specified small-universe, minimum-positive-rank-three branch.
-- Group the sets according to their elements outside a distinguished triple T.
-- If no element is frequent, each triple has some group with fewer than half
-- the possible incidences on T. The only possible sizes of such a group
-- are three and five, and its common outside part belongs to A.
-- H1 concerns a three-set obstruction for every triple. H2 concerns
-- a triple for which only five-set obstructions occur.

open Finset

-- Within a fixed outside trace, a present triple forces the top set.
-- If fewer than half of the three incidences are occupied on average,
-- the trace consists of the top, the bottom and either one singleton
-- or two singletons together with their union.
private lemma classify {m : ℕ} (T : Finset (Fin m)) (ht : T.card = 3)
    (F : Finset (Finset (Fin m))) (hs : ∀ U ∈ F, U ⊆ T)
    (hu : UnionClosed.IsUnionClosed F) (htop : T ∈ F)
    (hd : 2 * (∑ U ∈ F, U.card) < 3 * F.card) :
    ∅ ∈ F ∧ (F.card = 3 ∨ F.card = 5) := by
  classical
  let C := fun k : ℕ => F.filter (fun U => U.card = k)
  have sub (k : ℕ) : C k ⊆ T.powersetCard k := by
    intro U h
    exact mem_powersetCard.mpr ⟨hs U (mem_filter.mp h).1, (mem_filter.mp h).2⟩
  have count (k : ℕ) : (C k).card ≤ Nat.choose 3 k := by
    simpa only [card_powersetCard, ht] using card_le_card (sub k)
  have bound : ∀ U ∈ F, U.card ∈ range 4 := by
    intro U h
    exact mem_range.mpr (by have := card_le_card (hs U h); omega)
  have hsize : F.card = ∑ k ∈ range 4, (C k).card :=
    card_eq_sum_card_fiberwise (f := Finset.card) fun _ h => bound _ h
  have hweight : ∑ U ∈ F, U.card = ∑ k ∈ range 4, (C k).card * k := by
    simpa only [C, sum_const, smul_eq_mul] using
      (sum_fiberwise_of_maps_to' (g := Finset.card) bound (fun k => k)).symm
  rw [hsize, hweight] at hd
  simp only [sum_range_succ, sum_range_zero] at hd hsize
  have c₀ : (C 0).card ≤ 1 := count 0
  have c₁ : (C 1).card ≤ 3 := count 1
  have c₃ : (C 3).card = 1 := by
    have hlo : 0 < (C 3).card := card_pos.mpr ⟨T, mem_filter.mpr ⟨htop, ht⟩⟩
    exact le_antisymm (count 3) hlo
  have miss : (C 2).card < (C 1).card := by omega
  have nonempty : 0 < (C 0).card := by omega
  obtain ⟨U,hU⟩ := card_pos.mp nonempty
  obtain ⟨hUF,hU0⟩ := mem_filter.mp hU
  have hem : ∅ ∈ F := (card_eq_zero.mp hU0) ▸ hUF
  have union2 {i j : Fin m} (hi : {i} ∈ C 1) (hj : {j} ∈ C 1) (hne : i ≠ j) :
      {i,j} ∈ C 2 := by
    refine mem_filter.mpr ⟨?_, by simp [hne]⟩
    simpa using hu {i} (mem_filter.mp hi).1 {j} (mem_filter.mp hj).1
  have small : (C 1).card ≠ 3 := by
    intro hfull
    have all : C 1 = T.powersetCard 1 :=
      eq_of_subset_of_card_le (sub _) (by rw [card_powersetCard, ht, hfull]; decide)
    have hsub : T.powersetCard 2 ⊆ C 2 := by
      intro S hS
      obtain ⟨hst, hc⟩ := mem_powersetCard.mp hS
      obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp hc
      apply union2 _ _ hij
      · rw [all, mem_powersetCard]
        exact ⟨singleton_subset_iff.mpr (hst (by simp)), card_singleton _⟩
      · rw [all, mem_powersetCard]
        exact ⟨singleton_subset_iff.mpr (hst (by simp)), card_singleton _⟩
    have hle := card_le_card hsub
    rw [card_powersetCard, ht] at hle
    have hge : 3 ≤ (C 2).card := hle
    omega
  have lower (h : (C 1).card = 2) : 0 < (C 2).card := by
    obtain ⟨X,Y,hne,hxy⟩ := card_eq_two.mp h
    have hx : X ∈ C 1 := by rw [hxy]; simp
    have hy : Y ∈ C 1 := by rw [hxy]; simp
    obtain ⟨i,rfl⟩ := card_eq_one.mp (mem_filter.mp hx).2
    obtain ⟨j,rfl⟩ := card_eq_one.mp (mem_filter.mp hy).2
    exact card_pos.mpr ⟨_, union2 hx hy (fun e => hne (by rw [e]))⟩
  exact ⟨hem, by by_cases h : (C 1).card = 2; · have := lower h; omega
                 omega⟩

private lemma obstruction {m : ℕ} (A : Finset (Finset (Fin m)))
    (hu : UnionClosed.IsUnionClosed A) (T : Finset (Fin m)) (hT : T ∈ A)
    (ht : T.card = 3)
    (hl : ∀ i : Fin m, 2 * (A.filter fun X => i ∈ X).card < A.card) :
    ∃ D ∈ A, Disjoint D T ∧
      let B := A.filter fun X => X \ T = D
      2 * (∑ X ∈ B, (X ∩ T).card) < 3 * B.card ∧
      (B.card = 3 ∨ B.card = 5) := by
  classical
  have total : 2 * (∑ X ∈ A, (X ∩ T).card) < 3 * A.card := by
    have hd : ∑ X ∈ A, (X ∩ T).card = ∑ i ∈ T, (A.filter fun X => i ∈ X).card := by
      simp only [Finset.card_filter]
      rw [sum_comm (s := T)]
      apply sum_congr rfl
      intro X _
      rw [← Finset.card_filter, show T.filter (fun i => i ∈ X) = X ∩ T by
        ext i; simp [and_comm]]
    rw [hd, mul_sum]
    have hlt : (∑ i ∈ T, 2 * (A.filter fun X => i ∈ X).card) < ∑ _i ∈ T, A.card :=
      sum_lt_sum_of_nonempty (card_pos.mp (by omega : 0 < T.card)) (fun i _ => hl i)
    simpa only [sum_const, smul_eq_mul, ht] using hlt
  let f := fun X : Finset (Fin m) => X \ T
  let g := fun X : Finset (Fin m) => X ∩ T
  have bad : ∃ D ∈ A.image f, 2 * (∑ X ∈ A.filter (fun X => f X = D), (g X).card) <
      3 * (A.filter fun X => f X = D).card := by
    by_contra! h
    have hs := sum_le_sum h
    rw [← mul_sum, ← mul_sum, ← card_eq_sum_card_image, sum_fiberwise_of_maps_to
        (fun X hX => mem_image_of_mem f hX)] at hs
    exact (not_le_of_gt total) hs
  obtain ⟨D,hD,hbad⟩ := bad
  obtain ⟨Y,hY,rfl⟩ := mem_image.mp hD
  let B := A.filter (fun X => f X = f Y)
  let F := B.image g
  have inj : Set.InjOn g (B : Set (Finset (Fin m))) := by
    intro X hx Z hz he
    have h1 : X \ T = Y \ T := (mem_filter.mp hx).2
    have h2 : Z \ T = Y \ T := (mem_filter.mp hz).2
    change X ∩ T = Z ∩ T at he
    ext i
    have h3 := (Finset.ext_iff.mp (h1.trans h2.symm)) i
    have h4 := (Finset.ext_iff.mp he) i
    simp only [mem_inter, mem_sdiff] at h3 h4
    tauto
  have hc : F.card = B.card := card_image_of_injOn inj
  have hsub : ∀ U ∈ F, U ⊆ T := by
    intro U hU
    obtain ⟨X,_,rfl⟩ := mem_image.mp hU
    exact inter_subset_right
  have htop : T ∈ F := by
    refine mem_image.mpr ⟨Y ∪ T, mem_filter.mpr ⟨hu Y hY T hT, ?_⟩, ?_⟩
    · ext i; simp only [f, mem_union, mem_sdiff]; tauto
    · ext i; simp only [g, mem_inter, mem_union]; tauto
  have hcl : UnionClosed.IsUnionClosed F := by
    intro U hU W hW
    obtain ⟨X,hX,rfl⟩ := mem_image.mp hU
    obtain ⟨Z,hZ,rfl⟩ := mem_image.mp hW
    obtain ⟨hxa,hxf⟩ := mem_filter.mp hX
    obtain ⟨hza,hzf⟩ := mem_filter.mp hZ
    refine mem_image.mpr ⟨X ∪ Z, mem_filter.mpr ⟨hu X hxa Z hza, ?_⟩, ?_⟩
    · have h : f (X ∪ Z) = f X ∪ f Z := by
        ext i; simp only [f, mem_union, mem_sdiff]; tauto
      rw [h, hxf, hzf, union_idempotent]
    · ext i; simp only [g, mem_inter, mem_union]; tauto
  have hdef : 2 * (∑ U ∈ F, U.card) < 3 * F.card := by
    rw [hc, show (∑ U ∈ F, U.card) = ∑ X ∈ B, (g X).card from sum_image inj]
    exact hbad
  obtain ⟨hem,hsz⟩ := classify T ht F hsub hcl htop hdef
  obtain ⟨X,hX,h0⟩ := mem_image.mp hem
  obtain ⟨hxa,hxf⟩ := mem_filter.mp hX
  have heq : f Y = X := by
    rw [← hxf]
    ext i
    have hh := (Finset.ext_iff.mp h0) i
    simp only [g, mem_inter, notMem_empty] at hh
    simp only [f, mem_sdiff]
    tauto
  rw [hc] at hsz
  exact ⟨f Y, heq.symm ▸ hxa, sdiff_disjoint, hbad, hsz⟩

def H1 : Prop :=
  ∀ (m : ℕ), m ≤ 300 → ∀ (A : Finset (Finset (Fin m))), ∅ ∈ A →
    UnionClosed.IsUnionClosed A → (∀ X ∈ A, X.card ≠ 1 ∧ X.card ≠ 2) →
    (∃ X ∈ A, X.card = 3) →
    2 * ((univ.image (fun i : Fin m ↦ A.filter (fun X ↦ i ∈ X))).erase ∅).card < A.card →
    (∀ T ∈ A, T.card = 3 →
      ∃ D ∈ A, Disjoint D T ∧
        let B := A.filter fun X => X \ T = D
        2 * (∑ X ∈ B, (X ∩ T).card) < 3 * B.card ∧ B.card = 3) →
    ∃ i : Fin m, A.card ≤ 2 * (A.filter (fun X => i ∈ X)).card

def H2 : Prop :=
  ∀ (m : ℕ), m ≤ 300 → ∀ (A : Finset (Finset (Fin m))), ∅ ∈ A →
    UnionClosed.IsUnionClosed A → (∀ X ∈ A, X.card ≠ 1 ∧ X.card ≠ 2) →
    (∃ X ∈ A, X.card = 3) →
    2 * ((univ.image (fun i : Fin m ↦ A.filter (fun X ↦ i ∈ X))).erase ∅).card < A.card →
    (∃ T ∈ A, T.card = 3 ∧
      (¬ ∃ D ∈ A, Disjoint D T ∧
        let B := A.filter fun X => X \ T = D
        2 * (∑ X ∈ B, (X ∩ T).card) < 3 * B.card ∧ B.card = 3) ∧
      (∃ D ∈ A, Disjoint D T ∧
        let B := A.filter fun X => X \ T = D
        2 * (∑ X ∈ B, (X ∩ T).card) < 3 * B.card ∧ B.card = 5)) →
    ∃ i : Fin m, A.card ≤ 2 * (A.filter (fun X => i ∈ X)).card

theorem main : H1 → H2 → OMA.R_UnionClosed_union_closed_R1_H3_R3_H1_R1_H2_R1.H1 := by
  intro h₁ h₂ m hm A he hu hr ht hd
  classical
  by_contra h
  have low : ∀ i : Fin m, 2 * (A.filter fun X => i ∈ X).card < A.card :=
    fun i => lt_of_not_ge fun hi => h ⟨i,hi⟩
  by_cases hall : ∀ T ∈ A, T.card = 3 →
      ∃ D ∈ A, Disjoint D T ∧
        let B := A.filter fun X => X \ T = D
        2 * (∑ X ∈ B, (X ∩ T).card) < 3 * B.card ∧ B.card = 3
  · exact h (h₁ m hm A he hu hr ht hd hall)
  · obtain ⟨T,hT⟩ := not_forall.mp hall
    obtain ⟨hmem,hrest⟩ := _root_.not_imp.mp hT
    obtain ⟨hcard,hnot⟩ := _root_.not_imp.mp hrest
    obtain ⟨D,hD,hdis,hdef,hsize⟩ := obstruction A hu T hmem hcard low
    rcases hsize with h3 | h5
    · exact hnot ⟨D,hD,hdis,hdef,h3⟩
    · exact h (h₂ m hm A he hu hr ht hd ⟨T,hmem,hcard,hnot,D,hD,hdis,hdef,h5⟩)

end OMA.R_UnionClosed_union_closed_R1_H3_R3_H1_R1_H2_R1_H1_R1
