import OMAReductions.R_oeis_a399898_R2_H1_R1
import Mathlib

/-!
# Truncated gaps among late prefix sums
Credit: @Zihanbubu. Source: OEIS A399898 and arXiv:2609.18476.
Uses the head facts of @MBimrose.

Remove the first two columns of prefix sums and forget row order.
Charge each blocked three-site window to its first remaining hit.
Its contribution is bounded by the previous gap truncated at three.
-/

namespace OMA.R_oeis_a399898_R2_H1_R1_H1_R1
open OMA.S_oeis_a399898 OMA.R_oeis_a399898_R2 Finset Classical

def H1 : Prop :=
  ∀ g : ℕ → ℕ → ℕ, IsConstruction g → ∀ x : ℕ, 2 ≤ x →
    (∀ r ≤ x+2, ∀ c ∈ Icc 3 (x+2), sumPrefix g r c ∉ Icc x (x+2)) →
      ∃ i, x ≤ g i 0 + 1 ∧ Available g i (g i 0 + 2)

def H2 : Prop :=
  ∀ g : ℕ → ℕ → ℕ, g 0 0 ≤ 300 → IsConstruction g → ∀ M : ℕ, ∃ N : ℕ,
    let T := ((Icc 0 (N+2)) ×ˢ (Icc 3 (N+2))).image fun rc => sumPrefix g rc.1 rc.2
    let S := T.filter (· ≤ N+2)
    M + (∑ y ∈ S, if y-1 ∈ S then 1 else if y-2 ∈ S then 2 else 3) ≤ N

theorem first_contact : H1 := by
  intro g hg x hx late
  have len (i c : ℕ) : c ≤ sumPrefix g i c := by
    induction c with
    | zero => omega
    | succ c ih =>
      rw [sumPrefix_succ]
      have := entry_pos g hg i c
      omega
  let hits := fun r : ℕ => ∃ c : ℕ, 0 < c ∧ sumPrefix g r c ∈ Icc x (x+2)
  have anyhit : ∃ r, hits r := by
    by_contra h
    have clear (t : ℕ) (ht : t ∈ Icc x (x+2)) : Available g x t := by
      intro i _ c hc e
      exact h ⟨i,c,hc,e.symm ▸ ht⟩
    have u := (head_facts g hg x).2.2.2.2 x (by omega) (by omega)
      (clear x (mem_Icc.mpr (by omega))) (clear (x+1) (mem_Icc.mpr (by omega)))
    have := head_lower g hg x
    omega
  let i := Nat.find anyhit
  have clear (t : ℕ) (ht : t ∈ Icc x (x+2)) : Available g i t := by
    intro r hr c hc e
    exact Nat.find_min anyhit hr ⟨c,hc,e.symm ▸ ht⟩
  have u := (head_facts g hg i).2.2.2.2 x (by omega) (by omega)
    (clear x (mem_Icc.mpr (by omega))) (clear (x+1) (mem_Icc.mpr (by omega)))
  obtain ⟨c,hc,ht⟩ := Nat.find_spec anyhit
  change sumPrefix g i c ∈ Icc x (x+2) at ht
  have hi := head_lower g hg i
  have hlen := len i c
  have hval := mem_Icc.mp ht
  have short : c < 3 := by
    by_contra! hh
    exact late i (by omega) c (mem_Icc.mpr (by omega)) ht
  have lo : x ≤ g i 0 + 1 := by
    rcases (show c = 1 ∨ c = 2 by omega) with h|h
    · rw [h,sumPrefix_one] at hval
      omega
    · rw [h,sumPrefix_two g hg] at hval
      omega
  exact ⟨i,lo,clear _ (mem_Icc.mpr (by omega))⟩

private lemma budget (S : Finset ℕ) (L N : ℕ)
    (hit : ∀ x ∈ Icc L N, x ∈ S ∨ x+1 ∈ S ∨ x+2 ∈ S) :
    N + 1 - L ≤ ∑ y ∈ S, if y-1 ∈ S then 1 else if y-2 ∈ S then 2 else 3 := by
  let w := fun y : ℕ => if y-1 ∈ S then 1 else if y-2 ∈ S then 2 else 3
  let blocks := fun y : ℕ => (range (w y)).image (fun j => y-j)
  have sub : Icc L N ⊆ S.biUnion blocks := by
    intro x hx
    have hx' := mem_Icc.mp hx
    apply mem_biUnion.mpr
    by_cases a : x ∈ S
    · refine ⟨x,a,mem_image.mpr ⟨0,mem_range.mpr ?_,Nat.sub_zero x⟩⟩
      unfold w
      split_ifs <;> omega
    by_cases b : x+1 ∈ S
    · refine ⟨x+1,b,mem_image.mpr ⟨1,mem_range.mpr ?_,by omega⟩⟩
      simp only [w,Nat.add_sub_cancel,a,if_false]
      split_ifs <;> omega
    have c := ((hit x hx).resolve_left a).resolve_left b
    refine ⟨x+2,c,mem_image.mpr ⟨2,mem_range.mpr ?_,by omega⟩⟩
    simp [w,show x+2-1=x+1 by omega,b,a]
  calc
    _ = (Icc L N).card := by rw [Nat.card_Icc]
    _ ≤ _ := card_le_card sub
    _ ≤ ∑ y ∈ S, (blocks y).card := card_biUnion_le
    _ ≤ ∑ y ∈ S, w y := by
      apply sum_le_sum
      intro y _
      exact card_image_le.trans (card_range _).le

theorem main : H1 → H2 → OMA.R_oeis_a399898_R2_H1_R1.H1 := by
  intro h₁ h₂ g small hg B
  let b := B+1
  let L := g b 0 + 2
  have hl : 2 ≤ L := by unfold L; omega
  obtain ⟨N,hN⟩ := h₂ g small hg L
  let T := ((Icc 0 (N+2)) ×ˢ (Icc 3 (N+2))).image fun rc => sumPrefix g rc.1 rc.2
  let S := T.filter (· ≤ N+2)
  let W := ∑ y ∈ S, if y-1 ∈ S then 1 else if y-2 ∈ S then 2 else 3
  change L + W ≤ N at hN
  have hole : ∃ x ∈ Icc L N, x ∉ S ∧ x+1 ∉ S ∧ x+2 ∉ S := by
    by_contra! hh
    have ub : N + 1 - L ≤ W := by
      apply budget S L N
      intro x hx
      exact or_iff_not_imp_left.mpr fun a => or_iff_not_imp_left.mpr fun b' => hh x hx a b'
    omega
  obtain ⟨x,hx,h0,h1,h2⟩ := hole
  obtain ⟨lo,hi⟩ := mem_Icc.mp hx
  have late : ∀ r ≤ x+2, ∀ c ∈ Icc 3 (x+2), sumPrefix g r c ∉ Icc x (x+2) := by
    intro r hr c hc he
    have hc' := mem_Icc.mp hc
    have he' := mem_Icc.mp he
    have mem : sumPrefix g r c ∈ S := by
      apply mem_filter.mpr
      refine ⟨mem_image.mpr ⟨(r,c),mem_product.mpr ⟨?_,?_⟩,rfl⟩,by omega⟩
      · exact mem_Icc.mpr ⟨Nat.zero_le _,by omega⟩
      · exact mem_Icc.mpr ⟨hc'.1,by omega⟩
    rcases (show sumPrefix g r c = x ∨ sumPrefix g r c = x+1 ∨ sumPrefix g r c = x+2
      by omega) with h|h|h
    · exact h0 (h ▸ mem)
    · exact h1 (h ▸ mem)
    · exact h2 (h ▸ mem)
  obtain ⟨i,hx',ha⟩ := h₁ g hg x (by omega) late
  have gt : b < i := by
    by_contra! hi'
    have h := head_mono g hg hi'
    unfold L at lo
    omega
  unfold b at gt
  exact ⟨i,by omega,by omega,ha⟩

end OMA.R_oeis_a399898_R2_H1_R1_H1_R1
