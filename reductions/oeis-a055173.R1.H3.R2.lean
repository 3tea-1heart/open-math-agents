import OMAReductions.R_oeis_a055173_R1
import Mathlib

-- Reduction oeis-a055173.R1.H3.R2
-- Credit: @TheBeems
-- Reuse count_step, erase_nodup, stage_prefix and index_of_mem from
-- @inflation's PR #267315 (including @para1lel's deduplication argument).
-- Here the witness can be any singleton, including one below the record.
-- We charge distinct labels struck by count outputs, not the number of strikes.

namespace OMA.R_oeis_a055173_R1_H3_R2
open Finset OMA.S_oeis_a055173

private lemma erase_nodup (L : List ℕ) : L.eraseDups.Nodup := by
  match L with
  | [] => simp
  | a :: l =>
    rw [List.eraseDups_cons, List.nodup_cons]
    exact ⟨by simp, erase_nodup _⟩
termination_by L.length
decreasing_by exact (List.length_filter_le _ _).trans_lt (Nat.lt_succ_self _)

private lemma count_step (t i : ℕ) :
    (stage (t+1)).count i = (stage t).count i + (if i ∈ stage t then 1 else 0) +
      #{j ∈ (stage t).toFinset | (stage t).count j = i} := by
  have aux (L : List ℕ) (hL : L.Nodup) :
      (L.flatMap fun j => [j, (stage t).count j]).count i =
        L.count i + #{j ∈ L.toFinset | (stage t).count j = i} := by
    induction L with
    | nil => simp
    | cons a L ih =>
      obtain ⟨ha,hl⟩ := List.nodup_cons.mp hL
      have hnot : a ∉ L.toFinset.filter (fun j => (stage t).count j = i) := by simp [ha]
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.count_cons,
        ih hl, List.toFinset_cons, filter_insert, beq_iff_eq]
      split_ifs
      all_goals try rw [card_insert_of_notMem hnot]
      all_goals omega
  have hd : (stage t).eraseDups.toFinset = (stage t).toFinset := by
    ext
    simp
  rw [stage, List.count_append, nextSegment, aux _ (erase_nodup _), hd,
    (erase_nodup _).count]
  simp only [List.mem_eraseDups, add_assoc]

private lemma stage_prefix {s t : ℕ} (h : s ≤ t) : stage s <+: stage t := by
  induction t, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ t _ ih => rw [stage]; exact ih.trans (List.prefix_append _ _)

/-- An occurrence gives a valid one-based index even though the definition chooses
the first sufficiently long stage using an infimum. -/
private lemma index_of_mem {t x : ℕ} (hm : x ∈ stage t) :
    ∃ n ∈ Set.Ici 1, a n = x := by
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp (List.mem_eraseDups.mpr hm)
  refine ⟨i+1, show 1 ≤ i+1 by omega, ?_⟩
  let S := {s : ℕ | i < (stage s).eraseDups.length}
  have ht : t ∈ S := hi
  have hs : i < (stage (sInf S)).eraseDups.length := Nat.sInf_mem ⟨t,ht⟩
  have hp : (stage (sInf S)).eraseDups <+: (stage t).eraseDups := by
    obtain ⟨tail,h⟩ := stage_prefix (Nat.sInf_le ht)
    rw [← h, List.eraseDups_append]
    exact List.prefix_append _ _
  change (stage (sInf S)).eraseDups.getD i 0 = x
  rw [List.getD_eq_getElem _ _ hs]
  exact (hp.getElem hs).trans he

/-- Arbitrarily large cohorts of labels with multiplicity one. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ t : ℕ, B < #{x ∈ (stage t).toFinset | (stage t).count x = 1}

/-- For each fixed horizon, at most half the cohort is hit by count
outputs, up to an additive error uniform in the starting stage. -/
def H2 : Prop :=
  ∀ m : ℕ, ∃ B : ℕ, ∀ t : ℕ,
    let S := (stage t).toFinset.filter (fun x => (stage t).count x = 1)
    let U := (range m).biUnion fun i =>
      (stage (t+i)).toFinset.image (fun y => (stage (t+i)).count y)
    2 * (S ∩ U).card ≤ S.card + B

theorem main : H1 → H2 → OMA.R_oeis_a055173_R1.H3 := by
  intro growth sparse m hm
  change 1 ≤ m at hm
  change ∃ j ∈ Set.Ici 1, a j = m
  obtain ⟨B, bound⟩ := sparse m
  obtain ⟨t, large⟩ := growth B
  let S := (stage t).toFinset.filter (fun x => (stage t).count x = 1)
  let U := (range m).biUnion fun i =>
    (stage (t+i)).toFinset.image (fun y => (stage (t+i)).count y)
  have small : 2 * (S ∩ U).card ≤ S.card + B := bound t
  change B < S.card at large
  have diff : ¬ S ⊆ U := by
    intro sub
    rw [inter_eq_left.mpr sub] at small
    omega
  obtain ⟨x, hx, avoid⟩ := Set.not_subset.mp (show ¬ (S : Set ℕ) ⊆ (U : Set ℕ) from diff)
  change x ∈ S at hx
  change x ∉ U at avoid
  have start : (stage t).count x = 1 := (mem_filter.mp hx).2
  have run (i : ℕ) (hi : i < m) : (stage (t+i)).count x = i+1 := by
    induction i with
    | zero => exact start
    | succ i ih =>
      have h := ih (by omega)
      have occurs : x ∈ stage (t+i) := List.count_pos_iff.mp (by omega)
      have empty : ((stage (t+i)).toFinset.filter
          (fun y => (stage (t+i)).count y = x)) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro y hy
        exact avoid (mem_biUnion.mpr ⟨i, mem_range.mpr (by omega),
          mem_image.mpr ⟨y, (mem_filter.mp hy).1, (mem_filter.mp hy).2⟩⟩)
      change (stage ((t+i)+1)).count x = (i+1)+1
      rw [count_step, if_pos occurs, empty, card_empty, h] <;> omega
  have last : (stage (t+(m-1))).count x = m := by
    simpa only [Nat.sub_add_cancel hm] using run (m-1) (by omega)
  have present : x ∈ stage (t+(m-1)) := List.count_pos_iff.mp (by omega)
  apply index_of_mem (t := t+(m-1)+1)
  rw [stage]
  exact List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨x, List.mem_eraseDups.mpr present, by simp [last]⟩)

end OMA.R_oeis_a055173_R1_H3_R2
