import OMAReductions.R_minc_normalized_minimum_permanent_monotonicity_R1
import Mathlib

/-!
# Regular matrix reconstruction from a column-support profile

Step `minc-normalized-minimum-permanent-monotonicity.R1.H2`. Credit: @ordinarybob.
-/

namespace OMA.P_minc_normalized_minimum_permanent_monotonicity_R1_H2

open Finset OMA.S_minc_normalized_minimum_permanent_monotonicity

private lemma flatMap_replicate_length {α : Type*} (M : List α) (h : α → ℕ) :
    (M.flatMap (fun T => List.replicate (h T) T)).length = (M.map h).sum := by
  induction M with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, ih]

private lemma flatMap_replicate_count {α : Type*} [DecidableEq α]
    (M : List α) (hM : M.Nodup) (h : α → ℕ) (x : α) :
    (M.flatMap (fun T => List.replicate (h T) T)).count x = if x ∈ M then h x else 0 := by
  induction M with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hM
    rw [List.flatMap_cons, List.count_append, List.count_replicate, ih hM.2]
    by_cases hax : a = x
    · subst hax
      simp [hM.1]
    · have hne : (a == x) = false := beq_false_of_ne hax
      simp [hne, Ne.symm hax]

private lemma card_filter_getElem_eq_count {α : Type*} [DecidableEq α]
    (L : List α) (x : α) :
    (Finset.univ.filter (fun j : Fin L.length => L[j.val] = x)).card = L.count x := by
  induction L with
  | nil => simp
  | cons a t ih =>
    change (Finset.univ.filter (fun j : Fin (t.length + 1) => (a :: t)[j.val] = x)).card =
      List.count x (a :: t)
    rw [Finset.card_filter, Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ,
      List.count_cons, beq_iff_eq]
    rw [← Finset.card_filter, ih]
    by_cases h : a = x <;> simp [h, add_comm]

end OMA.P_minc_normalized_minimum_permanent_monotonicity_R1_H2

open OMA.P_minc_normalized_minimum_permanent_monotonicity_R1_H2
open Finset OMA.S_minc_normalized_minimum_permanent_monotonicity

theorem OMA.solution : OMA.R_minc_normalized_minimum_permanent_monotonicity_R1.H2 := by
  intro v k h ⟨htot, hcard, hdeg⟩
  let M : List (Finset (Fin v)) := (Finset.univ : Finset (Finset (Fin v))).toList
  let L : List (Finset (Fin v)) := M.flatMap (fun T => List.replicate (h T) T)
  have hL_len : L.length = v := by
    rw [flatMap_replicate_length]
    have hsum : (M.map h).sum = ∑ T : Finset (Fin v), h T := by
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
      rfl
    exact hsum.trans htot
  have hL_count : ∀ T : Finset (Fin v), L.count T = h T := by
    intro T
    rw [flatMap_replicate_count M Finset.univ.nodup_toList h T]
    simp [M]
  let e : Fin v ≃ Fin L.length := finCongr hL_len.symm
  let col : Fin v → Finset (Fin v) := fun j => L[(e j).val]
  have hcol_card_eq : ∀ T : Finset (Fin v),
      (Finset.univ.filter (fun j : Fin v => col j = T)).card = h T := by
    intro T
    rw [← hL_count T, ← card_filter_getElem_eq_count L T, Finset.card_filter, Finset.card_filter]
    exact Equiv.sum_comp e (fun j : Fin L.length => if L[j.val] = T then 1 else 0)
  let A : Matrix (Fin v) (Fin v) ℕ := Matrix.of fun i j => if i ∈ col j then 1 else 0
  have hsupp : ∀ j : Fin v, Finset.univ.filter (fun i : Fin v => A i j = 1) = col j := by
    intro j
    ext i
    simp [A]
  refine ⟨A, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i j
    simp only [A, Matrix.of_apply]
    split_ifs <;> omega
  · intro i
    have hfib := Finset.sum_fiberwise' (Finset.univ : Finset (Fin v)) col
      (fun T => if i ∈ T then (1 : ℕ) else 0)
    simp only [Finset.sum_const, smul_eq_mul, mul_ite, mul_one, mul_zero, hcol_card_eq] at hfib
    calc ∑ j : Fin v, A i j
        = ∑ j : Fin v, (if i ∈ col j then 1 else 0) := rfl
      _ = ∑ T : Finset (Fin v), (if i ∈ T then h T else 0) := hfib.symm
      _ = k := hdeg i
  · intro j
    have hpos : 0 < h (col j) := by
      rw [← hcol_card_eq (col j)]
      exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩
    calc ∑ i : Fin v, A i j
        = ∑ i : Fin v, (if i ∈ col j then 1 else 0) := rfl
      _ = (col j).card := by simp
      _ = k := hcard (col j) hpos.ne'
  · funext T
    dsimp only
    have hcongr : (Finset.univ.filter fun j : Fin v =>
        (Finset.univ.filter fun i : Fin v => A i j = 1) = T) =
        Finset.univ.filter (fun j : Fin v => col j = T) := by
      ext j
      simp [hsupp j]
    rw [hcongr, hcol_card_eq T]
