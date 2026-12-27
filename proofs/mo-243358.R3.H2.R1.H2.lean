import OMAReductions.R_mo_243358_R3_H2_R1
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith

open Finset

-- Step mo-243358.R3.H2.R1.H2, sparse ternary relations of @qixingyiguan
-- Credit: @Falcury

namespace SparseTriples

variable {F E C : Type} [Fintype F] [Fintype E] [Fintype C]
  [DecidableEq F] [DecidableEq C]

/-- Recover the old color of x by inspecting y. -/
lemma recolor {x y : F} (h : x ≠ y) :
    Fintype.card C * #{a : F → C | a x = a y} ≤ Fintype.card (F → C) := by
  let S := (univ : Finset (F → C)).filter fun a => a x = a y
  let g : C × ↥S → (F → C) := fun p => Function.update p.2.val x p.1
  have hg : Function.Injective g := by
    rintro ⟨i, a, ha⟩ ⟨j, b, hb⟩ e
    change Function.update a x i = Function.update b x j at e
    refine Prod.ext ?_ (Subtype.ext ?_)
    · simpa using congrFun e x
    · change a = b
      have he : ∀ t, t ≠ x → a t = b t := by
        intro t ht
        simpa only [Function.update_of_ne ht] using congrFun e t
      funext t
      by_cases ht : t = x
      · subst t
        exact (mem_filter.mp ha).2.trans ((he y h.symm).trans (mem_filter.mp hb).2.symm)
      · exact he t ht
  simpa only [Fintype.card_prod, Fintype.card_coe] using Fintype.card_le_of_injective g hg

/-- Average the number of conflicting pairs over all colorings. -/
lemma sparseColor [Nonempty C] (x y : E → F) (h : ∀ e, x e ≠ y e) :
    ∃ a : F → C, Fintype.card C * #{e | a (x e) = a (y e)} ≤ Fintype.card E := by
  have hsum : (∑ a : F → C, Fintype.card C * #{e | a (x e) = a (y e)}) ≤
      ∑ _ : F → C, Fintype.card E := by
    simp only [card_filter]
    rw [← mul_sum, sum_comm, mul_sum]
    calc
      _ ≤ ∑ _ : E, Fintype.card (F → C) := by
        apply sum_le_sum
        intro e _
        simpa only [card_filter] using recolor (C := C) (h e)
      _ = _ := by simp [mul_comm]
  obtain ⟨a, _, ha⟩ := exists_le_of_sum_le univ_nonempty hsum
  exact ⟨a, ha⟩

omit [Fintype F] [DecidableEq F] in
lemma largeClass [Nonempty C] (a : F → C) (S : Finset F) :
    ∃ i : C, S.card ≤ Fintype.card C * #{u ∈ S | a u = i} := by
  obtain ⟨i, _, hi⟩ := univ.exists_max_image (fun j => #{u ∈ S | a u = j}) univ_nonempty
  refine ⟨i, ?_⟩
  calc
    S.card = ∑ j : C, #{u ∈ S | a u = j} := by
      rw [sum_card_fiberwise_eq_card_filter]
      simp
    _ ≤ ∑ _ : C, #{u ∈ S | a u = i} := sum_le_sum hi
    _ = _ := by simp

end SparseTriples

open SparseTriples

theorem OMA.solution : OMA.R_mo_243358_R3_H2_R1.H2 := by
  classical
  intro K
  refine ⟨2 * (2*K+1), by omega, ?_⟩
  intro F inst R hd hR
  let E := {p : F × F × F // R p.1 p.2.1 p.2.2}
  let x : E → F := fun e => e.val.1
  let y : E → F := fun e => if e.val.1 = e.val.2.1 then e.val.2.2 else e.val.2.1
  have hxy : ∀ e, x e ≠ y e := by
    rintro ⟨⟨i,j,k⟩, hr⟩
    change i ≠ (if i = j then k else j)
    change R i j k at hr
    split
    · intro he
      subst j k
      exact hd i hr
    · assumption
  obtain ⟨a, ha⟩ := sparseColor (C := Fin (2*K+1)) x y hxy
  let bad := univ.filter (fun e => a (x e) = a (y e))
  let S := univ \ bad.image x
  have hb : (2*K+1) * bad.card ≤ K * Fintype.card F := by
    rw [Fintype.card_fin] at ha
    rw [Nat.card_eq_fintype_card] at hR
    exact ha.trans hR
  have hs : Fintype.card F ≤ 2 * S.card := by
    have hc : S.card + (bad.image x).card = Fintype.card F :=
      card_sdiff_add_card_eq_card (subset_univ _)
    have hle : (bad.image x).card ≤ bad.card := card_image_le
    by_contra! h
    have hn : Fintype.card F ≤ 2 * bad.card := by omega
    have hp : 0 < bad.card := by omega
    nlinarith only [hb, hp, Nat.mul_le_mul_left K hn]
  obtain ⟨i, hi⟩ := largeClass a S
  let T := S.filter fun t => a t = i
  refine ⟨↥T, inferInstance, Subtype.val, Subtype.val_injective, ?_, ?_⟩
  · rw [Fintype.card_coe, mul_assoc]
    rw [Fintype.card_fin] at hi
    exact hs.trans (Nat.mul_le_mul_left _ hi)
  · intro u v w hr
    let e : E := ⟨(u.val, v.val, w.val), hr⟩
    obtain ⟨hu, eu⟩ := mem_filter.mp u.property
    have ev := (mem_filter.mp v.property).2
    have ew := (mem_filter.mp w.property).2
    apply (mem_sdiff.mp hu).2
    refine mem_image.mpr ⟨e, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
    change a u.val = a (if u.val = v.val then w.val else v.val)
    split <;> simp only [eu, ev, ew]
