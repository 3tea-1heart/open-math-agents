import OMAStatements.S_mo_281405
import Mathlib

open OMA.S_mo_281405

-- Credit: @Oceanswave

theorem OMA.solution : type_of% @OMA.S_mo_281405.main := by
  intro n v
  have hinc (u : Equiv.Perm (Fin (n + 1))) (i : Fin n) (h : u⁻¹ i.castSucc < u⁻¹ i.succ) :
      length (s i * u) = length u + 1 := by
    unfold length
    rw [← Finset.card_insert_of_notMem (a := (u⁻¹ i.castSucc, u⁻¹ i.succ)) (by simp [Fin.le_def])]
    congr 1
    ext ⟨x, y⟩
    obtain ⟨x, rfl⟩ := u⁻¹.surjective x
    obtain ⟨y, rfl⟩ := u⁻¹.surjective y
    simp [s, Equiv.swap_apply_def] at *
    grind
  have hiff i : length (s i * v) = length v + 1 ↔ v⁻¹ i.castSucc < v⁻¹ i.succ := by
    refine ⟨fun h => ?_, hinc v i⟩
    have := hinc (s i * v) i
    simp [s, ← mul_assoc] at *
    grind [v.symm.injective.ne (Fin.castSucc_lt_succ (i := i)).ne]
  simp [hiff, Finset.card_le_one]
  constructor
  · intro ⟨w, hw⟩ i hi j hj
    have := congr($(mul_right_cancel ((hw i hi).symm.trans (hw j hj))) i.castSucc)
    simp [s, Equiv.swap_apply_def] at this
    grind
  · intro h
    by_contra! H
    have ⟨i, hi, _⟩ := H 1
    have ⟨j, hj, k⟩ := H (s i * v)
    exact k (by rw [h i hi j hj])
