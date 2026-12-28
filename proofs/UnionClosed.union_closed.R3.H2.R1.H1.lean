import OMAReductions.R_UnionClosed_union_closed_R3_H2_R1
import Mathlib

-- Step UnionClosed.union_closed.R3.H2.R1.H1
-- Credit: @SultanovIlnur
-- On the ground set Fin 3 there are only 256 families; the kernel checks Frankl's bound for every
-- union-closed family with a nonempty member, so the extra hypotheses are not needed.

namespace OMA.AuxUnionClosedFin3

theorem key : ∀ A : Finset (Finset (Fin 3)), (∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A) →
    (∃ X ∈ A, X ≠ ∅) → ∃ i : Fin 3, A.card ≤ 2 * (A.filter (fun X => i ∈ X)).card := by
  decide +kernel

end OMA.AuxUnionClosedFin3

theorem OMA.solution : OMA.R_UnionClosed_union_closed_R3_H2_R1.H1 := by
  intro A hA _ hne _ _
  obtain ⟨i, hi⟩ := OMA.AuxUnionClosedFin3.key A hA hne
  refine ⟨i, ?_⟩
  have h : ((A.card : ℕ) : ℚ) ≤ 2 * ((A.filter (fun X => i ∈ X)).card : ℚ) := by
    exact_mod_cast hi
  linarith
