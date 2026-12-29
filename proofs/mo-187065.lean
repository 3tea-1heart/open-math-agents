import OMAStatements.S_mo_187065
import Mathlib

open OMA.S_mo_187065 Set

theorem OMA.solution : type_of% @OMA.S_mo_187065.main := by
  refine ⟨fun P _ => ?_, fun N => ?_⟩
  · have : (0 : ℤ) ≤ i P * v P := by positivity
    simp only [invariant]
    refine ⟨⟨fun h => ?_, fun h => by simp [h]⟩, ?_⟩ <;> nlinarith
  · let R := Icc (0 : ℝ) (N+1) ×ˢ Icc (0 : ℝ) 1
    have hi : lattice ⁻¹' interior R = ∅ := by
      rw [interior_prod_eq]
      ext ⟨a, b⟩
      simp [lattice]
      norm_cast
      grind
    have hv : lattice ⁻¹' frontier R = Finset.Icc ((0, 0) : ℤ × ℤ) (N + 1, 1) := by
      rw [frontier, preimage_sdiff, hi, (isClosed_Icc.prod isClosed_Icc).closure_eq]
      ext ⟨a, b⟩
      simp [lattice]
      norm_cast
      grind
    refine ⟨R, ⟨by simp [R, interior_prod_eq, -Icc_prod_Icc]; positivity, {(0, 0), ((N : ℤ) + 1, 0), (0, 1), ((N : ℤ) + 1, 1)}, ?_⟩, by simp [invariant, i, hi], ?_, ?_⟩
    · trans convexHull ℝ ({0, (N + 1 : ℝ)} ×ˢ {0, 1})
      · rw [convexHull_prod, convexHull_pair, convexHull_pair,
          segment_eq_Icc (by positivity), segment_eq_Icc zero_le_one]
      · congr
        ext ⟨x, y⟩
        simp [lattice]
        grind
    · rw [v, hv, ncard_coe_finset, Finset.card_Icc_prod]
      simp
      omega
    · simp [R, MeasureTheory.Measure.volume_eq_prod, ENNReal.ofReal_add, -Icc_prod_Icc]
