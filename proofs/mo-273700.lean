import OMAStatements.S_mo_273700
import Mathlib

/-! Same plan as the previous proof: a supporting line for the first part, then the first part applied to the moment region.
The multiplier is now a single infimum, `sInf S`, over the slopes `(V - u.2) / (ε - u.1)` of the points with cost below `ε`. These are nonnegative, so the
infimum is too, and only the points with cost above `ε` need convexity. `and_iff_left_of_imp` gives the second part from the first without restating it.
Convexity of the moment region uses `ℝ≥0` weights, so `simp` handles the mixed measures. -/

open OMA.S_mo_273700 MeasureTheory Finset
theorem OMA.solution : type_of% @OMA.S_mo_273700.main := by
  refine (and_iff_left_of_imp fun P ↦ ?_).2 fun M ε C ⟨p, x, q⟩ ⟨a, b, i, l⟩ ↦ ?_
  · intro ι X _ _ _ _ c f o ε a b e z i l
    refine P _ ε ?_ ⟨_, ⟨fun i ↦ .dirac (o i), fun _ ↦ inferInstance, fun _ ↦ integrable_dirac (by simp), fun _ ↦ integrable_dirac (by simp), rfl⟩, by simp [meanMoment, z, e]⟩ ⟨(∑ i, a i) / Fintype.card ι, b, i, ?_⟩
    · rintro _ ⟨μ, h, u, v, rfl⟩ _ ⟨ν, k, s, t, rfl⟩ a b i j g
      lift a to NNReal using i
      lift b to NNReal using j
      refine ⟨fun i ↦ a • μ i + b • ν i, fun i ↦ ⟨by simp; exact_mod_cast g⟩, ?_, ?_, ?_⟩ <;> simp [u, v, s, t, meanMoment, integral_add_measure, Integrable.smul_measure_nnreal, sum_add_distrib, ← mul_sum, NNReal.smul_def]
      grind
    · rintro _ ⟨μ, h, u, v, rfl⟩
      simp only [meanMoment]
      rw [← mul_div_assoc, ← add_div, mul_sum, ← sum_add_distrib]
      gcongr with i
      have := (u i).const_mul b
      simpa [integral_add, this, integral_const_mul] using integral_mono (v i) ((integrable_const (a i)).add this) (l i)
  have ⟨V, L⟩ := Real.exists_isLUB (s := feasibleProfit M ε) ⟨_, p, x, q.le, rfl⟩ ⟨a + b * ε, by rintro _ ⟨z, h, k, rfl⟩; nlinarith [l z h]⟩
  have H z (h : z ∈ M) (k : z.1 ≤ ε) : z.2 ≤ V := L.1 ⟨z, h, k, rfl⟩
  let S := {m | ∃ z ∈ M, z.1 < ε ∧ (V - z.2) / (ε - z.1) = m}
  have B : ∀ m ∈ S, 0 ≤ m := by rintro _ ⟨z, h, k, rfl⟩; exact div_nonneg (by grind) (by grind)
  refine ⟨V, L, ⟨sInf S, Real.sInf_nonneg B, fun z h ↦ ?_⟩, fun d ⟨m, i, j⟩ ↦ L.2 ?_⟩
  · obtain k | k | k := lt_trichotomy z.1 ε
    · grind [(le_div_iff₀ (sub_pos.2 k)).1 (csInf_le ⟨0, B⟩ ⟨z, h, k, rfl⟩)]
    · grind
    · have : (z.2 - V) / (z.1 - ε) ≤ sInf S := le_csInf ⟨_, p, x, q, rfl⟩ (by
        rintro _ ⟨u, y, w, rfl⟩
        have D := sub_pos.2 (w.trans k)
        have := H _ (convex_iff_div.1 C y h (sub_nonneg.2 k.le) (sub_nonneg.2 w.le) (by grind)) (by simp; field_simp; grind)
        simp at this
        field_simp at this
        grind [div_le_div_iff₀ (sub_pos.2 k) (sub_pos.2 w)])
      grind [div_le_iff₀ (sub_pos.2 k)]
  · rintro _ ⟨z, h, k, rfl⟩
    nlinarith [j z h]
