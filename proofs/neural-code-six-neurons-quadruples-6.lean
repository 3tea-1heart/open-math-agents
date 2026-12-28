import OMAStatements.S_neural_code_six_neurons_quadruples_6
import Mathlib
namespace OMA_H_nc
/-- An open half-space of `ℝ^3` is open and convex. -/
theorem hs (a0 a1 a2 c : ℝ) : IsOpen {x : EuclideanSpace ℝ (Fin 3) | a0 * x 0 + a1 * x 1 + a2 * x 2 < c} ∧
    Convex ℝ {x : EuclideanSpace ℝ (Fin 3) | a0 * x 0 + a1 * x 1 + a2 * x 2 < c} := by
  have h : {x : EuclideanSpace ℝ (Fin 3) | a0 * x 0 + a1 * x 1 + a2 * x 2 < c} =
      (a0 • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) + a1 • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) + a2 • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) ⁻¹' Set.Iio c := by
    ext x; simp
  rw [h]
  exact ⟨(isOpen_Iio).preimage (ContinuousLinearMap.continuous _),
    (convex_Iio c).is_linear_preimage (LinearMap.isLinear (ContinuousLinearMap.toLinearMap _))⟩
theorem fin6 (i : Fin 6) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by
  revert i; decide
/-- The set of neuron 1: the open convex hull of (-12, -12, -19/10), (-12, -12, 10), (-12, 12, -19/10), (-12, 12, 10), (12, -12, -19/10), (12, -12, 10), (12, 12, -19/10), (12, 12, 10). -/
abbrev S0 : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | (-1) * x 0 + (0) * x 1 + (0) * x 2 < (12)} ∩ ({x | (0) * x 0 + (-1) * x 1 + (0) * x 2 < (12)} ∩ ({x | (0) * x 0 + (0) * x 1 + (-10) * x 2 < (19)} ∩ ({x | (0) * x 0 + (0) * x 1 + (1) * x 2 < (10)} ∩ ({x | (0) * x 0 + (1) * x 1 + (0) * x 2 < (12)} ∩ ({x | (1) * x 0 + (0) * x 1 + (0) * x 2 < (12)})))))
theorem open0 : IsOpen S0 :=
  IsOpen.inter (hs (-1) (0) (0) (12)).1 (IsOpen.inter (hs (0) (-1) (0) (12)).1 (IsOpen.inter (hs (0) (0) (-10) (19)).1 (IsOpen.inter (hs (0) (0) (1) (10)).1 (IsOpen.inter (hs (0) (1) (0) (12)).1 ((hs (1) (0) (0) (12)).1)))))
theorem convex0 : Convex ℝ S0 :=
  Convex.inter (hs (-1) (0) (0) (12)).2 (Convex.inter (hs (0) (-1) (0) (12)).2 (Convex.inter (hs (0) (0) (-10) (19)).2 (Convex.inter (hs (0) (0) (1) (10)).2 (Convex.inter (hs (0) (1) (0) (12)).2 ((hs (1) (0) (0) (12)).2)))))
/-- The set of neuron 2: the open convex hull of (-12, -12, -20), (-12, -12, 0), (-12, 12, -20), (-12, 12, 0), (12, -12, -20), (12, -12, 0), (12, 12, -20), (12, 12, 0). -/
abbrev S1 : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | (-1) * x 0 + (0) * x 1 + (0) * x 2 < (12)} ∩ ({x | (0) * x 0 + (-1) * x 1 + (0) * x 2 < (12)} ∩ ({x | (0) * x 0 + (0) * x 1 + (-1) * x 2 < (20)} ∩ ({x | (0) * x 0 + (0) * x 1 + (1) * x 2 < (0)} ∩ ({x | (0) * x 0 + (1) * x 1 + (0) * x 2 < (12)} ∩ ({x | (1) * x 0 + (0) * x 1 + (0) * x 2 < (12)})))))
theorem open1 : IsOpen S1 :=
  IsOpen.inter (hs (-1) (0) (0) (12)).1 (IsOpen.inter (hs (0) (-1) (0) (12)).1 (IsOpen.inter (hs (0) (0) (-1) (20)).1 (IsOpen.inter (hs (0) (0) (1) (0)).1 (IsOpen.inter (hs (0) (1) (0) (12)).1 ((hs (1) (0) (0) (12)).1)))))
theorem convex1 : Convex ℝ S1 :=
  Convex.inter (hs (-1) (0) (0) (12)).2 (Convex.inter (hs (0) (-1) (0) (12)).2 (Convex.inter (hs (0) (0) (-1) (20)).2 (Convex.inter (hs (0) (0) (1) (0)).2 (Convex.inter (hs (0) (1) (0) (12)).2 ((hs (1) (0) (0) (12)).2)))))
/-- The set of neuron 3: the open convex hull of (-6, -6, -18), (-6, -6, -16), (-6, 6, -6), (-6, 6, -4), (-2, 6, 0), (0, 6, 0), (6, -6, -6), (6, -6, -4), (6, -2, 0), (6, 0, 0). -/
abbrev S2 : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | (-1) * x 0 + (0) * x 1 + (0) * x 2 < (6)} ∩ ({x | (0) * x 0 + (-1) * x 1 + (0) * x 2 < (6)} ∩ ({x | (1) * x 0 + (1) * x 1 + (-1) * x 2 < (6)} ∩ ({x | (-1) * x 0 + (-1) * x 1 + (1) * x 2 < (-4)} ∩ ({x | (0) * x 0 + (1) * x 1 + (0) * x 2 < (6)} ∩ ({x | (0) * x 0 + (0) * x 1 + (1) * x 2 < (0)} ∩ ({x | (1) * x 0 + (0) * x 1 + (0) * x 2 < (6)}))))))
theorem open2 : IsOpen S2 :=
  IsOpen.inter (hs (-1) (0) (0) (6)).1 (IsOpen.inter (hs (0) (-1) (0) (6)).1 (IsOpen.inter (hs (1) (1) (-1) (6)).1 (IsOpen.inter (hs (-1) (-1) (1) (-4)).1 (IsOpen.inter (hs (0) (1) (0) (6)).1 (IsOpen.inter (hs (0) (0) (1) (0)).1 ((hs (1) (0) (0) (6)).1))))))
theorem convex2 : Convex ℝ S2 :=
  Convex.inter (hs (-1) (0) (0) (6)).2 (Convex.inter (hs (0) (-1) (0) (6)).2 (Convex.inter (hs (1) (1) (-1) (6)).2 (Convex.inter (hs (-1) (-1) (1) (-4)).2 (Convex.inter (hs (0) (1) (0) (6)).2 (Convex.inter (hs (0) (0) (1) (0)).2 ((hs (1) (0) (0) (6)).2))))))
/-- The set of neuron 4: the open convex hull of (-6, -1, -10), (-6, 1, -10), (-1, -1, 0), (-1, 1, 0), (0, 0, 2), (1, -1, 0), (1, 1, 0), (6, -1, -10), (6, 1, -10). -/
abbrev S3 : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | (-2) * x 0 + (0) * x 1 + (1) * x 2 < (2)} ∩ ({x | (0) * x 0 + (0) * x 1 + (-1) * x 2 < (10)} ∩ ({x | (0) * x 0 + (-1) * x 1 + (0) * x 2 < (1)} ∩ ({x | (0) * x 0 + (1) * x 1 + (0) * x 2 < (1)} ∩ ({x | (0) * x 0 + (-2) * x 1 + (1) * x 2 < (2)} ∩ ({x | (0) * x 0 + (2) * x 1 + (1) * x 2 < (2)} ∩ ({x | (2) * x 0 + (0) * x 1 + (1) * x 2 < (2)}))))))
theorem open3 : IsOpen S3 :=
  IsOpen.inter (hs (-2) (0) (1) (2)).1 (IsOpen.inter (hs (0) (0) (-1) (10)).1 (IsOpen.inter (hs (0) (-1) (0) (1)).1 (IsOpen.inter (hs (0) (1) (0) (1)).1 (IsOpen.inter (hs (0) (-2) (1) (2)).1 (IsOpen.inter (hs (0) (2) (1) (2)).1 ((hs (2) (0) (1) (2)).1))))))
theorem convex3 : Convex ℝ S3 :=
  Convex.inter (hs (-2) (0) (1) (2)).2 (Convex.inter (hs (0) (0) (-1) (10)).2 (Convex.inter (hs (0) (-1) (0) (1)).2 (Convex.inter (hs (0) (1) (0) (1)).2 (Convex.inter (hs (0) (-2) (1) (2)).2 (Convex.inter (hs (0) (2) (1) (2)).2 ((hs (2) (0) (1) (2)).2))))))
/-- The set of neuron 5: the open convex hull of (-1, -6, -10), (-1, -1, 0), (-1, 1, 0), (-1, 6, -10), (0, 0, 2), (1, -6, -10), (1, -1, 0), (1, 1, 0), (1, 6, -10). -/
abbrev S4 : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | (-1) * x 0 + (0) * x 1 + (0) * x 2 < (1)} ∩ ({x | (0) * x 0 + (-2) * x 1 + (1) * x 2 < (2)} ∩ ({x | (0) * x 0 + (0) * x 1 + (-1) * x 2 < (10)} ∩ ({x | (-2) * x 0 + (0) * x 1 + (1) * x 2 < (2)} ∩ ({x | (0) * x 0 + (2) * x 1 + (1) * x 2 < (2)} ∩ ({x | (2) * x 0 + (0) * x 1 + (1) * x 2 < (2)} ∩ ({x | (1) * x 0 + (0) * x 1 + (0) * x 2 < (1)}))))))
theorem open4 : IsOpen S4 :=
  IsOpen.inter (hs (-1) (0) (0) (1)).1 (IsOpen.inter (hs (0) (-2) (1) (2)).1 (IsOpen.inter (hs (0) (0) (-1) (10)).1 (IsOpen.inter (hs (-2) (0) (1) (2)).1 (IsOpen.inter (hs (0) (2) (1) (2)).1 (IsOpen.inter (hs (2) (0) (1) (2)).1 ((hs (1) (0) (0) (1)).1))))))
theorem convex4 : Convex ℝ S4 :=
  Convex.inter (hs (-1) (0) (0) (1)).2 (Convex.inter (hs (0) (-2) (1) (2)).2 (Convex.inter (hs (0) (0) (-1) (10)).2 (Convex.inter (hs (-2) (0) (1) (2)).2 (Convex.inter (hs (0) (2) (1) (2)).2 (Convex.inter (hs (2) (0) (1) (2)).2 ((hs (1) (0) (0) (1)).2))))))
/-- The set of neuron 6: the open convex hull of (-1/10, -1/10, 6/5), (-1/10, -1/10, 3/2), (-1/10, 1/10, 6/5), (-1/10, 1/10, 3/2), (1/10, -1/10, 6/5), (1/10, -1/10, 3/2), (1/10, 1/10, 6/5), (1/10, 1/10, 3/2), (12/5, 12/5, -3/20), (12/5, 12/5, -1/20), (12/5, 13/5, -3/20), (12/5, 13/5, -1/20), (13/5, 12/5, -3/20), (13/5, 12/5, -1/20), (13/5, 13/5, -3/20), (13/5, 13/5, -1/20). -/
abbrev S5 : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | (-10) * x 0 + (0) * x 1 + (0) * x 2 < (1)} ∩ ({x | (0) * x 0 + (-10) * x 1 + (0) * x 2 < (1)} ∩ ({x | (-270) * x 0 + (0) * x 1 + (-500) * x 2 < (-573)} ∩ ({x | (0) * x 0 + (-270) * x 1 + (-500) * x 2 < (-573)} ∩ ({x | (0) * x 0 + (0) * x 1 + (2) * x 2 < (3)} ∩ ({x | (-5) * x 0 + (5) * x 1 + (0) * x 2 < (1)} ∩ ({x | (0) * x 0 + (310) * x 1 + (500) * x 2 < (781)} ∩ ({x | (5) * x 0 + (-5) * x 1 + (0) * x 2 < (1)} ∩ ({x | (310) * x 0 + (0) * x 1 + (500) * x 2 < (781)} ∩ ({x | (0) * x 0 + (0) * x 1 + (-20) * x 2 < (3)} ∩ ({x | (0) * x 0 + (5) * x 1 + (0) * x 2 < (13)} ∩ ({x | (5) * x 0 + (0) * x 1 + (0) * x 2 < (13)})))))))))))
theorem open5 : IsOpen S5 :=
  IsOpen.inter (hs (-10) (0) (0) (1)).1 (IsOpen.inter (hs (0) (-10) (0) (1)).1 (IsOpen.inter (hs (-270) (0) (-500) (-573)).1 (IsOpen.inter (hs (0) (-270) (-500) (-573)).1 (IsOpen.inter (hs (0) (0) (2) (3)).1 (IsOpen.inter (hs (-5) (5) (0) (1)).1 (IsOpen.inter (hs (0) (310) (500) (781)).1 (IsOpen.inter (hs (5) (-5) (0) (1)).1 (IsOpen.inter (hs (310) (0) (500) (781)).1 (IsOpen.inter (hs (0) (0) (-20) (3)).1 (IsOpen.inter (hs (0) (5) (0) (13)).1 ((hs (5) (0) (0) (13)).1)))))))))))
theorem convex5 : Convex ℝ S5 :=
  Convex.inter (hs (-10) (0) (0) (1)).2 (Convex.inter (hs (0) (-10) (0) (1)).2 (Convex.inter (hs (-270) (0) (-500) (-573)).2 (Convex.inter (hs (0) (-270) (-500) (-573)).2 (Convex.inter (hs (0) (0) (2) (3)).2 (Convex.inter (hs (-5) (5) (0) (1)).2 (Convex.inter (hs (0) (310) (500) (781)).2 (Convex.inter (hs (5) (-5) (0) (1)).2 (Convex.inter (hs (310) (0) (500) (781)).2 (Convex.inter (hs (0) (0) (-20) (3)).2 (Convex.inter (hs (0) (5) (0) (13)).2 ((hs (5) (0) (0) (13)).2)))))))))))
/-- The six sets. -/
abbrev U : Fin 6 → Set (EuclideanSpace ℝ (Fin 3)) := ![S0, S1, S2, S3, S4, S5]
theorem cw0 : ({0, 1, 2, 3} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_quadruples_6.code := by
  simp [OMA.S_neural_code_six_neurons_quadruples_6.code]
theorem wit0 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({0, 1, 2, 3} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (7 / 4) ∧ x 1 = (3 / 4) ∧ x 2 = (-7 / 4) :=
    ⟨!₂[(7 / 4), (3 / 4), (-7 / 4)], rfl, rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∈ S0 := by norm_num [S0, e0, e1, e2]
  have m1 : x ∈ S1 := by norm_num [S1, e0, e1, e2]
  have m2 : x ∈ S2 := by norm_num [S2, e0, e1, e2]
  have m3 : x ∈ S3 := by norm_num [S3, e0, e1, e2]
  have m4 : x ∉ S4 := by norm_num [S4, e0, e1, e2]
  have m5 : x ∉ S5 := by norm_num [S5, e0, e1, e2]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_true (m0 : _ ∈ S0) (by decide)
  · exact iff_of_true (m1 : _ ∈ S1) (by decide)
  · exact iff_of_true (m2 : _ ∈ S2) (by decide)
  · exact iff_of_true (m3 : _ ∈ S3) (by decide)
  · exact iff_of_false (m4 : _ ∉ S4) (by decide)
  · exact iff_of_false (m5 : _ ∉ S5) (by decide)
theorem cw1 : ({0, 1, 2, 4} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_quadruples_6.code := by
  simp [OMA.S_neural_code_six_neurons_quadruples_6.code]
theorem wit1 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({0, 1, 2, 4} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (3 / 4) ∧ x 1 = (7 / 4) ∧ x 2 = (-7 / 4) :=
    ⟨!₂[(3 / 4), (7 / 4), (-7 / 4)], rfl, rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∈ S0 := by norm_num [S0, e0, e1, e2]
  have m1 : x ∈ S1 := by norm_num [S1, e0, e1, e2]
  have m2 : x ∈ S2 := by norm_num [S2, e0, e1, e2]
  have m3 : x ∉ S3 := by norm_num [S3, e0, e1, e2]
  have m4 : x ∈ S4 := by norm_num [S4, e0, e1, e2]
  have m5 : x ∉ S5 := by norm_num [S5, e0, e1, e2]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_true (m0 : _ ∈ S0) (by decide)
  · exact iff_of_true (m1 : _ ∈ S1) (by decide)
  · exact iff_of_true (m2 : _ ∈ S2) (by decide)
  · exact iff_of_false (m3 : _ ∉ S3) (by decide)
  · exact iff_of_true (m4 : _ ∈ S4) (by decide)
  · exact iff_of_false (m5 : _ ∉ S5) (by decide)
theorem cw2 : ({0, 1, 2, 5} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_quadruples_6.code := by
  simp [OMA.S_neural_code_six_neurons_quadruples_6.code]
theorem wit2 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({0, 1, 2, 5} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (12 / 5) ∧ x 1 = (51 / 20) ∧ x 2 = (-1 / 20) :=
    ⟨!₂[(12 / 5), (51 / 20), (-1 / 20)], rfl, rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∈ S0 := by norm_num [S0, e0, e1, e2]
  have m1 : x ∈ S1 := by norm_num [S1, e0, e1, e2]
  have m2 : x ∈ S2 := by norm_num [S2, e0, e1, e2]
  have m3 : x ∉ S3 := by norm_num [S3, e0, e1, e2]
  have m4 : x ∉ S4 := by norm_num [S4, e0, e1, e2]
  have m5 : x ∈ S5 := by norm_num [S5, e0, e1, e2]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_true (m0 : _ ∈ S0) (by decide)
  · exact iff_of_true (m1 : _ ∈ S1) (by decide)
  · exact iff_of_true (m2 : _ ∈ S2) (by decide)
  · exact iff_of_false (m3 : _ ∉ S3) (by decide)
  · exact iff_of_false (m4 : _ ∉ S4) (by decide)
  · exact iff_of_true (m5 : _ ∈ S5) (by decide)
theorem cw3 : ({0, 1, 3, 4} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_quadruples_6.code := by
  simp [OMA.S_neural_code_six_neurons_quadruples_6.code]
theorem wit3 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({0, 1, 3, 4} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (0) ∧ x 1 = (0) ∧ x 2 = (-1 / 10) :=
    ⟨!₂[(0), (0), (-1 / 10)], rfl, rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∈ S0 := by norm_num [S0, e0, e1, e2]
  have m1 : x ∈ S1 := by norm_num [S1, e0, e1, e2]
  have m2 : x ∉ S2 := by norm_num [S2, e0, e1, e2]
  have m3 : x ∈ S3 := by norm_num [S3, e0, e1, e2]
  have m4 : x ∈ S4 := by norm_num [S4, e0, e1, e2]
  have m5 : x ∉ S5 := by norm_num [S5, e0, e1, e2]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_true (m0 : _ ∈ S0) (by decide)
  · exact iff_of_true (m1 : _ ∈ S1) (by decide)
  · exact iff_of_false (m2 : _ ∉ S2) (by decide)
  · exact iff_of_true (m3 : _ ∈ S3) (by decide)
  · exact iff_of_true (m4 : _ ∈ S4) (by decide)
  · exact iff_of_false (m5 : _ ∉ S5) (by decide)
theorem cw4 : ({0, 3, 4, 5} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_quadruples_6.code := by
  simp [OMA.S_neural_code_six_neurons_quadruples_6.code]
theorem wit4 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({0, 3, 4, 5} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (3 / 10) ∧ x 1 = (3 / 10) ∧ x 2 = (1) :=
    ⟨!₂[(3 / 10), (3 / 10), (1)], rfl, rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∈ S0 := by norm_num [S0, e0, e1, e2]
  have m1 : x ∉ S1 := by norm_num [S1, e0, e1, e2]
  have m2 : x ∉ S2 := by norm_num [S2, e0, e1, e2]
  have m3 : x ∈ S3 := by norm_num [S3, e0, e1, e2]
  have m4 : x ∈ S4 := by norm_num [S4, e0, e1, e2]
  have m5 : x ∈ S5 := by norm_num [S5, e0, e1, e2]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_true (m0 : _ ∈ S0) (by decide)
  · exact iff_of_false (m1 : _ ∉ S1) (by decide)
  · exact iff_of_false (m2 : _ ∉ S2) (by decide)
  · exact iff_of_true (m3 : _ ∈ S3) (by decide)
  · exact iff_of_true (m4 : _ ∈ S4) (by decide)
  · exact iff_of_true (m5 : _ ∈ S5) (by decide)
theorem cw5 : ({1, 2, 3, 4} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_quadruples_6.code := by
  simp [OMA.S_neural_code_six_neurons_quadruples_6.code]
theorem wit5 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({1, 2, 3, 4} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (1 / 2) ∧ x 1 = (1 / 2) ∧ x 2 = (-7 / 2) :=
    ⟨!₂[(1 / 2), (1 / 2), (-7 / 2)], rfl, rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∉ S0 := by norm_num [S0, e0, e1, e2]
  have m1 : x ∈ S1 := by norm_num [S1, e0, e1, e2]
  have m2 : x ∈ S2 := by norm_num [S2, e0, e1, e2]
  have m3 : x ∈ S3 := by norm_num [S3, e0, e1, e2]
  have m4 : x ∈ S4 := by norm_num [S4, e0, e1, e2]
  have m5 : x ∉ S5 := by norm_num [S5, e0, e1, e2]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_false (m0 : _ ∉ S0) (by decide)
  · exact iff_of_true (m1 : _ ∈ S1) (by decide)
  · exact iff_of_true (m2 : _ ∈ S2) (by decide)
  · exact iff_of_true (m3 : _ ∈ S3) (by decide)
  · exact iff_of_true (m4 : _ ∈ S4) (by decide)
  · exact iff_of_false (m5 : _ ∉ S5) (by decide)
theorem cw6 : ({0, 1, 2} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_quadruples_6.code := by
  simp [OMA.S_neural_code_six_neurons_quadruples_6.code]
theorem wit6 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({0, 1, 2} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (0) ∧ x 1 = (4) ∧ x 2 = (-1 / 10) :=
    ⟨!₂[(0), (4), (-1 / 10)], rfl, rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∈ S0 := by norm_num [S0, e0, e1, e2]
  have m1 : x ∈ S1 := by norm_num [S1, e0, e1, e2]
  have m2 : x ∈ S2 := by norm_num [S2, e0, e1, e2]
  have m3 : x ∉ S3 := by norm_num [S3, e0, e1, e2]
  have m4 : x ∉ S4 := by norm_num [S4, e0, e1, e2]
  have m5 : x ∉ S5 := by norm_num [S5, e0, e1, e2]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_true (m0 : _ ∈ S0) (by decide)
  · exact iff_of_true (m1 : _ ∈ S1) (by decide)
  · exact iff_of_true (m2 : _ ∈ S2) (by decide)
  · exact iff_of_false (m3 : _ ∉ S3) (by decide)
  · exact iff_of_false (m4 : _ ∉ S4) (by decide)
  · exact iff_of_false (m5 : _ ∉ S5) (by decide)
theorem cw7 : ({0, 1, 3} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_quadruples_6.code := by
  simp [OMA.S_neural_code_six_neurons_quadruples_6.code]
theorem wit7 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({0, 1, 3} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (1) ∧ x 1 = (0) ∧ x 2 = (-1 / 10) :=
    ⟨!₂[(1), (0), (-1 / 10)], rfl, rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∈ S0 := by norm_num [S0, e0, e1, e2]
  have m1 : x ∈ S1 := by norm_num [S1, e0, e1, e2]
  have m2 : x ∉ S2 := by norm_num [S2, e0, e1, e2]
  have m3 : x ∈ S3 := by norm_num [S3, e0, e1, e2]
  have m4 : x ∉ S4 := by norm_num [S4, e0, e1, e2]
  have m5 : x ∉ S5 := by norm_num [S5, e0, e1, e2]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_true (m0 : _ ∈ S0) (by decide)
  · exact iff_of_true (m1 : _ ∈ S1) (by decide)
  · exact iff_of_false (m2 : _ ∉ S2) (by decide)
  · exact iff_of_true (m3 : _ ∈ S3) (by decide)
  · exact iff_of_false (m4 : _ ∉ S4) (by decide)
  · exact iff_of_false (m5 : _ ∉ S5) (by decide)
theorem cw8 : ({0, 1, 4} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_quadruples_6.code := by
  simp [OMA.S_neural_code_six_neurons_quadruples_6.code]
theorem wit8 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({0, 1, 4} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (0) ∧ x 1 = (1) ∧ x 2 = (-1 / 10) :=
    ⟨!₂[(0), (1), (-1 / 10)], rfl, rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∈ S0 := by norm_num [S0, e0, e1, e2]
  have m1 : x ∈ S1 := by norm_num [S1, e0, e1, e2]
  have m2 : x ∉ S2 := by norm_num [S2, e0, e1, e2]
  have m3 : x ∉ S3 := by norm_num [S3, e0, e1, e2]
  have m4 : x ∈ S4 := by norm_num [S4, e0, e1, e2]
  have m5 : x ∉ S5 := by norm_num [S5, e0, e1, e2]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_true (m0 : _ ∈ S0) (by decide)
  · exact iff_of_true (m1 : _ ∈ S1) (by decide)
  · exact iff_of_false (m2 : _ ∉ S2) (by decide)
  · exact iff_of_false (m3 : _ ∉ S3) (by decide)
  · exact iff_of_true (m4 : _ ∈ S4) (by decide)
  · exact iff_of_false (m5 : _ ∉ S5) (by decide)
theorem cw9 : ({0, 3, 4} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_quadruples_6.code := by
  simp [OMA.S_neural_code_six_neurons_quadruples_6.code]
theorem wit9 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({0, 3, 4} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (0) ∧ x 1 = (0) ∧ x 2 = (0) :=
    ⟨!₂[(0), (0), (0)], rfl, rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∈ S0 := by norm_num [S0, e0, e1, e2]
  have m1 : x ∉ S1 := by norm_num [S1, e0, e1, e2]
  have m2 : x ∉ S2 := by norm_num [S2, e0, e1, e2]
  have m3 : x ∈ S3 := by norm_num [S3, e0, e1, e2]
  have m4 : x ∈ S4 := by norm_num [S4, e0, e1, e2]
  have m5 : x ∉ S5 := by norm_num [S5, e0, e1, e2]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_true (m0 : _ ∈ S0) (by decide)
  · exact iff_of_false (m1 : _ ∉ S1) (by decide)
  · exact iff_of_false (m2 : _ ∉ S2) (by decide)
  · exact iff_of_true (m3 : _ ∈ S3) (by decide)
  · exact iff_of_true (m4 : _ ∈ S4) (by decide)
  · exact iff_of_false (m5 : _ ∉ S5) (by decide)
theorem cw10 : ({1, 2, 3} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_quadruples_6.code := by
  simp [OMA.S_neural_code_six_neurons_quadruples_6.code]
theorem wit10 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({1, 2, 3} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (7 / 4) ∧ x 1 = (3 / 4) ∧ x 2 = (-2) :=
    ⟨!₂[(7 / 4), (3 / 4), (-2)], rfl, rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∉ S0 := by norm_num [S0, e0, e1, e2]
  have m1 : x ∈ S1 := by norm_num [S1, e0, e1, e2]
  have m2 : x ∈ S2 := by norm_num [S2, e0, e1, e2]
  have m3 : x ∈ S3 := by norm_num [S3, e0, e1, e2]
  have m4 : x ∉ S4 := by norm_num [S4, e0, e1, e2]
  have m5 : x ∉ S5 := by norm_num [S5, e0, e1, e2]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_false (m0 : _ ∉ S0) (by decide)
  · exact iff_of_true (m1 : _ ∈ S1) (by decide)
  · exact iff_of_true (m2 : _ ∈ S2) (by decide)
  · exact iff_of_true (m3 : _ ∈ S3) (by decide)
  · exact iff_of_false (m4 : _ ∉ S4) (by decide)
  · exact iff_of_false (m5 : _ ∉ S5) (by decide)
theorem cw11 : ({1, 2, 4} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_quadruples_6.code := by
  simp [OMA.S_neural_code_six_neurons_quadruples_6.code]
theorem wit11 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({1, 2, 4} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (0) ∧ x 1 = (2) ∧ x 2 = (-21 / 10) :=
    ⟨!₂[(0), (2), (-21 / 10)], rfl, rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∉ S0 := by norm_num [S0, e0, e1, e2]
  have m1 : x ∈ S1 := by norm_num [S1, e0, e1, e2]
  have m2 : x ∈ S2 := by norm_num [S2, e0, e1, e2]
  have m3 : x ∉ S3 := by norm_num [S3, e0, e1, e2]
  have m4 : x ∈ S4 := by norm_num [S4, e0, e1, e2]
  have m5 : x ∉ S5 := by norm_num [S5, e0, e1, e2]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_false (m0 : _ ∉ S0) (by decide)
  · exact iff_of_true (m1 : _ ∈ S1) (by decide)
  · exact iff_of_true (m2 : _ ∈ S2) (by decide)
  · exact iff_of_false (m3 : _ ∉ S3) (by decide)
  · exact iff_of_true (m4 : _ ∈ S4) (by decide)
  · exact iff_of_false (m5 : _ ∉ S5) (by decide)
theorem cw12 : ({1, 3, 4} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_quadruples_6.code := by
  simp [OMA.S_neural_code_six_neurons_quadruples_6.code]
theorem wit12 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({1, 3, 4} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (0) ∧ x 1 = (0) ∧ x 2 = (-2) :=
    ⟨!₂[(0), (0), (-2)], rfl, rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∉ S0 := by norm_num [S0, e0, e1, e2]
  have m1 : x ∈ S1 := by norm_num [S1, e0, e1, e2]
  have m2 : x ∉ S2 := by norm_num [S2, e0, e1, e2]
  have m3 : x ∈ S3 := by norm_num [S3, e0, e1, e2]
  have m4 : x ∈ S4 := by norm_num [S4, e0, e1, e2]
  have m5 : x ∉ S5 := by norm_num [S5, e0, e1, e2]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_false (m0 : _ ∉ S0) (by decide)
  · exact iff_of_true (m1 : _ ∈ S1) (by decide)
  · exact iff_of_false (m2 : _ ∉ S2) (by decide)
  · exact iff_of_true (m3 : _ ∈ S3) (by decide)
  · exact iff_of_true (m4 : _ ∈ S4) (by decide)
  · exact iff_of_false (m5 : _ ∉ S5) (by decide)
theorem cw13 : ({0, 1} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_quadruples_6.code := by
  simp [OMA.S_neural_code_six_neurons_quadruples_6.code]
theorem wit13 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({0, 1} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (17 / 20) ∧ x 1 = (21 / 20) ∧ x 2 = (-1 / 10) :=
    ⟨!₂[(17 / 20), (21 / 20), (-1 / 10)], rfl, rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∈ S0 := by norm_num [S0, e0, e1, e2]
  have m1 : x ∈ S1 := by norm_num [S1, e0, e1, e2]
  have m2 : x ∉ S2 := by norm_num [S2, e0, e1, e2]
  have m3 : x ∉ S3 := by norm_num [S3, e0, e1, e2]
  have m4 : x ∉ S4 := by norm_num [S4, e0, e1, e2]
  have m5 : x ∉ S5 := by norm_num [S5, e0, e1, e2]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_true (m0 : _ ∈ S0) (by decide)
  · exact iff_of_true (m1 : _ ∈ S1) (by decide)
  · exact iff_of_false (m2 : _ ∉ S2) (by decide)
  · exact iff_of_false (m3 : _ ∉ S3) (by decide)
  · exact iff_of_false (m4 : _ ∉ S4) (by decide)
  · exact iff_of_false (m5 : _ ∉ S5) (by decide)
theorem cw14 : ({0, 5} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_quadruples_6.code := by
  simp [OMA.S_neural_code_six_neurons_quadruples_6.code]
theorem wit14 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({0, 5} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (2123 / 1000) ∧ x 1 = (2123 / 1000) ∧ x 2 = (0) :=
    ⟨!₂[(2123 / 1000), (2123 / 1000), (0)], rfl, rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∈ S0 := by norm_num [S0, e0, e1, e2]
  have m1 : x ∉ S1 := by norm_num [S1, e0, e1, e2]
  have m2 : x ∉ S2 := by norm_num [S2, e0, e1, e2]
  have m3 : x ∉ S3 := by norm_num [S3, e0, e1, e2]
  have m4 : x ∉ S4 := by norm_num [S4, e0, e1, e2]
  have m5 : x ∈ S5 := by norm_num [S5, e0, e1, e2]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_true (m0 : _ ∈ S0) (by decide)
  · exact iff_of_false (m1 : _ ∉ S1) (by decide)
  · exact iff_of_false (m2 : _ ∉ S2) (by decide)
  · exact iff_of_false (m3 : _ ∉ S3) (by decide)
  · exact iff_of_false (m4 : _ ∉ S4) (by decide)
  · exact iff_of_true (m5 : _ ∈ S5) (by decide)
theorem cw15 : ({1, 2} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_quadruples_6.code := by
  simp [OMA.S_neural_code_six_neurons_quadruples_6.code]
theorem wit15 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({1, 2} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (0) ∧ x 1 = (9 / 4) ∧ x 2 = (-2) :=
    ⟨!₂[(0), (9 / 4), (-2)], rfl, rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∉ S0 := by norm_num [S0, e0, e1, e2]
  have m1 : x ∈ S1 := by norm_num [S1, e0, e1, e2]
  have m2 : x ∈ S2 := by norm_num [S2, e0, e1, e2]
  have m3 : x ∉ S3 := by norm_num [S3, e0, e1, e2]
  have m4 : x ∉ S4 := by norm_num [S4, e0, e1, e2]
  have m5 : x ∉ S5 := by norm_num [S5, e0, e1, e2]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_false (m0 : _ ∉ S0) (by decide)
  · exact iff_of_true (m1 : _ ∈ S1) (by decide)
  · exact iff_of_true (m2 : _ ∈ S2) (by decide)
  · exact iff_of_false (m3 : _ ∉ S3) (by decide)
  · exact iff_of_false (m4 : _ ∉ S4) (by decide)
  · exact iff_of_false (m5 : _ ∉ S5) (by decide)
theorem cw16 : ({1, 3} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_quadruples_6.code := by
  simp [OMA.S_neural_code_six_neurons_quadruples_6.code]
theorem wit16 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({1, 3} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (1) ∧ x 1 = (0) ∧ x 2 = (-2) :=
    ⟨!₂[(1), (0), (-2)], rfl, rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∉ S0 := by norm_num [S0, e0, e1, e2]
  have m1 : x ∈ S1 := by norm_num [S1, e0, e1, e2]
  have m2 : x ∉ S2 := by norm_num [S2, e0, e1, e2]
  have m3 : x ∈ S3 := by norm_num [S3, e0, e1, e2]
  have m4 : x ∉ S4 := by norm_num [S4, e0, e1, e2]
  have m5 : x ∉ S5 := by norm_num [S5, e0, e1, e2]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_false (m0 : _ ∉ S0) (by decide)
  · exact iff_of_true (m1 : _ ∈ S1) (by decide)
  · exact iff_of_false (m2 : _ ∉ S2) (by decide)
  · exact iff_of_true (m3 : _ ∈ S3) (by decide)
  · exact iff_of_false (m4 : _ ∉ S4) (by decide)
  · exact iff_of_false (m5 : _ ∉ S5) (by decide)
theorem cw17 : ({1, 4} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_quadruples_6.code := by
  simp [OMA.S_neural_code_six_neurons_quadruples_6.code]
theorem wit17 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({1, 4} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (3 / 4) ∧ x 1 = (1) ∧ x 2 = (-2) :=
    ⟨!₂[(3 / 4), (1), (-2)], rfl, rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∉ S0 := by norm_num [S0, e0, e1, e2]
  have m1 : x ∈ S1 := by norm_num [S1, e0, e1, e2]
  have m2 : x ∉ S2 := by norm_num [S2, e0, e1, e2]
  have m3 : x ∉ S3 := by norm_num [S3, e0, e1, e2]
  have m4 : x ∈ S4 := by norm_num [S4, e0, e1, e2]
  have m5 : x ∉ S5 := by norm_num [S5, e0, e1, e2]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_false (m0 : _ ∉ S0) (by decide)
  · exact iff_of_true (m1 : _ ∈ S1) (by decide)
  · exact iff_of_false (m2 : _ ∉ S2) (by decide)
  · exact iff_of_false (m3 : _ ∉ S3) (by decide)
  · exact iff_of_true (m4 : _ ∈ S4) (by decide)
  · exact iff_of_false (m5 : _ ∉ S5) (by decide)
theorem cw18 : ({0} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_quadruples_6.code := by
  simp [OMA.S_neural_code_six_neurons_quadruples_6.code]
theorem wit18 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({0} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (1) ∧ x 1 = (1) ∧ x 2 = (0) :=
    ⟨!₂[(1), (1), (0)], rfl, rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∈ S0 := by norm_num [S0, e0, e1, e2]
  have m1 : x ∉ S1 := by norm_num [S1, e0, e1, e2]
  have m2 : x ∉ S2 := by norm_num [S2, e0, e1, e2]
  have m3 : x ∉ S3 := by norm_num [S3, e0, e1, e2]
  have m4 : x ∉ S4 := by norm_num [S4, e0, e1, e2]
  have m5 : x ∉ S5 := by norm_num [S5, e0, e1, e2]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_true (m0 : _ ∈ S0) (by decide)
  · exact iff_of_false (m1 : _ ∉ S1) (by decide)
  · exact iff_of_false (m2 : _ ∉ S2) (by decide)
  · exact iff_of_false (m3 : _ ∉ S3) (by decide)
  · exact iff_of_false (m4 : _ ∉ S4) (by decide)
  · exact iff_of_false (m5 : _ ∉ S5) (by decide)
theorem cw19 : ({1} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_quadruples_6.code := by
  simp [OMA.S_neural_code_six_neurons_quadruples_6.code]
theorem wit19 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({1} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (0) ∧ x 1 = (0) ∧ x 2 = (-10) :=
    ⟨!₂[(0), (0), (-10)], rfl, rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∉ S0 := by norm_num [S0, e0, e1, e2]
  have m1 : x ∈ S1 := by norm_num [S1, e0, e1, e2]
  have m2 : x ∉ S2 := by norm_num [S2, e0, e1, e2]
  have m3 : x ∉ S3 := by norm_num [S3, e0, e1, e2]
  have m4 : x ∉ S4 := by norm_num [S4, e0, e1, e2]
  have m5 : x ∉ S5 := by norm_num [S5, e0, e1, e2]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_false (m0 : _ ∉ S0) (by decide)
  · exact iff_of_true (m1 : _ ∈ S1) (by decide)
  · exact iff_of_false (m2 : _ ∉ S2) (by decide)
  · exact iff_of_false (m3 : _ ∉ S3) (by decide)
  · exact iff_of_false (m4 : _ ∉ S4) (by decide)
  · exact iff_of_false (m5 : _ ∉ S5) (by decide)
theorem cw20 : (∅ : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_quadruples_6.code := by
  simp [OMA.S_neural_code_six_neurons_quadruples_6.code]
theorem wit20 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ (∅ : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (0) ∧ x 1 = (0) ∧ x 2 = (-20) :=
    ⟨!₂[(0), (0), (-20)], rfl, rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∉ S0 := by norm_num [S0, e0, e1, e2]
  have m1 : x ∉ S1 := by norm_num [S1, e0, e1, e2]
  have m2 : x ∉ S2 := by norm_num [S2, e0, e1, e2]
  have m3 : x ∉ S3 := by norm_num [S3, e0, e1, e2]
  have m4 : x ∉ S4 := by norm_num [S4, e0, e1, e2]
  have m5 : x ∉ S5 := by norm_num [S5, e0, e1, e2]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_false (m0 : _ ∉ S0) (by decide)
  · exact iff_of_false (m1 : _ ∉ S1) (by decide)
  · exact iff_of_false (m2 : _ ∉ S2) (by decide)
  · exact iff_of_false (m3 : _ ∉ S3) (by decide)
  · exact iff_of_false (m4 : _ ∉ S4) (by decide)
  · exact iff_of_false (m5 : _ ∉ S5) (by decide)
set_option maxHeartbeats 4000000 in
/-- The neurons whose sets hold a given point always form a codeword. -/
theorem key (x : EuclideanSpace ℝ (Fin 3)) (σ : Finset (Fin 6))
    (h0 : ((-1) * x 0 + (0) * x 1 + (0) * x 2 < (12) ∧ (0) * x 0 + (-1) * x 1 + (0) * x 2 < (12) ∧ (0) * x 0 + (0) * x 1 + (-10) * x 2 < (19) ∧ (0) * x 0 + (0) * x 1 + (1) * x 2 < (10) ∧ (0) * x 0 + (1) * x 1 + (0) * x 2 < (12) ∧ (1) * x 0 + (0) * x 1 + (0) * x 2 < (12)) ↔ (0 : Fin 6) ∈ σ)
    (h1 : ((-1) * x 0 + (0) * x 1 + (0) * x 2 < (12) ∧ (0) * x 0 + (-1) * x 1 + (0) * x 2 < (12) ∧ (0) * x 0 + (0) * x 1 + (-1) * x 2 < (20) ∧ (0) * x 0 + (0) * x 1 + (1) * x 2 < (0) ∧ (0) * x 0 + (1) * x 1 + (0) * x 2 < (12) ∧ (1) * x 0 + (0) * x 1 + (0) * x 2 < (12)) ↔ (1 : Fin 6) ∈ σ)
    (h2 : ((-1) * x 0 + (0) * x 1 + (0) * x 2 < (6) ∧ (0) * x 0 + (-1) * x 1 + (0) * x 2 < (6) ∧ (1) * x 0 + (1) * x 1 + (-1) * x 2 < (6) ∧ (-1) * x 0 + (-1) * x 1 + (1) * x 2 < (-4) ∧ (0) * x 0 + (1) * x 1 + (0) * x 2 < (6) ∧ (0) * x 0 + (0) * x 1 + (1) * x 2 < (0) ∧ (1) * x 0 + (0) * x 1 + (0) * x 2 < (6)) ↔ (2 : Fin 6) ∈ σ)
    (h3 : ((-2) * x 0 + (0) * x 1 + (1) * x 2 < (2) ∧ (0) * x 0 + (0) * x 1 + (-1) * x 2 < (10) ∧ (0) * x 0 + (-1) * x 1 + (0) * x 2 < (1) ∧ (0) * x 0 + (1) * x 1 + (0) * x 2 < (1) ∧ (0) * x 0 + (-2) * x 1 + (1) * x 2 < (2) ∧ (0) * x 0 + (2) * x 1 + (1) * x 2 < (2) ∧ (2) * x 0 + (0) * x 1 + (1) * x 2 < (2)) ↔ (3 : Fin 6) ∈ σ)
    (h4 : ((-1) * x 0 + (0) * x 1 + (0) * x 2 < (1) ∧ (0) * x 0 + (-2) * x 1 + (1) * x 2 < (2) ∧ (0) * x 0 + (0) * x 1 + (-1) * x 2 < (10) ∧ (-2) * x 0 + (0) * x 1 + (1) * x 2 < (2) ∧ (0) * x 0 + (2) * x 1 + (1) * x 2 < (2) ∧ (2) * x 0 + (0) * x 1 + (1) * x 2 < (2) ∧ (1) * x 0 + (0) * x 1 + (0) * x 2 < (1)) ↔ (4 : Fin 6) ∈ σ)
    (h5 : ((-10) * x 0 + (0) * x 1 + (0) * x 2 < (1) ∧ (0) * x 0 + (-10) * x 1 + (0) * x 2 < (1) ∧ (-270) * x 0 + (0) * x 1 + (-500) * x 2 < (-573) ∧ (0) * x 0 + (-270) * x 1 + (-500) * x 2 < (-573) ∧ (0) * x 0 + (0) * x 1 + (2) * x 2 < (3) ∧ (-5) * x 0 + (5) * x 1 + (0) * x 2 < (1) ∧ (0) * x 0 + (310) * x 1 + (500) * x 2 < (781) ∧ (5) * x 0 + (-5) * x 1 + (0) * x 2 < (1) ∧ (310) * x 0 + (0) * x 1 + (500) * x 2 < (781) ∧ (0) * x 0 + (0) * x 1 + (-20) * x 2 < (3) ∧ (0) * x 0 + (5) * x 1 + (0) * x 2 < (13) ∧ (5) * x 0 + (0) * x 1 + (0) * x 2 < (13)) ↔ (5 : Fin 6) ∈ σ)
    : σ ∈ OMA.S_neural_code_six_neurons_quadruples_6.code := by
  by_cases m0 : (0 : Fin 6) ∈ σ
  · obtain ⟨p0_0, p0_1, p0_2, p0_3, p0_4, p0_5⟩ := h0.mpr m0
    by_cases m1 : (1 : Fin 6) ∈ σ
    · obtain ⟨p1_0, p1_1, p1_2, p1_3, p1_4, p1_5⟩ := h1.mpr m1
      by_cases m2 : (2 : Fin 6) ∈ σ
      · obtain ⟨p2_0, p2_1, p2_2, p2_3, p2_4, p2_5, p2_6⟩ := h2.mpr m2
        by_cases m3 : (3 : Fin 6) ∈ σ
        · obtain ⟨p3_0, p3_1, p3_2, p3_3, p3_4, p3_5, p3_6⟩ := h3.mpr m3
          by_cases m4 : (4 : Fin 6) ∈ σ
          · obtain ⟨p4_0, p4_1, p4_2, p4_3, p4_4, p4_5, p4_6⟩ := h4.mpr m4
            exfalso
            linarith only [p0_2, p2_3, p3_3, p4_6]
          · have n4 := (not_congr h4).mpr m4
            simp only [not_and_or, not_lt] at n4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3, p5_4, p5_5, p5_6, p5_7, p5_8, p5_9, p5_10, p5_11⟩ := h5.mpr m5
              exfalso
              linarith only [p2_3, p3_3, p5_11, p5_9]
            · have n5 := (not_congr h5).mpr m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = {0, 1, 2, 3} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw0
        · have n3 := (not_congr h3).mpr m3
          simp only [not_and_or, not_lt] at n3
          by_cases m4 : (4 : Fin 6) ∈ σ
          · obtain ⟨p4_0, p4_1, p4_2, p4_3, p4_4, p4_5, p4_6⟩ := h4.mpr m4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3, p5_4, p5_5, p5_6, p5_7, p5_8, p5_9, p5_10, p5_11⟩ := h5.mpr m5
              exfalso
              linarith only [p2_3, p4_6, p5_10, p5_9]
            · have n5 := (not_congr h5).mpr m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = {0, 1, 2, 4} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw1
          · have n4 := (not_congr h4).mpr m4
            simp only [not_and_or, not_lt] at n4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3, p5_4, p5_5, p5_6, p5_7, p5_8, p5_9, p5_10, p5_11⟩ := h5.mpr m5
              have e : σ = {0, 1, 2, 5} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw2
            · have n5 := (not_congr h5).mpr m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = {0, 1, 2} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw6
      · have n2 := (not_congr h2).mpr m2
        simp only [not_and_or, not_lt] at n2
        by_cases m3 : (3 : Fin 6) ∈ σ
        · obtain ⟨p3_0, p3_1, p3_2, p3_3, p3_4, p3_5, p3_6⟩ := h3.mpr m3
          by_cases m4 : (4 : Fin 6) ∈ σ
          · obtain ⟨p4_0, p4_1, p4_2, p4_3, p4_4, p4_5, p4_6⟩ := h4.mpr m4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3, p5_4, p5_5, p5_6, p5_7, p5_8, p5_9, p5_10, p5_11⟩ := h5.mpr m5
              exfalso
              linarith only [p1_3, p4_6, p5_2]
            · have n5 := (not_congr h5).mpr m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = {0, 1, 3, 4} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw3
          · have n4 := (not_congr h4).mpr m4
            simp only [not_and_or, not_lt] at n4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3, p5_4, p5_5, p5_6, p5_7, p5_8, p5_9, p5_10, p5_11⟩ := h5.mpr m5
              exfalso
              linarith only [p1_3, p3_6, p5_2]
            · have n5 := (not_congr h5).mpr m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = {0, 1, 3} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw7
        · have n3 := (not_congr h3).mpr m3
          simp only [not_and_or, not_lt] at n3
          by_cases m4 : (4 : Fin 6) ∈ σ
          · obtain ⟨p4_0, p4_1, p4_2, p4_3, p4_4, p4_5, p4_6⟩ := h4.mpr m4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3, p5_4, p5_5, p5_6, p5_7, p5_8, p5_9, p5_10, p5_11⟩ := h5.mpr m5
              exfalso
              linarith only [p1_3, p4_6, p5_2]
            · have n5 := (not_congr h5).mpr m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = {0, 1, 4} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw8
          · have n4 := (not_congr h4).mpr m4
            simp only [not_and_or, not_lt] at n4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3, p5_4, p5_5, p5_6, p5_7, p5_8, p5_9, p5_10, p5_11⟩ := h5.mpr m5
              exfalso
              rcases n2 with n2 | n2 | n2 | n2 | n2 | n2 | n2
              · linarith only [n2, p5_0]
              · linarith only [n2, p5_1]
              · linarith only [n2, p5_10, p5_11, p5_9]
              · linarith only [n2, p1_3, p5_2, p5_3]
              · linarith only [n2, p5_10]
              · linarith only [n2, p1_3]
              · linarith only [n2, p5_11]
            · have n5 := (not_congr h5).mpr m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = {0, 1} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw13
    · have n1 := (not_congr h1).mpr m1
      simp only [not_and_or, not_lt] at n1
      by_cases m2 : (2 : Fin 6) ∈ σ
      · obtain ⟨p2_0, p2_1, p2_2, p2_3, p2_4, p2_5, p2_6⟩ := h2.mpr m2
        exfalso
        rcases n1 with n1 | n1 | n1 | n1 | n1 | n1
        · linarith only [n1, p0_0]
        · linarith only [n1, p0_1]
        · linarith only [n1, p0_2]
        · linarith only [n1, p2_5]
        · linarith only [n1, p0_4]
        · linarith only [n1, p0_5]
      · have n2 := (not_congr h2).mpr m2
        simp only [not_and_or, not_lt] at n2
        by_cases m3 : (3 : Fin 6) ∈ σ
        · obtain ⟨p3_0, p3_1, p3_2, p3_3, p3_4, p3_5, p3_6⟩ := h3.mpr m3
          by_cases m4 : (4 : Fin 6) ∈ σ
          · obtain ⟨p4_0, p4_1, p4_2, p4_3, p4_4, p4_5, p4_6⟩ := h4.mpr m4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3, p5_4, p5_5, p5_6, p5_7, p5_8, p5_9, p5_10, p5_11⟩ := h5.mpr m5
              have e : σ = {0, 3, 4, 5} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw4
            · have n5 := (not_congr h5).mpr m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = {0, 3, 4} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw9
          · have n4 := (not_congr h4).mpr m4
            simp only [not_and_or, not_lt] at n4
            exfalso
            rcases n1 with n1 | n1 | n1 | n1 | n1 | n1
            · linarith only [n1, p0_0]
            · linarith only [n1, p0_1]
            · linarith only [n1, p3_1]
            · rcases n4 with n4 | n4 | n4 | n4 | n4 | n4 | n4
              · linarith only [n1, n4, p3_0]
              · linarith only [n4, p3_4]
              · linarith only [n4, p3_1]
              · linarith only [n4, p3_0]
              · linarith only [n4, p3_5]
              · linarith only [n4, p3_6]
              · linarith only [n1, n4, p3_6]
            · linarith only [n1, p0_4]
            · linarith only [n1, p0_5]
        · have n3 := (not_congr h3).mpr m3
          simp only [not_and_or, not_lt] at n3
          by_cases m4 : (4 : Fin 6) ∈ σ
          · obtain ⟨p4_0, p4_1, p4_2, p4_3, p4_4, p4_5, p4_6⟩ := h4.mpr m4
            exfalso
            rcases n1 with n1 | n1 | n1 | n1 | n1 | n1
            · linarith only [n1, p0_0]
            · linarith only [n1, p0_1]
            · linarith only [n1, p4_2]
            · rcases n3 with n3 | n3 | n3 | n3 | n3 | n3 | n3
              · linarith only [n3, p4_3]
              · linarith only [n3, p4_2]
              · linarith only [n1, n3, p4_1]
              · linarith only [n1, n3, p4_4]
              · linarith only [n3, p4_1]
              · linarith only [n3, p4_4]
              · linarith only [n3, p4_5]
            · linarith only [n1, p0_4]
            · linarith only [n1, p0_5]
          · have n4 := (not_congr h4).mpr m4
            simp only [not_and_or, not_lt] at n4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3, p5_4, p5_5, p5_6, p5_7, p5_8, p5_9, p5_10, p5_11⟩ := h5.mpr m5
              have e : σ = {0, 5} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw14
            · have n5 := (not_congr h5).mpr m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = {0} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw18
  · have n0 := (not_congr h0).mpr m0
    simp only [not_and_or, not_lt] at n0
    by_cases m1 : (1 : Fin 6) ∈ σ
    · obtain ⟨p1_0, p1_1, p1_2, p1_3, p1_4, p1_5⟩ := h1.mpr m1
      by_cases m2 : (2 : Fin 6) ∈ σ
      · obtain ⟨p2_0, p2_1, p2_2, p2_3, p2_4, p2_5, p2_6⟩ := h2.mpr m2
        by_cases m3 : (3 : Fin 6) ∈ σ
        · obtain ⟨p3_0, p3_1, p3_2, p3_3, p3_4, p3_5, p3_6⟩ := h3.mpr m3
          by_cases m4 : (4 : Fin 6) ∈ σ
          · obtain ⟨p4_0, p4_1, p4_2, p4_3, p4_4, p4_5, p4_6⟩ := h4.mpr m4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3, p5_4, p5_5, p5_6, p5_7, p5_8, p5_9, p5_10, p5_11⟩ := h5.mpr m5
              exfalso
              linarith only [p2_3, p3_3, p4_6, p5_9]
            · have n5 := (not_congr h5).mpr m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = {1, 2, 3, 4} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw5
          · have n4 := (not_congr h4).mpr m4
            simp only [not_and_or, not_lt] at n4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3, p5_4, p5_5, p5_6, p5_7, p5_8, p5_9, p5_10, p5_11⟩ := h5.mpr m5
              exfalso
              linarith only [p2_3, p3_3, p5_11, p5_9]
            · have n5 := (not_congr h5).mpr m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = {1, 2, 3} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw10
        · have n3 := (not_congr h3).mpr m3
          simp only [not_and_or, not_lt] at n3
          by_cases m4 : (4 : Fin 6) ∈ σ
          · obtain ⟨p4_0, p4_1, p4_2, p4_3, p4_4, p4_5, p4_6⟩ := h4.mpr m4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3, p5_4, p5_5, p5_6, p5_7, p5_8, p5_9, p5_10, p5_11⟩ := h5.mpr m5
              exfalso
              linarith only [p2_3, p4_6, p5_10, p5_9]
            · have n5 := (not_congr h5).mpr m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = {1, 2, 4} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw11
          · have n4 := (not_congr h4).mpr m4
            simp only [not_and_or, not_lt] at n4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3, p5_4, p5_5, p5_6, p5_7, p5_8, p5_9, p5_10, p5_11⟩ := h5.mpr m5
              exfalso
              rcases n0 with n0 | n0 | n0 | n0 | n0 | n0
              · linarith only [n0, p1_0]
              · linarith only [n0, p1_1]
              · linarith only [n0, p5_9]
              · linarith only [n0, p5_4]
              · linarith only [n0, p1_4]
              · linarith only [n0, p1_5]
            · have n5 := (not_congr h5).mpr m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = {1, 2} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw15
      · have n2 := (not_congr h2).mpr m2
        simp only [not_and_or, not_lt] at n2
        by_cases m3 : (3 : Fin 6) ∈ σ
        · obtain ⟨p3_0, p3_1, p3_2, p3_3, p3_4, p3_5, p3_6⟩ := h3.mpr m3
          by_cases m4 : (4 : Fin 6) ∈ σ
          · obtain ⟨p4_0, p4_1, p4_2, p4_3, p4_4, p4_5, p4_6⟩ := h4.mpr m4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3, p5_4, p5_5, p5_6, p5_7, p5_8, p5_9, p5_10, p5_11⟩ := h5.mpr m5
              exfalso
              linarith only [p1_3, p4_6, p5_2]
            · have n5 := (not_congr h5).mpr m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = {1, 3, 4} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw12
          · have n4 := (not_congr h4).mpr m4
            simp only [not_and_or, not_lt] at n4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3, p5_4, p5_5, p5_6, p5_7, p5_8, p5_9, p5_10, p5_11⟩ := h5.mpr m5
              exfalso
              linarith only [p1_3, p3_6, p5_2]
            · have n5 := (not_congr h5).mpr m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = {1, 3} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw16
        · have n3 := (not_congr h3).mpr m3
          simp only [not_and_or, not_lt] at n3
          by_cases m4 : (4 : Fin 6) ∈ σ
          · obtain ⟨p4_0, p4_1, p4_2, p4_3, p4_4, p4_5, p4_6⟩ := h4.mpr m4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3, p5_4, p5_5, p5_6, p5_7, p5_8, p5_9, p5_10, p5_11⟩ := h5.mpr m5
              exfalso
              linarith only [p1_3, p4_6, p5_2]
            · have n5 := (not_congr h5).mpr m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = {1, 4} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw17
          · have n4 := (not_congr h4).mpr m4
            simp only [not_and_or, not_lt] at n4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3, p5_4, p5_5, p5_6, p5_7, p5_8, p5_9, p5_10, p5_11⟩ := h5.mpr m5
              exfalso
              rcases n0 with n0 | n0 | n0 | n0 | n0 | n0
              · linarith only [n0, p1_0]
              · linarith only [n0, p1_1]
              · linarith only [n0, p5_9]
              · linarith only [n0, p5_4]
              · linarith only [n0, p1_4]
              · linarith only [n0, p1_5]
            · have n5 := (not_congr h5).mpr m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = {1} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw19
    · have n1 := (not_congr h1).mpr m1
      simp only [not_and_or, not_lt] at n1
      by_cases m2 : (2 : Fin 6) ∈ σ
      · obtain ⟨p2_0, p2_1, p2_2, p2_3, p2_4, p2_5, p2_6⟩ := h2.mpr m2
        exfalso
        rcases n1 with n1 | n1 | n1 | n1 | n1 | n1
        · linarith only [n1, p2_0]
        · linarith only [n1, p2_1]
        · linarith only [n1, p2_0, p2_1, p2_2]
        · linarith only [n1, p2_5]
        · linarith only [n1, p2_4]
        · linarith only [n1, p2_6]
      · have n2 := (not_congr h2).mpr m2
        simp only [not_and_or, not_lt] at n2
        by_cases m3 : (3 : Fin 6) ∈ σ
        · obtain ⟨p3_0, p3_1, p3_2, p3_3, p3_4, p3_5, p3_6⟩ := h3.mpr m3
          exfalso
          rcases n0 with n0 | n0 | n0 | n0 | n0 | n0
          · linarith only [n0, p3_0, p3_1]
          · linarith only [n0, p3_2]
          · rcases n1 with n1 | n1 | n1 | n1 | n1 | n1
            · linarith only [n1, p3_0, p3_1]
            · linarith only [n1, p3_2]
            · linarith only [n1, p3_1]
            · linarith only [n0, n1]
            · linarith only [n1, p3_3]
            · linarith only [n1, p3_1, p3_6]
          · linarith only [n0, p3_3, p3_4]
          · linarith only [n0, p3_3]
          · linarith only [n0, p3_1, p3_6]
        · have n3 := (not_congr h3).mpr m3
          simp only [not_and_or, not_lt] at n3
          by_cases m4 : (4 : Fin 6) ∈ σ
          · obtain ⟨p4_0, p4_1, p4_2, p4_3, p4_4, p4_5, p4_6⟩ := h4.mpr m4
            exfalso
            rcases n0 with n0 | n0 | n0 | n0 | n0 | n0
            · linarith only [n0, p4_0]
            · linarith only [n0, p4_1, p4_2]
            · rcases n1 with n1 | n1 | n1 | n1 | n1 | n1
              · linarith only [n1, p4_0]
              · linarith only [n1, p4_1, p4_2]
              · linarith only [n1, p4_2]
              · linarith only [n0, n1]
              · linarith only [n1, p4_2, p4_4]
              · linarith only [n1, p4_6]
            · linarith only [n0, p4_3, p4_6]
            · linarith only [n0, p4_2, p4_4]
            · linarith only [n0, p4_6]
          · have n4 := (not_congr h4).mpr m4
            simp only [not_and_or, not_lt] at n4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3, p5_4, p5_5, p5_6, p5_7, p5_8, p5_9, p5_10, p5_11⟩ := h5.mpr m5
              exfalso
              rcases n0 with n0 | n0 | n0 | n0 | n0 | n0
              · linarith only [n0, p5_0]
              · linarith only [n0, p5_1]
              · linarith only [n0, p5_9]
              · linarith only [n0, p5_4]
              · linarith only [n0, p5_10]
              · linarith only [n0, p5_11]
            · have n5 := (not_congr h5).mpr m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = ∅ := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw20
end OMA_H_nc
theorem OMA.solution : type_of% @OMA.S_neural_code_six_neurons_quadruples_6.main := by
  refine ⟨3, OMA_H_nc.U, ⟨?_, ?_⟩, ?_⟩
  · intro i
    fin_cases i
    exacts [OMA_H_nc.open0, OMA_H_nc.open1, OMA_H_nc.open2, OMA_H_nc.open3, OMA_H_nc.open4, OMA_H_nc.open5]
  · intro σ
    constructor
    · intro hσ
      have hσ' : σ ∈ ({{0, 1, 2, 3}, {0, 1, 2, 4}, {0, 1, 2, 5}, {0, 1, 3, 4}, {0, 3, 4, 5}, {1, 2, 3, 4}, {0, 1, 2}, {0, 1, 3}, {0, 1, 4}, {0, 3, 4}, {1, 2, 3}, {1, 2, 4}, {1, 3, 4}, {0, 1}, {0, 5}, {1, 2}, {1, 3}, {1, 4}, {0}, {1}, ∅} : Finset (Finset (Fin 6))) := by
        simpa [OMA.S_neural_code_six_neurons_quadruples_6.code] using hσ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hσ'
      rcases hσ' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [OMA_H_nc.wit0, OMA_H_nc.wit1, OMA_H_nc.wit2, OMA_H_nc.wit3, OMA_H_nc.wit4, OMA_H_nc.wit5, OMA_H_nc.wit6, OMA_H_nc.wit7, OMA_H_nc.wit8, OMA_H_nc.wit9, OMA_H_nc.wit10, OMA_H_nc.wit11, OMA_H_nc.wit12, OMA_H_nc.wit13, OMA_H_nc.wit14, OMA_H_nc.wit15, OMA_H_nc.wit16, OMA_H_nc.wit17, OMA_H_nc.wit18, OMA_H_nc.wit19, OMA_H_nc.wit20]
    · rintro ⟨x, hx⟩
      exact OMA_H_nc.key x σ (hx 0) (hx 1) (hx 2) (hx 3) (hx 4) (hx 5)
  · intro i
    fin_cases i
    exacts [OMA_H_nc.convex0, OMA_H_nc.convex1, OMA_H_nc.convex2, OMA_H_nc.convex3, OMA_H_nc.convex4, OMA_H_nc.convex5]
