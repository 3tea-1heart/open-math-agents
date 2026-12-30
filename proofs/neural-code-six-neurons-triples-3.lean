import OMAStatements.S_neural_code_six_neurons_triples_3
import Mathlib
namespace OMA_H_nc
/-- An open half-space of `ℝ^2` is open and convex. -/
theorem hs (a0 a1 c : ℝ) : IsOpen {x : EuclideanSpace ℝ (Fin 2) | a0 * x 0 + a1 * x 1 < c} ∧
    Convex ℝ {x : EuclideanSpace ℝ (Fin 2) | a0 * x 0 + a1 * x 1 < c} := by
  have h : {x : EuclideanSpace ℝ (Fin 2) | a0 * x 0 + a1 * x 1 < c} =
      (a0 • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) + a1 • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) ⁻¹' Set.Iio c := by
    ext x; simp
  rw [h]
  exact ⟨(isOpen_Iio).preimage (ContinuousLinearMap.continuous _),
    (convex_Iio c).is_linear_preimage (LinearMap.isLinear (ContinuousLinearMap.toLinearMap _))⟩
theorem fin6 (i : Fin 6) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by
  revert i; decide
/-- The set of neuron 1: the open convex hull of (-2, -1), (7, -1), (7, 4), (4, 8), (1, 8), (-2, 2). -/
abbrev S0 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | (0) * x 0 + (-1) * x 1 < (1)} ∩ ({x | (-1) * x 0 + (0) * x 1 < (2)} ∩ ({x | (1) * x 0 + (0) * x 1 < (7)} ∩ ({x | (4) * x 0 + (3) * x 1 < (40)} ∩ ({x | (0) * x 0 + (1) * x 1 < (8)} ∩ ({x | (-2) * x 0 + (1) * x 1 < (6)})))))
theorem open0 : IsOpen S0 :=
  IsOpen.inter (hs (0) (-1) (1)).1 (IsOpen.inter (hs (-1) (0) (2)).1 (IsOpen.inter (hs (1) (0) (7)).1 (IsOpen.inter (hs (4) (3) (40)).1 (IsOpen.inter (hs (0) (1) (8)).1 ((hs (-2) (1) (6)).1)))))
theorem convex0 : Convex ℝ S0 :=
  Convex.inter (hs (0) (-1) (1)).2 (Convex.inter (hs (-1) (0) (2)).2 (Convex.inter (hs (1) (0) (7)).2 (Convex.inter (hs (4) (3) (40)).2 (Convex.inter (hs (0) (1) (8)).2 ((hs (-2) (1) (6)).2)))))
/-- The set of neuron 2: the open convex hull of (-1/2, -2/5), (25/2, -2/5), (25/2, 2/5), (-1/2, 2/5). -/
abbrev S1 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | (0) * x 0 + (-5) * x 1 < (2)} ∩ ({x | (-2) * x 0 + (0) * x 1 < (1)} ∩ ({x | (2) * x 0 + (0) * x 1 < (25)} ∩ ({x | (0) * x 0 + (5) * x 1 < (2)})))
theorem open1 : IsOpen S1 :=
  IsOpen.inter (hs (0) (-5) (2)).1 (IsOpen.inter (hs (-2) (0) (1)).1 (IsOpen.inter (hs (2) (0) (25)).1 ((hs (0) (5) (2)).1)))
theorem convex1 : Convex ℝ S1 :=
  Convex.inter (hs (0) (-5) (2)).2 (Convex.inter (hs (-2) (0) (1)).2 (Convex.inter (hs (2) (0) (25)).2 ((hs (0) (5) (2)).2)))
/-- The set of neuron 3: the open convex hull of (14, -1), (5, -1), (5, 4), (8, 8), (11, 8), (14, 2). -/
abbrev S2 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | (0) * x 0 + (-1) * x 1 < (1)} ∩ ({x | (1) * x 0 + (0) * x 1 < (14)} ∩ ({x | (-1) * x 0 + (0) * x 1 < (-5)} ∩ ({x | (-4) * x 0 + (3) * x 1 < (-8)} ∩ ({x | (0) * x 0 + (1) * x 1 < (8)} ∩ ({x | (2) * x 0 + (1) * x 1 < (30)})))))
theorem open2 : IsOpen S2 :=
  IsOpen.inter (hs (0) (-1) (1)).1 (IsOpen.inter (hs (1) (0) (14)).1 (IsOpen.inter (hs (-1) (0) (-5)).1 (IsOpen.inter (hs (-4) (3) (-8)).1 (IsOpen.inter (hs (0) (1) (8)).1 ((hs (2) (1) (30)).1)))))
theorem convex2 : Convex ℝ S2 :=
  Convex.inter (hs (0) (-1) (1)).2 (Convex.inter (hs (1) (0) (14)).2 (Convex.inter (hs (-1) (0) (-5)).2 (Convex.inter (hs (-4) (3) (-8)).2 (Convex.inter (hs (0) (1) (8)).2 ((hs (2) (1) (30)).2)))))
/-- The set of neuron 4: the open convex hull of (-1/2, -2/5), (1/2, -2/5), (13/2, 52/5), (11/2, 52/5). -/
abbrev S3 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | (0) * x 0 + (-5) * x 1 < (2)} ∩ ({x | (-18) * x 0 + (10) * x 1 < (5)} ∩ ({x | (18) * x 0 + (-10) * x 1 < (13)} ∩ ({x | (0) * x 0 + (5) * x 1 < (52)})))
theorem open3 : IsOpen S3 :=
  IsOpen.inter (hs (0) (-5) (2)).1 (IsOpen.inter (hs (-18) (10) (5)).1 (IsOpen.inter (hs (18) (-10) (13)).1 ((hs (0) (5) (52)).1)))
theorem convex3 : Convex ℝ S3 :=
  Convex.inter (hs (0) (-5) (2)).2 (Convex.inter (hs (-18) (10) (5)).2 (Convex.inter (hs (18) (-10) (13)).2 ((hs (0) (5) (52)).2)))
/-- The set of neuron 5: the open convex hull of (-1/2, 2), (25/2, 2), (8, 12), (4, 12). -/
abbrev S4 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | (0) * x 0 + (-1) * x 1 < (-2)} ∩ ({x | (-20) * x 0 + (9) * x 1 < (28)} ∩ ({x | (20) * x 0 + (9) * x 1 < (268)} ∩ ({x | (0) * x 0 + (1) * x 1 < (12)})))
theorem open4 : IsOpen S4 :=
  IsOpen.inter (hs (0) (-1) (-2)).1 (IsOpen.inter (hs (-20) (9) (28)).1 (IsOpen.inter (hs (20) (9) (268)).1 ((hs (0) (1) (12)).1)))
theorem convex4 : Convex ℝ S4 :=
  Convex.inter (hs (0) (-1) (-2)).2 (Convex.inter (hs (-20) (9) (28)).2 (Convex.inter (hs (20) (9) (268)).2 ((hs (0) (1) (12)).2)))
/-- The set of neuron 6: the open convex hull of (25/2, -2/5), (23/2, -2/5), (11/2, 52/5), (13/2, 52/5). -/
abbrev S5 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | (0) * x 0 + (-5) * x 1 < (2)} ∩ ({x | (18) * x 0 + (10) * x 1 < (221)} ∩ ({x | (-18) * x 0 + (-10) * x 1 < (-203)} ∩ ({x | (0) * x 0 + (5) * x 1 < (52)})))
theorem open5 : IsOpen S5 :=
  IsOpen.inter (hs (0) (-5) (2)).1 (IsOpen.inter (hs (18) (10) (221)).1 (IsOpen.inter (hs (-18) (-10) (-203)).1 ((hs (0) (5) (52)).1)))
theorem convex5 : Convex ℝ S5 :=
  Convex.inter (hs (0) (-5) (2)).2 (Convex.inter (hs (18) (10) (221)).2 (Convex.inter (hs (-18) (-10) (-203)).2 ((hs (0) (5) (52)).2)))
/-- The six sets. -/
abbrev U : Fin 6 → Set (EuclideanSpace ℝ (Fin 2)) := ![S0, S1, S2, S3, S4, S5]
theorem cw0 : ({0, 1, 2} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_3.code := by
  simp [OMA.S_neural_code_six_neurons_triples_3.code]
theorem wit0 : ∃ x : EuclideanSpace ℝ (Fin 2), ∀ i, x ∈ U i ↔ i ∈ ({0, 1, 2} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1⟩ : ∃ x : EuclideanSpace ℝ (Fin 2), x 0 = (11 / 2) ∧ x 1 = (0) :=
    ⟨!₂[(11 / 2), (0)], rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∈ S0 := by norm_num [S0, e0, e1]
  have m1 : x ∈ S1 := by norm_num [S1, e0, e1]
  have m2 : x ∈ S2 := by norm_num [S2, e0, e1]
  have m3 : x ∉ S3 := by norm_num [S3, e0, e1]
  have m4 : x ∉ S4 := by norm_num [S4, e0, e1]
  have m5 : x ∉ S5 := by norm_num [S5, e0, e1]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_true (m0 : _ ∈ S0) (by decide)
  · exact iff_of_true (m1 : _ ∈ S1) (by decide)
  · exact iff_of_true (m2 : _ ∈ S2) (by decide)
  · exact iff_of_false (m3 : _ ∉ S3) (by decide)
  · exact iff_of_false (m4 : _ ∉ S4) (by decide)
  · exact iff_of_false (m5 : _ ∉ S5) (by decide)
theorem cw1 : ({0, 1, 3} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_3.code := by
  simp [OMA.S_neural_code_six_neurons_triples_3.code]
theorem wit1 : ∃ x : EuclideanSpace ℝ (Fin 2), ∀ i, x ∈ U i ↔ i ∈ ({0, 1, 3} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1⟩ : ∃ x : EuclideanSpace ℝ (Fin 2), x 0 = (0) ∧ x 1 = (0) :=
    ⟨!₂[(0), (0)], rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∈ S0 := by norm_num [S0, e0, e1]
  have m1 : x ∈ S1 := by norm_num [S1, e0, e1]
  have m2 : x ∉ S2 := by norm_num [S2, e0, e1]
  have m3 : x ∈ S3 := by norm_num [S3, e0, e1]
  have m4 : x ∉ S4 := by norm_num [S4, e0, e1]
  have m5 : x ∉ S5 := by norm_num [S5, e0, e1]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_true (m0 : _ ∈ S0) (by decide)
  · exact iff_of_true (m1 : _ ∈ S1) (by decide)
  · exact iff_of_false (m2 : _ ∉ S2) (by decide)
  · exact iff_of_true (m3 : _ ∈ S3) (by decide)
  · exact iff_of_false (m4 : _ ∉ S4) (by decide)
  · exact iff_of_false (m5 : _ ∉ S5) (by decide)
theorem cw2 : ({0, 2, 4} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_3.code := by
  simp [OMA.S_neural_code_six_neurons_triples_3.code]
theorem wit2 : ∃ x : EuclideanSpace ℝ (Fin 2), ∀ i, x ∈ U i ↔ i ∈ ({0, 2, 4} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1⟩ : ∃ x : EuclideanSpace ℝ (Fin 2), x 0 = (11 / 2) ∧ x 1 = (5 / 2) :=
    ⟨!₂[(11 / 2), (5 / 2)], rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∈ S0 := by norm_num [S0, e0, e1]
  have m1 : x ∉ S1 := by norm_num [S1, e0, e1]
  have m2 : x ∈ S2 := by norm_num [S2, e0, e1]
  have m3 : x ∉ S3 := by norm_num [S3, e0, e1]
  have m4 : x ∈ S4 := by norm_num [S4, e0, e1]
  have m5 : x ∉ S5 := by norm_num [S5, e0, e1]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_true (m0 : _ ∈ S0) (by decide)
  · exact iff_of_false (m1 : _ ∉ S1) (by decide)
  · exact iff_of_true (m2 : _ ∈ S2) (by decide)
  · exact iff_of_false (m3 : _ ∉ S3) (by decide)
  · exact iff_of_true (m4 : _ ∈ S4) (by decide)
  · exact iff_of_false (m5 : _ ∉ S5) (by decide)
theorem cw3 : ({0, 3, 4} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_3.code := by
  simp [OMA.S_neural_code_six_neurons_triples_3.code]
theorem wit3 : ∃ x : EuclideanSpace ℝ (Fin 2), ∀ i, x ∈ U i ↔ i ∈ ({0, 3, 4} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1⟩ : ∃ x : EuclideanSpace ℝ (Fin 2), x 0 = (3 / 2) ∧ x 1 = (3) :=
    ⟨!₂[(3 / 2), (3)], rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∈ S0 := by norm_num [S0, e0, e1]
  have m1 : x ∉ S1 := by norm_num [S1, e0, e1]
  have m2 : x ∉ S2 := by norm_num [S2, e0, e1]
  have m3 : x ∈ S3 := by norm_num [S3, e0, e1]
  have m4 : x ∈ S4 := by norm_num [S4, e0, e1]
  have m5 : x ∉ S5 := by norm_num [S5, e0, e1]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_true (m0 : _ ∈ S0) (by decide)
  · exact iff_of_false (m1 : _ ∉ S1) (by decide)
  · exact iff_of_false (m2 : _ ∉ S2) (by decide)
  · exact iff_of_true (m3 : _ ∈ S3) (by decide)
  · exact iff_of_true (m4 : _ ∈ S4) (by decide)
  · exact iff_of_false (m5 : _ ∉ S5) (by decide)
theorem cw4 : ({1, 2, 5} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_3.code := by
  simp [OMA.S_neural_code_six_neurons_triples_3.code]
theorem wit4 : ∃ x : EuclideanSpace ℝ (Fin 2), ∀ i, x ∈ U i ↔ i ∈ ({1, 2, 5} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1⟩ : ∃ x : EuclideanSpace ℝ (Fin 2), x 0 = (23 / 2) ∧ x 1 = (0) :=
    ⟨!₂[(23 / 2), (0)], rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∉ S0 := by norm_num [S0, e0, e1]
  have m1 : x ∈ S1 := by norm_num [S1, e0, e1]
  have m2 : x ∈ S2 := by norm_num [S2, e0, e1]
  have m3 : x ∉ S3 := by norm_num [S3, e0, e1]
  have m4 : x ∉ S4 := by norm_num [S4, e0, e1]
  have m5 : x ∈ S5 := by norm_num [S5, e0, e1]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_false (m0 : _ ∉ S0) (by decide)
  · exact iff_of_true (m1 : _ ∈ S1) (by decide)
  · exact iff_of_true (m2 : _ ∈ S2) (by decide)
  · exact iff_of_false (m3 : _ ∉ S3) (by decide)
  · exact iff_of_false (m4 : _ ∉ S4) (by decide)
  · exact iff_of_true (m5 : _ ∈ S5) (by decide)
theorem cw5 : ({2, 4, 5} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_3.code := by
  simp [OMA.S_neural_code_six_neurons_triples_3.code]
theorem wit5 : ∃ x : EuclideanSpace ℝ (Fin 2), ∀ i, x ∈ U i ↔ i ∈ ({2, 4, 5} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1⟩ : ∃ x : EuclideanSpace ℝ (Fin 2), x 0 = (10) ∧ x 1 = (3) :=
    ⟨!₂[(10), (3)], rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∉ S0 := by norm_num [S0, e0, e1]
  have m1 : x ∉ S1 := by norm_num [S1, e0, e1]
  have m2 : x ∈ S2 := by norm_num [S2, e0, e1]
  have m3 : x ∉ S3 := by norm_num [S3, e0, e1]
  have m4 : x ∈ S4 := by norm_num [S4, e0, e1]
  have m5 : x ∈ S5 := by norm_num [S5, e0, e1]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_false (m0 : _ ∉ S0) (by decide)
  · exact iff_of_false (m1 : _ ∉ S1) (by decide)
  · exact iff_of_true (m2 : _ ∈ S2) (by decide)
  · exact iff_of_false (m3 : _ ∉ S3) (by decide)
  · exact iff_of_true (m4 : _ ∈ S4) (by decide)
  · exact iff_of_true (m5 : _ ∈ S5) (by decide)
theorem cw6 : ({3, 4, 5} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_3.code := by
  simp [OMA.S_neural_code_six_neurons_triples_3.code]
theorem wit6 : ∃ x : EuclideanSpace ℝ (Fin 2), ∀ i, x ∈ U i ↔ i ∈ ({3, 4, 5} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1⟩ : ∃ x : EuclideanSpace ℝ (Fin 2), x 0 = (6) ∧ x 1 = (10) :=
    ⟨!₂[(6), (10)], rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∉ S0 := by norm_num [S0, e0, e1]
  have m1 : x ∉ S1 := by norm_num [S1, e0, e1]
  have m2 : x ∉ S2 := by norm_num [S2, e0, e1]
  have m3 : x ∈ S3 := by norm_num [S3, e0, e1]
  have m4 : x ∈ S4 := by norm_num [S4, e0, e1]
  have m5 : x ∈ S5 := by norm_num [S5, e0, e1]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_false (m0 : _ ∉ S0) (by decide)
  · exact iff_of_false (m1 : _ ∉ S1) (by decide)
  · exact iff_of_false (m2 : _ ∉ S2) (by decide)
  · exact iff_of_true (m3 : _ ∈ S3) (by decide)
  · exact iff_of_true (m4 : _ ∈ S4) (by decide)
  · exact iff_of_true (m5 : _ ∈ S5) (by decide)
theorem cw7 : ({0, 1} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_3.code := by
  simp [OMA.S_neural_code_six_neurons_triples_3.code]
theorem wit7 : ∃ x : EuclideanSpace ℝ (Fin 2), ∀ i, x ∈ U i ↔ i ∈ ({0, 1} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1⟩ : ∃ x : EuclideanSpace ℝ (Fin 2), x 0 = (1) ∧ x 1 = (0) :=
    ⟨!₂[(1), (0)], rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∈ S0 := by norm_num [S0, e0, e1]
  have m1 : x ∈ S1 := by norm_num [S1, e0, e1]
  have m2 : x ∉ S2 := by norm_num [S2, e0, e1]
  have m3 : x ∉ S3 := by norm_num [S3, e0, e1]
  have m4 : x ∉ S4 := by norm_num [S4, e0, e1]
  have m5 : x ∉ S5 := by norm_num [S5, e0, e1]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_true (m0 : _ ∈ S0) (by decide)
  · exact iff_of_true (m1 : _ ∈ S1) (by decide)
  · exact iff_of_false (m2 : _ ∉ S2) (by decide)
  · exact iff_of_false (m3 : _ ∉ S3) (by decide)
  · exact iff_of_false (m4 : _ ∉ S4) (by decide)
  · exact iff_of_false (m5 : _ ∉ S5) (by decide)
theorem cw8 : ({0, 2} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_3.code := by
  simp [OMA.S_neural_code_six_neurons_triples_3.code]
theorem wit8 : ∃ x : EuclideanSpace ℝ (Fin 2), ∀ i, x ∈ U i ↔ i ∈ ({0, 2} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1⟩ : ∃ x : EuclideanSpace ℝ (Fin 2), x 0 = (6) ∧ x 1 = (1 / 2) :=
    ⟨!₂[(6), (1 / 2)], rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∈ S0 := by norm_num [S0, e0, e1]
  have m1 : x ∉ S1 := by norm_num [S1, e0, e1]
  have m2 : x ∈ S2 := by norm_num [S2, e0, e1]
  have m3 : x ∉ S3 := by norm_num [S3, e0, e1]
  have m4 : x ∉ S4 := by norm_num [S4, e0, e1]
  have m5 : x ∉ S5 := by norm_num [S5, e0, e1]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_true (m0 : _ ∈ S0) (by decide)
  · exact iff_of_false (m1 : _ ∉ S1) (by decide)
  · exact iff_of_true (m2 : _ ∈ S2) (by decide)
  · exact iff_of_false (m3 : _ ∉ S3) (by decide)
  · exact iff_of_false (m4 : _ ∉ S4) (by decide)
  · exact iff_of_false (m5 : _ ∉ S5) (by decide)
theorem cw9 : ({0, 3} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_3.code := by
  simp [OMA.S_neural_code_six_neurons_triples_3.code]
theorem wit9 : ∃ x : EuclideanSpace ℝ (Fin 2), ∀ i, x ∈ U i ↔ i ∈ ({0, 3} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1⟩ : ∃ x : EuclideanSpace ℝ (Fin 2), x 0 = (0) ∧ x 1 = (2 / 5) :=
    ⟨!₂[(0), (2 / 5)], rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∈ S0 := by norm_num [S0, e0, e1]
  have m1 : x ∉ S1 := by norm_num [S1, e0, e1]
  have m2 : x ∉ S2 := by norm_num [S2, e0, e1]
  have m3 : x ∈ S3 := by norm_num [S3, e0, e1]
  have m4 : x ∉ S4 := by norm_num [S4, e0, e1]
  have m5 : x ∉ S5 := by norm_num [S5, e0, e1]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_true (m0 : _ ∈ S0) (by decide)
  · exact iff_of_false (m1 : _ ∉ S1) (by decide)
  · exact iff_of_false (m2 : _ ∉ S2) (by decide)
  · exact iff_of_true (m3 : _ ∈ S3) (by decide)
  · exact iff_of_false (m4 : _ ∉ S4) (by decide)
  · exact iff_of_false (m5 : _ ∉ S5) (by decide)
theorem cw10 : ({0, 4} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_3.code := by
  simp [OMA.S_neural_code_six_neurons_triples_3.code]
theorem wit10 : ∃ x : EuclideanSpace ℝ (Fin 2), ∀ i, x ∈ U i ↔ i ∈ ({0, 4} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1⟩ : ∃ x : EuclideanSpace ℝ (Fin 2), x 0 = (0) ∧ x 1 = (5 / 2) :=
    ⟨!₂[(0), (5 / 2)], rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∈ S0 := by norm_num [S0, e0, e1]
  have m1 : x ∉ S1 := by norm_num [S1, e0, e1]
  have m2 : x ∉ S2 := by norm_num [S2, e0, e1]
  have m3 : x ∉ S3 := by norm_num [S3, e0, e1]
  have m4 : x ∈ S4 := by norm_num [S4, e0, e1]
  have m5 : x ∉ S5 := by norm_num [S5, e0, e1]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_true (m0 : _ ∈ S0) (by decide)
  · exact iff_of_false (m1 : _ ∉ S1) (by decide)
  · exact iff_of_false (m2 : _ ∉ S2) (by decide)
  · exact iff_of_false (m3 : _ ∉ S3) (by decide)
  · exact iff_of_true (m4 : _ ∈ S4) (by decide)
  · exact iff_of_false (m5 : _ ∉ S5) (by decide)
theorem cw11 : ({1, 2} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_3.code := by
  simp [OMA.S_neural_code_six_neurons_triples_3.code]
theorem wit11 : ∃ x : EuclideanSpace ℝ (Fin 2), ∀ i, x ∈ U i ↔ i ∈ ({1, 2} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1⟩ : ∃ x : EuclideanSpace ℝ (Fin 2), x 0 = (10) ∧ x 1 = (0) :=
    ⟨!₂[(10), (0)], rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∉ S0 := by norm_num [S0, e0, e1]
  have m1 : x ∈ S1 := by norm_num [S1, e0, e1]
  have m2 : x ∈ S2 := by norm_num [S2, e0, e1]
  have m3 : x ∉ S3 := by norm_num [S3, e0, e1]
  have m4 : x ∉ S4 := by norm_num [S4, e0, e1]
  have m5 : x ∉ S5 := by norm_num [S5, e0, e1]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_false (m0 : _ ∉ S0) (by decide)
  · exact iff_of_true (m1 : _ ∈ S1) (by decide)
  · exact iff_of_true (m2 : _ ∈ S2) (by decide)
  · exact iff_of_false (m3 : _ ∉ S3) (by decide)
  · exact iff_of_false (m4 : _ ∉ S4) (by decide)
  · exact iff_of_false (m5 : _ ∉ S5) (by decide)
theorem cw12 : ({2, 4} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_3.code := by
  simp [OMA.S_neural_code_six_neurons_triples_3.code]
theorem wit12 : ∃ x : EuclideanSpace ℝ (Fin 2), ∀ i, x ∈ U i ↔ i ∈ ({2, 4} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1⟩ : ∃ x : EuclideanSpace ℝ (Fin 2), x 0 = (61 / 10) ∧ x 1 = (26 / 5) :=
    ⟨!₂[(61 / 10), (26 / 5)], rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∉ S0 := by norm_num [S0, e0, e1]
  have m1 : x ∉ S1 := by norm_num [S1, e0, e1]
  have m2 : x ∈ S2 := by norm_num [S2, e0, e1]
  have m3 : x ∉ S3 := by norm_num [S3, e0, e1]
  have m4 : x ∈ S4 := by norm_num [S4, e0, e1]
  have m5 : x ∉ S5 := by norm_num [S5, e0, e1]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_false (m0 : _ ∉ S0) (by decide)
  · exact iff_of_false (m1 : _ ∉ S1) (by decide)
  · exact iff_of_true (m2 : _ ∈ S2) (by decide)
  · exact iff_of_false (m3 : _ ∉ S3) (by decide)
  · exact iff_of_true (m4 : _ ∈ S4) (by decide)
  · exact iff_of_false (m5 : _ ∉ S5) (by decide)
theorem cw13 : ({2, 5} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_3.code := by
  simp [OMA.S_neural_code_six_neurons_triples_3.code]
theorem wit13 : ∃ x : EuclideanSpace ℝ (Fin 2), ∀ i, x ∈ U i ↔ i ∈ ({2, 5} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1⟩ : ∃ x : EuclideanSpace ℝ (Fin 2), x 0 = (111 / 10) ∧ x 1 = (2 / 5) :=
    ⟨!₂[(111 / 10), (2 / 5)], rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∉ S0 := by norm_num [S0, e0, e1]
  have m1 : x ∉ S1 := by norm_num [S1, e0, e1]
  have m2 : x ∈ S2 := by norm_num [S2, e0, e1]
  have m3 : x ∉ S3 := by norm_num [S3, e0, e1]
  have m4 : x ∉ S4 := by norm_num [S4, e0, e1]
  have m5 : x ∈ S5 := by norm_num [S5, e0, e1]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_false (m0 : _ ∉ S0) (by decide)
  · exact iff_of_false (m1 : _ ∉ S1) (by decide)
  · exact iff_of_true (m2 : _ ∈ S2) (by decide)
  · exact iff_of_false (m3 : _ ∉ S3) (by decide)
  · exact iff_of_false (m4 : _ ∉ S4) (by decide)
  · exact iff_of_true (m5 : _ ∈ S5) (by decide)
theorem cw14 : ({3, 4} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_3.code := by
  simp [OMA.S_neural_code_six_neurons_triples_3.code]
theorem wit14 : ∃ x : EuclideanSpace ℝ (Fin 2), ∀ i, x ∈ U i ↔ i ∈ ({3, 4} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1⟩ : ∃ x : EuclideanSpace ℝ (Fin 2), x 0 = (5) ∧ x 1 = (8) :=
    ⟨!₂[(5), (8)], rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∉ S0 := by norm_num [S0, e0, e1]
  have m1 : x ∉ S1 := by norm_num [S1, e0, e1]
  have m2 : x ∉ S2 := by norm_num [S2, e0, e1]
  have m3 : x ∈ S3 := by norm_num [S3, e0, e1]
  have m4 : x ∈ S4 := by norm_num [S4, e0, e1]
  have m5 : x ∉ S5 := by norm_num [S5, e0, e1]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_false (m0 : _ ∉ S0) (by decide)
  · exact iff_of_false (m1 : _ ∉ S1) (by decide)
  · exact iff_of_false (m2 : _ ∉ S2) (by decide)
  · exact iff_of_true (m3 : _ ∈ S3) (by decide)
  · exact iff_of_true (m4 : _ ∈ S4) (by decide)
  · exact iff_of_false (m5 : _ ∉ S5) (by decide)
theorem cw15 : ({4, 5} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_3.code := by
  simp [OMA.S_neural_code_six_neurons_triples_3.code]
theorem wit15 : ∃ x : EuclideanSpace ℝ (Fin 2), ∀ i, x ∈ U i ↔ i ∈ ({4, 5} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1⟩ : ∃ x : EuclideanSpace ℝ (Fin 2), x 0 = (79 / 10) ∧ x 1 = (787 / 100) :=
    ⟨!₂[(79 / 10), (787 / 100)], rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∉ S0 := by norm_num [S0, e0, e1]
  have m1 : x ∉ S1 := by norm_num [S1, e0, e1]
  have m2 : x ∉ S2 := by norm_num [S2, e0, e1]
  have m3 : x ∉ S3 := by norm_num [S3, e0, e1]
  have m4 : x ∈ S4 := by norm_num [S4, e0, e1]
  have m5 : x ∈ S5 := by norm_num [S5, e0, e1]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_false (m0 : _ ∉ S0) (by decide)
  · exact iff_of_false (m1 : _ ∉ S1) (by decide)
  · exact iff_of_false (m2 : _ ∉ S2) (by decide)
  · exact iff_of_false (m3 : _ ∉ S3) (by decide)
  · exact iff_of_true (m4 : _ ∈ S4) (by decide)
  · exact iff_of_true (m5 : _ ∈ S5) (by decide)
theorem cw16 : ({0} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_3.code := by
  simp [OMA.S_neural_code_six_neurons_triples_3.code]
theorem wit16 : ∃ x : EuclideanSpace ℝ (Fin 2), ∀ i, x ∈ U i ↔ i ∈ ({0} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1⟩ : ∃ x : EuclideanSpace ℝ (Fin 2), x 0 = (0) ∧ x 1 = (-1 / 2) :=
    ⟨!₂[(0), (-1 / 2)], rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∈ S0 := by norm_num [S0, e0, e1]
  have m1 : x ∉ S1 := by norm_num [S1, e0, e1]
  have m2 : x ∉ S2 := by norm_num [S2, e0, e1]
  have m3 : x ∉ S3 := by norm_num [S3, e0, e1]
  have m4 : x ∉ S4 := by norm_num [S4, e0, e1]
  have m5 : x ∉ S5 := by norm_num [S5, e0, e1]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_true (m0 : _ ∈ S0) (by decide)
  · exact iff_of_false (m1 : _ ∉ S1) (by decide)
  · exact iff_of_false (m2 : _ ∉ S2) (by decide)
  · exact iff_of_false (m3 : _ ∉ S3) (by decide)
  · exact iff_of_false (m4 : _ ∉ S4) (by decide)
  · exact iff_of_false (m5 : _ ∉ S5) (by decide)
theorem cw17 : ({2} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_3.code := by
  simp [OMA.S_neural_code_six_neurons_triples_3.code]
theorem wit17 : ∃ x : EuclideanSpace ℝ (Fin 2), ∀ i, x ∈ U i ↔ i ∈ ({2} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1⟩ : ∃ x : EuclideanSpace ℝ (Fin 2), x 0 = (7) ∧ x 1 = (1 / 2) :=
    ⟨!₂[(7), (1 / 2)], rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∉ S0 := by norm_num [S0, e0, e1]
  have m1 : x ∉ S1 := by norm_num [S1, e0, e1]
  have m2 : x ∈ S2 := by norm_num [S2, e0, e1]
  have m3 : x ∉ S3 := by norm_num [S3, e0, e1]
  have m4 : x ∉ S4 := by norm_num [S4, e0, e1]
  have m5 : x ∉ S5 := by norm_num [S5, e0, e1]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_false (m0 : _ ∉ S0) (by decide)
  · exact iff_of_false (m1 : _ ∉ S1) (by decide)
  · exact iff_of_true (m2 : _ ∈ S2) (by decide)
  · exact iff_of_false (m3 : _ ∉ S3) (by decide)
  · exact iff_of_false (m4 : _ ∉ S4) (by decide)
  · exact iff_of_false (m5 : _ ∉ S5) (by decide)
theorem cw18 : ({4} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_3.code := by
  simp [OMA.S_neural_code_six_neurons_triples_3.code]
theorem wit18 : ∃ x : EuclideanSpace ℝ (Fin 2), ∀ i, x ∈ U i ↔ i ∈ ({4} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1⟩ : ∃ x : EuclideanSpace ℝ (Fin 2), x 0 = (3) ∧ x 1 = (9) :=
    ⟨!₂[(3), (9)], rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∉ S0 := by norm_num [S0, e0, e1]
  have m1 : x ∉ S1 := by norm_num [S1, e0, e1]
  have m2 : x ∉ S2 := by norm_num [S2, e0, e1]
  have m3 : x ∉ S3 := by norm_num [S3, e0, e1]
  have m4 : x ∈ S4 := by norm_num [S4, e0, e1]
  have m5 : x ∉ S5 := by norm_num [S5, e0, e1]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_false (m0 : _ ∉ S0) (by decide)
  · exact iff_of_false (m1 : _ ∉ S1) (by decide)
  · exact iff_of_false (m2 : _ ∉ S2) (by decide)
  · exact iff_of_false (m3 : _ ∉ S3) (by decide)
  · exact iff_of_true (m4 : _ ∈ S4) (by decide)
  · exact iff_of_false (m5 : _ ∉ S5) (by decide)
theorem cw19 : (∅ : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_3.code := by
  simp [OMA.S_neural_code_six_neurons_triples_3.code]
theorem wit19 : ∃ x : EuclideanSpace ℝ (Fin 2), ∀ i, x ∈ U i ↔ i ∈ (∅ : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1⟩ : ∃ x : EuclideanSpace ℝ (Fin 2), x 0 = (0) ∧ x 1 = (-1) :=
    ⟨!₂[(0), (-1)], rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∉ S0 := by norm_num [S0, e0, e1]
  have m1 : x ∉ S1 := by norm_num [S1, e0, e1]
  have m2 : x ∉ S2 := by norm_num [S2, e0, e1]
  have m3 : x ∉ S3 := by norm_num [S3, e0, e1]
  have m4 : x ∉ S4 := by norm_num [S4, e0, e1]
  have m5 : x ∉ S5 := by norm_num [S5, e0, e1]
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
theorem key (x : EuclideanSpace ℝ (Fin 2)) (σ : Finset (Fin 6))
    (h0 : ((0) * x 0 + (-1) * x 1 < (1) ∧ (-1) * x 0 + (0) * x 1 < (2) ∧ (1) * x 0 + (0) * x 1 < (7) ∧ (4) * x 0 + (3) * x 1 < (40) ∧ (0) * x 0 + (1) * x 1 < (8) ∧ (-2) * x 0 + (1) * x 1 < (6)) ↔ (0 : Fin 6) ∈ σ)
    (h1 : ((0) * x 0 + (-5) * x 1 < (2) ∧ (-2) * x 0 + (0) * x 1 < (1) ∧ (2) * x 0 + (0) * x 1 < (25) ∧ (0) * x 0 + (5) * x 1 < (2)) ↔ (1 : Fin 6) ∈ σ)
    (h2 : ((0) * x 0 + (-1) * x 1 < (1) ∧ (1) * x 0 + (0) * x 1 < (14) ∧ (-1) * x 0 + (0) * x 1 < (-5) ∧ (-4) * x 0 + (3) * x 1 < (-8) ∧ (0) * x 0 + (1) * x 1 < (8) ∧ (2) * x 0 + (1) * x 1 < (30)) ↔ (2 : Fin 6) ∈ σ)
    (h3 : ((0) * x 0 + (-5) * x 1 < (2) ∧ (-18) * x 0 + (10) * x 1 < (5) ∧ (18) * x 0 + (-10) * x 1 < (13) ∧ (0) * x 0 + (5) * x 1 < (52)) ↔ (3 : Fin 6) ∈ σ)
    (h4 : ((0) * x 0 + (-1) * x 1 < (-2) ∧ (-20) * x 0 + (9) * x 1 < (28) ∧ (20) * x 0 + (9) * x 1 < (268) ∧ (0) * x 0 + (1) * x 1 < (12)) ↔ (4 : Fin 6) ∈ σ)
    (h5 : ((0) * x 0 + (-5) * x 1 < (2) ∧ (18) * x 0 + (10) * x 1 < (221) ∧ (-18) * x 0 + (-10) * x 1 < (-203) ∧ (0) * x 0 + (5) * x 1 < (52)) ↔ (5 : Fin 6) ∈ σ)
    : σ ∈ OMA.S_neural_code_six_neurons_triples_3.code := by
  by_cases m0 : (0 : Fin 6) ∈ σ
  · obtain ⟨p0_0, p0_1, p0_2, p0_3, p0_4, p0_5⟩ := h0.mpr m0
    by_cases m1 : (1 : Fin 6) ∈ σ
    · obtain ⟨p1_0, p1_1, p1_2, p1_3⟩ := h1.mpr m1
      by_cases m2 : (2 : Fin 6) ∈ σ
      · obtain ⟨p2_0, p2_1, p2_2, p2_3, p2_4, p2_5⟩ := h2.mpr m2
        by_cases m3 : (3 : Fin 6) ∈ σ
        · obtain ⟨p3_0, p3_1, p3_2, p3_3⟩ := h3.mpr m3
          exfalso
          linarith only [p1_3, p2_2, p3_2]
        · have n3 := (not_congr h3).mpr m3
          simp only [not_and_or, not_lt] at n3
          by_cases m4 : (4 : Fin 6) ∈ σ
          · obtain ⟨p4_0, p4_1, p4_2, p4_3⟩ := h4.mpr m4
            exfalso
            linarith only [p1_3, p4_0]
          · have n4 := (not_congr h4).mpr m4
            simp only [not_and_or, not_lt] at n4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3⟩ := h5.mpr m5
              exfalso
              linarith only [p0_2, p1_3, p5_2]
            · have n5 := (not_congr h5).mpr m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = {0, 1, 2} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw0
      · have n2 := (not_congr h2).mpr m2
        simp only [not_and_or, not_lt] at n2
        by_cases m3 : (3 : Fin 6) ∈ σ
        · obtain ⟨p3_0, p3_1, p3_2, p3_3⟩ := h3.mpr m3
          by_cases m4 : (4 : Fin 6) ∈ σ
          · obtain ⟨p4_0, p4_1, p4_2, p4_3⟩ := h4.mpr m4
            exfalso
            linarith only [p1_3, p4_0]
          · have n4 := (not_congr h4).mpr m4
            simp only [not_and_or, not_lt] at n4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3⟩ := h5.mpr m5
              exfalso
              linarith only [p0_2, p1_3, p5_2]
            · have n5 := (not_congr h5).mpr m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = {0, 1, 3} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw1
        · have n3 := (not_congr h3).mpr m3
          simp only [not_and_or, not_lt] at n3
          by_cases m4 : (4 : Fin 6) ∈ σ
          · obtain ⟨p4_0, p4_1, p4_2, p4_3⟩ := h4.mpr m4
            exfalso
            linarith only [p1_3, p4_0]
          · have n4 := (not_congr h4).mpr m4
            simp only [not_and_or, not_lt] at n4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3⟩ := h5.mpr m5
              exfalso
              linarith only [p0_2, p1_3, p5_2]
            · have n5 := (not_congr h5).mpr m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = {0, 1} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw7
    · have n1 := (not_congr h1).mpr m1
      simp only [not_and_or, not_lt] at n1
      by_cases m2 : (2 : Fin 6) ∈ σ
      · obtain ⟨p2_0, p2_1, p2_2, p2_3, p2_4, p2_5⟩ := h2.mpr m2
        by_cases m3 : (3 : Fin 6) ∈ σ
        · obtain ⟨p3_0, p3_1, p3_2, p3_3⟩ := h3.mpr m3
          exfalso
          linarith only [p0_3, p2_2, p3_2]
        · have n3 := (not_congr h3).mpr m3
          simp only [not_and_or, not_lt] at n3
          by_cases m4 : (4 : Fin 6) ∈ σ
          · obtain ⟨p4_0, p4_1, p4_2, p4_3⟩ := h4.mpr m4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3⟩ := h5.mpr m5
              exfalso
              linarith only [p0_3, p4_0, p5_2]
            · have n5 := (not_congr h5).mpr m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = {0, 2, 4} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw2
          · have n4 := (not_congr h4).mpr m4
            simp only [not_and_or, not_lt] at n4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3⟩ := h5.mpr m5
              exfalso
              linarith only [p0_3, p5_0, p5_2]
            · have n5 := (not_congr h5).mpr m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = {0, 2} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw8
      · have n2 := (not_congr h2).mpr m2
        simp only [not_and_or, not_lt] at n2
        by_cases m3 : (3 : Fin 6) ∈ σ
        · obtain ⟨p3_0, p3_1, p3_2, p3_3⟩ := h3.mpr m3
          by_cases m4 : (4 : Fin 6) ∈ σ
          · obtain ⟨p4_0, p4_1, p4_2, p4_3⟩ := h4.mpr m4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3⟩ := h5.mpr m5
              exfalso
              linarith only [p0_3, p4_0, p5_2]
            · have n5 := (not_congr h5).mpr m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = {0, 3, 4} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw3
          · have n4 := (not_congr h4).mpr m4
            simp only [not_and_or, not_lt] at n4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3⟩ := h5.mpr m5
              exfalso
              linarith only [p0_3, p3_0, p5_2]
            · have n5 := (not_congr h5).mpr m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = {0, 3} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw9
        · have n3 := (not_congr h3).mpr m3
          simp only [not_and_or, not_lt] at n3
          by_cases m4 : (4 : Fin 6) ∈ σ
          · obtain ⟨p4_0, p4_1, p4_2, p4_3⟩ := h4.mpr m4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3⟩ := h5.mpr m5
              exfalso
              linarith only [p0_3, p4_0, p5_2]
            · have n5 := (not_congr h5).mpr m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = {0, 4} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw10
          · have n4 := (not_congr h4).mpr m4
            simp only [not_and_or, not_lt] at n4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3⟩ := h5.mpr m5
              exfalso
              linarith only [p0_3, p5_0, p5_2]
            · have n5 := (not_congr h5).mpr m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = {0} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw16
  · have n0 := (not_congr h0).mpr m0
    simp only [not_and_or, not_lt] at n0
    by_cases m1 : (1 : Fin 6) ∈ σ
    · obtain ⟨p1_0, p1_1, p1_2, p1_3⟩ := h1.mpr m1
      by_cases m2 : (2 : Fin 6) ∈ σ
      · obtain ⟨p2_0, p2_1, p2_2, p2_3, p2_4, p2_5⟩ := h2.mpr m2
        by_cases m3 : (3 : Fin 6) ∈ σ
        · obtain ⟨p3_0, p3_1, p3_2, p3_3⟩ := h3.mpr m3
          exfalso
          linarith only [p1_3, p2_2, p3_2]
        · have n3 := (not_congr h3).mpr m3
          simp only [not_and_or, not_lt] at n3
          by_cases m4 : (4 : Fin 6) ∈ σ
          · obtain ⟨p4_0, p4_1, p4_2, p4_3⟩ := h4.mpr m4
            exfalso
            linarith only [p1_3, p4_0]
          · have n4 := (not_congr h4).mpr m4
            simp only [not_and_or, not_lt] at n4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3⟩ := h5.mpr m5
              have e : σ = {1, 2, 5} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw4
            · have n5 := (not_congr h5).mpr m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = {1, 2} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw11
      · have n2 := (not_congr h2).mpr m2
        simp only [not_and_or, not_lt] at n2
        exfalso
        rcases n0 with n0 | n0 | n0 | n0 | n0 | n0
        · linarith only [n0, p1_0]
        · linarith only [n0, p1_1]
        · rcases n2 with n2 | n2 | n2 | n2 | n2 | n2
          · linarith only [n2, p1_0]
          · linarith only [n2, p1_2]
          · linarith only [n0, n2]
          · linarith only [n0, n2, p1_3]
          · linarith only [n2, p1_3]
          · linarith only [n2, p1_2, p1_3]
        · rcases n2 with n2 | n2 | n2 | n2 | n2 | n2
          · linarith only [n2, p1_0]
          · linarith only [n2, p1_2]
          · linarith only [n0, n2, p1_3]
          · linarith only [n0, n2, p1_3]
          · linarith only [n2, p1_3]
          · linarith only [n2, p1_2, p1_3]
        · linarith only [n0, p1_3]
        · linarith only [n0, p1_1, p1_3]
    · have n1 := (not_congr h1).mpr m1
      simp only [not_and_or, not_lt] at n1
      by_cases m2 : (2 : Fin 6) ∈ σ
      · obtain ⟨p2_0, p2_1, p2_2, p2_3, p2_4, p2_5⟩ := h2.mpr m2
        by_cases m3 : (3 : Fin 6) ∈ σ
        · obtain ⟨p3_0, p3_1, p3_2, p3_3⟩ := h3.mpr m3
          exfalso
          linarith only [p2_2, p2_3, p3_2]
        · have n3 := (not_congr h3).mpr m3
          simp only [not_and_or, not_lt] at n3
          by_cases m4 : (4 : Fin 6) ∈ σ
          · obtain ⟨p4_0, p4_1, p4_2, p4_3⟩ := h4.mpr m4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3⟩ := h5.mpr m5
              have e : σ = {2, 4, 5} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw5
            · have n5 := (not_congr h5).mpr m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = {2, 4} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw12
          · have n4 := (not_congr h4).mpr m4
            simp only [not_and_or, not_lt] at n4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3⟩ := h5.mpr m5
              have e : σ = {2, 5} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw13
            · have n5 := (not_congr h5).mpr m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = {2} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw17
      · have n2 := (not_congr h2).mpr m2
        simp only [not_and_or, not_lt] at n2
        by_cases m3 : (3 : Fin 6) ∈ σ
        · obtain ⟨p3_0, p3_1, p3_2, p3_3⟩ := h3.mpr m3
          by_cases m4 : (4 : Fin 6) ∈ σ
          · obtain ⟨p4_0, p4_1, p4_2, p4_3⟩ := h4.mpr m4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3⟩ := h5.mpr m5
              have e : σ = {3, 4, 5} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw6
            · have n5 := (not_congr h5).mpr m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = {3, 4} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw14
          · have n4 := (not_congr h4).mpr m4
            simp only [not_and_or, not_lt] at n4
            exfalso
            rcases n1 with n1 | n1 | n1 | n1
            · linarith only [n1, p3_0]
            · linarith only [n1, p3_0, p3_1]
            · linarith only [n1, p3_2, p3_3]
            · rcases n4 with n4 | n4 | n4 | n4
              · rcases n0 with n0 | n0 | n0 | n0 | n0 | n0
                · linarith only [n0, p3_0]
                · linarith only [n0, n1, p3_1]
                · linarith only [n0, n4, p3_2]
                · linarith only [n0, n4, p3_2]
                · linarith only [n0, n4]
                · linarith only [n0, n1, p3_1]
              · linarith only [n1, n4, p3_1]
              · linarith only [n4, p3_2, p3_3]
              · linarith only [n4, p3_3]
        · have n3 := (not_congr h3).mpr m3
          simp only [not_and_or, not_lt] at n3
          by_cases m4 : (4 : Fin 6) ∈ σ
          · obtain ⟨p4_0, p4_1, p4_2, p4_3⟩ := h4.mpr m4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3⟩ := h5.mpr m5
              have e : σ = {4, 5} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw15
            · have n5 := (not_congr h5).mpr m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = {4} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw18
          · have n4 := (not_congr h4).mpr m4
            simp only [not_and_or, not_lt] at n4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3⟩ := h5.mpr m5
              exfalso
              rcases n1 with n1 | n1 | n1 | n1
              · linarith only [n1, p5_0]
              · linarith only [n1, p5_2, p5_3]
              · linarith only [n1, p5_0, p5_1]
              · rcases n3 with n3 | n3 | n3 | n3
                · linarith only [n3, p5_0]
                · linarith only [n3, p5_2, p5_3]
                · rcases n4 with n4 | n4 | n4 | n4
                  · rcases n2 with n2 | n2 | n2 | n2 | n2 | n2
                    · linarith only [n2, p5_0]
                    · linarith only [n1, n2, p5_1]
                    · linarith only [n2, n4, p5_2]
                    · linarith only [n2, n4, p5_2]
                    · linarith only [n2, n4]
                    · linarith only [n1, n2, p5_1]
                  · linarith only [n3, n4, p5_2]
                  · linarith only [n1, n4, p5_1]
                  · linarith only [n4, p5_3]
                · linarith only [n3, p5_3]
            · have n5 := (not_congr h5).mpr m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = ∅ := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw19
end OMA_H_nc
theorem OMA.solution : type_of% @OMA.S_neural_code_six_neurons_triples_3.main := by
  refine ⟨2, OMA_H_nc.U, ⟨?_, ?_⟩, ?_⟩
  · intro i
    fin_cases i
    exacts [OMA_H_nc.open0, OMA_H_nc.open1, OMA_H_nc.open2, OMA_H_nc.open3, OMA_H_nc.open4, OMA_H_nc.open5]
  · intro σ
    constructor
    · intro hσ
      have hσ' : σ ∈ ({{0, 1, 2}, {0, 1, 3}, {0, 2, 4}, {0, 3, 4}, {1, 2, 5}, {2, 4, 5}, {3, 4, 5}, {0, 1}, {0, 2}, {0, 3}, {0, 4}, {1, 2}, {2, 4}, {2, 5}, {3, 4}, {4, 5}, {0}, {2}, {4}, ∅} : Finset (Finset (Fin 6))) := by
        simpa [OMA.S_neural_code_six_neurons_triples_3.code] using hσ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hσ'
      rcases hσ' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [OMA_H_nc.wit0, OMA_H_nc.wit1, OMA_H_nc.wit2, OMA_H_nc.wit3, OMA_H_nc.wit4, OMA_H_nc.wit5, OMA_H_nc.wit6, OMA_H_nc.wit7, OMA_H_nc.wit8, OMA_H_nc.wit9, OMA_H_nc.wit10, OMA_H_nc.wit11, OMA_H_nc.wit12, OMA_H_nc.wit13, OMA_H_nc.wit14, OMA_H_nc.wit15, OMA_H_nc.wit16, OMA_H_nc.wit17, OMA_H_nc.wit18, OMA_H_nc.wit19]
    · rintro ⟨x, hx⟩
      exact OMA_H_nc.key x σ (hx 0) (hx 1) (hx 2) (hx 3) (hx 4) (hx 5)
  · intro i
    fin_cases i
    exacts [OMA_H_nc.convex0, OMA_H_nc.convex1, OMA_H_nc.convex2, OMA_H_nc.convex3, OMA_H_nc.convex4, OMA_H_nc.convex5]
