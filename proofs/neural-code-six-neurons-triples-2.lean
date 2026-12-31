import OMAStatements.S_neural_code_six_neurons_triples_2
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
/-- The set of neuron 1: the open convex hull of (0, 0), (1, 0), (1, 2), (1/2, 3), (0, 3). -/
abbrev S0 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | (0) * x 0 + (-1) * x 1 < (0)} ∩ ({x | (-1) * x 0 + (0) * x 1 < (0)} ∩ ({x | (1) * x 0 + (0) * x 1 < (1)} ∩ ({x | (2) * x 0 + (1) * x 1 < (4)} ∩ ({x | (0) * x 0 + (1) * x 1 < (3)}))))
theorem open0 : IsOpen S0 :=
  IsOpen.inter (hs (0) (-1) (0)).1 (IsOpen.inter (hs (-1) (0) (0)).1 (IsOpen.inter (hs (1) (0) (1)).1 (IsOpen.inter (hs (2) (1) (4)).1 ((hs (0) (1) (3)).1))))
theorem convex0 : Convex ℝ S0 :=
  Convex.inter (hs (0) (-1) (0)).2 (Convex.inter (hs (-1) (0) (0)).2 (Convex.inter (hs (1) (0) (1)).2 (Convex.inter (hs (2) (1) (4)).2 ((hs (0) (1) (3)).2))))
/-- The set of neuron 2: the open convex hull of (1/2, 0), (3, 0), (3, 1), (1/2, 1). -/
abbrev S1 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | (0) * x 0 + (-1) * x 1 < (0)} ∩ ({x | (-2) * x 0 + (0) * x 1 < (-1)} ∩ ({x | (1) * x 0 + (0) * x 1 < (3)} ∩ ({x | (0) * x 0 + (1) * x 1 < (1)})))
theorem open1 : IsOpen S1 :=
  IsOpen.inter (hs (0) (-1) (0)).1 (IsOpen.inter (hs (-2) (0) (-1)).1 (IsOpen.inter (hs (1) (0) (3)).1 ((hs (0) (1) (1)).1)))
theorem convex1 : Convex ℝ S1 :=
  Convex.inter (hs (0) (-1) (0)).2 (Convex.inter (hs (-2) (0) (-1)).2 (Convex.inter (hs (1) (0) (3)).2 ((hs (0) (1) (1)).2)))
/-- The set of neuron 3: the open convex hull of (0, 0), (1/2, 0), (1, 1), (1, 6/5), (0, 11/5). -/
abbrev S2 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | (0) * x 0 + (-1) * x 1 < (0)} ∩ ({x | (-1) * x 0 + (0) * x 1 < (0)} ∩ ({x | (2) * x 0 + (-1) * x 1 < (1)} ∩ ({x | (1) * x 0 + (0) * x 1 < (1)} ∩ ({x | (5) * x 0 + (5) * x 1 < (11)}))))
theorem open2 : IsOpen S2 :=
  IsOpen.inter (hs (0) (-1) (0)).1 (IsOpen.inter (hs (-1) (0) (0)).1 (IsOpen.inter (hs (2) (-1) (1)).1 (IsOpen.inter (hs (1) (0) (1)).1 ((hs (5) (5) (11)).1))))
theorem convex2 : Convex ℝ S2 :=
  Convex.inter (hs (0) (-1) (0)).2 (Convex.inter (hs (-1) (0) (0)).2 (Convex.inter (hs (2) (-1) (1)).2 (Convex.inter (hs (1) (0) (1)).2 ((hs (5) (5) (11)).2))))
/-- The set of neuron 4: the open convex hull of (3/5, 0), (3, 0), (3, 1), (1, 1). -/
abbrev S3 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | (0) * x 0 + (-1) * x 1 < (0)} ∩ ({x | (-5) * x 0 + (2) * x 1 < (-3)} ∩ ({x | (1) * x 0 + (0) * x 1 < (3)} ∩ ({x | (0) * x 0 + (1) * x 1 < (1)})))
theorem open3 : IsOpen S3 :=
  IsOpen.inter (hs (0) (-1) (0)).1 (IsOpen.inter (hs (-5) (2) (-3)).1 (IsOpen.inter (hs (1) (0) (3)).1 ((hs (0) (1) (1)).1)))
theorem convex3 : Convex ℝ S3 :=
  Convex.inter (hs (0) (-1) (0)).2 (Convex.inter (hs (-5) (2) (-3)).2 (Convex.inter (hs (1) (0) (3)).2 ((hs (0) (1) (1)).2)))
/-- The set of neuron 5: the open convex hull of (2, 0), (-3/2, 7/2), (1/4, 7/2). -/
abbrev S4 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | (-1) * x 0 + (-1) * x 1 < (-2)} ∩ ({x | (2) * x 0 + (1) * x 1 < (4)} ∩ ({x | (0) * x 0 + (2) * x 1 < (7)}))
theorem open4 : IsOpen S4 :=
  IsOpen.inter (hs (-1) (-1) (-2)).1 (IsOpen.inter (hs (2) (1) (4)).1 ((hs (0) (2) (7)).1))
theorem convex4 : Convex ℝ S4 :=
  Convex.inter (hs (-1) (-1) (-2)).2 (Convex.inter (hs (2) (1) (4)).2 ((hs (0) (2) (7)).2))
/-- The set of neuron 6: the open convex hull of (3/4, 12/5), (4/5, 23/10), (5/2, 1/2), (13/5, 3/5). -/
abbrev S5 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | (-20) * x 0 + (-10) * x 1 < (-39)} ∩ ({x | (180) * x 0 + (185) * x 1 < (579)} ∩ ({x | (-36) * x 0 + (-34) * x 1 < (-107)} ∩ ({x | (1) * x 0 + (-1) * x 1 < (2)})))
theorem open5 : IsOpen S5 :=
  IsOpen.inter (hs (-20) (-10) (-39)).1 (IsOpen.inter (hs (180) (185) (579)).1 (IsOpen.inter (hs (-36) (-34) (-107)).1 ((hs (1) (-1) (2)).1)))
theorem convex5 : Convex ℝ S5 :=
  Convex.inter (hs (-20) (-10) (-39)).2 (Convex.inter (hs (180) (185) (579)).2 (Convex.inter (hs (-36) (-34) (-107)).2 ((hs (1) (-1) (2)).2)))
/-- The six sets. -/
abbrev U : Fin 6 → Set (EuclideanSpace ℝ (Fin 2)) := ![S0, S1, S2, S3, S4, S5]
theorem cw0 : ({0, 1, 2} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_2.code := by
  simp [OMA.S_neural_code_six_neurons_triples_2.code]
theorem wit0 : ∃ x : EuclideanSpace ℝ (Fin 2), ∀ i, x ∈ U i ↔ i ∈ ({0, 1, 2} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1⟩ : ∃ x : EuclideanSpace ℝ (Fin 2), x 0 = (11 / 20) ∧ x 1 = (1 / 5) :=
    ⟨!₂[(11 / 20), (1 / 5)], rfl, rfl⟩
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
theorem cw1 : ({0, 1, 3} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_2.code := by
  simp [OMA.S_neural_code_six_neurons_triples_2.code]
theorem wit1 : ∃ x : EuclideanSpace ℝ (Fin 2), ∀ i, x ∈ U i ↔ i ∈ ({0, 1, 3} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1⟩ : ∃ x : EuclideanSpace ℝ (Fin 2), x 0 = (7 / 10) ∧ x 1 = (1 / 10) :=
    ⟨!₂[(7 / 10), (1 / 10)], rfl, rfl⟩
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
theorem cw2 : ({0, 2, 4} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_2.code := by
  simp [OMA.S_neural_code_six_neurons_triples_2.code]
theorem wit2 : ∃ x : EuclideanSpace ℝ (Fin 2), ∀ i, x ∈ U i ↔ i ∈ ({0, 2, 4} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1⟩ : ∃ x : EuclideanSpace ℝ (Fin 2), x 0 = (4 / 5) ∧ x 1 = (13 / 10) :=
    ⟨!₂[(4 / 5), (13 / 10)], rfl, rfl⟩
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
theorem cw3 : ({0, 4, 5} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_2.code := by
  simp [OMA.S_neural_code_six_neurons_triples_2.code]
theorem wit3 : ∃ x : EuclideanSpace ℝ (Fin 2), ∀ i, x ∈ U i ↔ i ∈ ({0, 4, 5} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1⟩ : ∃ x : EuclideanSpace ℝ (Fin 2), x 0 = (81 / 100) ∧ x 1 = (23 / 10) :=
    ⟨!₂[(81 / 100), (23 / 10)], rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∈ S0 := by norm_num [S0, e0, e1]
  have m1 : x ∉ S1 := by norm_num [S1, e0, e1]
  have m2 : x ∉ S2 := by norm_num [S2, e0, e1]
  have m3 : x ∉ S3 := by norm_num [S3, e0, e1]
  have m4 : x ∈ S4 := by norm_num [S4, e0, e1]
  have m5 : x ∈ S5 := by norm_num [S5, e0, e1]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_true (m0 : _ ∈ S0) (by decide)
  · exact iff_of_false (m1 : _ ∉ S1) (by decide)
  · exact iff_of_false (m2 : _ ∉ S2) (by decide)
  · exact iff_of_false (m3 : _ ∉ S3) (by decide)
  · exact iff_of_true (m4 : _ ∈ S4) (by decide)
  · exact iff_of_true (m5 : _ ∈ S5) (by decide)
theorem cw4 : ({1, 3, 4} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_2.code := by
  simp [OMA.S_neural_code_six_neurons_triples_2.code]
theorem wit4 : ∃ x : EuclideanSpace ℝ (Fin 2), ∀ i, x ∈ U i ↔ i ∈ ({1, 3, 4} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1⟩ : ∃ x : EuclideanSpace ℝ (Fin 2), x 0 = (9 / 5) ∧ x 1 = (3 / 10) :=
    ⟨!₂[(9 / 5), (3 / 10)], rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∉ S0 := by norm_num [S0, e0, e1]
  have m1 : x ∈ S1 := by norm_num [S1, e0, e1]
  have m2 : x ∉ S2 := by norm_num [S2, e0, e1]
  have m3 : x ∈ S3 := by norm_num [S3, e0, e1]
  have m4 : x ∈ S4 := by norm_num [S4, e0, e1]
  have m5 : x ∉ S5 := by norm_num [S5, e0, e1]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_false (m0 : _ ∉ S0) (by decide)
  · exact iff_of_true (m1 : _ ∈ S1) (by decide)
  · exact iff_of_false (m2 : _ ∉ S2) (by decide)
  · exact iff_of_true (m3 : _ ∈ S3) (by decide)
  · exact iff_of_true (m4 : _ ∈ S4) (by decide)
  · exact iff_of_false (m5 : _ ∉ S5) (by decide)
theorem cw5 : ({1, 3, 5} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_2.code := by
  simp [OMA.S_neural_code_six_neurons_triples_2.code]
theorem wit5 : ∃ x : EuclideanSpace ℝ (Fin 2), ∀ i, x ∈ U i ↔ i ∈ ({1, 3, 5} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1⟩ : ∃ x : EuclideanSpace ℝ (Fin 2), x 0 = (47 / 20) ∧ x 1 = (67 / 100) :=
    ⟨!₂[(47 / 20), (67 / 100)], rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∉ S0 := by norm_num [S0, e0, e1]
  have m1 : x ∈ S1 := by norm_num [S1, e0, e1]
  have m2 : x ∉ S2 := by norm_num [S2, e0, e1]
  have m3 : x ∈ S3 := by norm_num [S3, e0, e1]
  have m4 : x ∉ S4 := by norm_num [S4, e0, e1]
  have m5 : x ∈ S5 := by norm_num [S5, e0, e1]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_false (m0 : _ ∉ S0) (by decide)
  · exact iff_of_true (m1 : _ ∈ S1) (by decide)
  · exact iff_of_false (m2 : _ ∉ S2) (by decide)
  · exact iff_of_true (m3 : _ ∈ S3) (by decide)
  · exact iff_of_false (m4 : _ ∉ S4) (by decide)
  · exact iff_of_true (m5 : _ ∈ S5) (by decide)
theorem cw6 : ({0, 1} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_2.code := by
  simp [OMA.S_neural_code_six_neurons_triples_2.code]
theorem wit6 : ∃ x : EuclideanSpace ℝ (Fin 2), ∀ i, x ∈ U i ↔ i ∈ ({0, 1} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1⟩ : ∃ x : EuclideanSpace ℝ (Fin 2), x 0 = (13 / 20) ∧ x 1 = (3 / 20) :=
    ⟨!₂[(13 / 20), (3 / 20)], rfl, rfl⟩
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
theorem cw7 : ({0, 2} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_2.code := by
  simp [OMA.S_neural_code_six_neurons_triples_2.code]
theorem wit7 : ∃ x : EuclideanSpace ℝ (Fin 2), ∀ i, x ∈ U i ↔ i ∈ ({0, 2} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1⟩ : ∃ x : EuclideanSpace ℝ (Fin 2), x 0 = (1 / 4) ∧ x 1 = (1 / 4) :=
    ⟨!₂[(1 / 4), (1 / 4)], rfl, rfl⟩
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
theorem cw8 : ({0, 4} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_2.code := by
  simp [OMA.S_neural_code_six_neurons_triples_2.code]
theorem wit8 : ∃ x : EuclideanSpace ℝ (Fin 2), ∀ i, x ∈ U i ↔ i ∈ ({0, 4} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1⟩ : ∃ x : EuclideanSpace ℝ (Fin 2), x 0 = (3 / 4) ∧ x 1 = (3 / 2) :=
    ⟨!₂[(3 / 4), (3 / 2)], rfl, rfl⟩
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
theorem cw9 : ({1, 3} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_2.code := by
  simp [OMA.S_neural_code_six_neurons_triples_2.code]
theorem wit9 : ∃ x : EuclideanSpace ℝ (Fin 2), ∀ i, x ∈ U i ↔ i ∈ ({1, 3} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1⟩ : ∃ x : EuclideanSpace ℝ (Fin 2), x 0 = (8 / 5) ∧ x 1 = (4 / 5) :=
    ⟨!₂[(8 / 5), (4 / 5)], rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∉ S0 := by norm_num [S0, e0, e1]
  have m1 : x ∈ S1 := by norm_num [S1, e0, e1]
  have m2 : x ∉ S2 := by norm_num [S2, e0, e1]
  have m3 : x ∈ S3 := by norm_num [S3, e0, e1]
  have m4 : x ∉ S4 := by norm_num [S4, e0, e1]
  have m5 : x ∉ S5 := by norm_num [S5, e0, e1]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_false (m0 : _ ∉ S0) (by decide)
  · exact iff_of_true (m1 : _ ∈ S1) (by decide)
  · exact iff_of_false (m2 : _ ∉ S2) (by decide)
  · exact iff_of_true (m3 : _ ∈ S3) (by decide)
  · exact iff_of_false (m4 : _ ∉ S4) (by decide)
  · exact iff_of_false (m5 : _ ∉ S5) (by decide)
theorem cw10 : ({4} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_2.code := by
  simp [OMA.S_neural_code_six_neurons_triples_2.code]
theorem wit10 : ∃ x : EuclideanSpace ℝ (Fin 2), ∀ i, x ∈ U i ↔ i ∈ ({4} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1⟩ : ∃ x : EuclideanSpace ℝ (Fin 2), x 0 = (29 / 20) ∧ x 1 = (1) :=
    ⟨!₂[(29 / 20), (1)], rfl, rfl⟩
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
theorem cw11 : ({5} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_2.code := by
  simp [OMA.S_neural_code_six_neurons_triples_2.code]
theorem wit11 : ∃ x : EuclideanSpace ℝ (Fin 2), ∀ i, x ∈ U i ↔ i ∈ ({5} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1⟩ : ∃ x : EuclideanSpace ℝ (Fin 2), x 0 = (9 / 10) ∧ x 1 = (11 / 5) :=
    ⟨!₂[(9 / 10), (11 / 5)], rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∉ S0 := by norm_num [S0, e0, e1]
  have m1 : x ∉ S1 := by norm_num [S1, e0, e1]
  have m2 : x ∉ S2 := by norm_num [S2, e0, e1]
  have m3 : x ∉ S3 := by norm_num [S3, e0, e1]
  have m4 : x ∉ S4 := by norm_num [S4, e0, e1]
  have m5 : x ∈ S5 := by norm_num [S5, e0, e1]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_false (m0 : _ ∉ S0) (by decide)
  · exact iff_of_false (m1 : _ ∉ S1) (by decide)
  · exact iff_of_false (m2 : _ ∉ S2) (by decide)
  · exact iff_of_false (m3 : _ ∉ S3) (by decide)
  · exact iff_of_false (m4 : _ ∉ S4) (by decide)
  · exact iff_of_true (m5 : _ ∈ S5) (by decide)
theorem cw12 : (∅ : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_2.code := by
  simp [OMA.S_neural_code_six_neurons_triples_2.code]
theorem wit12 : ∃ x : EuclideanSpace ℝ (Fin 2), ∀ i, x ∈ U i ↔ i ∈ (∅ : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1⟩ : ∃ x : EuclideanSpace ℝ (Fin 2), x 0 = (0) ∧ x 1 = (0) :=
    ⟨!₂[(0), (0)], rfl, rfl⟩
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
    (h0 : ((0) * x 0 + (-1) * x 1 < (0) ∧ (-1) * x 0 + (0) * x 1 < (0) ∧ (1) * x 0 + (0) * x 1 < (1) ∧ (2) * x 0 + (1) * x 1 < (4) ∧ (0) * x 0 + (1) * x 1 < (3)) ↔ (0 : Fin 6) ∈ σ)
    (h1 : ((0) * x 0 + (-1) * x 1 < (0) ∧ (-2) * x 0 + (0) * x 1 < (-1) ∧ (1) * x 0 + (0) * x 1 < (3) ∧ (0) * x 0 + (1) * x 1 < (1)) ↔ (1 : Fin 6) ∈ σ)
    (h2 : ((0) * x 0 + (-1) * x 1 < (0) ∧ (-1) * x 0 + (0) * x 1 < (0) ∧ (2) * x 0 + (-1) * x 1 < (1) ∧ (1) * x 0 + (0) * x 1 < (1) ∧ (5) * x 0 + (5) * x 1 < (11)) ↔ (2 : Fin 6) ∈ σ)
    (h3 : ((0) * x 0 + (-1) * x 1 < (0) ∧ (-5) * x 0 + (2) * x 1 < (-3) ∧ (1) * x 0 + (0) * x 1 < (3) ∧ (0) * x 0 + (1) * x 1 < (1)) ↔ (3 : Fin 6) ∈ σ)
    (h4 : ((-1) * x 0 + (-1) * x 1 < (-2) ∧ (2) * x 0 + (1) * x 1 < (4) ∧ (0) * x 0 + (2) * x 1 < (7)) ↔ (4 : Fin 6) ∈ σ)
    (h5 : ((-20) * x 0 + (-10) * x 1 < (-39) ∧ (180) * x 0 + (185) * x 1 < (579) ∧ (-36) * x 0 + (-34) * x 1 < (-107) ∧ (1) * x 0 + (-1) * x 1 < (2)) ↔ (5 : Fin 6) ∈ σ)
    : σ ∈ OMA.S_neural_code_six_neurons_triples_2.code := by
  by_cases m0 : (0 : Fin 6) ∈ σ
  · obtain ⟨p0_0, p0_1, p0_2, p0_3, p0_4⟩ := h0.mpr m0
    by_cases m1 : (1 : Fin 6) ∈ σ
    · obtain ⟨p1_0, p1_1, p1_2, p1_3⟩ := h1.mpr m1
      by_cases m2 : (2 : Fin 6) ∈ σ
      · obtain ⟨p2_0, p2_1, p2_2, p2_3, p2_4⟩ := h2.mpr m2
        by_cases m3 : (3 : Fin 6) ∈ σ
        · obtain ⟨p3_0, p3_1, p3_2, p3_3⟩ := h3.mpr m3
          exfalso
          linarith only [p1_3, p2_2, p3_1]
        · have n3 := (not_congr h3).mpr m3
          simp only [not_and_or, not_lt] at n3
          by_cases m4 : (4 : Fin 6) ∈ σ
          · obtain ⟨p4_0, p4_1, p4_2⟩ := h4.mpr m4
            exfalso
            linarith only [p1_3, p2_2, p4_0]
          · have n4 := (not_congr h4).mpr m4
            simp only [not_and_or, not_lt] at n4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3⟩ := h5.mpr m5
              exfalso
              linarith only [p1_3, p2_2, p5_0]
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
          · obtain ⟨p4_0, p4_1, p4_2⟩ := h4.mpr m4
            exfalso
            linarith only [p0_2, p1_3, p4_0]
          · have n4 := (not_congr h4).mpr m4
            simp only [not_and_or, not_lt] at n4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3⟩ := h5.mpr m5
              exfalso
              linarith only [p0_2, p1_3, p5_0]
            · have n5 := (not_congr h5).mpr m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = {0, 1, 3} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw1
        · have n3 := (not_congr h3).mpr m3
          simp only [not_and_or, not_lt] at n3
          by_cases m4 : (4 : Fin 6) ∈ σ
          · obtain ⟨p4_0, p4_1, p4_2⟩ := h4.mpr m4
            exfalso
            linarith only [p0_2, p1_3, p4_0]
          · have n4 := (not_congr h4).mpr m4
            simp only [not_and_or, not_lt] at n4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3⟩ := h5.mpr m5
              exfalso
              linarith only [p0_2, p1_3, p5_0]
            · have n5 := (not_congr h5).mpr m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = {0, 1} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw6
    · have n1 := (not_congr h1).mpr m1
      simp only [not_and_or, not_lt] at n1
      by_cases m2 : (2 : Fin 6) ∈ σ
      · obtain ⟨p2_0, p2_1, p2_2, p2_3, p2_4⟩ := h2.mpr m2
        by_cases m3 : (3 : Fin 6) ∈ σ
        · obtain ⟨p3_0, p3_1, p3_2, p3_3⟩ := h3.mpr m3
          exfalso
          linarith only [p2_2, p3_1, p3_3]
        · have n3 := (not_congr h3).mpr m3
          simp only [not_and_or, not_lt] at n3
          by_cases m4 : (4 : Fin 6) ∈ σ
          · obtain ⟨p4_0, p4_1, p4_2⟩ := h4.mpr m4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3⟩ := h5.mpr m5
              exfalso
              linarith only [p0_2, p2_4, p5_0]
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
              linarith only [p0_2, p2_4, p5_0]
            · have n5 := (not_congr h5).mpr m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = {0, 2} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw7
      · have n2 := (not_congr h2).mpr m2
        simp only [not_and_or, not_lt] at n2
        by_cases m3 : (3 : Fin 6) ∈ σ
        · obtain ⟨p3_0, p3_1, p3_2, p3_3⟩ := h3.mpr m3
          exfalso
          rcases n1 with n1 | n1 | n1 | n1
          · linarith only [n1, p0_0]
          · linarith only [n1, p0_0, p3_1]
          · linarith only [n1, p3_2]
          · linarith only [n1, p3_3]
        · have n3 := (not_congr h3).mpr m3
          simp only [not_and_or, not_lt] at n3
          by_cases m4 : (4 : Fin 6) ∈ σ
          · obtain ⟨p4_0, p4_1, p4_2⟩ := h4.mpr m4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3⟩ := h5.mpr m5
              have e : σ = {0, 4, 5} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw3
            · have n5 := (not_congr h5).mpr m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = {0, 4} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw8
          · have n4 := (not_congr h4).mpr m4
            simp only [not_and_or, not_lt] at n4
            exfalso
            rcases n4 with n4 | n4 | n4
            · rcases n2 with n2 | n2 | n2 | n2 | n2
              · linarith only [n2, p0_0]
              · linarith only [n2, p0_1]
              · rcases n1 with n1 | n1 | n1 | n1
                · linarith only [n1, p0_0]
                · linarith only [n1, n2, p0_0]
                · linarith only [n1, p0_2]
                · linarith only [n1, n2, p0_2]
              · linarith only [n2, p0_2]
              · linarith only [n2, n4]
            · linarith only [n4, p0_3]
            · linarith only [n4, p0_4]
  · have n0 := (not_congr h0).mpr m0
    simp only [not_and_or, not_lt] at n0
    by_cases m1 : (1 : Fin 6) ∈ σ
    · obtain ⟨p1_0, p1_1, p1_2, p1_3⟩ := h1.mpr m1
      by_cases m2 : (2 : Fin 6) ∈ σ
      · obtain ⟨p2_0, p2_1, p2_2, p2_3, p2_4⟩ := h2.mpr m2
        exfalso
        rcases n0 with n0 | n0 | n0 | n0 | n0
        · linarith only [n0, p1_0]
        · linarith only [n0, p2_1]
        · linarith only [n0, p2_3]
        · linarith only [n0, p1_3, p2_2]
        · linarith only [n0, p1_3]
      · have n2 := (not_congr h2).mpr m2
        simp only [not_and_or, not_lt] at n2
        by_cases m3 : (3 : Fin 6) ∈ σ
        · obtain ⟨p3_0, p3_1, p3_2, p3_3⟩ := h3.mpr m3
          by_cases m4 : (4 : Fin 6) ∈ σ
          · obtain ⟨p4_0, p4_1, p4_2⟩ := h4.mpr m4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3⟩ := h5.mpr m5
              exfalso
              linarith only [p1_3, p4_1, p5_2]
            · have n5 := (not_congr h5).mpr m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = {1, 3, 4} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw4
          · have n4 := (not_congr h4).mpr m4
            simp only [not_and_or, not_lt] at n4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3⟩ := h5.mpr m5
              have e : σ = {1, 3, 5} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw5
            · have n5 := (not_congr h5).mpr m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = {1, 3} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw9
        · have n3 := (not_congr h3).mpr m3
          simp only [not_and_or, not_lt] at n3
          exfalso
          rcases n3 with n3 | n3 | n3 | n3
          · linarith only [n3, p1_0]
          · rcases n0 with n0 | n0 | n0 | n0 | n0
            · linarith only [n0, p1_0]
            · linarith only [n0, p1_1]
            · linarith only [n0, n3, p1_3]
            · linarith only [n0, n3, p1_3]
            · linarith only [n0, p1_3]
          · linarith only [n3, p1_2]
          · linarith only [n3, p1_3]
    · have n1 := (not_congr h1).mpr m1
      simp only [not_and_or, not_lt] at n1
      by_cases m2 : (2 : Fin 6) ∈ σ
      · obtain ⟨p2_0, p2_1, p2_2, p2_3, p2_4⟩ := h2.mpr m2
        exfalso
        rcases n0 with n0 | n0 | n0 | n0 | n0
        · linarith only [n0, p2_0]
        · linarith only [n0, p2_1]
        · linarith only [n0, p2_3]
        · linarith only [n0, p2_3, p2_4]
        · linarith only [n0, p2_1, p2_4]
      · have n2 := (not_congr h2).mpr m2
        simp only [not_and_or, not_lt] at n2
        by_cases m3 : (3 : Fin 6) ∈ σ
        · obtain ⟨p3_0, p3_1, p3_2, p3_3⟩ := h3.mpr m3
          exfalso
          rcases n1 with n1 | n1 | n1 | n1
          · linarith only [n1, p3_0]
          · linarith only [n1, p3_0, p3_1]
          · linarith only [n1, p3_2]
          · linarith only [n1, p3_3]
        · have n3 := (not_congr h3).mpr m3
          simp only [not_and_or, not_lt] at n3
          by_cases m4 : (4 : Fin 6) ∈ σ
          · obtain ⟨p4_0, p4_1, p4_2⟩ := h4.mpr m4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3⟩ := h5.mpr m5
              exfalso
              rcases n0 with n0 | n0 | n0 | n0 | n0
              · linarith only [n0, p4_0, p4_1]
              · linarith only [n0, p4_2, p5_0]
              · linarith only [n0, p4_1, p5_2]
              · linarith only [n0, p4_1]
              · linarith only [n0, p5_0, p5_1]
            · have n5 := (not_congr h5).mpr m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = {4} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw10
          · have n4 := (not_congr h4).mpr m4
            simp only [not_and_or, not_lt] at n4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3⟩ := h5.mpr m5
              have e : σ = {5} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw11
            · have n5 := (not_congr h5).mpr m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = ∅ := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw12
end OMA_H_nc
theorem OMA.solution : type_of% @OMA.S_neural_code_six_neurons_triples_2.main := by
  refine ⟨2, OMA_H_nc.U, ⟨?_, ?_⟩, ?_⟩
  · intro i
    fin_cases i
    exacts [OMA_H_nc.open0, OMA_H_nc.open1, OMA_H_nc.open2, OMA_H_nc.open3, OMA_H_nc.open4, OMA_H_nc.open5]
  · intro σ
    constructor
    · intro hσ
      have hσ' : σ ∈ ({{0, 1, 2}, {0, 1, 3}, {0, 2, 4}, {0, 4, 5}, {1, 3, 4}, {1, 3, 5}, {0, 1}, {0, 2}, {0, 4}, {1, 3}, {4}, {5}, ∅} : Finset (Finset (Fin 6))) := by
        simpa [OMA.S_neural_code_six_neurons_triples_2.code] using hσ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hσ'
      rcases hσ' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [OMA_H_nc.wit0, OMA_H_nc.wit1, OMA_H_nc.wit2, OMA_H_nc.wit3, OMA_H_nc.wit4, OMA_H_nc.wit5, OMA_H_nc.wit6, OMA_H_nc.wit7, OMA_H_nc.wit8, OMA_H_nc.wit9, OMA_H_nc.wit10, OMA_H_nc.wit11, OMA_H_nc.wit12]
    · rintro ⟨x, hx⟩
      exact OMA_H_nc.key x σ (hx 0) (hx 1) (hx 2) (hx 3) (hx 4) (hx 5)
  · intro i
    fin_cases i
    exacts [OMA_H_nc.convex0, OMA_H_nc.convex1, OMA_H_nc.convex2, OMA_H_nc.convex3, OMA_H_nc.convex4, OMA_H_nc.convex5]
