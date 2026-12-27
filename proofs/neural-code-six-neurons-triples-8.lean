import OMAStatements.S_neural_code_six_neurons_triples_8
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
/-- The set of neuron 1: the open convex hull of (-30, 11/2, 30), (-30, 71/5, 30), (-30, 30, 11/2), (-30, 30, 71/5), (11/2, -30, 30), (11/2, 30, -30), (71/5, -30, 30), (71/5, 30, -30), (30, -30, 11/2), (30, -30, 71/5), (30, 11/2, -30), (30, 71/5, -30). -/
abbrev S0 : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | (-1) * x 0 + (0) * x 1 + (0) * x 2 < (30)} ∩ ({x | (0) * x 0 + (0) * x 1 + (1) * x 2 < (30)} ∩ ({x | (-2) * x 0 + (-2) * x 1 + (-2) * x 2 < (-11)} ∩ ({x | (5) * x 0 + (5) * x 1 + (5) * x 2 < (71)} ∩ ({x | (0) * x 0 + (1) * x 1 + (0) * x 2 < (30)} ∩ ({x | (0) * x 0 + (-1) * x 1 + (0) * x 2 < (30)} ∩ ({x | (0) * x 0 + (0) * x 1 + (-1) * x 2 < (30)} ∩ ({x | (1) * x 0 + (0) * x 1 + (0) * x 2 < (30)})))))))
theorem open0 : IsOpen S0 :=
  IsOpen.inter (hs (-1) (0) (0) (30)).1 (IsOpen.inter (hs (0) (0) (1) (30)).1 (IsOpen.inter (hs (-2) (-2) (-2) (-11)).1 (IsOpen.inter (hs (5) (5) (5) (71)).1 (IsOpen.inter (hs (0) (1) (0) (30)).1 (IsOpen.inter (hs (0) (-1) (0) (30)).1 (IsOpen.inter (hs (0) (0) (-1) (30)).1 ((hs (1) (0) (0) (30)).1)))))))
theorem convex0 : Convex ℝ S0 :=
  Convex.inter (hs (-1) (0) (0) (30)).2 (Convex.inter (hs (0) (0) (1) (30)).2 (Convex.inter (hs (-2) (-2) (-2) (-11)).2 (Convex.inter (hs (5) (5) (5) (71)).2 (Convex.inter (hs (0) (1) (0) (30)).2 (Convex.inter (hs (0) (-1) (0) (30)).2 (Convex.inter (hs (0) (0) (-1) (30)).2 ((hs (1) (0) (0) (30)).2)))))))
/-- The set of neuron 2: the open convex hull of (-1, -30, -30), (-1, -30, 30), (-1, 30, -30), (-1, 30, 30), (1, -30, -30), (1, -30, 30), (1, 30, -30), (1, 30, 30). -/
abbrev S1 : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | (-1) * x 0 + (0) * x 1 + (0) * x 2 < (1)} ∩ ({x | (0) * x 0 + (-1) * x 1 + (0) * x 2 < (30)} ∩ ({x | (0) * x 0 + (0) * x 1 + (-1) * x 2 < (30)} ∩ ({x | (0) * x 0 + (0) * x 1 + (1) * x 2 < (30)} ∩ ({x | (0) * x 0 + (1) * x 1 + (0) * x 2 < (30)} ∩ ({x | (1) * x 0 + (0) * x 1 + (0) * x 2 < (1)})))))
theorem open1 : IsOpen S1 :=
  IsOpen.inter (hs (-1) (0) (0) (1)).1 (IsOpen.inter (hs (0) (-1) (0) (30)).1 (IsOpen.inter (hs (0) (0) (-1) (30)).1 (IsOpen.inter (hs (0) (0) (1) (30)).1 (IsOpen.inter (hs (0) (1) (0) (30)).1 ((hs (1) (0) (0) (1)).1)))))
theorem convex1 : Convex ℝ S1 :=
  Convex.inter (hs (-1) (0) (0) (1)).2 (Convex.inter (hs (0) (-1) (0) (30)).2 (Convex.inter (hs (0) (0) (-1) (30)).2 (Convex.inter (hs (0) (0) (1) (30)).2 (Convex.inter (hs (0) (1) (0) (30)).2 ((hs (1) (0) (0) (1)).2)))))
/-- The set of neuron 3: the open convex hull of (-30, -1, -30), (-30, -1, 30), (-30, 1, -30), (-30, 1, 30), (30, -1, -30), (30, -1, 30), (30, 1, -30), (30, 1, 30). -/
abbrev S2 : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | (-1) * x 0 + (0) * x 1 + (0) * x 2 < (30)} ∩ ({x | (0) * x 0 + (-1) * x 1 + (0) * x 2 < (1)} ∩ ({x | (0) * x 0 + (0) * x 1 + (-1) * x 2 < (30)} ∩ ({x | (0) * x 0 + (0) * x 1 + (1) * x 2 < (30)} ∩ ({x | (0) * x 0 + (1) * x 1 + (0) * x 2 < (1)} ∩ ({x | (1) * x 0 + (0) * x 1 + (0) * x 2 < (30)})))))
theorem open2 : IsOpen S2 :=
  IsOpen.inter (hs (-1) (0) (0) (30)).1 (IsOpen.inter (hs (0) (-1) (0) (1)).1 (IsOpen.inter (hs (0) (0) (-1) (30)).1 (IsOpen.inter (hs (0) (0) (1) (30)).1 (IsOpen.inter (hs (0) (1) (0) (1)).1 ((hs (1) (0) (0) (30)).1)))))
theorem convex2 : Convex ℝ S2 :=
  Convex.inter (hs (-1) (0) (0) (30)).2 (Convex.inter (hs (0) (-1) (0) (1)).2 (Convex.inter (hs (0) (0) (-1) (30)).2 (Convex.inter (hs (0) (0) (1) (30)).2 (Convex.inter (hs (0) (1) (0) (1)).2 ((hs (1) (0) (0) (30)).2)))))
/-- The set of neuron 4: the open convex hull of (-19/20, 63/20, 9/4), (-19/20, 63/20, 47/20), (-19/20, 13/4, 9/4), (-19/20, 13/4, 47/20), (-17/20, 63/20, 9/4), (-17/20, 63/20, 47/20), (-17/20, 13/4, 9/4), (-17/20, 13/4, 47/20), (199/10, -1/10, -1/10), (199/10, -1/10, 1/10), (199/10, 1/10, -1/10), (199/10, 1/10, 1/10), (201/10, -1/10, -1/10), (201/10, -1/10, 1/10), (201/10, 1/10, -1/10), (201/10, 1/10, 1/10). -/
abbrev S3 : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | (-20) * x 0 + (0) * x 1 + (0) * x 2 < (19)} ∩ ({x | (-325) * x 0 + (-2085) * x 1 + (0) * x 2 < (-6259)} ∩ ({x | (-235) * x 0 + (0) * x 1 + (-2085) * x 2 < (-4468)} ∩ ({x | (0) * x 0 + (0) * x 1 + (20) * x 2 < (47)} ∩ ({x | (0) * x 0 + (-45) * x 1 + (65) * x 2 < (11)} ∩ ({x | (0) * x 0 + (4) * x 1 + (0) * x 2 < (13)} ∩ ({x | (0) * x 0 + (47) * x 1 + (-63) * x 2 < (11)} ∩ ({x | (225) * x 0 + (0) * x 1 + (2095) * x 2 < (4732)} ∩ ({x | (315) * x 0 + (2095) * x 1 + (0) * x 2 < (6541)} ∩ ({x | (0) * x 0 + (-10) * x 1 + (0) * x 2 < (1)} ∩ ({x | (0) * x 0 + (0) * x 1 + (-10) * x 2 < (1)} ∩ ({x | (10) * x 0 + (0) * x 1 + (0) * x 2 < (201)})))))))))))
theorem open3 : IsOpen S3 :=
  IsOpen.inter (hs (-20) (0) (0) (19)).1 (IsOpen.inter (hs (-325) (-2085) (0) (-6259)).1 (IsOpen.inter (hs (-235) (0) (-2085) (-4468)).1 (IsOpen.inter (hs (0) (0) (20) (47)).1 (IsOpen.inter (hs (0) (-45) (65) (11)).1 (IsOpen.inter (hs (0) (4) (0) (13)).1 (IsOpen.inter (hs (0) (47) (-63) (11)).1 (IsOpen.inter (hs (225) (0) (2095) (4732)).1 (IsOpen.inter (hs (315) (2095) (0) (6541)).1 (IsOpen.inter (hs (0) (-10) (0) (1)).1 (IsOpen.inter (hs (0) (0) (-10) (1)).1 ((hs (10) (0) (0) (201)).1)))))))))))
theorem convex3 : Convex ℝ S3 :=
  Convex.inter (hs (-20) (0) (0) (19)).2 (Convex.inter (hs (-325) (-2085) (0) (-6259)).2 (Convex.inter (hs (-235) (0) (-2085) (-4468)).2 (Convex.inter (hs (0) (0) (20) (47)).2 (Convex.inter (hs (0) (-45) (65) (11)).2 (Convex.inter (hs (0) (4) (0) (13)).2 (Convex.inter (hs (0) (47) (-63) (11)).2 (Convex.inter (hs (225) (0) (2095) (4732)).2 (Convex.inter (hs (315) (2095) (0) (6541)).2 (Convex.inter (hs (0) (-10) (0) (1)).2 (Convex.inter (hs (0) (0) (-10) (1)).2 ((hs (10) (0) (0) (201)).2)))))))))))
/-- The set of neuron 5: the open convex hull of (-30, -30, -1), (-30, -30, 1), (-30, 30, -1), (-30, 30, 1), (30, -30, -1), (30, -30, 1), (30, 30, -1), (30, 30, 1). -/
abbrev S4 : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | (-1) * x 0 + (0) * x 1 + (0) * x 2 < (30)} ∩ ({x | (0) * x 0 + (-1) * x 1 + (0) * x 2 < (30)} ∩ ({x | (0) * x 0 + (0) * x 1 + (-1) * x 2 < (1)} ∩ ({x | (0) * x 0 + (0) * x 1 + (1) * x 2 < (1)} ∩ ({x | (0) * x 0 + (1) * x 1 + (0) * x 2 < (30)} ∩ ({x | (1) * x 0 + (0) * x 1 + (0) * x 2 < (30)})))))
theorem open4 : IsOpen S4 :=
  IsOpen.inter (hs (-1) (0) (0) (30)).1 (IsOpen.inter (hs (0) (-1) (0) (30)).1 (IsOpen.inter (hs (0) (0) (-1) (1)).1 (IsOpen.inter (hs (0) (0) (1) (1)).1 (IsOpen.inter (hs (0) (1) (0) (30)).1 ((hs (1) (0) (0) (30)).1)))))
theorem convex4 : Convex ℝ S4 :=
  Convex.inter (hs (-1) (0) (0) (30)).2 (Convex.inter (hs (0) (-1) (0) (30)).2 (Convex.inter (hs (0) (0) (-1) (1)).2 (Convex.inter (hs (0) (0) (1) (1)).2 (Convex.inter (hs (0) (1) (0) (30)).2 ((hs (1) (0) (0) (30)).2)))))
/-- The set of neuron 6: the open convex hull of (-6/5, -6/5, 69/10), (-6/5, -6/5, 71/10), (-6/5, 69/10, -6/5), (-6/5, 71/10, -6/5), (69/10, -6/5, -6/5), (71/10, -6/5, -6/5), (14/5, 14/5, 0). -/
abbrev S5 : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | (-5) * x 0 + (0) * x 1 + (0) * x 2 < (6)} ∩ ({x | (0) * x 0 + (-5) * x 1 + (0) * x 2 < (6)} ∩ ({x | (-2) * x 0 + (-2) * x 1 + (-2) * x 2 < (-9)} ∩ ({x | (155) * x 0 + (200) * x 1 + (200) * x 2 < (994)} ∩ ({x | (200) * x 0 + (155) * x 1 + (200) * x 2 < (994)} ∩ ({x | (0) * x 0 + (0) * x 1 + (-5) * x 2 < (6)} ∩ ({x | (20) * x 0 + (20) * x 1 + (5) * x 2 < (112)}))))))
theorem open5 : IsOpen S5 :=
  IsOpen.inter (hs (-5) (0) (0) (6)).1 (IsOpen.inter (hs (0) (-5) (0) (6)).1 (IsOpen.inter (hs (-2) (-2) (-2) (-9)).1 (IsOpen.inter (hs (155) (200) (200) (994)).1 (IsOpen.inter (hs (200) (155) (200) (994)).1 (IsOpen.inter (hs (0) (0) (-5) (6)).1 ((hs (20) (20) (5) (112)).1))))))
theorem convex5 : Convex ℝ S5 :=
  Convex.inter (hs (-5) (0) (0) (6)).2 (Convex.inter (hs (0) (-5) (0) (6)).2 (Convex.inter (hs (-2) (-2) (-2) (-9)).2 (Convex.inter (hs (155) (200) (200) (994)).2 (Convex.inter (hs (200) (155) (200) (994)).2 (Convex.inter (hs (0) (0) (-5) (6)).2 ((hs (20) (20) (5) (112)).2))))))
/-- The six sets. -/
abbrev U : Fin 6 → Set (EuclideanSpace ℝ (Fin 3)) := ![S0, S1, S2, S3, S4, S5]
theorem cw0 : ({0, 1, 2} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_8.code := by
  simp [OMA.S_neural_code_six_neurons_triples_8.code]
theorem wit0 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({0, 1, 2} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (0) ∧ x 1 = (1 / 2) ∧ x 2 = (11 / 2) :=
    ⟨!₂[(0), (1 / 2), (11 / 2)], rfl, rfl, rfl⟩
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
theorem cw1 : ({0, 1, 3} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_8.code := by
  simp [OMA.S_neural_code_six_neurons_triples_8.code]
theorem wit1 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({0, 1, 3} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (2 / 5) ∧ x 1 = (3) ∧ x 2 = (11 / 5) :=
    ⟨!₂[(2 / 5), (3), (11 / 5)], rfl, rfl, rfl⟩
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
theorem cw2 : ({0, 1, 4} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_8.code := by
  simp [OMA.S_neural_code_six_neurons_triples_8.code]
theorem wit2 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({0, 1, 4} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (0) ∧ x 1 = (6) ∧ x 2 = (0) :=
    ⟨!₂[(0), (6), (0)], rfl, rfl, rfl⟩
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
theorem cw3 : ({0, 2, 4} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_8.code := by
  simp [OMA.S_neural_code_six_neurons_triples_8.code]
theorem wit3 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({0, 2, 4} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (23 / 5) ∧ x 1 = (3 / 5) ∧ x 2 = (3 / 5) :=
    ⟨!₂[(23 / 5), (3 / 5), (3 / 5)], rfl, rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∈ S0 := by norm_num [S0, e0, e1, e2]
  have m1 : x ∉ S1 := by norm_num [S1, e0, e1, e2]
  have m2 : x ∈ S2 := by norm_num [S2, e0, e1, e2]
  have m3 : x ∉ S3 := by norm_num [S3, e0, e1, e2]
  have m4 : x ∈ S4 := by norm_num [S4, e0, e1, e2]
  have m5 : x ∉ S5 := by norm_num [S5, e0, e1, e2]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_true (m0 : _ ∈ S0) (by decide)
  · exact iff_of_false (m1 : _ ∉ S1) (by decide)
  · exact iff_of_true (m2 : _ ∈ S2) (by decide)
  · exact iff_of_false (m3 : _ ∉ S3) (by decide)
  · exact iff_of_true (m4 : _ ∈ S4) (by decide)
  · exact iff_of_false (m5 : _ ∉ S5) (by decide)
theorem cw4 : ({0, 3, 4} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_8.code := by
  simp [OMA.S_neural_code_six_neurons_triples_8.code]
theorem wit4 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({0, 3, 4} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (121 / 10) ∧ x 1 = (5 / 4) ∧ x 2 = (4 / 5) :=
    ⟨!₂[(121 / 10), (5 / 4), (4 / 5)], rfl, rfl, rfl⟩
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
theorem cw5 : ({0, 4, 5} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_8.code := by
  simp [OMA.S_neural_code_six_neurons_triples_8.code]
theorem wit5 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({0, 4, 5} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (13 / 5) ∧ x 1 = (59 / 20) ∧ x 2 = (0) :=
    ⟨!₂[(13 / 5), (59 / 20), (0)], rfl, rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∈ S0 := by norm_num [S0, e0, e1, e2]
  have m1 : x ∉ S1 := by norm_num [S1, e0, e1, e2]
  have m2 : x ∉ S2 := by norm_num [S2, e0, e1, e2]
  have m3 : x ∉ S3 := by norm_num [S3, e0, e1, e2]
  have m4 : x ∈ S4 := by norm_num [S4, e0, e1, e2]
  have m5 : x ∈ S5 := by norm_num [S5, e0, e1, e2]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_true (m0 : _ ∈ S0) (by decide)
  · exact iff_of_false (m1 : _ ∉ S1) (by decide)
  · exact iff_of_false (m2 : _ ∉ S2) (by decide)
  · exact iff_of_false (m3 : _ ∉ S3) (by decide)
  · exact iff_of_true (m4 : _ ∈ S4) (by decide)
  · exact iff_of_true (m5 : _ ∈ S5) (by decide)
theorem cw6 : ({1, 2, 4} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_8.code := by
  simp [OMA.S_neural_code_six_neurons_triples_8.code]
theorem wit6 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({1, 2, 4} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (0) ∧ x 1 = (0) ∧ x 2 = (0) :=
    ⟨!₂[(0), (0), (0)], rfl, rfl, rfl⟩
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
theorem cw7 : ({1, 2, 5} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_8.code := by
  simp [OMA.S_neural_code_six_neurons_triples_8.code]
theorem wit7 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({1, 2, 5} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (0) ∧ x 1 = (0) ∧ x 2 = (23 / 5) :=
    ⟨!₂[(0), (0), (23 / 5)], rfl, rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∉ S0 := by norm_num [S0, e0, e1, e2]
  have m1 : x ∈ S1 := by norm_num [S1, e0, e1, e2]
  have m2 : x ∈ S2 := by norm_num [S2, e0, e1, e2]
  have m3 : x ∉ S3 := by norm_num [S3, e0, e1, e2]
  have m4 : x ∉ S4 := by norm_num [S4, e0, e1, e2]
  have m5 : x ∈ S5 := by norm_num [S5, e0, e1, e2]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_false (m0 : _ ∉ S0) (by decide)
  · exact iff_of_true (m1 : _ ∈ S1) (by decide)
  · exact iff_of_true (m2 : _ ∈ S2) (by decide)
  · exact iff_of_false (m3 : _ ∉ S3) (by decide)
  · exact iff_of_false (m4 : _ ∉ S4) (by decide)
  · exact iff_of_true (m5 : _ ∈ S5) (by decide)
theorem cw8 : ({1, 3, 5} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_8.code := by
  simp [OMA.S_neural_code_six_neurons_triples_8.code]
theorem wit8 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({1, 3, 5} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (-5834787 / 16803620) ∧ x 1 = (89869411 / 29406335) ∧ x 2 = (128337647 / 58812670) :=
    ⟨!₂[(-5834787 / 16803620), (89869411 / 29406335), (128337647 / 58812670)], rfl, rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∉ S0 := by norm_num [S0, e0, e1, e2]
  have m1 : x ∈ S1 := by norm_num [S1, e0, e1, e2]
  have m2 : x ∉ S2 := by norm_num [S2, e0, e1, e2]
  have m3 : x ∈ S3 := by norm_num [S3, e0, e1, e2]
  have m4 : x ∉ S4 := by norm_num [S4, e0, e1, e2]
  have m5 : x ∈ S5 := by norm_num [S5, e0, e1, e2]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_false (m0 : _ ∉ S0) (by decide)
  · exact iff_of_true (m1 : _ ∈ S1) (by decide)
  · exact iff_of_false (m2 : _ ∉ S2) (by decide)
  · exact iff_of_true (m3 : _ ∈ S3) (by decide)
  · exact iff_of_false (m4 : _ ∉ S4) (by decide)
  · exact iff_of_true (m5 : _ ∈ S5) (by decide)
theorem cw9 : ({1, 4, 5} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_8.code := by
  simp [OMA.S_neural_code_six_neurons_triples_8.code]
theorem wit9 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({1, 4, 5} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (0) ∧ x 1 = (17 / 4) ∧ x 2 = (1 / 2) :=
    ⟨!₂[(0), (17 / 4), (1 / 2)], rfl, rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∉ S0 := by norm_num [S0, e0, e1, e2]
  have m1 : x ∈ S1 := by norm_num [S1, e0, e1, e2]
  have m2 : x ∉ S2 := by norm_num [S2, e0, e1, e2]
  have m3 : x ∉ S3 := by norm_num [S3, e0, e1, e2]
  have m4 : x ∈ S4 := by norm_num [S4, e0, e1, e2]
  have m5 : x ∈ S5 := by norm_num [S5, e0, e1, e2]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_false (m0 : _ ∉ S0) (by decide)
  · exact iff_of_true (m1 : _ ∈ S1) (by decide)
  · exact iff_of_false (m2 : _ ∉ S2) (by decide)
  · exact iff_of_false (m3 : _ ∉ S3) (by decide)
  · exact iff_of_true (m4 : _ ∈ S4) (by decide)
  · exact iff_of_true (m5 : _ ∈ S5) (by decide)
theorem cw10 : ({2, 3, 4} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_8.code := by
  simp [OMA.S_neural_code_six_neurons_triples_8.code]
theorem wit10 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({2, 3, 4} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (1230253 / 77834) ∧ x 1 = (83805 / 155668) ∧ x 2 = (281481 / 778340) :=
    ⟨!₂[(1230253 / 77834), (83805 / 155668), (281481 / 778340)], rfl, rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∉ S0 := by norm_num [S0, e0, e1, e2]
  have m1 : x ∉ S1 := by norm_num [S1, e0, e1, e2]
  have m2 : x ∈ S2 := by norm_num [S2, e0, e1, e2]
  have m3 : x ∈ S3 := by norm_num [S3, e0, e1, e2]
  have m4 : x ∈ S4 := by norm_num [S4, e0, e1, e2]
  have m5 : x ∉ S5 := by norm_num [S5, e0, e1, e2]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_false (m0 : _ ∉ S0) (by decide)
  · exact iff_of_false (m1 : _ ∉ S1) (by decide)
  · exact iff_of_true (m2 : _ ∈ S2) (by decide)
  · exact iff_of_true (m3 : _ ∈ S3) (by decide)
  · exact iff_of_true (m4 : _ ∈ S4) (by decide)
  · exact iff_of_false (m5 : _ ∉ S5) (by decide)
theorem cw11 : ({2, 4, 5} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_8.code := by
  simp [OMA.S_neural_code_six_neurons_triples_8.code]
theorem wit11 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({2, 4, 5} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (18 / 5) ∧ x 1 = (3 / 5) ∧ x 2 = (3 / 5) :=
    ⟨!₂[(18 / 5), (3 / 5), (3 / 5)], rfl, rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∉ S0 := by norm_num [S0, e0, e1, e2]
  have m1 : x ∉ S1 := by norm_num [S1, e0, e1, e2]
  have m2 : x ∈ S2 := by norm_num [S2, e0, e1, e2]
  have m3 : x ∉ S3 := by norm_num [S3, e0, e1, e2]
  have m4 : x ∈ S4 := by norm_num [S4, e0, e1, e2]
  have m5 : x ∈ S5 := by norm_num [S5, e0, e1, e2]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_false (m0 : _ ∉ S0) (by decide)
  · exact iff_of_false (m1 : _ ∉ S1) (by decide)
  · exact iff_of_true (m2 : _ ∈ S2) (by decide)
  · exact iff_of_false (m3 : _ ∉ S3) (by decide)
  · exact iff_of_true (m4 : _ ∈ S4) (by decide)
  · exact iff_of_true (m5 : _ ∈ S5) (by decide)
theorem cw12 : ({0, 1} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_8.code := by
  simp [OMA.S_neural_code_six_neurons_triples_8.code]
theorem wit12 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({0, 1} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (0) ∧ x 1 = (5) ∧ x 2 = (1) :=
    ⟨!₂[(0), (5), (1)], rfl, rfl, rfl⟩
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
theorem cw13 : ({0, 2} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_8.code := by
  simp [OMA.S_neural_code_six_neurons_triples_8.code]
theorem wit13 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({0, 2} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (1) ∧ x 1 = (1 / 2) ∧ x 2 = (9 / 2) :=
    ⟨!₂[(1), (1 / 2), (9 / 2)], rfl, rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∈ S0 := by norm_num [S0, e0, e1, e2]
  have m1 : x ∉ S1 := by norm_num [S1, e0, e1, e2]
  have m2 : x ∈ S2 := by norm_num [S2, e0, e1, e2]
  have m3 : x ∉ S3 := by norm_num [S3, e0, e1, e2]
  have m4 : x ∉ S4 := by norm_num [S4, e0, e1, e2]
  have m5 : x ∉ S5 := by norm_num [S5, e0, e1, e2]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_true (m0 : _ ∈ S0) (by decide)
  · exact iff_of_false (m1 : _ ∉ S1) (by decide)
  · exact iff_of_true (m2 : _ ∈ S2) (by decide)
  · exact iff_of_false (m3 : _ ∉ S3) (by decide)
  · exact iff_of_false (m4 : _ ∉ S4) (by decide)
  · exact iff_of_false (m5 : _ ∉ S5) (by decide)
theorem cw14 : ({0, 3} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_8.code := by
  simp [OMA.S_neural_code_six_neurons_triples_8.code]
theorem wit14 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({0, 3} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (1) ∧ x 1 = (57 / 20) ∧ x 2 = (41 / 20) :=
    ⟨!₂[(1), (57 / 20), (41 / 20)], rfl, rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∈ S0 := by norm_num [S0, e0, e1, e2]
  have m1 : x ∉ S1 := by norm_num [S1, e0, e1, e2]
  have m2 : x ∉ S2 := by norm_num [S2, e0, e1, e2]
  have m3 : x ∈ S3 := by norm_num [S3, e0, e1, e2]
  have m4 : x ∉ S4 := by norm_num [S4, e0, e1, e2]
  have m5 : x ∉ S5 := by norm_num [S5, e0, e1, e2]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_true (m0 : _ ∈ S0) (by decide)
  · exact iff_of_false (m1 : _ ∉ S1) (by decide)
  · exact iff_of_false (m2 : _ ∉ S2) (by decide)
  · exact iff_of_true (m3 : _ ∈ S3) (by decide)
  · exact iff_of_false (m4 : _ ∉ S4) (by decide)
  · exact iff_of_false (m5 : _ ∉ S5) (by decide)
theorem cw15 : ({0, 4} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_8.code := by
  simp [OMA.S_neural_code_six_neurons_triples_8.code]
theorem wit15 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({0, 4} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (1) ∧ x 1 = (5) ∧ x 2 = (0) :=
    ⟨!₂[(1), (5), (0)], rfl, rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∈ S0 := by norm_num [S0, e0, e1, e2]
  have m1 : x ∉ S1 := by norm_num [S1, e0, e1, e2]
  have m2 : x ∉ S2 := by norm_num [S2, e0, e1, e2]
  have m3 : x ∉ S3 := by norm_num [S3, e0, e1, e2]
  have m4 : x ∈ S4 := by norm_num [S4, e0, e1, e2]
  have m5 : x ∉ S5 := by norm_num [S5, e0, e1, e2]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_true (m0 : _ ∈ S0) (by decide)
  · exact iff_of_false (m1 : _ ∉ S1) (by decide)
  · exact iff_of_false (m2 : _ ∉ S2) (by decide)
  · exact iff_of_false (m3 : _ ∉ S3) (by decide)
  · exact iff_of_true (m4 : _ ∈ S4) (by decide)
  · exact iff_of_false (m5 : _ ∉ S5) (by decide)
theorem cw16 : ({1, 2} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_8.code := by
  simp [OMA.S_neural_code_six_neurons_triples_8.code]
theorem wit16 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({1, 2} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (0) ∧ x 1 = (0) ∧ x 2 = (-1) :=
    ⟨!₂[(0), (0), (-1)], rfl, rfl, rfl⟩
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
theorem cw17 : ({1, 3} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_8.code := by
  simp [OMA.S_neural_code_six_neurons_triples_8.code]
theorem wit17 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({1, 3} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (0) ∧ x 1 = (1501 / 500) ∧ x 2 = (2143 / 1000) :=
    ⟨!₂[(0), (1501 / 500), (2143 / 1000)], rfl, rfl, rfl⟩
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
theorem cw18 : ({1, 4} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_8.code := by
  simp [OMA.S_neural_code_six_neurons_triples_8.code]
theorem wit18 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({1, 4} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (0) ∧ x 1 = (1) ∧ x 2 = (1 / 2) :=
    ⟨!₂[(0), (1), (1 / 2)], rfl, rfl, rfl⟩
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
theorem cw19 : ({1, 5} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_8.code := by
  simp [OMA.S_neural_code_six_neurons_triples_8.code]
theorem wit19 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({1, 5} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (0) ∧ x 1 = (1) ∧ x 2 = (79 / 20) :=
    ⟨!₂[(0), (1), (79 / 20)], rfl, rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∉ S0 := by norm_num [S0, e0, e1, e2]
  have m1 : x ∈ S1 := by norm_num [S1, e0, e1, e2]
  have m2 : x ∉ S2 := by norm_num [S2, e0, e1, e2]
  have m3 : x ∉ S3 := by norm_num [S3, e0, e1, e2]
  have m4 : x ∉ S4 := by norm_num [S4, e0, e1, e2]
  have m5 : x ∈ S5 := by norm_num [S5, e0, e1, e2]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_false (m0 : _ ∉ S0) (by decide)
  · exact iff_of_true (m1 : _ ∈ S1) (by decide)
  · exact iff_of_false (m2 : _ ∉ S2) (by decide)
  · exact iff_of_false (m3 : _ ∉ S3) (by decide)
  · exact iff_of_false (m4 : _ ∉ S4) (by decide)
  · exact iff_of_true (m5 : _ ∈ S5) (by decide)
theorem cw20 : ({2, 4} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_8.code := by
  simp [OMA.S_neural_code_six_neurons_triples_8.code]
theorem wit20 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({2, 4} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (1) ∧ x 1 = (0) ∧ x 2 = (0) :=
    ⟨!₂[(1), (0), (0)], rfl, rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∉ S0 := by norm_num [S0, e0, e1, e2]
  have m1 : x ∉ S1 := by norm_num [S1, e0, e1, e2]
  have m2 : x ∈ S2 := by norm_num [S2, e0, e1, e2]
  have m3 : x ∉ S3 := by norm_num [S3, e0, e1, e2]
  have m4 : x ∈ S4 := by norm_num [S4, e0, e1, e2]
  have m5 : x ∉ S5 := by norm_num [S5, e0, e1, e2]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_false (m0 : _ ∉ S0) (by decide)
  · exact iff_of_false (m1 : _ ∉ S1) (by decide)
  · exact iff_of_true (m2 : _ ∈ S2) (by decide)
  · exact iff_of_false (m3 : _ ∉ S3) (by decide)
  · exact iff_of_true (m4 : _ ∈ S4) (by decide)
  · exact iff_of_false (m5 : _ ∉ S5) (by decide)
theorem cw21 : ({2, 5} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_8.code := by
  simp [OMA.S_neural_code_six_neurons_triples_8.code]
theorem wit21 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({2, 5} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (1) ∧ x 1 = (0) ∧ x 2 = (18 / 5) :=
    ⟨!₂[(1), (0), (18 / 5)], rfl, rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∉ S0 := by norm_num [S0, e0, e1, e2]
  have m1 : x ∉ S1 := by norm_num [S1, e0, e1, e2]
  have m2 : x ∈ S2 := by norm_num [S2, e0, e1, e2]
  have m3 : x ∉ S3 := by norm_num [S3, e0, e1, e2]
  have m4 : x ∉ S4 := by norm_num [S4, e0, e1, e2]
  have m5 : x ∈ S5 := by norm_num [S5, e0, e1, e2]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_false (m0 : _ ∉ S0) (by decide)
  · exact iff_of_false (m1 : _ ∉ S1) (by decide)
  · exact iff_of_true (m2 : _ ∈ S2) (by decide)
  · exact iff_of_false (m3 : _ ∉ S3) (by decide)
  · exact iff_of_false (m4 : _ ∉ S4) (by decide)
  · exact iff_of_true (m5 : _ ∈ S5) (by decide)
theorem cw22 : ({3, 4} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_8.code := by
  simp [OMA.S_neural_code_six_neurons_triples_8.code]
theorem wit22 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({3, 4} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (1289449 / 108524) ∧ x 1 = (1449533 / 1085240) ∧ x 2 = (213277 / 217048) :=
    ⟨!₂[(1289449 / 108524), (1449533 / 1085240), (213277 / 217048)], rfl, rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∉ S0 := by norm_num [S0, e0, e1, e2]
  have m1 : x ∉ S1 := by norm_num [S1, e0, e1, e2]
  have m2 : x ∉ S2 := by norm_num [S2, e0, e1, e2]
  have m3 : x ∈ S3 := by norm_num [S3, e0, e1, e2]
  have m4 : x ∈ S4 := by norm_num [S4, e0, e1, e2]
  have m5 : x ∉ S5 := by norm_num [S5, e0, e1, e2]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_false (m0 : _ ∉ S0) (by decide)
  · exact iff_of_false (m1 : _ ∉ S1) (by decide)
  · exact iff_of_false (m2 : _ ∉ S2) (by decide)
  · exact iff_of_true (m3 : _ ∈ S3) (by decide)
  · exact iff_of_true (m4 : _ ∈ S4) (by decide)
  · exact iff_of_false (m5 : _ ∉ S5) (by decide)
theorem cw23 : ({4, 5} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_8.code := by
  simp [OMA.S_neural_code_six_neurons_triples_8.code]
theorem wit23 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({4, 5} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (1) ∧ x 1 = (3) ∧ x 2 = (3 / 4) :=
    ⟨!₂[(1), (3), (3 / 4)], rfl, rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∉ S0 := by norm_num [S0, e0, e1, e2]
  have m1 : x ∉ S1 := by norm_num [S1, e0, e1, e2]
  have m2 : x ∉ S2 := by norm_num [S2, e0, e1, e2]
  have m3 : x ∉ S3 := by norm_num [S3, e0, e1, e2]
  have m4 : x ∈ S4 := by norm_num [S4, e0, e1, e2]
  have m5 : x ∈ S5 := by norm_num [S5, e0, e1, e2]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_false (m0 : _ ∉ S0) (by decide)
  · exact iff_of_false (m1 : _ ∉ S1) (by decide)
  · exact iff_of_false (m2 : _ ∉ S2) (by decide)
  · exact iff_of_false (m3 : _ ∉ S3) (by decide)
  · exact iff_of_true (m4 : _ ∈ S4) (by decide)
  · exact iff_of_true (m5 : _ ∈ S5) (by decide)
theorem cw24 : ({0} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_8.code := by
  simp [OMA.S_neural_code_six_neurons_triples_8.code]
theorem wit24 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({0} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (1) ∧ x 1 = (4) ∧ x 2 = (1) :=
    ⟨!₂[(1), (4), (1)], rfl, rfl, rfl⟩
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
theorem cw25 : ({1} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_8.code := by
  simp [OMA.S_neural_code_six_neurons_triples_8.code]
theorem wit25 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({1} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (0) ∧ x 1 = (1) ∧ x 2 = (1) :=
    ⟨!₂[(0), (1), (1)], rfl, rfl, rfl⟩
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
theorem cw26 : ({2} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_8.code := by
  simp [OMA.S_neural_code_six_neurons_triples_8.code]
theorem wit26 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({2} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (1) ∧ x 1 = (0) ∧ x 2 = (1) :=
    ⟨!₂[(1), (0), (1)], rfl, rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∉ S0 := by norm_num [S0, e0, e1, e2]
  have m1 : x ∉ S1 := by norm_num [S1, e0, e1, e2]
  have m2 : x ∈ S2 := by norm_num [S2, e0, e1, e2]
  have m3 : x ∉ S3 := by norm_num [S3, e0, e1, e2]
  have m4 : x ∉ S4 := by norm_num [S4, e0, e1, e2]
  have m5 : x ∉ S5 := by norm_num [S5, e0, e1, e2]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_false (m0 : _ ∉ S0) (by decide)
  · exact iff_of_false (m1 : _ ∉ S1) (by decide)
  · exact iff_of_true (m2 : _ ∈ S2) (by decide)
  · exact iff_of_false (m3 : _ ∉ S3) (by decide)
  · exact iff_of_false (m4 : _ ∉ S4) (by decide)
  · exact iff_of_false (m5 : _ ∉ S5) (by decide)
theorem cw27 : ({4} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_8.code := by
  simp [OMA.S_neural_code_six_neurons_triples_8.code]
theorem wit27 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({4} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (1) ∧ x 1 = (1) ∧ x 2 = (1 / 2) :=
    ⟨!₂[(1), (1), (1 / 2)], rfl, rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∉ S0 := by norm_num [S0, e0, e1, e2]
  have m1 : x ∉ S1 := by norm_num [S1, e0, e1, e2]
  have m2 : x ∉ S2 := by norm_num [S2, e0, e1, e2]
  have m3 : x ∉ S3 := by norm_num [S3, e0, e1, e2]
  have m4 : x ∈ S4 := by norm_num [S4, e0, e1, e2]
  have m5 : x ∉ S5 := by norm_num [S5, e0, e1, e2]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_false (m0 : _ ∉ S0) (by decide)
  · exact iff_of_false (m1 : _ ∉ S1) (by decide)
  · exact iff_of_false (m2 : _ ∉ S2) (by decide)
  · exact iff_of_false (m3 : _ ∉ S3) (by decide)
  · exact iff_of_true (m4 : _ ∈ S4) (by decide)
  · exact iff_of_false (m5 : _ ∉ S5) (by decide)
theorem cw28 : ({5} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_8.code := by
  simp [OMA.S_neural_code_six_neurons_triples_8.code]
theorem wit28 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({5} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (1) ∧ x 1 = (1) ∧ x 2 = (3) :=
    ⟨!₂[(1), (1), (3)], rfl, rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∉ S0 := by norm_num [S0, e0, e1, e2]
  have m1 : x ∉ S1 := by norm_num [S1, e0, e1, e2]
  have m2 : x ∉ S2 := by norm_num [S2, e0, e1, e2]
  have m3 : x ∉ S3 := by norm_num [S3, e0, e1, e2]
  have m4 : x ∉ S4 := by norm_num [S4, e0, e1, e2]
  have m5 : x ∈ S5 := by norm_num [S5, e0, e1, e2]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_false (m0 : _ ∉ S0) (by decide)
  · exact iff_of_false (m1 : _ ∉ S1) (by decide)
  · exact iff_of_false (m2 : _ ∉ S2) (by decide)
  · exact iff_of_false (m3 : _ ∉ S3) (by decide)
  · exact iff_of_false (m4 : _ ∉ S4) (by decide)
  · exact iff_of_true (m5 : _ ∈ S5) (by decide)
theorem cw29 : (∅ : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_8.code := by
  simp [OMA.S_neural_code_six_neurons_triples_8.code]
theorem wit29 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ (∅ : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (1) ∧ x 1 = (1) ∧ x 2 = (-1) :=
    ⟨!₂[(1), (1), (-1)], rfl, rfl, rfl⟩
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
    (h0 : ((-1) * x 0 + (0) * x 1 + (0) * x 2 < (30) ∧ (0) * x 0 + (0) * x 1 + (1) * x 2 < (30) ∧ (-2) * x 0 + (-2) * x 1 + (-2) * x 2 < (-11) ∧ (5) * x 0 + (5) * x 1 + (5) * x 2 < (71) ∧ (0) * x 0 + (1) * x 1 + (0) * x 2 < (30) ∧ (0) * x 0 + (-1) * x 1 + (0) * x 2 < (30) ∧ (0) * x 0 + (0) * x 1 + (-1) * x 2 < (30) ∧ (1) * x 0 + (0) * x 1 + (0) * x 2 < (30)) ↔ (0 : Fin 6) ∈ σ)
    (h1 : ((-1) * x 0 + (0) * x 1 + (0) * x 2 < (1) ∧ (0) * x 0 + (-1) * x 1 + (0) * x 2 < (30) ∧ (0) * x 0 + (0) * x 1 + (-1) * x 2 < (30) ∧ (0) * x 0 + (0) * x 1 + (1) * x 2 < (30) ∧ (0) * x 0 + (1) * x 1 + (0) * x 2 < (30) ∧ (1) * x 0 + (0) * x 1 + (0) * x 2 < (1)) ↔ (1 : Fin 6) ∈ σ)
    (h2 : ((-1) * x 0 + (0) * x 1 + (0) * x 2 < (30) ∧ (0) * x 0 + (-1) * x 1 + (0) * x 2 < (1) ∧ (0) * x 0 + (0) * x 1 + (-1) * x 2 < (30) ∧ (0) * x 0 + (0) * x 1 + (1) * x 2 < (30) ∧ (0) * x 0 + (1) * x 1 + (0) * x 2 < (1) ∧ (1) * x 0 + (0) * x 1 + (0) * x 2 < (30)) ↔ (2 : Fin 6) ∈ σ)
    (h3 : ((-20) * x 0 + (0) * x 1 + (0) * x 2 < (19) ∧ (-325) * x 0 + (-2085) * x 1 + (0) * x 2 < (-6259) ∧ (-235) * x 0 + (0) * x 1 + (-2085) * x 2 < (-4468) ∧ (0) * x 0 + (0) * x 1 + (20) * x 2 < (47) ∧ (0) * x 0 + (-45) * x 1 + (65) * x 2 < (11) ∧ (0) * x 0 + (4) * x 1 + (0) * x 2 < (13) ∧ (0) * x 0 + (47) * x 1 + (-63) * x 2 < (11) ∧ (225) * x 0 + (0) * x 1 + (2095) * x 2 < (4732) ∧ (315) * x 0 + (2095) * x 1 + (0) * x 2 < (6541) ∧ (0) * x 0 + (-10) * x 1 + (0) * x 2 < (1) ∧ (0) * x 0 + (0) * x 1 + (-10) * x 2 < (1) ∧ (10) * x 0 + (0) * x 1 + (0) * x 2 < (201)) ↔ (3 : Fin 6) ∈ σ)
    (h4 : ((-1) * x 0 + (0) * x 1 + (0) * x 2 < (30) ∧ (0) * x 0 + (-1) * x 1 + (0) * x 2 < (30) ∧ (0) * x 0 + (0) * x 1 + (-1) * x 2 < (1) ∧ (0) * x 0 + (0) * x 1 + (1) * x 2 < (1) ∧ (0) * x 0 + (1) * x 1 + (0) * x 2 < (30) ∧ (1) * x 0 + (0) * x 1 + (0) * x 2 < (30)) ↔ (4 : Fin 6) ∈ σ)
    (h5 : ((-5) * x 0 + (0) * x 1 + (0) * x 2 < (6) ∧ (0) * x 0 + (-5) * x 1 + (0) * x 2 < (6) ∧ (-2) * x 0 + (-2) * x 1 + (-2) * x 2 < (-9) ∧ (155) * x 0 + (200) * x 1 + (200) * x 2 < (994) ∧ (200) * x 0 + (155) * x 1 + (200) * x 2 < (994) ∧ (0) * x 0 + (0) * x 1 + (-5) * x 2 < (6) ∧ (20) * x 0 + (20) * x 1 + (5) * x 2 < (112)) ↔ (5 : Fin 6) ∈ σ)
    : σ ∈ OMA.S_neural_code_six_neurons_triples_8.code := by
  by_cases m0 : (0 : Fin 6) ∈ σ
  · obtain ⟨p0_0, p0_1, p0_2, p0_3, p0_4, p0_5, p0_6, p0_7⟩ := h0.mpr m0
    by_cases m1 : (1 : Fin 6) ∈ σ
    · obtain ⟨p1_0, p1_1, p1_2, p1_3, p1_4, p1_5⟩ := h1.mpr m1
      by_cases m2 : (2 : Fin 6) ∈ σ
      · obtain ⟨p2_0, p2_1, p2_2, p2_3, p2_4, p2_5⟩ := h2.mpr m2
        by_cases m3 : (3 : Fin 6) ∈ σ
        · obtain ⟨p3_0, p3_1, p3_2, p3_3, p3_4, p3_5, p3_6, p3_7, p3_8, p3_9, p3_10, p3_11⟩ := h3.mpr m3
          exfalso
          linarith only [p0_2, p1_5, p2_4, p3_3]
        · have n3 := (not_congr h3).mpr m3
          simp only [not_and_or, not_lt] at n3
          by_cases m4 : (4 : Fin 6) ∈ σ
          · obtain ⟨p4_0, p4_1, p4_2, p4_3, p4_4, p4_5⟩ := h4.mpr m4
            exfalso
            linarith only [p0_2, p1_5, p2_4, p4_3]
          · have n4 := (not_congr h4).mpr m4
            simp only [not_and_or, not_lt] at n4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3, p5_4, p5_5, p5_6⟩ := h5.mpr m5
              exfalso
              linarith only [p0_2, p1_5, p5_3]
            · have n5 := (not_congr h5).mpr m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = {0, 1, 2} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw0
      · have n2 := (not_congr h2).mpr m2
        simp only [not_and_or, not_lt] at n2
        by_cases m3 : (3 : Fin 6) ∈ σ
        · obtain ⟨p3_0, p3_1, p3_2, p3_3, p3_4, p3_5, p3_6, p3_7, p3_8, p3_9, p3_10, p3_11⟩ := h3.mpr m3
          by_cases m4 : (4 : Fin 6) ∈ σ
          · obtain ⟨p4_0, p4_1, p4_2, p4_3, p4_4, p4_5⟩ := h4.mpr m4
            exfalso
            linarith only [p0_2, p1_5, p3_5, p4_3]
          · have n4 := (not_congr h4).mpr m4
            simp only [not_and_or, not_lt] at n4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3, p5_4, p5_5, p5_6⟩ := h5.mpr m5
              exfalso
              linarith only [p0_2, p1_5, p5_3]
            · have n5 := (not_congr h5).mpr m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = {0, 1, 3} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw1
        · have n3 := (not_congr h3).mpr m3
          simp only [not_and_or, not_lt] at n3
          by_cases m4 : (4 : Fin 6) ∈ σ
          · obtain ⟨p4_0, p4_1, p4_2, p4_3, p4_4, p4_5⟩ := h4.mpr m4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3, p5_4, p5_5, p5_6⟩ := h5.mpr m5
              exfalso
              linarith only [p0_2, p1_5, p5_3]
            · have n5 := (not_congr h5).mpr m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = {0, 1, 4} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw2
          · have n4 := (not_congr h4).mpr m4
            simp only [not_and_or, not_lt] at n4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3, p5_4, p5_5, p5_6⟩ := h5.mpr m5
              exfalso
              linarith only [p0_2, p1_5, p5_3]
            · have n5 := (not_congr h5).mpr m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = {0, 1} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw12
    · have n1 := (not_congr h1).mpr m1
      simp only [not_and_or, not_lt] at n1
      by_cases m2 : (2 : Fin 6) ∈ σ
      · obtain ⟨p2_0, p2_1, p2_2, p2_3, p2_4, p2_5⟩ := h2.mpr m2
        by_cases m3 : (3 : Fin 6) ∈ σ
        · obtain ⟨p3_0, p3_1, p3_2, p3_3, p3_4, p3_5, p3_6, p3_7, p3_8, p3_9, p3_10, p3_11⟩ := h3.mpr m3
          exfalso
          linarith only [p0_3, p2_4, p3_1, p3_2]
        · have n3 := (not_congr h3).mpr m3
          simp only [not_and_or, not_lt] at n3
          by_cases m4 : (4 : Fin 6) ∈ σ
          · obtain ⟨p4_0, p4_1, p4_2, p4_3, p4_4, p4_5⟩ := h4.mpr m4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3, p5_4, p5_5, p5_6⟩ := h5.mpr m5
              exfalso
              linarith only [p0_2, p2_4, p5_4]
            · have n5 := (not_congr h5).mpr m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = {0, 2, 4} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw3
          · have n4 := (not_congr h4).mpr m4
            simp only [not_and_or, not_lt] at n4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3, p5_4, p5_5, p5_6⟩ := h5.mpr m5
              exfalso
              linarith only [p0_2, p2_4, p5_4]
            · have n5 := (not_congr h5).mpr m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = {0, 2} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw13
      · have n2 := (not_congr h2).mpr m2
        simp only [not_and_or, not_lt] at n2
        by_cases m3 : (3 : Fin 6) ∈ σ
        · obtain ⟨p3_0, p3_1, p3_2, p3_3, p3_4, p3_5, p3_6, p3_7, p3_8, p3_9, p3_10, p3_11⟩ := h3.mpr m3
          by_cases m4 : (4 : Fin 6) ∈ σ
          · obtain ⟨p4_0, p4_1, p4_2, p4_3, p4_4, p4_5⟩ := h4.mpr m4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3, p5_4, p5_5, p5_6⟩ := h5.mpr m5
              exfalso
              linarith only [p3_1, p3_2, p4_3, p5_3]
            · have n5 := (not_congr h5).mpr m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = {0, 3, 4} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw4
          · have n4 := (not_congr h4).mpr m4
            simp only [not_and_or, not_lt] at n4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3, p5_4, p5_5, p5_6⟩ := h5.mpr m5
              exfalso
              linarith only [p0_2, p3_1, p3_2, p5_3]
            · have n5 := (not_congr h5).mpr m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = {0, 3} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw14
        · have n3 := (not_congr h3).mpr m3
          simp only [not_and_or, not_lt] at n3
          by_cases m4 : (4 : Fin 6) ∈ σ
          · obtain ⟨p4_0, p4_1, p4_2, p4_3, p4_4, p4_5⟩ := h4.mpr m4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3, p5_4, p5_5, p5_6⟩ := h5.mpr m5
              have e : σ = {0, 4, 5} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw5
            · have n5 := (not_congr h5).mpr m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = {0, 4} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw15
          · have n4 := (not_congr h4).mpr m4
            simp only [not_and_or, not_lt] at n4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3, p5_4, p5_5, p5_6⟩ := h5.mpr m5
              exfalso
              rcases n4 with n4 | n4 | n4 | n4 | n4 | n4
              · linarith only [n4, p0_0]
              · linarith only [n4, p0_5]
              · linarith only [n4, p0_2, p5_6]
              · linarith only [n4, p0_2, p5_3, p5_4]
              · linarith only [n4, p0_4]
              · linarith only [n4, p0_7]
            · have n5 := (not_congr h5).mpr m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = {0} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw24
  · have n0 := (not_congr h0).mpr m0
    simp only [not_and_or, not_lt] at n0
    by_cases m1 : (1 : Fin 6) ∈ σ
    · obtain ⟨p1_0, p1_1, p1_2, p1_3, p1_4, p1_5⟩ := h1.mpr m1
      by_cases m2 : (2 : Fin 6) ∈ σ
      · obtain ⟨p2_0, p2_1, p2_2, p2_3, p2_4, p2_5⟩ := h2.mpr m2
        by_cases m3 : (3 : Fin 6) ∈ σ
        · obtain ⟨p3_0, p3_1, p3_2, p3_3, p3_4, p3_5, p3_6, p3_7, p3_8, p3_9, p3_10, p3_11⟩ := h3.mpr m3
          exfalso
          linarith only [p1_5, p2_4, p3_1]
        · have n3 := (not_congr h3).mpr m3
          simp only [not_and_or, not_lt] at n3
          by_cases m4 : (4 : Fin 6) ∈ σ
          · obtain ⟨p4_0, p4_1, p4_2, p4_3, p4_4, p4_5⟩ := h4.mpr m4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3, p5_4, p5_5, p5_6⟩ := h5.mpr m5
              exfalso
              linarith only [p1_5, p2_4, p4_3, p5_2]
            · have n5 := (not_congr h5).mpr m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = {1, 2, 4} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw6
          · have n4 := (not_congr h4).mpr m4
            simp only [not_and_or, not_lt] at n4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3, p5_4, p5_5, p5_6⟩ := h5.mpr m5
              have e : σ = {1, 2, 5} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw7
            · have n5 := (not_congr h5).mpr m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = {1, 2} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw16
      · have n2 := (not_congr h2).mpr m2
        simp only [not_and_or, not_lt] at n2
        by_cases m3 : (3 : Fin 6) ∈ σ
        · obtain ⟨p3_0, p3_1, p3_2, p3_3, p3_4, p3_5, p3_6, p3_7, p3_8, p3_9, p3_10, p3_11⟩ := h3.mpr m3
          by_cases m4 : (4 : Fin 6) ∈ σ
          · obtain ⟨p4_0, p4_1, p4_2, p4_3, p4_4, p4_5⟩ := h4.mpr m4
            exfalso
            linarith only [p1_5, p3_2, p4_3]
          · have n4 := (not_congr h4).mpr m4
            simp only [not_and_or, not_lt] at n4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3, p5_4, p5_5, p5_6⟩ := h5.mpr m5
              have e : σ = {1, 3, 5} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw8
            · have n5 := (not_congr h5).mpr m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = {1, 3} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw17
        · have n3 := (not_congr h3).mpr m3
          simp only [not_and_or, not_lt] at n3
          by_cases m4 : (4 : Fin 6) ∈ σ
          · obtain ⟨p4_0, p4_1, p4_2, p4_3, p4_4, p4_5⟩ := h4.mpr m4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3, p5_4, p5_5, p5_6⟩ := h5.mpr m5
              have e : σ = {1, 4, 5} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw9
            · have n5 := (not_congr h5).mpr m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = {1, 4} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw18
          · have n4 := (not_congr h4).mpr m4
            simp only [not_and_or, not_lt] at n4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3, p5_4, p5_5, p5_6⟩ := h5.mpr m5
              have e : σ = {1, 5} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw19
            · have n5 := (not_congr h5).mpr m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = {1} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw25
    · have n1 := (not_congr h1).mpr m1
      simp only [not_and_or, not_lt] at n1
      by_cases m2 : (2 : Fin 6) ∈ σ
      · obtain ⟨p2_0, p2_1, p2_2, p2_3, p2_4, p2_5⟩ := h2.mpr m2
        by_cases m3 : (3 : Fin 6) ∈ σ
        · obtain ⟨p3_0, p3_1, p3_2, p3_3, p3_4, p3_5, p3_6, p3_7, p3_8, p3_9, p3_10, p3_11⟩ := h3.mpr m3
          by_cases m4 : (4 : Fin 6) ∈ σ
          · obtain ⟨p4_0, p4_1, p4_2, p4_3, p4_4, p4_5⟩ := h4.mpr m4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3, p5_4, p5_5, p5_6⟩ := h5.mpr m5
              exfalso
              linarith only [p2_4, p3_1, p3_10, p5_3]
            · have n5 := (not_congr h5).mpr m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = {2, 3, 4} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw10
          · have n4 := (not_congr h4).mpr m4
            simp only [not_and_or, not_lt] at n4
            exfalso
            rcases n4 with n4 | n4 | n4 | n4 | n4 | n4
            · linarith only [n4, p2_0]
            · linarith only [n4, p2_1]
            · linarith only [n4, p3_10]
            · linarith only [n4, p2_4, p3_4]
            · linarith only [n4, p3_5]
            · linarith only [n4, p2_5]
        · have n3 := (not_congr h3).mpr m3
          simp only [not_and_or, not_lt] at n3
          by_cases m4 : (4 : Fin 6) ∈ σ
          · obtain ⟨p4_0, p4_1, p4_2, p4_3, p4_4, p4_5⟩ := h4.mpr m4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3, p5_4, p5_5, p5_6⟩ := h5.mpr m5
              have e : σ = {2, 4, 5} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw11
            · have n5 := (not_congr h5).mpr m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = {2, 4} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw20
          · have n4 := (not_congr h4).mpr m4
            simp only [not_and_or, not_lt] at n4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3, p5_4, p5_5, p5_6⟩ := h5.mpr m5
              have e : σ = {2, 5} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw21
            · have n5 := (not_congr h5).mpr m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = {2} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw26
      · have n2 := (not_congr h2).mpr m2
        simp only [not_and_or, not_lt] at n2
        by_cases m3 : (3 : Fin 6) ∈ σ
        · obtain ⟨p3_0, p3_1, p3_2, p3_3, p3_4, p3_5, p3_6, p3_7, p3_8, p3_9, p3_10, p3_11⟩ := h3.mpr m3
          by_cases m4 : (4 : Fin 6) ∈ σ
          · obtain ⟨p4_0, p4_1, p4_2, p4_3, p4_4, p4_5⟩ := h4.mpr m4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3, p5_4, p5_5, p5_6⟩ := h5.mpr m5
              exfalso
              linarith only [p3_1, p3_2, p4_3, p5_3]
            · have n5 := (not_congr h5).mpr m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = {3, 4} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw22
          · have n4 := (not_congr h4).mpr m4
            simp only [not_and_or, not_lt] at n4
            exfalso
            rcases n1 with n1 | n1 | n1 | n1 | n1 | n1
            · linarith only [n1, p3_0]
            · linarith only [n1, p3_9]
            · linarith only [n1, p3_10]
            · linarith only [n1, p3_3]
            · linarith only [n1, p3_5]
            · rcases n0 with n0 | n0 | n0 | n0 | n0 | n0 | n0 | n0
              · linarith only [n0, p3_0]
              · linarith only [n0, p3_3]
              · linarith only [n0, n1, p3_1, p3_2]
              · rcases n4 with n4 | n4 | n4 | n4 | n4 | n4
                · linarith only [n4, p3_0]
                · linarith only [n4, p3_9]
                · linarith only [n4, p3_10]
                · linarith only [n0, n4, p3_7, p3_8]
                · linarith only [n4, p3_5]
                · linarith only [n4, p3_11]
              · linarith only [n0, p3_5]
              · linarith only [n0, p3_9]
              · linarith only [n0, p3_10]
              · linarith only [n0, p3_11]
        · have n3 := (not_congr h3).mpr m3
          simp only [not_and_or, not_lt] at n3
          by_cases m4 : (4 : Fin 6) ∈ σ
          · obtain ⟨p4_0, p4_1, p4_2, p4_3, p4_4, p4_5⟩ := h4.mpr m4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3, p5_4, p5_5, p5_6⟩ := h5.mpr m5
              have e : σ = {4, 5} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw23
            · have n5 := (not_congr h5).mpr m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = {4} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw27
          · have n4 := (not_congr h4).mpr m4
            simp only [not_and_or, not_lt] at n4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3, p5_4, p5_5, p5_6⟩ := h5.mpr m5
              have e : σ = {5} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw28
            · have n5 := (not_congr h5).mpr m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = ∅ := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw29
end OMA_H_nc
theorem OMA.solution : type_of% @OMA.S_neural_code_six_neurons_triples_8.main := by
  refine ⟨3, OMA_H_nc.U, ⟨?_, ?_⟩, ?_⟩
  · intro i
    fin_cases i
    exacts [OMA_H_nc.open0, OMA_H_nc.open1, OMA_H_nc.open2, OMA_H_nc.open3, OMA_H_nc.open4, OMA_H_nc.open5]
  · intro σ
    constructor
    · intro hσ
      have hσ' : σ ∈ ({{0, 1, 2}, {0, 1, 3}, {0, 1, 4}, {0, 2, 4}, {0, 3, 4}, {0, 4, 5}, {1, 2, 4}, {1, 2, 5}, {1, 3, 5}, {1, 4, 5}, {2, 3, 4}, {2, 4, 5}, {0, 1}, {0, 2}, {0, 3}, {0, 4}, {1, 2}, {1, 3}, {1, 4}, {1, 5}, {2, 4}, {2, 5}, {3, 4}, {4, 5}, {0}, {1}, {2}, {4}, {5}, ∅} : Finset (Finset (Fin 6))) := by
        simpa [OMA.S_neural_code_six_neurons_triples_8.code] using hσ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hσ'
      rcases hσ' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [OMA_H_nc.wit0, OMA_H_nc.wit1, OMA_H_nc.wit2, OMA_H_nc.wit3, OMA_H_nc.wit4, OMA_H_nc.wit5, OMA_H_nc.wit6, OMA_H_nc.wit7, OMA_H_nc.wit8, OMA_H_nc.wit9, OMA_H_nc.wit10, OMA_H_nc.wit11, OMA_H_nc.wit12, OMA_H_nc.wit13, OMA_H_nc.wit14, OMA_H_nc.wit15, OMA_H_nc.wit16, OMA_H_nc.wit17, OMA_H_nc.wit18, OMA_H_nc.wit19, OMA_H_nc.wit20, OMA_H_nc.wit21, OMA_H_nc.wit22, OMA_H_nc.wit23, OMA_H_nc.wit24, OMA_H_nc.wit25, OMA_H_nc.wit26, OMA_H_nc.wit27, OMA_H_nc.wit28, OMA_H_nc.wit29]
    · rintro ⟨x, hx⟩
      exact OMA_H_nc.key x σ (hx 0) (hx 1) (hx 2) (hx 3) (hx 4) (hx 5)
  · intro i
    fin_cases i
    exacts [OMA_H_nc.convex0, OMA_H_nc.convex1, OMA_H_nc.convex2, OMA_H_nc.convex3, OMA_H_nc.convex4, OMA_H_nc.convex5]
