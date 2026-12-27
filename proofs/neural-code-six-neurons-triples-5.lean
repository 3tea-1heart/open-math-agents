import OMAStatements.S_neural_code_six_neurons_triples_5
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
/-- The set of neuron 1: the open convex hull of (-20, -2, 0), (-20, 4, 0), (30, -2, 0), (30, 4, 0), (-20, -10, 2), (-20, -4, 2), (30, -10, 2), (30, -4, 2). -/
abbrev S0 : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | (0) * x 0 + (0) * x 1 + (-1) * x 2 < (0)} ∩ ({x | (-1) * x 0 + (0) * x 1 + (0) * x 2 < (20)} ∩ ({x | (0) * x 0 + (-1) * x 1 + (-4) * x 2 < (2)} ∩ ({x | (0) * x 0 + (1) * x 1 + (4) * x 2 < (4)} ∩ ({x | (1) * x 0 + (0) * x 1 + (0) * x 2 < (30)} ∩ ({x | (0) * x 0 + (0) * x 1 + (1) * x 2 < (2)})))))
theorem open0 : IsOpen S0 :=
  IsOpen.inter (hs (0) (0) (-1) (0)).1 (IsOpen.inter (hs (-1) (0) (0) (20)).1 (IsOpen.inter (hs (0) (-1) (-4) (2)).1 (IsOpen.inter (hs (0) (1) (4) (4)).1 (IsOpen.inter (hs (1) (0) (0) (30)).1 ((hs (0) (0) (1) (2)).1)))))
theorem convex0 : Convex ℝ S0 :=
  Convex.inter (hs (0) (0) (-1) (0)).2 (Convex.inter (hs (-1) (0) (0) (20)).2 (Convex.inter (hs (0) (-1) (-4) (2)).2 (Convex.inter (hs (0) (1) (4) (4)).2 (Convex.inter (hs (1) (0) (0) (30)).2 ((hs (0) (0) (1) (2)).2)))))
/-- The set of neuron 2: the open convex hull of (2, -9/2, 0), (2, 30, 0), (4, -9/2, 0), (4, 30, 0), (-6, -9/2, 2), (-6, 30, 2), (-4, -9/2, 2), (-4, 30, 2). -/
abbrev S1 : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | (0) * x 0 + (0) * x 1 + (-1) * x 2 < (0)} ∩ ({x | (-1) * x 0 + (0) * x 1 + (-4) * x 2 < (-2)} ∩ ({x | (0) * x 0 + (-2) * x 1 + (0) * x 2 < (9)} ∩ ({x | (0) * x 0 + (1) * x 1 + (0) * x 2 < (30)} ∩ ({x | (1) * x 0 + (0) * x 1 + (4) * x 2 < (4)} ∩ ({x | (0) * x 0 + (0) * x 1 + (1) * x 2 < (2)})))))
theorem open1 : IsOpen S1 :=
  IsOpen.inter (hs (0) (0) (-1) (0)).1 (IsOpen.inter (hs (-1) (0) (-4) (-2)).1 (IsOpen.inter (hs (0) (-2) (0) (9)).1 (IsOpen.inter (hs (0) (1) (0) (30)).1 (IsOpen.inter (hs (1) (0) (4) (4)).1 ((hs (0) (0) (1) (2)).1)))))
theorem convex1 : Convex ℝ S1 :=
  Convex.inter (hs (0) (0) (-1) (0)).2 (Convex.inter (hs (-1) (0) (-4) (-2)).2 (Convex.inter (hs (0) (-2) (0) (9)).2 (Convex.inter (hs (0) (1) (0) (30)).2 (Convex.inter (hs (1) (0) (4) (4)).2 ((hs (0) (0) (1) (2)).2)))))
/-- The set of neuron 3: the open convex hull of (-18, 22, 0), (22, -18, 0), (-33/2, 47/2, 0), (47/2, -33/2, 0), (-12, 28, 2), (28, -12, 2), (-21/2, 59/2, 2), (59/2, -21/2, 2). -/
abbrev S2 : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | (0) * x 0 + (0) * x 1 + (-1) * x 2 < (0)} ∩ ({x | (-1) * x 0 + (-1) * x 1 + (6) * x 2 < (-4)} ∩ ({x | (-1) * x 0 + (1) * x 1 + (0) * x 2 < (40)} ∩ ({x | (1) * x 0 + (-1) * x 1 + (0) * x 2 < (40)} ∩ ({x | (1) * x 0 + (1) * x 1 + (-6) * x 2 < (7)} ∩ ({x | (0) * x 0 + (0) * x 1 + (1) * x 2 < (2)})))))
theorem open2 : IsOpen S2 :=
  IsOpen.inter (hs (0) (0) (-1) (0)).1 (IsOpen.inter (hs (-1) (-1) (6) (-4)).1 (IsOpen.inter (hs (-1) (1) (0) (40)).1 (IsOpen.inter (hs (1) (-1) (0) (40)).1 (IsOpen.inter (hs (1) (1) (-6) (7)).1 ((hs (0) (0) (1) (2)).1)))))
theorem convex2 : Convex ℝ S2 :=
  Convex.inter (hs (0) (0) (-1) (0)).2 (Convex.inter (hs (-1) (-1) (6) (-4)).2 (Convex.inter (hs (-1) (1) (0) (40)).2 (Convex.inter (hs (1) (-1) (0) (40)).2 (Convex.inter (hs (1) (1) (-6) (7)).2 ((hs (0) (0) (1) (2)).2)))))
/-- The set of neuron 4: the open convex hull of (-45, -45, 9/10), (-45, -45, 11/10), (-45, 45, 9/10), (-45, 45, 11/10), (45, -45, 9/10), (45, -45, 11/10), (45, 45, 9/10), (45, 45, 11/10). -/
abbrev S3 : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | (-1) * x 0 + (0) * x 1 + (0) * x 2 < (45)} ∩ ({x | (0) * x 0 + (-1) * x 1 + (0) * x 2 < (45)} ∩ ({x | (0) * x 0 + (0) * x 1 + (-10) * x 2 < (-9)} ∩ ({x | (0) * x 0 + (0) * x 1 + (10) * x 2 < (11)} ∩ ({x | (0) * x 0 + (1) * x 1 + (0) * x 2 < (45)} ∩ ({x | (1) * x 0 + (0) * x 1 + (0) * x 2 < (45)})))))
theorem open3 : IsOpen S3 :=
  IsOpen.inter (hs (-1) (0) (0) (45)).1 (IsOpen.inter (hs (0) (-1) (0) (45)).1 (IsOpen.inter (hs (0) (0) (-10) (-9)).1 (IsOpen.inter (hs (0) (0) (10) (11)).1 (IsOpen.inter (hs (0) (1) (0) (45)).1 ((hs (1) (0) (0) (45)).1)))))
theorem convex3 : Convex ℝ S3 :=
  Convex.inter (hs (-1) (0) (0) (45)).2 (Convex.inter (hs (0) (-1) (0) (45)).2 (Convex.inter (hs (0) (0) (-10) (-9)).2 (Convex.inter (hs (0) (0) (10) (11)).2 (Convex.inter (hs (0) (1) (0) (45)).2 ((hs (1) (0) (0) (45)).2)))))
/-- The set of neuron 5: the open convex hull of (1, -447/100, 1/2), (10, -597/100, 1), (35/2, -747/100, 1), (13, -15/2, 21/20). -/
abbrev S4 : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | (20) * x 0 + (100) * x 1 + (-60) * x 2 < (-457)} ∩ ({x | (-460) * x 0 + (-700) * x 1 + (6180) * x 2 < (5759)} ∩ ({x | (-180) * x 0 + (-4100) * x 1 + (-18660) * x 2 < (8817)} ∩ ({x | (20) * x 0 + (100) * x 1 + (1860) * x 2 < (1463)})))
theorem open4 : IsOpen S4 :=
  IsOpen.inter (hs (20) (100) (-60) (-457)).1 (IsOpen.inter (hs (-460) (-700) (6180) (5759)).1 (IsOpen.inter (hs (-180) (-4100) (-18660) (8817)).1 ((hs (20) (100) (1860) (1463)).1)))
theorem convex4 : Convex ℝ S4 :=
  Convex.inter (hs (20) (100) (-60) (-457)).2 (Convex.inter (hs (-460) (-700) (6180) (5759)).2 (Convex.inter (hs (-180) (-4100) (-18660) (8817)).2 ((hs (20) (100) (1860) (1463)).2)))
/-- The set of neuron 6: the open convex hull of (13/2, 3/2, 12/25), (13/2, 3/2, 53/100), (67/10, 3/2, 12/25), (67/10, 3/2, 53/100), (4/5, -9/2, 12/25), (4/5, -9/2, 53/100), (6/5, -9/2, 12/25), (6/5, -9/2, 53/100). -/
abbrev S5 : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | (0) * x 0 + (2) * x 1 + (0) * x 2 < (3)} ∩ ({x | (-40) * x 0 + (38) * x 1 + (0) * x 2 < (-203)} ∩ ({x | (0) * x 0 + (0) * x 1 + (-25) * x 2 < (-12)} ∩ ({x | (0) * x 0 + (0) * x 1 + (100) * x 2 < (53)} ∩ ({x | (120) * x 0 + (-110) * x 1 + (0) * x 2 < (639)} ∩ ({x | (0) * x 0 + (-2) * x 1 + (0) * x 2 < (9)})))))
theorem open5 : IsOpen S5 :=
  IsOpen.inter (hs (0) (2) (0) (3)).1 (IsOpen.inter (hs (-40) (38) (0) (-203)).1 (IsOpen.inter (hs (0) (0) (-25) (-12)).1 (IsOpen.inter (hs (0) (0) (100) (53)).1 (IsOpen.inter (hs (120) (-110) (0) (639)).1 ((hs (0) (-2) (0) (9)).1)))))
theorem convex5 : Convex ℝ S5 :=
  Convex.inter (hs (0) (2) (0) (3)).2 (Convex.inter (hs (-40) (38) (0) (-203)).2 (Convex.inter (hs (0) (0) (-25) (-12)).2 (Convex.inter (hs (0) (0) (100) (53)).2 (Convex.inter (hs (120) (-110) (0) (639)).2 ((hs (0) (-2) (0) (9)).2)))))
/-- The six sets. -/
abbrev U : Fin 6 → Set (EuclideanSpace ℝ (Fin 3)) := ![S0, S1, S2, S3, S4, S5]
theorem cw0 : ({0, 1, 2} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_5.code := by
  simp [OMA.S_neural_code_six_neurons_triples_5.code]
theorem wit0 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({0, 1, 2} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (8 / 5) ∧ x 1 = (67 / 20) ∧ x 2 = (3 / 20) :=
    ⟨!₂[(8 / 5), (67 / 20), (3 / 20)], rfl, rfl, rfl⟩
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
theorem cw1 : ({0, 1, 3} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_5.code := by
  simp [OMA.S_neural_code_six_neurons_triples_5.code]
theorem wit1 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({0, 1, 3} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (0) ∧ x 1 = (0) ∧ x 2 = (19 / 20) :=
    ⟨!₂[(0), (0), (19 / 20)], rfl, rfl, rfl⟩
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
theorem cw2 : ({0, 1, 5} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_5.code := by
  simp [OMA.S_neural_code_six_neurons_triples_5.code]
theorem wit2 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({0, 1, 5} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (32 / 25) ∧ x 1 = (-799 / 200) ∧ x 2 = (101 / 200) :=
    ⟨!₂[(32 / 25), (-799 / 200), (101 / 200)], rfl, rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∈ S0 := by norm_num [S0, e0, e1, e2]
  have m1 : x ∈ S1 := by norm_num [S1, e0, e1, e2]
  have m2 : x ∉ S2 := by norm_num [S2, e0, e1, e2]
  have m3 : x ∉ S3 := by norm_num [S3, e0, e1, e2]
  have m4 : x ∉ S4 := by norm_num [S4, e0, e1, e2]
  have m5 : x ∈ S5 := by norm_num [S5, e0, e1, e2]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_true (m0 : _ ∈ S0) (by decide)
  · exact iff_of_true (m1 : _ ∈ S1) (by decide)
  · exact iff_of_false (m2 : _ ∉ S2) (by decide)
  · exact iff_of_false (m3 : _ ∉ S3) (by decide)
  · exact iff_of_false (m4 : _ ∉ S4) (by decide)
  · exact iff_of_true (m5 : _ ∈ S5) (by decide)
theorem cw3 : ({0, 2, 3} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_5.code := by
  simp [OMA.S_neural_code_six_neurons_triples_5.code]
theorem wit3 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({0, 2, 3} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (249 / 25) ∧ x 1 = (0) ∧ x 2 = (49 / 50) :=
    ⟨!₂[(249 / 25), (0), (49 / 50)], rfl, rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∈ S0 := by norm_num [S0, e0, e1, e2]
  have m1 : x ∉ S1 := by norm_num [S1, e0, e1, e2]
  have m2 : x ∈ S2 := by norm_num [S2, e0, e1, e2]
  have m3 : x ∈ S3 := by norm_num [S3, e0, e1, e2]
  have m4 : x ∉ S4 := by norm_num [S4, e0, e1, e2]
  have m5 : x ∉ S5 := by norm_num [S5, e0, e1, e2]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_true (m0 : _ ∈ S0) (by decide)
  · exact iff_of_false (m1 : _ ∉ S1) (by decide)
  · exact iff_of_true (m2 : _ ∈ S2) (by decide)
  · exact iff_of_true (m3 : _ ∈ S3) (by decide)
  · exact iff_of_false (m4 : _ ∉ S4) (by decide)
  · exact iff_of_false (m5 : _ ∉ S5) (by decide)
theorem cw4 : ({0, 2, 5} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_5.code := by
  simp [OMA.S_neural_code_six_neurons_triples_5.code]
theorem wit4 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({0, 2, 5} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (769 / 125) ∧ x 1 = (903 / 1000) ∧ x 2 = (101 / 200) :=
    ⟨!₂[(769 / 125), (903 / 1000), (101 / 200)], rfl, rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∈ S0 := by norm_num [S0, e0, e1, e2]
  have m1 : x ∉ S1 := by norm_num [S1, e0, e1, e2]
  have m2 : x ∈ S2 := by norm_num [S2, e0, e1, e2]
  have m3 : x ∉ S3 := by norm_num [S3, e0, e1, e2]
  have m4 : x ∉ S4 := by norm_num [S4, e0, e1, e2]
  have m5 : x ∈ S5 := by norm_num [S5, e0, e1, e2]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_true (m0 : _ ∈ S0) (by decide)
  · exact iff_of_false (m1 : _ ∉ S1) (by decide)
  · exact iff_of_true (m2 : _ ∈ S2) (by decide)
  · exact iff_of_false (m3 : _ ∉ S3) (by decide)
  · exact iff_of_false (m4 : _ ∉ S4) (by decide)
  · exact iff_of_true (m5 : _ ∈ S5) (by decide)
theorem cw5 : ({0, 3, 4} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_5.code := by
  simp [OMA.S_neural_code_six_neurons_triples_5.code]
theorem wit5 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({0, 3, 4} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (395053 / 40600) ∧ x 1 = (-60141 / 10150) ∧ x 2 = (197 / 200) :=
    ⟨!₂[(395053 / 40600), (-60141 / 10150), (197 / 200)], rfl, rfl, rfl⟩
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
theorem cw6 : ({1, 2, 3} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_5.code := by
  simp [OMA.S_neural_code_six_neurons_triples_5.code]
theorem wit6 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({1, 2, 3} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (0) ∧ x 1 = (249 / 25) ∧ x 2 = (49 / 50) :=
    ⟨!₂[(0), (249 / 25), (49 / 50)], rfl, rfl, rfl⟩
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
theorem cw7 : ({1, 4, 5} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_5.code := by
  simp [OMA.S_neural_code_six_neurons_triples_5.code]
theorem wit7 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({1, 4, 5} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (261 / 250) ∧ x 1 = (-2239 / 500) ∧ x 2 = (251 / 500) :=
    ⟨!₂[(261 / 250), (-2239 / 500), (251 / 500)], rfl, rfl, rfl⟩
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
theorem cw8 : ({2, 3, 4} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_5.code := by
  simp [OMA.S_neural_code_six_neurons_triples_5.code]
theorem wit8 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({2, 3, 4} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (8318339 / 476000) ∧ x 1 = (-3553659 / 476000) ∧ x 2 = (1399 / 1400) :=
    ⟨!₂[(8318339 / 476000), (-3553659 / 476000), (1399 / 1400)], rfl, rfl, rfl⟩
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
theorem cw9 : ({0, 1} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_5.code := by
  simp [OMA.S_neural_code_six_neurons_triples_5.code]
theorem wit9 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({0, 1} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (1 / 2) ∧ x 1 = (0) ∧ x 2 = (1 / 2) :=
    ⟨!₂[(1 / 2), (0), (1 / 2)], rfl, rfl, rfl⟩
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
theorem cw10 : ({0, 2} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_5.code := by
  simp [OMA.S_neural_code_six_neurons_triples_5.code]
theorem wit10 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({0, 2} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (51 / 10) ∧ x 1 = (0) ∧ x 2 = (3 / 20) :=
    ⟨!₂[(51 / 10), (0), (3 / 20)], rfl, rfl, rfl⟩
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
theorem cw11 : ({0, 3} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_5.code := by
  simp [OMA.S_neural_code_six_neurons_triples_5.code]
theorem wit11 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({0, 3} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (17 / 100) ∧ x 1 = (11 / 100) ∧ x 2 = (24 / 25) :=
    ⟨!₂[(17 / 100), (11 / 100), (24 / 25)], rfl, rfl, rfl⟩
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
theorem cw12 : ({0, 5} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_5.code := by
  simp [OMA.S_neural_code_six_neurons_triples_5.code]
theorem wit12 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({0, 5} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (51 / 10) ∧ x 1 = (0) ∧ x 2 = (1 / 2) :=
    ⟨!₂[(51 / 10), (0), (1 / 2)], rfl, rfl, rfl⟩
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
theorem cw13 : ({1, 2} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_5.code := by
  simp [OMA.S_neural_code_six_neurons_triples_5.code]
theorem wit13 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({1, 2} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (0) ∧ x 1 = (353 / 50) ∧ x 2 = (253 / 500) :=
    ⟨!₂[(0), (353 / 50), (253 / 500)], rfl, rfl, rfl⟩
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
theorem cw14 : ({1, 3} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_5.code := by
  simp [OMA.S_neural_code_six_neurons_triples_5.code]
theorem wit14 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({1, 3} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (0) ∧ x 1 = (1 / 5) ∧ x 2 = (19 / 20) :=
    ⟨!₂[(0), (1 / 5), (19 / 20)], rfl, rfl, rfl⟩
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
theorem cw15 : ({1, 5} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_5.code := by
  simp [OMA.S_neural_code_six_neurons_triples_5.code]
theorem wit15 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({1, 5} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (401 / 500) ∧ x 1 = (-2249 / 500) ∧ x 2 = (241 / 500) :=
    ⟨!₂[(401 / 500), (-2249 / 500), (241 / 500)], rfl, rfl, rfl⟩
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
theorem cw16 : ({2, 3} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_5.code := by
  simp [OMA.S_neural_code_six_neurons_triples_5.code]
theorem wit16 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({2, 3} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (-9 / 5) ∧ x 1 = (231 / 20) ∧ x 2 = (19 / 20) :=
    ⟨!₂[(-9 / 5), (231 / 20), (19 / 20)], rfl, rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∉ S0 := by norm_num [S0, e0, e1, e2]
  have m1 : x ∉ S1 := by norm_num [S1, e0, e1, e2]
  have m2 : x ∈ S2 := by norm_num [S2, e0, e1, e2]
  have m3 : x ∈ S3 := by norm_num [S3, e0, e1, e2]
  have m4 : x ∉ S4 := by norm_num [S4, e0, e1, e2]
  have m5 : x ∉ S5 := by norm_num [S5, e0, e1, e2]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_false (m0 : _ ∉ S0) (by decide)
  · exact iff_of_false (m1 : _ ∉ S1) (by decide)
  · exact iff_of_true (m2 : _ ∈ S2) (by decide)
  · exact iff_of_true (m3 : _ ∈ S3) (by decide)
  · exact iff_of_false (m4 : _ ∉ S4) (by decide)
  · exact iff_of_false (m5 : _ ∉ S5) (by decide)
theorem cw17 : ({3, 4} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_5.code := by
  simp [OMA.S_neural_code_six_neurons_triples_5.code]
theorem wit17 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({3, 4} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (9481 / 1000) ∧ x 1 = (-1471 / 250) ∧ x 2 = (971 / 1000) :=
    ⟨!₂[(9481 / 1000), (-1471 / 250), (971 / 1000)], rfl, rfl, rfl⟩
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
theorem cw18 : ({0} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_5.code := by
  simp [OMA.S_neural_code_six_neurons_triples_5.code]
theorem wit18 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({0} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (0) ∧ x 1 = (0) ∧ x 2 = (1 / 2) :=
    ⟨!₂[(0), (0), (1 / 2)], rfl, rfl, rfl⟩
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
theorem cw19 : ({1} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_5.code := by
  simp [OMA.S_neural_code_six_neurons_triples_5.code]
theorem wit19 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({1} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (0) ∧ x 1 = (-503 / 125) ∧ x 2 = (253 / 500) :=
    ⟨!₂[(0), (-503 / 125), (253 / 500)], rfl, rfl, rfl⟩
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
theorem cw20 : ({2} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_5.code := by
  simp [OMA.S_neural_code_six_neurons_triples_5.code]
theorem wit20 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({2} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (0) ∧ x 1 = (69 / 10) ∧ x 2 = (2 / 5) :=
    ⟨!₂[(0), (69 / 10), (2 / 5)], rfl, rfl, rfl⟩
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
theorem cw21 : ({3} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_5.code := by
  simp [OMA.S_neural_code_six_neurons_triples_5.code]
theorem wit21 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({3} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (1) ∧ x 1 = (0) ∧ x 2 = (1) :=
    ⟨!₂[(1), (0), (1)], rfl, rfl, rfl⟩
  refine ⟨x, ?_⟩
  have m0 : x ∉ S0 := by norm_num [S0, e0, e1, e2]
  have m1 : x ∉ S1 := by norm_num [S1, e0, e1, e2]
  have m2 : x ∉ S2 := by norm_num [S2, e0, e1, e2]
  have m3 : x ∈ S3 := by norm_num [S3, e0, e1, e2]
  have m4 : x ∉ S4 := by norm_num [S4, e0, e1, e2]
  have m5 : x ∉ S5 := by norm_num [S5, e0, e1, e2]
  intro i
  rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_false (m0 : _ ∉ S0) (by decide)
  · exact iff_of_false (m1 : _ ∉ S1) (by decide)
  · exact iff_of_false (m2 : _ ∉ S2) (by decide)
  · exact iff_of_true (m3 : _ ∈ S3) (by decide)
  · exact iff_of_false (m4 : _ ∉ S4) (by decide)
  · exact iff_of_false (m5 : _ ∉ S5) (by decide)
theorem cw22 : ({4} : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_5.code := by
  simp [OMA.S_neural_code_six_neurons_triples_5.code]
theorem wit22 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ ({4} : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (55891 / 48025) ∧ x 1 = (-9 / 2) ∧ x 2 = (97013 / 192100) :=
    ⟨!₂[(55891 / 48025), (-9 / 2), (97013 / 192100)], rfl, rfl, rfl⟩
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
theorem cw23 : (∅ : Finset (Fin 6)) ∈ OMA.S_neural_code_six_neurons_triples_5.code := by
  simp [OMA.S_neural_code_six_neurons_triples_5.code]
theorem wit23 : ∃ x : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ U i ↔ i ∈ (∅ : Finset (Fin 6)) := by
  obtain ⟨x, e0, e1, e2⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), x 0 = (0) ∧ x 1 = (0) ∧ x 2 = (0) :=
    ⟨!₂[(0), (0), (0)], rfl, rfl, rfl⟩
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
    (h0 : ((0) * x 0 + (0) * x 1 + (-1) * x 2 < (0) ∧ (-1) * x 0 + (0) * x 1 + (0) * x 2 < (20) ∧ (0) * x 0 + (-1) * x 1 + (-4) * x 2 < (2) ∧ (0) * x 0 + (1) * x 1 + (4) * x 2 < (4) ∧ (1) * x 0 + (0) * x 1 + (0) * x 2 < (30) ∧ (0) * x 0 + (0) * x 1 + (1) * x 2 < (2)) ↔ (0 : Fin 6) ∈ σ)
    (h1 : ((0) * x 0 + (0) * x 1 + (-1) * x 2 < (0) ∧ (-1) * x 0 + (0) * x 1 + (-4) * x 2 < (-2) ∧ (0) * x 0 + (-2) * x 1 + (0) * x 2 < (9) ∧ (0) * x 0 + (1) * x 1 + (0) * x 2 < (30) ∧ (1) * x 0 + (0) * x 1 + (4) * x 2 < (4) ∧ (0) * x 0 + (0) * x 1 + (1) * x 2 < (2)) ↔ (1 : Fin 6) ∈ σ)
    (h2 : ((0) * x 0 + (0) * x 1 + (-1) * x 2 < (0) ∧ (-1) * x 0 + (-1) * x 1 + (6) * x 2 < (-4) ∧ (-1) * x 0 + (1) * x 1 + (0) * x 2 < (40) ∧ (1) * x 0 + (-1) * x 1 + (0) * x 2 < (40) ∧ (1) * x 0 + (1) * x 1 + (-6) * x 2 < (7) ∧ (0) * x 0 + (0) * x 1 + (1) * x 2 < (2)) ↔ (2 : Fin 6) ∈ σ)
    (h3 : ((-1) * x 0 + (0) * x 1 + (0) * x 2 < (45) ∧ (0) * x 0 + (-1) * x 1 + (0) * x 2 < (45) ∧ (0) * x 0 + (0) * x 1 + (-10) * x 2 < (-9) ∧ (0) * x 0 + (0) * x 1 + (10) * x 2 < (11) ∧ (0) * x 0 + (1) * x 1 + (0) * x 2 < (45) ∧ (1) * x 0 + (0) * x 1 + (0) * x 2 < (45)) ↔ (3 : Fin 6) ∈ σ)
    (h4 : ((20) * x 0 + (100) * x 1 + (-60) * x 2 < (-457) ∧ (-460) * x 0 + (-700) * x 1 + (6180) * x 2 < (5759) ∧ (-180) * x 0 + (-4100) * x 1 + (-18660) * x 2 < (8817) ∧ (20) * x 0 + (100) * x 1 + (1860) * x 2 < (1463)) ↔ (4 : Fin 6) ∈ σ)
    (h5 : ((0) * x 0 + (2) * x 1 + (0) * x 2 < (3) ∧ (-40) * x 0 + (38) * x 1 + (0) * x 2 < (-203) ∧ (0) * x 0 + (0) * x 1 + (-25) * x 2 < (-12) ∧ (0) * x 0 + (0) * x 1 + (100) * x 2 < (53) ∧ (120) * x 0 + (-110) * x 1 + (0) * x 2 < (639) ∧ (0) * x 0 + (-2) * x 1 + (0) * x 2 < (9)) ↔ (5 : Fin 6) ∈ σ)
    : σ ∈ OMA.S_neural_code_six_neurons_triples_5.code := by
  by_cases m0 : (0 : Fin 6) ∈ σ
  · obtain ⟨p0_0, p0_1, p0_2, p0_3, p0_4, p0_5⟩ := h0.mpr m0
    by_cases m1 : (1 : Fin 6) ∈ σ
    · obtain ⟨p1_0, p1_1, p1_2, p1_3, p1_4, p1_5⟩ := h1.mpr m1
      by_cases m2 : (2 : Fin 6) ∈ σ
      · obtain ⟨p2_0, p2_1, p2_2, p2_3, p2_4, p2_5⟩ := h2.mpr m2
        by_cases m3 : (3 : Fin 6) ∈ σ
        · obtain ⟨p3_0, p3_1, p3_2, p3_3, p3_4, p3_5⟩ := h3.mpr m3
          exfalso
          linarith only [p0_3, p1_4, p2_1, p3_2]
        · have n3 := (not_congr h3).mpr m3
          simp only [not_and_or, not_lt] at n3
          by_cases m4 : (4 : Fin 6) ∈ σ
          · obtain ⟨p4_0, p4_1, p4_2, p4_3⟩ := h4.mpr m4
            exfalso
            linarith only [p0_0, p1_2, p2_1, p4_0]
          · have n4 := (not_congr h4).mpr m4
            simp only [not_and_or, not_lt] at n4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3, p5_4, p5_5⟩ := h5.mpr m5
              exfalso
              linarith only [p1_4, p2_1, p5_0, p5_2]
            · have n5 := (not_congr h5).mpr m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = {0, 1, 2} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw0
      · have n2 := (not_congr h2).mpr m2
        simp only [not_and_or, not_lt] at n2
        by_cases m3 : (3 : Fin 6) ∈ σ
        · obtain ⟨p3_0, p3_1, p3_2, p3_3, p3_4, p3_5⟩ := h3.mpr m3
          by_cases m4 : (4 : Fin 6) ∈ σ
          · obtain ⟨p4_0, p4_1, p4_2, p4_3⟩ := h4.mpr m4
            exfalso
            linarith only [p1_2, p3_2, p4_0, p4_1]
          · have n4 := (not_congr h4).mpr m4
            simp only [not_and_or, not_lt] at n4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3, p5_4, p5_5⟩ := h5.mpr m5
              exfalso
              linarith only [p3_2, p5_3]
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
            linarith only [p0_2, p1_4, p4_0, p4_1]
          · have n4 := (not_congr h4).mpr m4
            simp only [not_and_or, not_lt] at n4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3, p5_4, p5_5⟩ := h5.mpr m5
              have e : σ = {0, 1, 5} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw2
            · have n5 := (not_congr h5).mpr m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = {0, 1} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw9
    · have n1 := (not_congr h1).mpr m1
      simp only [not_and_or, not_lt] at n1
      by_cases m2 : (2 : Fin 6) ∈ σ
      · obtain ⟨p2_0, p2_1, p2_2, p2_3, p2_4, p2_5⟩ := h2.mpr m2
        by_cases m3 : (3 : Fin 6) ∈ σ
        · obtain ⟨p3_0, p3_1, p3_2, p3_3, p3_4, p3_5⟩ := h3.mpr m3
          by_cases m4 : (4 : Fin 6) ∈ σ
          · obtain ⟨p4_0, p4_1, p4_2, p4_3⟩ := h4.mpr m4
            exfalso
            linarith only [p0_2, p2_1, p3_3, p4_0]
          · have n4 := (not_congr h4).mpr m4
            simp only [not_and_or, not_lt] at n4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3, p5_4, p5_5⟩ := h5.mpr m5
              exfalso
              linarith only [p3_2, p5_3]
            · have n5 := (not_congr h5).mpr m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = {0, 2, 3} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw3
        · have n3 := (not_congr h3).mpr m3
          simp only [not_and_or, not_lt] at n3
          by_cases m4 : (4 : Fin 6) ∈ σ
          · obtain ⟨p4_0, p4_1, p4_2, p4_3⟩ := h4.mpr m4
            exfalso
            linarith only [p0_2, p2_1, p4_0, p4_3]
          · have n4 := (not_congr h4).mpr m4
            simp only [not_and_or, not_lt] at n4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3, p5_4, p5_5⟩ := h5.mpr m5
              have e : σ = {0, 2, 5} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw4
            · have n5 := (not_congr h5).mpr m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = {0, 2} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw10
      · have n2 := (not_congr h2).mpr m2
        simp only [not_and_or, not_lt] at n2
        by_cases m3 : (3 : Fin 6) ∈ σ
        · obtain ⟨p3_0, p3_1, p3_2, p3_3, p3_4, p3_5⟩ := h3.mpr m3
          by_cases m4 : (4 : Fin 6) ∈ σ
          · obtain ⟨p4_0, p4_1, p4_2, p4_3⟩ := h4.mpr m4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3, p5_4, p5_5⟩ := h5.mpr m5
              exfalso
              linarith only [p3_2, p5_3]
            · have n5 := (not_congr h5).mpr m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = {0, 3, 4} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw5
          · have n4 := (not_congr h4).mpr m4
            simp only [not_and_or, not_lt] at n4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3, p5_4, p5_5⟩ := h5.mpr m5
              exfalso
              linarith only [p3_2, p5_3]
            · have n5 := (not_congr h5).mpr m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = {0, 3} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw11
        · have n3 := (not_congr h3).mpr m3
          simp only [not_and_or, not_lt] at n3
          by_cases m4 : (4 : Fin 6) ∈ σ
          · obtain ⟨p4_0, p4_1, p4_2, p4_3⟩ := h4.mpr m4
            exfalso
            rcases n3 with n3 | n3 | n3 | n3 | n3 | n3
            · linarith only [n3, p0_1]
            · linarith only [n3, p0_2, p0_5]
            · linarith only [n3, p0_2, p4_0, p4_1]
            · linarith only [n3, p0_2, p4_1, p4_3]
            · linarith only [n3, p0_0, p0_3]
            · linarith only [n3, p0_4]
          · have n4 := (not_congr h4).mpr m4
            simp only [not_and_or, not_lt] at n4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3, p5_4, p5_5⟩ := h5.mpr m5
              have e : σ = {0, 5} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw12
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
      · obtain ⟨p2_0, p2_1, p2_2, p2_3, p2_4, p2_5⟩ := h2.mpr m2
        by_cases m3 : (3 : Fin 6) ∈ σ
        · obtain ⟨p3_0, p3_1, p3_2, p3_3, p3_4, p3_5⟩ := h3.mpr m3
          by_cases m4 : (4 : Fin 6) ∈ σ
          · obtain ⟨p4_0, p4_1, p4_2, p4_3⟩ := h4.mpr m4
            exfalso
            linarith only [p1_4, p2_1, p3_2, p4_0]
          · have n4 := (not_congr h4).mpr m4
            simp only [not_and_or, not_lt] at n4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3, p5_4, p5_5⟩ := h5.mpr m5
              exfalso
              linarith only [p3_2, p5_3]
            · have n5 := (not_congr h5).mpr m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = {1, 2, 3} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw6
        · have n3 := (not_congr h3).mpr m3
          simp only [not_and_or, not_lt] at n3
          by_cases m4 : (4 : Fin 6) ∈ σ
          · obtain ⟨p4_0, p4_1, p4_2, p4_3⟩ := h4.mpr m4
            exfalso
            linarith only [p1_0, p1_4, p2_1, p4_0]
          · have n4 := (not_congr h4).mpr m4
            simp only [not_and_or, not_lt] at n4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3, p5_4, p5_5⟩ := h5.mpr m5
              exfalso
              linarith only [p1_4, p2_1, p5_0, p5_2]
            · have n5 := (not_congr h5).mpr m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = {1, 2} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw13
      · have n2 := (not_congr h2).mpr m2
        simp only [not_and_or, not_lt] at n2
        by_cases m3 : (3 : Fin 6) ∈ σ
        · obtain ⟨p3_0, p3_1, p3_2, p3_3, p3_4, p3_5⟩ := h3.mpr m3
          by_cases m4 : (4 : Fin 6) ∈ σ
          · obtain ⟨p4_0, p4_1, p4_2, p4_3⟩ := h4.mpr m4
            exfalso
            linarith only [p1_4, p3_2, p4_0, p4_1]
          · have n4 := (not_congr h4).mpr m4
            simp only [not_and_or, not_lt] at n4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3, p5_4, p5_5⟩ := h5.mpr m5
              exfalso
              linarith only [p3_2, p5_3]
            · have n5 := (not_congr h5).mpr m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = {1, 3} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw14
        · have n3 := (not_congr h3).mpr m3
          simp only [not_and_or, not_lt] at n3
          by_cases m4 : (4 : Fin 6) ∈ σ
          · obtain ⟨p4_0, p4_1, p4_2, p4_3⟩ := h4.mpr m4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3, p5_4, p5_5⟩ := h5.mpr m5
              have e : σ = {1, 4, 5} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw7
            · have n5 := (not_congr h5).mpr m5
              simp only [not_and_or, not_lt] at n5
              exfalso
              rcases n5 with n5 | n5 | n5 | n5 | n5 | n5
              · linarith only [n5, p1_1, p1_5, p4_0]
              · linarith only [n5, p4_0, p4_1, p4_2]
              · linarith only [n5, p4_0, p4_1, p4_2]
              · linarith only [n5, p1_2, p4_0, p4_1]
              · linarith only [n5, p1_2, p4_0, p4_1]
              · linarith only [n5, p1_2]
          · have n4 := (not_congr h4).mpr m4
            simp only [not_and_or, not_lt] at n4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3, p5_4, p5_5⟩ := h5.mpr m5
              have e : σ = {1, 5} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw15
            · have n5 := (not_congr h5).mpr m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = {1} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw19
    · have n1 := (not_congr h1).mpr m1
      simp only [not_and_or, not_lt] at n1
      by_cases m2 : (2 : Fin 6) ∈ σ
      · obtain ⟨p2_0, p2_1, p2_2, p2_3, p2_4, p2_5⟩ := h2.mpr m2
        by_cases m3 : (3 : Fin 6) ∈ σ
        · obtain ⟨p3_0, p3_1, p3_2, p3_3, p3_4, p3_5⟩ := h3.mpr m3
          by_cases m4 : (4 : Fin 6) ∈ σ
          · obtain ⟨p4_0, p4_1, p4_2, p4_3⟩ := h4.mpr m4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3, p5_4, p5_5⟩ := h5.mpr m5
              exfalso
              linarith only [p3_2, p5_3]
            · have n5 := (not_congr h5).mpr m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = {2, 3, 4} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw8
          · have n4 := (not_congr h4).mpr m4
            simp only [not_and_or, not_lt] at n4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3, p5_4, p5_5⟩ := h5.mpr m5
              exfalso
              linarith only [p3_2, p5_3]
            · have n5 := (not_congr h5).mpr m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = {2, 3} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw16
        · have n3 := (not_congr h3).mpr m3
          simp only [not_and_or, not_lt] at n3
          by_cases m4 : (4 : Fin 6) ∈ σ
          · obtain ⟨p4_0, p4_1, p4_2, p4_3⟩ := h4.mpr m4
            exfalso
            rcases n3 with n3 | n3 | n3 | n3 | n3 | n3
            · linarith only [n3, p2_0, p2_1, p2_2]
            · linarith only [n3, p2_0, p2_1, p2_3]
            · linarith only [n3, p2_1, p4_0, p4_2]
            · linarith only [n3, p2_1, p4_2, p4_3]
            · linarith only [n3, p2_2, p2_4, p2_5]
            · linarith only [n3, p2_3, p2_4, p2_5]
          · have n4 := (not_congr h4).mpr m4
            simp only [not_and_or, not_lt] at n4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3, p5_4, p5_5⟩ := h5.mpr m5
              exfalso
              rcases n0 with n0 | n0 | n0 | n0 | n0 | n0
              · linarith only [n0, p2_0]
              · linarith only [n0, p2_1, p5_0, p5_2]
              · linarith only [n0, p2_1, p5_2, p5_4]
              · linarith only [n0, p5_0, p5_3]
              · linarith only [n0, p2_4, p5_3, p5_5]
              · linarith only [n0, p2_5]
            · have n5 := (not_congr h5).mpr m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = {2} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw20
      · have n2 := (not_congr h2).mpr m2
        simp only [not_and_or, not_lt] at n2
        by_cases m3 : (3 : Fin 6) ∈ σ
        · obtain ⟨p3_0, p3_1, p3_2, p3_3, p3_4, p3_5⟩ := h3.mpr m3
          by_cases m4 : (4 : Fin 6) ∈ σ
          · obtain ⟨p4_0, p4_1, p4_2, p4_3⟩ := h4.mpr m4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3, p5_4, p5_5⟩ := h5.mpr m5
              exfalso
              linarith only [p3_2, p5_3]
            · have n5 := (not_congr h5).mpr m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = {3, 4} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw17
          · have n4 := (not_congr h4).mpr m4
            simp only [not_and_or, not_lt] at n4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3, p5_4, p5_5⟩ := h5.mpr m5
              exfalso
              linarith only [p3_2, p5_3]
            · have n5 := (not_congr h5).mpr m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = {3} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw21
        · have n3 := (not_congr h3).mpr m3
          simp only [not_and_or, not_lt] at n3
          by_cases m4 : (4 : Fin 6) ∈ σ
          · obtain ⟨p4_0, p4_1, p4_2, p4_3⟩ := h4.mpr m4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3, p5_4, p5_5⟩ := h5.mpr m5
              exfalso
              rcases n1 with n1 | n1 | n1 | n1 | n1 | n1
              · linarith only [n1, p5_2]
              · linarith only [n1, p4_0, p4_1, p5_2]
              · linarith only [n1, p5_5]
              · linarith only [n1, p5_0]
              · linarith only [n1, p4_0, p4_1, p5_5]
              · linarith only [n1, p5_3]
            · have n5 := (not_congr h5).mpr m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = {4} := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw22
          · have n4 := (not_congr h4).mpr m4
            simp only [not_and_or, not_lt] at n4
            by_cases m5 : (5 : Fin 6) ∈ σ
            · obtain ⟨p5_0, p5_1, p5_2, p5_3, p5_4, p5_5⟩ := h5.mpr m5
              exfalso
              rcases n0 with n0 | n0 | n0 | n0 | n0 | n0
              · linarith only [n0, p5_2]
              · linarith only [n0, p5_1, p5_5]
              · rcases n1 with n1 | n1 | n1 | n1 | n1 | n1
                · linarith only [n1, p5_2]
                · linarith only [n1, p5_1, p5_2, p5_5]
                · linarith only [n1, p5_5]
                · linarith only [n1, p5_0]
                · linarith only [n0, n1, p5_3, p5_4]
                · linarith only [n1, p5_3]
              · linarith only [n0, p5_0, p5_3]
              · linarith only [n0, p5_0, p5_4]
              · linarith only [n0, p5_3]
            · have n5 := (not_congr h5).mpr m5
              simp only [not_and_or, not_lt] at n5
              have e : σ = ∅ := by
                ext i; rcases fin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [m0, m1, m2, m3, m4, m5]
              rw [e]; exact cw23
end OMA_H_nc
theorem OMA.solution : type_of% @OMA.S_neural_code_six_neurons_triples_5.main := by
  refine ⟨3, OMA_H_nc.U, ⟨?_, ?_⟩, ?_⟩
  · intro i
    fin_cases i
    exacts [OMA_H_nc.open0, OMA_H_nc.open1, OMA_H_nc.open2, OMA_H_nc.open3, OMA_H_nc.open4, OMA_H_nc.open5]
  · intro σ
    constructor
    · intro hσ
      have hσ' : σ ∈ ({{0, 1, 2}, {0, 1, 3}, {0, 1, 5}, {0, 2, 3}, {0, 2, 5}, {0, 3, 4}, {1, 2, 3}, {1, 4, 5}, {2, 3, 4}, {0, 1}, {0, 2}, {0, 3}, {0, 5}, {1, 2}, {1, 3}, {1, 5}, {2, 3}, {3, 4}, {0}, {1}, {2}, {3}, {4}, ∅} : Finset (Finset (Fin 6))) := by
        simpa [OMA.S_neural_code_six_neurons_triples_5.code] using hσ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hσ'
      rcases hσ' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [OMA_H_nc.wit0, OMA_H_nc.wit1, OMA_H_nc.wit2, OMA_H_nc.wit3, OMA_H_nc.wit4, OMA_H_nc.wit5, OMA_H_nc.wit6, OMA_H_nc.wit7, OMA_H_nc.wit8, OMA_H_nc.wit9, OMA_H_nc.wit10, OMA_H_nc.wit11, OMA_H_nc.wit12, OMA_H_nc.wit13, OMA_H_nc.wit14, OMA_H_nc.wit15, OMA_H_nc.wit16, OMA_H_nc.wit17, OMA_H_nc.wit18, OMA_H_nc.wit19, OMA_H_nc.wit20, OMA_H_nc.wit21, OMA_H_nc.wit22, OMA_H_nc.wit23]
    · rintro ⟨x, hx⟩
      exact OMA_H_nc.key x σ (hx 0) (hx 1) (hx 2) (hx 3) (hx 4) (hx 5)
  · intro i
    fin_cases i
    exacts [OMA_H_nc.convex0, OMA_H_nc.convex1, OMA_H_nc.convex2, OMA_H_nc.convex3, OMA_H_nc.convex4, OMA_H_nc.convex5]
