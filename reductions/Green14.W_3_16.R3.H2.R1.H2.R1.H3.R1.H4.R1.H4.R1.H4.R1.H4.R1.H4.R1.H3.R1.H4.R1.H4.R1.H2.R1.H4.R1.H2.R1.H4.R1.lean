import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @ordinarybob

/-! Balanced split of `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H2.R1.H4` into 2 CI-safe sub-branches (p = 115). -/

namespace OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1

/-- Sub-branch 1 for p = 115. -/
def H1 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 115 ≤ p → p ≤ 115 →
    (∃ F ∈ ([
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 1), (128, 1), (129, 1), (131, 0), (132, 1), (137, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 1), (128, 1), (129, 1), (131, 0), (132, 1), (137, 1), (141, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 1), (128, 1), (129, 1), (131, 0), (132, 1), (137, 1), (141, 1), (145, 1), (109, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 1), (128, 1), (129, 1), (131, 0), (132, 1), (137, 1), (141, 1), (145, 1), (109, 1), (133, 1), (105, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 1), (128, 1), (129, 1), (131, 0), (132, 1), (137, 1), (141, 1), (145, 1), (109, 1), (133, 1), (105, 1)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 1), (128, 1), (129, 1), (131, 1), (134, 1), (137, 1)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Sub-branch 2 for p = 115. -/
def H2 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 115 ≤ p → p ≤ 115 →
    (∃ F ∈ ([
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 1), (128, 1), (129, 1), (131, 0), (132, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 1), (128, 1), (129, 1), (131, 0), (132, 1), (137, 1), (141, 1), (145, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 1), (128, 1), (129, 1), (131, 0), (132, 1), (137, 1), (141, 1), (145, 1), (109, 1), (133, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 1), (128, 1), (129, 1), (131, 1), (134, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 1), (128, 1), (129, 1), (131, 1), (134, 1), (137, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

theorem main : H1 → H2 → OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1.H4 := by
  intro h1 h2 c p hlo hhi hc hp hq hsym hr hb
  have two (b : Fin 2) : b = 0 ∨ b = 1 := by fin_cases b <;> simp
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  ·
    exact h2 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 1), (128, 1), (129, 1), (131, 0), (132, 0)], by decide, hmem⟩ hp hq hsym hr hb
  ·
    exact h1 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 1), (128, 1), (129, 1), (131, 0), (132, 1), (137, 0)], by decide, hmem⟩ hp hq hsym hr hb
  ·
    have hb0 : c 116 = 1 := hmem (116, 1) (by decide)
    have hb1 : c 117 = 1 := hmem (117, 1) (by decide)
    have hb2 : c 118 = 1 := hmem (118, 1) (by decide)
    have hb3 : c 119 = 1 := hmem (119, 1) (by decide)
    have hb4 : c 114 = 0 := hmem (114, 0) (by decide)
    have hb5 : c 125 = 1 := hmem (125, 1) (by decide)
    have hb6 : c 126 = 1 := hmem (126, 1) (by decide)
    have hb7 : c 127 = 1 := hmem (127, 1) (by decide)
    have hb8 : c 128 = 1 := hmem (128, 1) (by decide)
    have hb9 : c 129 = 1 := hmem (129, 1) (by decide)
    have hb10 : c 131 = 0 := hmem (131, 0) (by decide)
    have hb11 : c 132 = 1 := hmem (132, 1) (by decide)
    have hb12 : c 137 = 1 := hmem (137, 1) (by decide)
    rcases two (c 141) with hw141_0 | hw141_0
    ·
      exact h1 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 1), (128, 1), (129, 1), (131, 0), (132, 1), (137, 1), (141, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hw141_0]⟩ hp hq hsym hr hb
    ·
      rcases two (c 145) with hw145_1 | hw145_1
      ·
        exact h2 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 1), (128, 1), (129, 1), (131, 0), (132, 1), (137, 1), (141, 1), (145, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hw141_0, hw145_1]⟩ hp hq hsym hr hb
      ·
        rcases two (c 109) with hw109_2 | hw109_2
        ·
          exact h1 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 1), (128, 1), (129, 1), (131, 0), (132, 1), (137, 1), (141, 1), (145, 1), (109, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hw141_0, hw145_1, hw109_2]⟩ hp hq hsym hr hb
        ·
          rcases two (c 133) with hw133_3 | hw133_3
          ·
            exact h2 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 1), (128, 1), (129, 1), (131, 0), (132, 1), (137, 1), (141, 1), (145, 1), (109, 1), (133, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hw141_0, hw145_1, hw109_2, hw133_3]⟩ hp hq hsym hr hb
          ·
            rcases two (c 105) with hw105_4 | hw105_4
            ·
              exact h1 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 1), (128, 1), (129, 1), (131, 0), (132, 1), (137, 1), (141, 1), (145, 1), (109, 1), (133, 1), (105, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hw141_0, hw145_1, hw109_2, hw133_3, hw105_4]⟩ hp hq hsym hr hb
            ·
              exact h1 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 1), (128, 1), (129, 1), (131, 0), (132, 1), (137, 1), (141, 1), (145, 1), (109, 1), (133, 1), (105, 1)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hw141_0, hw145_1, hw109_2, hw133_3, hw105_4]⟩ hp hq hsym hr hb
  ·
    have hb0 : c 116 = 1 := hmem (116, 1) (by decide)
    have hb1 : c 117 = 1 := hmem (117, 1) (by decide)
    have hb2 : c 118 = 1 := hmem (118, 1) (by decide)
    have hb3 : c 119 = 1 := hmem (119, 1) (by decide)
    have hb4 : c 114 = 0 := hmem (114, 0) (by decide)
    have hb5 : c 125 = 1 := hmem (125, 1) (by decide)
    have hb6 : c 126 = 1 := hmem (126, 1) (by decide)
    have hb7 : c 127 = 1 := hmem (127, 1) (by decide)
    have hb8 : c 128 = 1 := hmem (128, 1) (by decide)
    have hb9 : c 129 = 1 := hmem (129, 1) (by decide)
    have hb10 : c 131 = 1 := hmem (131, 1) (by decide)
    rcases two (c 134) with hw134_0 | hw134_0
    ·
      exact h2 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 1), (128, 1), (129, 1), (131, 1), (134, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hw134_0]⟩ hp hq hsym hr hb
    ·
      rcases two (c 137) with hw137_1 | hw137_1
      ·
        exact h2 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 1), (128, 1), (129, 1), (131, 1), (134, 1), (137, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hw134_0, hw137_1]⟩ hp hq hsym hr hb
      ·
        exact h1 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 1), (128, 1), (129, 1), (131, 1), (134, 1), (137, 1)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hw134_0, hw137_1]⟩ hp hq hsym hr hb

end OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1
