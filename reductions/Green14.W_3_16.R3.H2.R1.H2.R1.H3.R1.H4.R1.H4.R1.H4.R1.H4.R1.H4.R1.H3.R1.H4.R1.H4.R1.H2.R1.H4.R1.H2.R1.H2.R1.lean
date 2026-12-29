import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @ordinarybob

/-! Balanced split of `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H2.R1.H2` into 3 CI-safe sub-branches (p = 115). -/

namespace OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1

/-- Sub-branch 1 for p = 115. -/
def H1 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 115 ≤ p → p ≤ 115 →
    (∃ F ∈ ([
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 0), (131, 1), (137, 0), (144, 1)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 0), (131, 1), (137, 1), (128, 1), (134, 1), (110, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 0), (131, 1), (137, 1), (128, 1), (134, 1), (110, 1), (107, 1)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 1), (128, 0), (145, 0), (148, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 1), (128, 0), (145, 0), (148, 1), (99, 1), (106, 1), (134, 1), (155, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 1), (128, 0), (145, 1), (147, 0), (101, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 1), (128, 0), (145, 1), (147, 0), (101, 1), (129, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 1), (128, 0), (145, 1), (147, 0), (101, 1), (129, 1), (105, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 1), (128, 0), (145, 1), (147, 0), (101, 1), (129, 1), (105, 1)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Sub-branch 2 for p = 115. -/
def H2 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 115 ≤ p → p ≤ 115 →
    (∃ F ∈ ([
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 0), (131, 1), (137, 0), (144, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 0), (131, 1), (137, 1), (128, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 0), (131, 1), (137, 1), (128, 1), (134, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 1), (128, 0), (145, 0), (148, 1), (99, 1), (106, 1), (134, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 1), (128, 0), (145, 0), (148, 1), (99, 1), (106, 1), (134, 1), (155, 1), (92, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 1), (128, 0), (145, 1), (147, 1), (149, 0), (97, 1)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Sub-branch 3 for p = 115. -/
def H3 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 115 ≤ p → p ≤ 115 →
    (∃ F ∈ ([
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 0), (131, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 0), (131, 1), (137, 1), (128, 1), (134, 1), (110, 1), (107, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 1), (128, 0), (145, 0), (148, 1), (99, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 1), (128, 0), (145, 0), (148, 1), (99, 1), (106, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 1), (128, 0), (145, 0), (148, 1), (99, 1), (106, 1), (134, 1), (155, 1), (92, 1)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 1), (128, 0), (145, 1), (147, 1), (149, 0), (97, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

theorem main : H1 → H2 → H3 → OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1.H2 := by
  intro h1 h2 h3 c p hlo hhi hc hp hq hsym hr hb
  have two (b : Fin 2) : b = 0 ∨ b = 1 := by fin_cases b <;> simp
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl
  ·
    exact h3 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 0), (131, 0)], by decide, hmem⟩ hp hq hsym hr hb
  ·
    have hb0 : c 116 = 1 := hmem (116, 1) (by decide)
    have hb1 : c 117 = 1 := hmem (117, 1) (by decide)
    have hb2 : c 118 = 1 := hmem (118, 1) (by decide)
    have hb3 : c 119 = 1 := hmem (119, 1) (by decide)
    have hb4 : c 114 = 0 := hmem (114, 0) (by decide)
    have hb5 : c 125 = 1 := hmem (125, 1) (by decide)
    have hb6 : c 126 = 1 := hmem (126, 1) (by decide)
    have hb7 : c 127 = 0 := hmem (127, 0) (by decide)
    have hb8 : c 131 = 1 := hmem (131, 1) (by decide)
    have hb9 : c 137 = 0 := hmem (137, 0) (by decide)
    rcases two (c 144) with hw144_0 | hw144_0
    ·
      exact h2 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 0), (131, 1), (137, 0), (144, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hw144_0]⟩ hp hq hsym hr hb
    ·
      exact h1 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 0), (131, 1), (137, 0), (144, 1)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hw144_0]⟩ hp hq hsym hr hb
  ·
    have hb0 : c 116 = 1 := hmem (116, 1) (by decide)
    have hb1 : c 117 = 1 := hmem (117, 1) (by decide)
    have hb2 : c 118 = 1 := hmem (118, 1) (by decide)
    have hb3 : c 119 = 1 := hmem (119, 1) (by decide)
    have hb4 : c 114 = 0 := hmem (114, 0) (by decide)
    have hb5 : c 125 = 1 := hmem (125, 1) (by decide)
    have hb6 : c 126 = 1 := hmem (126, 1) (by decide)
    have hb7 : c 127 = 0 := hmem (127, 0) (by decide)
    have hb8 : c 131 = 1 := hmem (131, 1) (by decide)
    have hb9 : c 137 = 1 := hmem (137, 1) (by decide)
    rcases two (c 128) with hw128_0 | hw128_0
    ·
      exact h2 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 0), (131, 1), (137, 1), (128, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hw128_0]⟩ hp hq hsym hr hb
    ·
      rcases two (c 134) with hw134_1 | hw134_1
      ·
        exact h2 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 0), (131, 1), (137, 1), (128, 1), (134, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hw128_0, hw134_1]⟩ hp hq hsym hr hb
      ·
        rcases two (c 110) with hw110_2 | hw110_2
        ·
          exact h1 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 0), (131, 1), (137, 1), (128, 1), (134, 1), (110, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hw128_0, hw134_1, hw110_2]⟩ hp hq hsym hr hb
        ·
          rcases two (c 107) with hw107_3 | hw107_3
          ·
            exact h3 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 0), (131, 1), (137, 1), (128, 1), (134, 1), (110, 1), (107, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hw128_0, hw134_1, hw110_2, hw107_3]⟩ hp hq hsym hr hb
          ·
            exact h1 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 0), (131, 1), (137, 1), (128, 1), (134, 1), (110, 1), (107, 1)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hw128_0, hw134_1, hw110_2, hw107_3]⟩ hp hq hsym hr hb
  ·
    have hb0 : c 116 = 1 := hmem (116, 1) (by decide)
    have hb1 : c 117 = 1 := hmem (117, 1) (by decide)
    have hb2 : c 118 = 1 := hmem (118, 1) (by decide)
    have hb3 : c 119 = 1 := hmem (119, 1) (by decide)
    have hb4 : c 114 = 0 := hmem (114, 0) (by decide)
    have hb5 : c 125 = 1 := hmem (125, 1) (by decide)
    have hb6 : c 126 = 1 := hmem (126, 1) (by decide)
    have hb7 : c 127 = 1 := hmem (127, 1) (by decide)
    have hb8 : c 128 = 0 := hmem (128, 0) (by decide)
    have hb9 : c 145 = 0 := hmem (145, 0) (by decide)
    rcases two (c 148) with hw148_0 | hw148_0
    ·
      exact h1 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 1), (128, 0), (145, 0), (148, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hw148_0]⟩ hp hq hsym hr hb
    ·
      rcases two (c 99) with hw99_1 | hw99_1
      ·
        exact h3 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 1), (128, 0), (145, 0), (148, 1), (99, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hw148_0, hw99_1]⟩ hp hq hsym hr hb
      ·
        rcases two (c 106) with hw106_2 | hw106_2
        ·
          exact h3 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 1), (128, 0), (145, 0), (148, 1), (99, 1), (106, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hw148_0, hw99_1, hw106_2]⟩ hp hq hsym hr hb
        ·
          rcases two (c 134) with hw134_3 | hw134_3
          ·
            exact h2 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 1), (128, 0), (145, 0), (148, 1), (99, 1), (106, 1), (134, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hw148_0, hw99_1, hw106_2, hw134_3]⟩ hp hq hsym hr hb
          ·
            rcases two (c 155) with hw155_4 | hw155_4
            ·
              exact h1 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 1), (128, 0), (145, 0), (148, 1), (99, 1), (106, 1), (134, 1), (155, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hw148_0, hw99_1, hw106_2, hw134_3, hw155_4]⟩ hp hq hsym hr hb
            ·
              rcases two (c 92) with hw92_5 | hw92_5
              ·
                exact h2 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 1), (128, 0), (145, 0), (148, 1), (99, 1), (106, 1), (134, 1), (155, 1), (92, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hw148_0, hw99_1, hw106_2, hw134_3, hw155_4, hw92_5]⟩ hp hq hsym hr hb
              ·
                exact h3 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 1), (128, 0), (145, 0), (148, 1), (99, 1), (106, 1), (134, 1), (155, 1), (92, 1)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hw148_0, hw99_1, hw106_2, hw134_3, hw155_4, hw92_5]⟩ hp hq hsym hr hb
  ·
    have hb0 : c 116 = 1 := hmem (116, 1) (by decide)
    have hb1 : c 117 = 1 := hmem (117, 1) (by decide)
    have hb2 : c 118 = 1 := hmem (118, 1) (by decide)
    have hb3 : c 119 = 1 := hmem (119, 1) (by decide)
    have hb4 : c 114 = 0 := hmem (114, 0) (by decide)
    have hb5 : c 125 = 1 := hmem (125, 1) (by decide)
    have hb6 : c 126 = 1 := hmem (126, 1) (by decide)
    have hb7 : c 127 = 1 := hmem (127, 1) (by decide)
    have hb8 : c 128 = 0 := hmem (128, 0) (by decide)
    have hb9 : c 145 = 1 := hmem (145, 1) (by decide)
    have hb10 : c 147 = 0 := hmem (147, 0) (by decide)
    rcases two (c 101) with hw101_0 | hw101_0
    ·
      exact h1 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 1), (128, 0), (145, 1), (147, 0), (101, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hw101_0]⟩ hp hq hsym hr hb
    ·
      rcases two (c 129) with hw129_1 | hw129_1
      ·
        exact h1 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 1), (128, 0), (145, 1), (147, 0), (101, 1), (129, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hw101_0, hw129_1]⟩ hp hq hsym hr hb
      ·
        rcases two (c 105) with hw105_2 | hw105_2
        ·
          exact h1 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 1), (128, 0), (145, 1), (147, 0), (101, 1), (129, 1), (105, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hw101_0, hw129_1, hw105_2]⟩ hp hq hsym hr hb
        ·
          exact h1 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 1), (128, 0), (145, 1), (147, 0), (101, 1), (129, 1), (105, 1)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hw101_0, hw129_1, hw105_2]⟩ hp hq hsym hr hb
  ·
    have hb0 : c 116 = 1 := hmem (116, 1) (by decide)
    have hb1 : c 117 = 1 := hmem (117, 1) (by decide)
    have hb2 : c 118 = 1 := hmem (118, 1) (by decide)
    have hb3 : c 119 = 1 := hmem (119, 1) (by decide)
    have hb4 : c 114 = 0 := hmem (114, 0) (by decide)
    have hb5 : c 125 = 1 := hmem (125, 1) (by decide)
    have hb6 : c 126 = 1 := hmem (126, 1) (by decide)
    have hb7 : c 127 = 1 := hmem (127, 1) (by decide)
    have hb8 : c 128 = 0 := hmem (128, 0) (by decide)
    have hb9 : c 145 = 1 := hmem (145, 1) (by decide)
    have hb10 : c 147 = 1 := hmem (147, 1) (by decide)
    have hb11 : c 149 = 0 := hmem (149, 0) (by decide)
    rcases two (c 97) with hw97_0 | hw97_0
    ·
      exact h3 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 1), (128, 0), (145, 1), (147, 1), (149, 0), (97, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hw97_0]⟩ hp hq hsym hr hb
    ·
      exact h2 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 0), (125, 1), (126, 1), (127, 1), (128, 0), (145, 1), (147, 1), (149, 0), (97, 1)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hw97_0]⟩ hp hq hsym hr hb

end OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1
