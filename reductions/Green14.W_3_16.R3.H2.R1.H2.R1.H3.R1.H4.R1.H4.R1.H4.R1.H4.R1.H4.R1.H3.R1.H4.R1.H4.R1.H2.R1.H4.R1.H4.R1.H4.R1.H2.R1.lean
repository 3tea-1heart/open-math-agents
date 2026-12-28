import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @ordinarybob
/-! Balanced split of `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H2` into 3 CI-safe sub-branches (p = 115). -/

namespace OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1

/-- Sub-branch 1 for p = 115. -/
def H1 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 115 ≤ p → p ≤ 115 →
    (∃ F ∈ ([
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 0), (98, 0), (105, 1), (129, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 0), (98, 0), (105, 1), (129, 1), (108, 1)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 0), (98, 1), (110, 0), (108, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 0), (98, 1), (110, 0), (108, 1)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Sub-branch 2 for p = 115. -/
def H2 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 115 ≤ p → p ≤ 115 →
    (∃ F ∈ ([
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 0), (96, 1), (100, 1), (108, 1), (112, 1), (110, 1), (106, 0), (111, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 0), (96, 1), (100, 1), (108, 1), (112, 1), (110, 1), (106, 0), (111, 1), (105, 1), (99, 1)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 0), (96, 1), (100, 1), (108, 1), (112, 1), (110, 1), (106, 1), (98, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 0), (98, 0), (105, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Sub-branch 3 for p = 115. -/
def H3 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 115 ≤ p → p ≤ 115 →
    (∃ F ∈ ([
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 0), (96, 1), (100, 1), (108, 1), (112, 1), (110, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 0), (96, 1), (100, 1), (108, 1), (112, 1), (110, 1), (106, 0), (111, 1), (105, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 0), (96, 1), (100, 1), (108, 1), (112, 1), (110, 1), (106, 0), (111, 1), (105, 1), (99, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 0), (96, 1), (100, 1), (108, 1), (112, 1), (110, 1), (106, 1), (98, 1)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 0), (98, 0), (105, 1), (129, 1), (108, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

theorem main : H1 → H2 → H3 → OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1.H2 := by
  intro h1 h2 h3 c p hlo hhi hc hp hq hsym hr hb
  have two (b : Fin 2) : b = 0 ∨ b = 1 := by fin_cases b <;> simp
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  ·
    exact h3 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 0), (96, 1), (100, 1), (108, 1), (112, 1), (110, 0)], by decide, hmem⟩ hp hq hsym hr hb
  ·
    have hb0 : c 116 = 1 := hmem (116, 1) (by decide)
    have hb1 : c 117 = 1 := hmem (117, 1) (by decide)
    have hb2 : c 118 = 1 := hmem (118, 1) (by decide)
    have hb3 : c 119 = 1 := hmem (119, 1) (by decide)
    have hb4 : c 114 = 1 := hmem (114, 1) (by decide)
    have hb5 : c 125 = 1 := hmem (125, 1) (by decide)
    have hb6 : c 126 = 1 := hmem (126, 1) (by decide)
    have hb7 : c 113 = 1 := hmem (113, 1) (by decide)
    have hb8 : c 127 = 1 := hmem (127, 1) (by decide)
    have hb9 : c 128 = 0 := hmem (128, 0) (by decide)
    have hb10 : c 96 = 1 := hmem (96, 1) (by decide)
    have hb11 : c 100 = 1 := hmem (100, 1) (by decide)
    have hb12 : c 108 = 1 := hmem (108, 1) (by decide)
    have hb13 : c 112 = 1 := hmem (112, 1) (by decide)
    have hb14 : c 110 = 1 := hmem (110, 1) (by decide)
    have hb15 : c 106 = 0 := hmem (106, 0) (by decide)
    rcases two (c 111) with hw111_0 | hw111_0
    ·
      exact h2 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 0), (96, 1), (100, 1), (108, 1), (112, 1), (110, 1), (106, 0), (111, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hb13, hb14, hb15, hw111_0]⟩ hp hq hsym hr hb
    ·
      rcases two (c 105) with hw105_1 | hw105_1
      ·
        exact h3 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 0), (96, 1), (100, 1), (108, 1), (112, 1), (110, 1), (106, 0), (111, 1), (105, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hb13, hb14, hb15, hw111_0, hw105_1]⟩ hp hq hsym hr hb
      ·
        rcases two (c 99) with hw99_2 | hw99_2
        ·
          exact h3 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 0), (96, 1), (100, 1), (108, 1), (112, 1), (110, 1), (106, 0), (111, 1), (105, 1), (99, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hb13, hb14, hb15, hw111_0, hw105_1, hw99_2]⟩ hp hq hsym hr hb
        ·
          exact h2 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 0), (96, 1), (100, 1), (108, 1), (112, 1), (110, 1), (106, 0), (111, 1), (105, 1), (99, 1)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hb13, hb14, hb15, hw111_0, hw105_1, hw99_2]⟩ hp hq hsym hr hb
  ·
    have hb0 : c 116 = 1 := hmem (116, 1) (by decide)
    have hb1 : c 117 = 1 := hmem (117, 1) (by decide)
    have hb2 : c 118 = 1 := hmem (118, 1) (by decide)
    have hb3 : c 119 = 1 := hmem (119, 1) (by decide)
    have hb4 : c 114 = 1 := hmem (114, 1) (by decide)
    have hb5 : c 125 = 1 := hmem (125, 1) (by decide)
    have hb6 : c 126 = 1 := hmem (126, 1) (by decide)
    have hb7 : c 113 = 1 := hmem (113, 1) (by decide)
    have hb8 : c 127 = 1 := hmem (127, 1) (by decide)
    have hb9 : c 128 = 0 := hmem (128, 0) (by decide)
    have hb10 : c 96 = 1 := hmem (96, 1) (by decide)
    have hb11 : c 100 = 1 := hmem (100, 1) (by decide)
    have hb12 : c 108 = 1 := hmem (108, 1) (by decide)
    have hb13 : c 112 = 1 := hmem (112, 1) (by decide)
    have hb14 : c 110 = 1 := hmem (110, 1) (by decide)
    have hb15 : c 106 = 1 := hmem (106, 1) (by decide)
    rcases two (c 98) with hw98_0 | hw98_0
    ·
      exact h2 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 0), (96, 1), (100, 1), (108, 1), (112, 1), (110, 1), (106, 1), (98, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hb13, hb14, hb15, hw98_0]⟩ hp hq hsym hr hb
    ·
      exact h3 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 0), (96, 1), (100, 1), (108, 1), (112, 1), (110, 1), (106, 1), (98, 1)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hb13, hb14, hb15, hw98_0]⟩ hp hq hsym hr hb
  ·
    have hb0 : c 116 = 1 := hmem (116, 1) (by decide)
    have hb1 : c 117 = 1 := hmem (117, 1) (by decide)
    have hb2 : c 118 = 1 := hmem (118, 1) (by decide)
    have hb3 : c 119 = 1 := hmem (119, 1) (by decide)
    have hb4 : c 114 = 1 := hmem (114, 1) (by decide)
    have hb5 : c 125 = 1 := hmem (125, 1) (by decide)
    have hb6 : c 126 = 1 := hmem (126, 1) (by decide)
    have hb7 : c 113 = 1 := hmem (113, 1) (by decide)
    have hb8 : c 127 = 1 := hmem (127, 1) (by decide)
    have hb9 : c 128 = 1 := hmem (128, 1) (by decide)
    have hb10 : c 130 = 0 := hmem (130, 0) (by decide)
    have hb11 : c 98 = 0 := hmem (98, 0) (by decide)
    rcases two (c 105) with hw105_0 | hw105_0
    ·
      exact h2 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 0), (98, 0), (105, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hw105_0]⟩ hp hq hsym hr hb
    ·
      rcases two (c 129) with hw129_1 | hw129_1
      ·
        exact h1 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 0), (98, 0), (105, 1), (129, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hw105_0, hw129_1]⟩ hp hq hsym hr hb
      ·
        rcases two (c 108) with hw108_2 | hw108_2
        ·
          exact h3 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 0), (98, 0), (105, 1), (129, 1), (108, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hw105_0, hw129_1, hw108_2]⟩ hp hq hsym hr hb
        ·
          exact h1 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 0), (98, 0), (105, 1), (129, 1), (108, 1)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hw105_0, hw129_1, hw108_2]⟩ hp hq hsym hr hb
  ·
    have hb0 : c 116 = 1 := hmem (116, 1) (by decide)
    have hb1 : c 117 = 1 := hmem (117, 1) (by decide)
    have hb2 : c 118 = 1 := hmem (118, 1) (by decide)
    have hb3 : c 119 = 1 := hmem (119, 1) (by decide)
    have hb4 : c 114 = 1 := hmem (114, 1) (by decide)
    have hb5 : c 125 = 1 := hmem (125, 1) (by decide)
    have hb6 : c 126 = 1 := hmem (126, 1) (by decide)
    have hb7 : c 113 = 1 := hmem (113, 1) (by decide)
    have hb8 : c 127 = 1 := hmem (127, 1) (by decide)
    have hb9 : c 128 = 1 := hmem (128, 1) (by decide)
    have hb10 : c 130 = 0 := hmem (130, 0) (by decide)
    have hb11 : c 98 = 1 := hmem (98, 1) (by decide)
    have hb12 : c 110 = 0 := hmem (110, 0) (by decide)
    rcases two (c 108) with hw108_0 | hw108_0
    ·
      exact h1 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 0), (98, 1), (110, 0), (108, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hw108_0]⟩ hp hq hsym hr hb
    ·
      exact h1 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 0), (98, 1), (110, 0), (108, 1)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hw108_0]⟩ hp hq hsym hr hb

end OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1
