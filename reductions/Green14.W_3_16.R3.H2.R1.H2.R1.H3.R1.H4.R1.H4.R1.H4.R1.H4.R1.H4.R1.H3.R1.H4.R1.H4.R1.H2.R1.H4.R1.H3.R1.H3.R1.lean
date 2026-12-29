import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1
import Mathlib

/-! Balanced split of `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H3.R1.H3` into 2 CI-safe sub-branches (p = 115). -/

namespace OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1

/-- Sub-branch 1 for p = 115. -/
def H1 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 115 ≤ p → p ≤ 115 →
    (∃ F ∈ ([
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 0), (111, 1), (129, 1), (102, 0), (138, 1), (126, 1), (132, 1), (144, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 0), (111, 1), (129, 1), (102, 1), (126, 0), (99, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 0), (111, 1), (129, 1), (102, 1), (126, 0), (99, 1), (87, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 0), (111, 1), (129, 1), (102, 1), (126, 0), (99, 1), (87, 1), (81, 1), (93, 1), (75, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 0), (111, 1), (129, 1), (102, 1), (126, 0), (99, 1), (87, 1), (81, 1), (93, 1), (75, 1), (141, 1)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Sub-branch 2 for p = 115. -/
def H2 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 115 ≤ p → p ≤ 115 →
    (∃ F ∈ ([
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 0), (111, 1), (129, 1), (102, 0), (138, 1), (126, 1), (132, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 0), (111, 1), (129, 1), (102, 0), (138, 1), (126, 1), (132, 1), (144, 1)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 0), (111, 1), (129, 1), (102, 1), (126, 0), (99, 1), (87, 1), (81, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 0), (111, 1), (129, 1), (102, 1), (126, 0), (99, 1), (87, 1), (81, 1), (93, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 0), (111, 1), (129, 1), (102, 1), (126, 0), (99, 1), (87, 1), (81, 1), (93, 1), (75, 1), (141, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

theorem main : H1 → H2 → OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1.H3 := by
  intro h1 h2 c p hlo hhi hc hp hq hsym hr hb
  have two (b : Fin 2) : b = 0 ∨ b = 1 := by fin_cases b <;> simp
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  ·
    have hb0 : c 116 = 1 := hmem (116, 1) (by decide)
    have hb1 : c 117 = 1 := hmem (117, 1) (by decide)
    have hb2 : c 118 = 1 := hmem (118, 1) (by decide)
    have hb3 : c 119 = 1 := hmem (119, 1) (by decide)
    have hb4 : c 114 = 1 := hmem (114, 1) (by decide)
    have hb5 : c 125 = 0 := hmem (125, 0) (by decide)
    have hb6 : c 111 = 1 := hmem (111, 1) (by decide)
    have hb7 : c 129 = 1 := hmem (129, 1) (by decide)
    have hb8 : c 102 = 0 := hmem (102, 0) (by decide)
    have hb9 : c 138 = 1 := hmem (138, 1) (by decide)
    have hb10 : c 126 = 1 := hmem (126, 1) (by decide)
    rcases two (c 132) with hw132_0 | hw132_0
    ·
      exact h2 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 0), (111, 1), (129, 1), (102, 0), (138, 1), (126, 1), (132, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hw132_0]⟩ hp hq hsym hr hb
    ·
      rcases two (c 144) with hw144_1 | hw144_1
      ·
        exact h1 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 0), (111, 1), (129, 1), (102, 0), (138, 1), (126, 1), (132, 1), (144, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hw132_0, hw144_1]⟩ hp hq hsym hr hb
      ·
        exact h2 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 0), (111, 1), (129, 1), (102, 0), (138, 1), (126, 1), (132, 1), (144, 1)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hw132_0, hw144_1]⟩ hp hq hsym hr hb
  ·
    exact h1 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 0), (111, 1), (129, 1), (102, 1), (126, 0), (99, 0)], by decide, hmem⟩ hp hq hsym hr hb
  ·
    exact h1 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 0), (111, 1), (129, 1), (102, 1), (126, 0), (99, 1), (87, 0)], by decide, hmem⟩ hp hq hsym hr hb
  ·
    exact h2 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 0), (111, 1), (129, 1), (102, 1), (126, 0), (99, 1), (87, 1), (81, 0)], by decide, hmem⟩ hp hq hsym hr hb
  ·
    have hb0 : c 116 = 1 := hmem (116, 1) (by decide)
    have hb1 : c 117 = 1 := hmem (117, 1) (by decide)
    have hb2 : c 118 = 1 := hmem (118, 1) (by decide)
    have hb3 : c 119 = 1 := hmem (119, 1) (by decide)
    have hb4 : c 114 = 1 := hmem (114, 1) (by decide)
    have hb5 : c 125 = 0 := hmem (125, 0) (by decide)
    have hb6 : c 111 = 1 := hmem (111, 1) (by decide)
    have hb7 : c 129 = 1 := hmem (129, 1) (by decide)
    have hb8 : c 102 = 1 := hmem (102, 1) (by decide)
    have hb9 : c 126 = 0 := hmem (126, 0) (by decide)
    have hb10 : c 99 = 1 := hmem (99, 1) (by decide)
    have hb11 : c 87 = 1 := hmem (87, 1) (by decide)
    have hb12 : c 81 = 1 := hmem (81, 1) (by decide)
    rcases two (c 93) with hw93_0 | hw93_0
    ·
      exact h2 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 0), (111, 1), (129, 1), (102, 1), (126, 0), (99, 1), (87, 1), (81, 1), (93, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hw93_0]⟩ hp hq hsym hr hb
    ·
      rcases two (c 75) with hw75_1 | hw75_1
      ·
        exact h1 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 0), (111, 1), (129, 1), (102, 1), (126, 0), (99, 1), (87, 1), (81, 1), (93, 1), (75, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hw93_0, hw75_1]⟩ hp hq hsym hr hb
      ·
        rcases two (c 141) with hw141_2 | hw141_2
        ·
          exact h2 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 0), (111, 1), (129, 1), (102, 1), (126, 0), (99, 1), (87, 1), (81, 1), (93, 1), (75, 1), (141, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hw93_0, hw75_1, hw141_2]⟩ hp hq hsym hr hb
        ·
          exact h1 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 0), (111, 1), (129, 1), (102, 1), (126, 0), (99, 1), (87, 1), (81, 1), (93, 1), (75, 1), (141, 1)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hw93_0, hw75_1, hw141_2]⟩ hp hq hsym hr hb

end OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1
