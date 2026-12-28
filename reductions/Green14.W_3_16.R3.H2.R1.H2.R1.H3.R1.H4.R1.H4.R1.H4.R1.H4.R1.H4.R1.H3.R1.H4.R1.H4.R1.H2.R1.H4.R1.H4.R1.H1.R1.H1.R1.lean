import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @ordinarybob
/-! Balanced split of `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H1.R1.H1` into 2 CI-safe sub-branches (p = 115). -/

namespace OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1

/-- Sub-branch 1 for p = 115. -/
def H1 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 115 ≤ p → p ≤ 115 →
    (∃ F ∈ ([
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 0), (128, 0), (147, 1), (143, 1), (145, 0), (112, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 0), (128, 0), (147, 1), (143, 1), (145, 0), (112, 1), (142, 1), (132, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 0), (128, 0), (147, 1), (143, 1), (145, 0), (112, 1), (142, 1), (132, 1)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 0), (128, 0), (147, 1), (143, 1), (145, 1), (131, 1), (129, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 0), (128, 0), (147, 1), (143, 1), (145, 1), (131, 1), (129, 1), (133, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 0), (128, 0), (147, 1), (143, 1), (145, 1), (131, 1), (129, 1), (133, 1)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Sub-branch 2 for p = 115. -/
def H2 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 115 ≤ p → p ≤ 115 →
    (∃ F ∈ ([
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 0), (128, 0), (147, 0), (101, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 0), (128, 0), (147, 0), (101, 1), (113, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 0), (128, 0), (147, 0), (101, 1), (113, 1)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 0), (128, 0), (147, 1), (143, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 0), (128, 0), (147, 1), (143, 1), (145, 0), (112, 1), (142, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 0), (128, 0), (147, 1), (143, 1), (145, 1), (131, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 0), (128, 1), (134, 0), (98, 0), (100, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 0), (128, 1), (134, 0), (98, 0), (100, 1)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

theorem main : H1 → H2 → OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1.H1 := by
  intro h1 h2 c p hlo hhi hc hp hq hsym hr hb
  have two (b : Fin 2) : b = 0 ∨ b = 1 := by fin_cases b <;> simp
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl
  ·
    have hb0 : c 116 = 1 := hmem (116, 1) (by decide)
    have hb1 : c 117 = 1 := hmem (117, 1) (by decide)
    have hb2 : c 118 = 1 := hmem (118, 1) (by decide)
    have hb3 : c 119 = 1 := hmem (119, 1) (by decide)
    have hb4 : c 114 = 1 := hmem (114, 1) (by decide)
    have hb5 : c 125 = 1 := hmem (125, 1) (by decide)
    have hb6 : c 126 = 0 := hmem (126, 0) (by decide)
    have hb7 : c 128 = 0 := hmem (128, 0) (by decide)
    have hb8 : c 147 = 0 := hmem (147, 0) (by decide)
    rcases two (c 101) with hw101_0 | hw101_0
    ·
      exact h2 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 0), (128, 0), (147, 0), (101, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hw101_0]⟩ hp hq hsym hr hb
    ·
      rcases two (c 113) with hw113_1 | hw113_1
      ·
        exact h2 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 0), (128, 0), (147, 0), (101, 1), (113, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hw101_0, hw113_1]⟩ hp hq hsym hr hb
      ·
        exact h2 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 0), (128, 0), (147, 0), (101, 1), (113, 1)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hw101_0, hw113_1]⟩ hp hq hsym hr hb
  ·
    exact h2 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 0), (128, 0), (147, 1), (143, 0)], by decide, hmem⟩ hp hq hsym hr hb
  ·
    have hb0 : c 116 = 1 := hmem (116, 1) (by decide)
    have hb1 : c 117 = 1 := hmem (117, 1) (by decide)
    have hb2 : c 118 = 1 := hmem (118, 1) (by decide)
    have hb3 : c 119 = 1 := hmem (119, 1) (by decide)
    have hb4 : c 114 = 1 := hmem (114, 1) (by decide)
    have hb5 : c 125 = 1 := hmem (125, 1) (by decide)
    have hb6 : c 126 = 0 := hmem (126, 0) (by decide)
    have hb7 : c 128 = 0 := hmem (128, 0) (by decide)
    have hb8 : c 147 = 1 := hmem (147, 1) (by decide)
    have hb9 : c 143 = 1 := hmem (143, 1) (by decide)
    have hb10 : c 145 = 0 := hmem (145, 0) (by decide)
    rcases two (c 112) with hw112_0 | hw112_0
    ·
      exact h1 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 0), (128, 0), (147, 1), (143, 1), (145, 0), (112, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hw112_0]⟩ hp hq hsym hr hb
    ·
      rcases two (c 142) with hw142_1 | hw142_1
      ·
        exact h2 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 0), (128, 0), (147, 1), (143, 1), (145, 0), (112, 1), (142, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hw112_0, hw142_1]⟩ hp hq hsym hr hb
      ·
        rcases two (c 132) with hw132_2 | hw132_2
        ·
          exact h1 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 0), (128, 0), (147, 1), (143, 1), (145, 0), (112, 1), (142, 1), (132, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hw112_0, hw142_1, hw132_2]⟩ hp hq hsym hr hb
        ·
          exact h1 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 0), (128, 0), (147, 1), (143, 1), (145, 0), (112, 1), (142, 1), (132, 1)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hw112_0, hw142_1, hw132_2]⟩ hp hq hsym hr hb
  ·
    exact h2 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 0), (128, 0), (147, 1), (143, 1), (145, 1), (131, 0)], by decide, hmem⟩ hp hq hsym hr hb
  ·
    have hb0 : c 116 = 1 := hmem (116, 1) (by decide)
    have hb1 : c 117 = 1 := hmem (117, 1) (by decide)
    have hb2 : c 118 = 1 := hmem (118, 1) (by decide)
    have hb3 : c 119 = 1 := hmem (119, 1) (by decide)
    have hb4 : c 114 = 1 := hmem (114, 1) (by decide)
    have hb5 : c 125 = 1 := hmem (125, 1) (by decide)
    have hb6 : c 126 = 0 := hmem (126, 0) (by decide)
    have hb7 : c 128 = 0 := hmem (128, 0) (by decide)
    have hb8 : c 147 = 1 := hmem (147, 1) (by decide)
    have hb9 : c 143 = 1 := hmem (143, 1) (by decide)
    have hb10 : c 145 = 1 := hmem (145, 1) (by decide)
    have hb11 : c 131 = 1 := hmem (131, 1) (by decide)
    rcases two (c 129) with hw129_0 | hw129_0
    ·
      exact h1 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 0), (128, 0), (147, 1), (143, 1), (145, 1), (131, 1), (129, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hw129_0]⟩ hp hq hsym hr hb
    ·
      rcases two (c 133) with hw133_1 | hw133_1
      ·
        exact h1 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 0), (128, 0), (147, 1), (143, 1), (145, 1), (131, 1), (129, 1), (133, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hw129_0, hw133_1]⟩ hp hq hsym hr hb
      ·
        exact h1 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 0), (128, 0), (147, 1), (143, 1), (145, 1), (131, 1), (129, 1), (133, 1)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hw129_0, hw133_1]⟩ hp hq hsym hr hb
  ·
    have hb0 : c 116 = 1 := hmem (116, 1) (by decide)
    have hb1 : c 117 = 1 := hmem (117, 1) (by decide)
    have hb2 : c 118 = 1 := hmem (118, 1) (by decide)
    have hb3 : c 119 = 1 := hmem (119, 1) (by decide)
    have hb4 : c 114 = 1 := hmem (114, 1) (by decide)
    have hb5 : c 125 = 1 := hmem (125, 1) (by decide)
    have hb6 : c 126 = 0 := hmem (126, 0) (by decide)
    have hb7 : c 128 = 1 := hmem (128, 1) (by decide)
    have hb8 : c 134 = 0 := hmem (134, 0) (by decide)
    have hb9 : c 98 = 0 := hmem (98, 0) (by decide)
    rcases two (c 100) with hw100_0 | hw100_0
    ·
      exact h2 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 0), (128, 1), (134, 0), (98, 0), (100, 0)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hw100_0]⟩ hp hq hsym hr hb
    ·
      exact h2 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 0), (128, 1), (134, 0), (98, 0), (100, 1)], by decide, by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hw100_0]⟩ hp hq hsym hr hb

end OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1
