import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1
import Mathlib

/-! Balanced split of `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1.H4` into 4 CI-safe subsets for p = 115. -/

namespace OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1

/-- Subset 1 of partial colourings for p = 115. -/
def H1 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 115 ≤ p → p ≤ 115 →
    (∃ F ∈ ([
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 0), (96, 0), (132, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 0), (96, 0), (132, 1)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 0), (96, 1), (100, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 0), (96, 1), (100, 1), (108, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 0), (96, 1), (100, 1), (108, 1), (112, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Subset 2 of partial colourings for p = 115. -/
def H2 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 115 ≤ p → p ≤ 115 →
    (∃ F ∈ ([
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 0), (96, 1), (100, 1), (108, 1), (112, 1), (110, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 0), (96, 1), (100, 1), (108, 1), (112, 1), (110, 1), (106, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 0), (96, 1), (100, 1), (108, 1), (112, 1), (110, 1), (106, 1)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 0), (98, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 0), (98, 1), (110, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Subset 3 of partial colourings for p = 115. -/
def H3 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 115 ≤ p → p ≤ 115 →
    (∃ F ∈ ([
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 0), (98, 1), (110, 1), (104, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 0), (98, 1), (110, 1), (104, 1)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 1), (131, 0), (132, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 1), (131, 0), (132, 1), (112, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Subset 4 of partial colourings for p = 115. -/
def H4 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 115 ≤ p → p ≤ 115 →
    (∃ F ∈ ([
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 1), (131, 0), (132, 1), (112, 1)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 1), (131, 1), (110, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 1), (131, 1), (110, 1), (134, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 1), (131, 1), (110, 1), (134, 1)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1.H4 := by
  intro h1 h2 h3 h4 c p hlo hhi hc hp hq hsym hr hb
  have two (b : Fin 2) : b = 0 ∨ b = 1 := by fin_cases b <;> simp
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  rcases two (c 128) with hx_0 | hx_0
  ·
    rcases two (c 96) with hx_1 | hx_1
    ·
      rcases two (c 132) with hx_2 | hx_2
      ·
        refine h1 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 0), (96, 0), (132, 0)], by decide, ?_⟩ hp hq hsym hr hb
        intro q hq'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
        rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hmem (116, 1) (by decide)
        · exact hmem (117, 1) (by decide)
        · exact hmem (118, 1) (by decide)
        · exact hmem (119, 1) (by decide)
        · exact hmem (114, 1) (by decide)
        · exact hmem (125, 1) (by decide)
        · exact hmem (126, 1) (by decide)
        · exact hmem (113, 1) (by decide)
        · exact hmem (127, 1) (by decide)
        · exact hx_0
        · exact hx_1
        · exact hx_2
      ·
        refine h1 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 0), (96, 0), (132, 1)], by decide, ?_⟩ hp hq hsym hr hb
        intro q hq'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
        rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hmem (116, 1) (by decide)
        · exact hmem (117, 1) (by decide)
        · exact hmem (118, 1) (by decide)
        · exact hmem (119, 1) (by decide)
        · exact hmem (114, 1) (by decide)
        · exact hmem (125, 1) (by decide)
        · exact hmem (126, 1) (by decide)
        · exact hmem (113, 1) (by decide)
        · exact hmem (127, 1) (by decide)
        · exact hx_0
        · exact hx_1
        · exact hx_2
    ·
      rcases two (c 100) with hx_2 | hx_2
      ·
        refine h1 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 0), (96, 1), (100, 0)], by decide, ?_⟩ hp hq hsym hr hb
        intro q hq'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
        rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hmem (116, 1) (by decide)
        · exact hmem (117, 1) (by decide)
        · exact hmem (118, 1) (by decide)
        · exact hmem (119, 1) (by decide)
        · exact hmem (114, 1) (by decide)
        · exact hmem (125, 1) (by decide)
        · exact hmem (126, 1) (by decide)
        · exact hmem (113, 1) (by decide)
        · exact hmem (127, 1) (by decide)
        · exact hx_0
        · exact hx_1
        · exact hx_2
      ·
        rcases two (c 108) with hx_3 | hx_3
        ·
          refine h1 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 0), (96, 1), (100, 1), (108, 0)], by decide, ?_⟩ hp hq hsym hr hb
          intro q hq'
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
          rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact hmem (116, 1) (by decide)
          · exact hmem (117, 1) (by decide)
          · exact hmem (118, 1) (by decide)
          · exact hmem (119, 1) (by decide)
          · exact hmem (114, 1) (by decide)
          · exact hmem (125, 1) (by decide)
          · exact hmem (126, 1) (by decide)
          · exact hmem (113, 1) (by decide)
          · exact hmem (127, 1) (by decide)
          · exact hx_0
          · exact hx_1
          · exact hx_2
          · exact hx_3
        ·
          rcases two (c 112) with hx_4 | hx_4
          ·
            refine h1 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 0), (96, 1), (100, 1), (108, 1), (112, 0)], by decide, ?_⟩ hp hq hsym hr hb
            intro q hq'
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
            rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact hmem (116, 1) (by decide)
            · exact hmem (117, 1) (by decide)
            · exact hmem (118, 1) (by decide)
            · exact hmem (119, 1) (by decide)
            · exact hmem (114, 1) (by decide)
            · exact hmem (125, 1) (by decide)
            · exact hmem (126, 1) (by decide)
            · exact hmem (113, 1) (by decide)
            · exact hmem (127, 1) (by decide)
            · exact hx_0
            · exact hx_1
            · exact hx_2
            · exact hx_3
            · exact hx_4
          ·
            rcases two (c 110) with hx_5 | hx_5
            ·
              refine h2 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 0), (96, 1), (100, 1), (108, 1), (112, 1), (110, 0)], by decide, ?_⟩ hp hq hsym hr hb
              intro q hq'
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
              rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact hmem (116, 1) (by decide)
              · exact hmem (117, 1) (by decide)
              · exact hmem (118, 1) (by decide)
              · exact hmem (119, 1) (by decide)
              · exact hmem (114, 1) (by decide)
              · exact hmem (125, 1) (by decide)
              · exact hmem (126, 1) (by decide)
              · exact hmem (113, 1) (by decide)
              · exact hmem (127, 1) (by decide)
              · exact hx_0
              · exact hx_1
              · exact hx_2
              · exact hx_3
              · exact hx_4
              · exact hx_5
            ·
              rcases two (c 106) with hx_6 | hx_6
              ·
                refine h2 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 0), (96, 1), (100, 1), (108, 1), (112, 1), (110, 1), (106, 0)], by decide, ?_⟩ hp hq hsym hr hb
                intro q hq'
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
                rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact hmem (116, 1) (by decide)
                · exact hmem (117, 1) (by decide)
                · exact hmem (118, 1) (by decide)
                · exact hmem (119, 1) (by decide)
                · exact hmem (114, 1) (by decide)
                · exact hmem (125, 1) (by decide)
                · exact hmem (126, 1) (by decide)
                · exact hmem (113, 1) (by decide)
                · exact hmem (127, 1) (by decide)
                · exact hx_0
                · exact hx_1
                · exact hx_2
                · exact hx_3
                · exact hx_4
                · exact hx_5
                · exact hx_6
              ·
                refine h2 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 0), (96, 1), (100, 1), (108, 1), (112, 1), (110, 1), (106, 1)], by decide, ?_⟩ hp hq hsym hr hb
                intro q hq'
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
                rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact hmem (116, 1) (by decide)
                · exact hmem (117, 1) (by decide)
                · exact hmem (118, 1) (by decide)
                · exact hmem (119, 1) (by decide)
                · exact hmem (114, 1) (by decide)
                · exact hmem (125, 1) (by decide)
                · exact hmem (126, 1) (by decide)
                · exact hmem (113, 1) (by decide)
                · exact hmem (127, 1) (by decide)
                · exact hx_0
                · exact hx_1
                · exact hx_2
                · exact hx_3
                · exact hx_4
                · exact hx_5
                · exact hx_6
  ·
    rcases two (c 130) with hx_1 | hx_1
    ·
      rcases two (c 98) with hx_2 | hx_2
      ·
        refine h2 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 0), (98, 0)], by decide, ?_⟩ hp hq hsym hr hb
        intro q hq'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
        rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hmem (116, 1) (by decide)
        · exact hmem (117, 1) (by decide)
        · exact hmem (118, 1) (by decide)
        · exact hmem (119, 1) (by decide)
        · exact hmem (114, 1) (by decide)
        · exact hmem (125, 1) (by decide)
        · exact hmem (126, 1) (by decide)
        · exact hmem (113, 1) (by decide)
        · exact hmem (127, 1) (by decide)
        · exact hx_0
        · exact hx_1
        · exact hx_2
      ·
        rcases two (c 110) with hx_3 | hx_3
        ·
          refine h2 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 0), (98, 1), (110, 0)], by decide, ?_⟩ hp hq hsym hr hb
          intro q hq'
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
          rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact hmem (116, 1) (by decide)
          · exact hmem (117, 1) (by decide)
          · exact hmem (118, 1) (by decide)
          · exact hmem (119, 1) (by decide)
          · exact hmem (114, 1) (by decide)
          · exact hmem (125, 1) (by decide)
          · exact hmem (126, 1) (by decide)
          · exact hmem (113, 1) (by decide)
          · exact hmem (127, 1) (by decide)
          · exact hx_0
          · exact hx_1
          · exact hx_2
          · exact hx_3
        ·
          rcases two (c 104) with hx_4 | hx_4
          ·
            refine h3 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 0), (98, 1), (110, 1), (104, 0)], by decide, ?_⟩ hp hq hsym hr hb
            intro q hq'
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
            rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact hmem (116, 1) (by decide)
            · exact hmem (117, 1) (by decide)
            · exact hmem (118, 1) (by decide)
            · exact hmem (119, 1) (by decide)
            · exact hmem (114, 1) (by decide)
            · exact hmem (125, 1) (by decide)
            · exact hmem (126, 1) (by decide)
            · exact hmem (113, 1) (by decide)
            · exact hmem (127, 1) (by decide)
            · exact hx_0
            · exact hx_1
            · exact hx_2
            · exact hx_3
            · exact hx_4
          ·
            refine h3 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 0), (98, 1), (110, 1), (104, 1)], by decide, ?_⟩ hp hq hsym hr hb
            intro q hq'
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
            rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact hmem (116, 1) (by decide)
            · exact hmem (117, 1) (by decide)
            · exact hmem (118, 1) (by decide)
            · exact hmem (119, 1) (by decide)
            · exact hmem (114, 1) (by decide)
            · exact hmem (125, 1) (by decide)
            · exact hmem (126, 1) (by decide)
            · exact hmem (113, 1) (by decide)
            · exact hmem (127, 1) (by decide)
            · exact hx_0
            · exact hx_1
            · exact hx_2
            · exact hx_3
            · exact hx_4
    ·
      rcases two (c 131) with hx_2 | hx_2
      ·
        rcases two (c 132) with hx_3 | hx_3
        ·
          refine h3 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 1), (131, 0), (132, 0)], by decide, ?_⟩ hp hq hsym hr hb
          intro q hq'
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
          rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact hmem (116, 1) (by decide)
          · exact hmem (117, 1) (by decide)
          · exact hmem (118, 1) (by decide)
          · exact hmem (119, 1) (by decide)
          · exact hmem (114, 1) (by decide)
          · exact hmem (125, 1) (by decide)
          · exact hmem (126, 1) (by decide)
          · exact hmem (113, 1) (by decide)
          · exact hmem (127, 1) (by decide)
          · exact hx_0
          · exact hx_1
          · exact hx_2
          · exact hx_3
        ·
          rcases two (c 112) with hx_4 | hx_4
          ·
            refine h3 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 1), (131, 0), (132, 1), (112, 0)], by decide, ?_⟩ hp hq hsym hr hb
            intro q hq'
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
            rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact hmem (116, 1) (by decide)
            · exact hmem (117, 1) (by decide)
            · exact hmem (118, 1) (by decide)
            · exact hmem (119, 1) (by decide)
            · exact hmem (114, 1) (by decide)
            · exact hmem (125, 1) (by decide)
            · exact hmem (126, 1) (by decide)
            · exact hmem (113, 1) (by decide)
            · exact hmem (127, 1) (by decide)
            · exact hx_0
            · exact hx_1
            · exact hx_2
            · exact hx_3
            · exact hx_4
          ·
            refine h4 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 1), (131, 0), (132, 1), (112, 1)], by decide, ?_⟩ hp hq hsym hr hb
            intro q hq'
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
            rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact hmem (116, 1) (by decide)
            · exact hmem (117, 1) (by decide)
            · exact hmem (118, 1) (by decide)
            · exact hmem (119, 1) (by decide)
            · exact hmem (114, 1) (by decide)
            · exact hmem (125, 1) (by decide)
            · exact hmem (126, 1) (by decide)
            · exact hmem (113, 1) (by decide)
            · exact hmem (127, 1) (by decide)
            · exact hx_0
            · exact hx_1
            · exact hx_2
            · exact hx_3
            · exact hx_4
      ·
        rcases two (c 110) with hx_3 | hx_3
        ·
          refine h4 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 1), (131, 1), (110, 0)], by decide, ?_⟩ hp hq hsym hr hb
          intro q hq'
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
          rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact hmem (116, 1) (by decide)
          · exact hmem (117, 1) (by decide)
          · exact hmem (118, 1) (by decide)
          · exact hmem (119, 1) (by decide)
          · exact hmem (114, 1) (by decide)
          · exact hmem (125, 1) (by decide)
          · exact hmem (126, 1) (by decide)
          · exact hmem (113, 1) (by decide)
          · exact hmem (127, 1) (by decide)
          · exact hx_0
          · exact hx_1
          · exact hx_2
          · exact hx_3
        ·
          rcases two (c 134) with hx_4 | hx_4
          ·
            refine h4 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 1), (131, 1), (110, 1), (134, 0)], by decide, ?_⟩ hp hq hsym hr hb
            intro q hq'
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
            rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact hmem (116, 1) (by decide)
            · exact hmem (117, 1) (by decide)
            · exact hmem (118, 1) (by decide)
            · exact hmem (119, 1) (by decide)
            · exact hmem (114, 1) (by decide)
            · exact hmem (125, 1) (by decide)
            · exact hmem (126, 1) (by decide)
            · exact hmem (113, 1) (by decide)
            · exact hmem (127, 1) (by decide)
            · exact hx_0
            · exact hx_1
            · exact hx_2
            · exact hx_3
            · exact hx_4
          ·
            refine h4 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 1), (126, 1), (113, 1), (127, 1), (128, 1), (130, 1), (131, 1), (110, 1), (134, 1)], by decide, ?_⟩ hp hq hsym hr hb
            intro q hq'
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
            rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact hmem (116, 1) (by decide)
            · exact hmem (117, 1) (by decide)
            · exact hmem (118, 1) (by decide)
            · exact hmem (119, 1) (by decide)
            · exact hmem (114, 1) (by decide)
            · exact hmem (125, 1) (by decide)
            · exact hmem (126, 1) (by decide)
            · exact hmem (113, 1) (by decide)
            · exact hmem (127, 1) (by decide)
            · exact hx_0
            · exact hx_1
            · exact hx_2
            · exact hx_3
            · exact hx_4

end OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1
