import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1
import Mathlib

/-! Balanced split of `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H3` into 4 CI-safe subsets for p = 115. -/

namespace OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1

/-- Subset 1 of partial colourings for p = 115. -/
def H1 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 115 ≤ p → p ≤ 115 →
    (∃ F ∈ ([
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 0), (111, 0), (129, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 0), (111, 0), (129, 1), (89, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 0), (111, 0), (129, 1), (89, 1), (137, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 0), (111, 0), (129, 1), (89, 1), (137, 1), (145, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 0), (111, 0), (129, 1), (89, 1), (137, 1), (145, 1), (153, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 0), (111, 0), (129, 1), (89, 1), (137, 1), (145, 1), (153, 1), (161, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 0), (111, 0), (129, 1), (89, 1), (137, 1), (145, 1), (153, 1), (161, 1)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 0), (111, 1), (129, 0), (151, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 0), (111, 1), (129, 0), (151, 1), (95, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Subset 2 of partial colourings for p = 115. -/
def H2 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 115 ≤ p → p ≤ 115 →
    (∃ F ∈ ([
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 0), (111, 1), (129, 0), (151, 1), (95, 1), (103, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 0), (111, 1), (129, 0), (151, 1), (95, 1), (103, 1), (87, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 0), (111, 1), (129, 0), (151, 1), (95, 1), (103, 1), (87, 1), (79, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 0), (111, 1), (129, 0), (151, 1), (95, 1), (103, 1), (87, 1), (79, 1), (159, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 0), (111, 1), (129, 0), (151, 1), (95, 1), (103, 1), (87, 1), (79, 1), (159, 1)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 0), (111, 1), (129, 1), (102, 0), (138, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 0), (111, 1), (129, 1), (102, 0), (138, 1), (126, 0)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Subset 3 of partial colourings for p = 115. -/
def H3 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 115 ≤ p → p ≤ 115 →
    (∃ F ∈ ([
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 0), (111, 1), (129, 1), (102, 0), (138, 1), (126, 1)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 0), (111, 1), (129, 1), (102, 1), (126, 0), (99, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 0), (111, 1), (129, 1), (102, 1), (126, 0), (99, 1), (87, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 0), (111, 1), (129, 1), (102, 1), (126, 0), (99, 1), (87, 1), (81, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 0), (111, 1), (129, 1), (102, 1), (126, 0), (99, 1), (87, 1), (81, 1)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

/-- Subset 4 of partial colourings for p = 115. -/
def H4 : Prop :=
  ∀ c : ℕ → Fin 2, ∀ p : ℕ, 115 ≤ p → p ≤ 115 →
    (∃ F ∈ ([
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 0), (111, 1), (129, 1), (102, 1), (126, 1), (108, 0), (138, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 0), (111, 1), (129, 1), (102, 1), (126, 1), (108, 0), (138, 1)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 0), (111, 1), (129, 1), (102, 1), (126, 1), (108, 1), (132, 0)],
      [(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 0), (111, 1), (129, 1), (102, 1), (126, 1), (108, 1), (132, 1)]] : List (List (ℕ × Fin 2))), ∀ q ∈ F, c q.1 = q.2) →
    c p = 0 → c (239 - p) = 1 →
    (∀ z : ℕ, p < z → z ≤ 119 → c (239 - z) = c z) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1.H3 := by
  intro h1 h2 h3 h4 c p hlo hhi hc hp hq hsym hr hb
  have two (b : Fin 2) : b = 0 ∨ b = 1 := by fin_cases b <;> simp
  obtain ⟨F, hF, hmem⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  rcases two (c 111) with hx_0 | hx_0
  ·
    rcases two (c 129) with hx_1 | hx_1
    ·
      refine h1 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 0), (111, 0), (129, 0)], by decide, ?_⟩ hp hq hsym hr hb
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hmem (116, 1) (by decide)
      · exact hmem (117, 1) (by decide)
      · exact hmem (118, 1) (by decide)
      · exact hmem (119, 1) (by decide)
      · exact hmem (114, 1) (by decide)
      · exact hmem (125, 0) (by decide)
      · exact hx_0
      · exact hx_1
    ·
      rcases two (c 89) with hx_2 | hx_2
      ·
        refine h1 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 0), (111, 0), (129, 1), (89, 0)], by decide, ?_⟩ hp hq hsym hr hb
        intro q hq'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
        rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hmem (116, 1) (by decide)
        · exact hmem (117, 1) (by decide)
        · exact hmem (118, 1) (by decide)
        · exact hmem (119, 1) (by decide)
        · exact hmem (114, 1) (by decide)
        · exact hmem (125, 0) (by decide)
        · exact hx_0
        · exact hx_1
        · exact hx_2
      ·
        rcases two (c 137) with hx_3 | hx_3
        ·
          refine h1 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 0), (111, 0), (129, 1), (89, 1), (137, 0)], by decide, ?_⟩ hp hq hsym hr hb
          intro q hq'
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
          rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact hmem (116, 1) (by decide)
          · exact hmem (117, 1) (by decide)
          · exact hmem (118, 1) (by decide)
          · exact hmem (119, 1) (by decide)
          · exact hmem (114, 1) (by decide)
          · exact hmem (125, 0) (by decide)
          · exact hx_0
          · exact hx_1
          · exact hx_2
          · exact hx_3
        ·
          rcases two (c 145) with hx_4 | hx_4
          ·
            refine h1 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 0), (111, 0), (129, 1), (89, 1), (137, 1), (145, 0)], by decide, ?_⟩ hp hq hsym hr hb
            intro q hq'
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
            rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact hmem (116, 1) (by decide)
            · exact hmem (117, 1) (by decide)
            · exact hmem (118, 1) (by decide)
            · exact hmem (119, 1) (by decide)
            · exact hmem (114, 1) (by decide)
            · exact hmem (125, 0) (by decide)
            · exact hx_0
            · exact hx_1
            · exact hx_2
            · exact hx_3
            · exact hx_4
          ·
            rcases two (c 153) with hx_5 | hx_5
            ·
              refine h1 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 0), (111, 0), (129, 1), (89, 1), (137, 1), (145, 1), (153, 0)], by decide, ?_⟩ hp hq hsym hr hb
              intro q hq'
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
              rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact hmem (116, 1) (by decide)
              · exact hmem (117, 1) (by decide)
              · exact hmem (118, 1) (by decide)
              · exact hmem (119, 1) (by decide)
              · exact hmem (114, 1) (by decide)
              · exact hmem (125, 0) (by decide)
              · exact hx_0
              · exact hx_1
              · exact hx_2
              · exact hx_3
              · exact hx_4
              · exact hx_5
            ·
              rcases two (c 161) with hx_6 | hx_6
              ·
                refine h1 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 0), (111, 0), (129, 1), (89, 1), (137, 1), (145, 1), (153, 1), (161, 0)], by decide, ?_⟩ hp hq hsym hr hb
                intro q hq'
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
                rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact hmem (116, 1) (by decide)
                · exact hmem (117, 1) (by decide)
                · exact hmem (118, 1) (by decide)
                · exact hmem (119, 1) (by decide)
                · exact hmem (114, 1) (by decide)
                · exact hmem (125, 0) (by decide)
                · exact hx_0
                · exact hx_1
                · exact hx_2
                · exact hx_3
                · exact hx_4
                · exact hx_5
                · exact hx_6
              ·
                refine h1 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 0), (111, 0), (129, 1), (89, 1), (137, 1), (145, 1), (153, 1), (161, 1)], by decide, ?_⟩ hp hq hsym hr hb
                intro q hq'
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
                rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact hmem (116, 1) (by decide)
                · exact hmem (117, 1) (by decide)
                · exact hmem (118, 1) (by decide)
                · exact hmem (119, 1) (by decide)
                · exact hmem (114, 1) (by decide)
                · exact hmem (125, 0) (by decide)
                · exact hx_0
                · exact hx_1
                · exact hx_2
                · exact hx_3
                · exact hx_4
                · exact hx_5
                · exact hx_6
  ·
    rcases two (c 129) with hx_1 | hx_1
    ·
      rcases two (c 151) with hx_2 | hx_2
      ·
        refine h1 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 0), (111, 1), (129, 0), (151, 0)], by decide, ?_⟩ hp hq hsym hr hb
        intro q hq'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
        rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hmem (116, 1) (by decide)
        · exact hmem (117, 1) (by decide)
        · exact hmem (118, 1) (by decide)
        · exact hmem (119, 1) (by decide)
        · exact hmem (114, 1) (by decide)
        · exact hmem (125, 0) (by decide)
        · exact hx_0
        · exact hx_1
        · exact hx_2
      ·
        rcases two (c 95) with hx_3 | hx_3
        ·
          refine h1 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 0), (111, 1), (129, 0), (151, 1), (95, 0)], by decide, ?_⟩ hp hq hsym hr hb
          intro q hq'
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
          rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact hmem (116, 1) (by decide)
          · exact hmem (117, 1) (by decide)
          · exact hmem (118, 1) (by decide)
          · exact hmem (119, 1) (by decide)
          · exact hmem (114, 1) (by decide)
          · exact hmem (125, 0) (by decide)
          · exact hx_0
          · exact hx_1
          · exact hx_2
          · exact hx_3
        ·
          rcases two (c 103) with hx_4 | hx_4
          ·
            refine h2 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 0), (111, 1), (129, 0), (151, 1), (95, 1), (103, 0)], by decide, ?_⟩ hp hq hsym hr hb
            intro q hq'
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
            rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact hmem (116, 1) (by decide)
            · exact hmem (117, 1) (by decide)
            · exact hmem (118, 1) (by decide)
            · exact hmem (119, 1) (by decide)
            · exact hmem (114, 1) (by decide)
            · exact hmem (125, 0) (by decide)
            · exact hx_0
            · exact hx_1
            · exact hx_2
            · exact hx_3
            · exact hx_4
          ·
            rcases two (c 87) with hx_5 | hx_5
            ·
              refine h2 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 0), (111, 1), (129, 0), (151, 1), (95, 1), (103, 1), (87, 0)], by decide, ?_⟩ hp hq hsym hr hb
              intro q hq'
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
              rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact hmem (116, 1) (by decide)
              · exact hmem (117, 1) (by decide)
              · exact hmem (118, 1) (by decide)
              · exact hmem (119, 1) (by decide)
              · exact hmem (114, 1) (by decide)
              · exact hmem (125, 0) (by decide)
              · exact hx_0
              · exact hx_1
              · exact hx_2
              · exact hx_3
              · exact hx_4
              · exact hx_5
            ·
              rcases two (c 79) with hx_6 | hx_6
              ·
                refine h2 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 0), (111, 1), (129, 0), (151, 1), (95, 1), (103, 1), (87, 1), (79, 0)], by decide, ?_⟩ hp hq hsym hr hb
                intro q hq'
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
                rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact hmem (116, 1) (by decide)
                · exact hmem (117, 1) (by decide)
                · exact hmem (118, 1) (by decide)
                · exact hmem (119, 1) (by decide)
                · exact hmem (114, 1) (by decide)
                · exact hmem (125, 0) (by decide)
                · exact hx_0
                · exact hx_1
                · exact hx_2
                · exact hx_3
                · exact hx_4
                · exact hx_5
                · exact hx_6
              ·
                rcases two (c 159) with hx_7 | hx_7
                ·
                  refine h2 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 0), (111, 1), (129, 0), (151, 1), (95, 1), (103, 1), (87, 1), (79, 1), (159, 0)], by decide, ?_⟩ hp hq hsym hr hb
                  intro q hq'
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
                  rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · exact hmem (116, 1) (by decide)
                  · exact hmem (117, 1) (by decide)
                  · exact hmem (118, 1) (by decide)
                  · exact hmem (119, 1) (by decide)
                  · exact hmem (114, 1) (by decide)
                  · exact hmem (125, 0) (by decide)
                  · exact hx_0
                  · exact hx_1
                  · exact hx_2
                  · exact hx_3
                  · exact hx_4
                  · exact hx_5
                  · exact hx_6
                  · exact hx_7
                ·
                  refine h2 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 0), (111, 1), (129, 0), (151, 1), (95, 1), (103, 1), (87, 1), (79, 1), (159, 1)], by decide, ?_⟩ hp hq hsym hr hb
                  intro q hq'
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
                  rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · exact hmem (116, 1) (by decide)
                  · exact hmem (117, 1) (by decide)
                  · exact hmem (118, 1) (by decide)
                  · exact hmem (119, 1) (by decide)
                  · exact hmem (114, 1) (by decide)
                  · exact hmem (125, 0) (by decide)
                  · exact hx_0
                  · exact hx_1
                  · exact hx_2
                  · exact hx_3
                  · exact hx_4
                  · exact hx_5
                  · exact hx_6
                  · exact hx_7
    ·
      rcases two (c 102) with hx_2 | hx_2
      ·
        rcases two (c 138) with hx_3 | hx_3
        ·
          refine h2 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 0), (111, 1), (129, 1), (102, 0), (138, 0)], by decide, ?_⟩ hp hq hsym hr hb
          intro q hq'
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
          rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact hmem (116, 1) (by decide)
          · exact hmem (117, 1) (by decide)
          · exact hmem (118, 1) (by decide)
          · exact hmem (119, 1) (by decide)
          · exact hmem (114, 1) (by decide)
          · exact hmem (125, 0) (by decide)
          · exact hx_0
          · exact hx_1
          · exact hx_2
          · exact hx_3
        ·
          rcases two (c 126) with hx_4 | hx_4
          ·
            refine h2 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 0), (111, 1), (129, 1), (102, 0), (138, 1), (126, 0)], by decide, ?_⟩ hp hq hsym hr hb
            intro q hq'
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
            rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact hmem (116, 1) (by decide)
            · exact hmem (117, 1) (by decide)
            · exact hmem (118, 1) (by decide)
            · exact hmem (119, 1) (by decide)
            · exact hmem (114, 1) (by decide)
            · exact hmem (125, 0) (by decide)
            · exact hx_0
            · exact hx_1
            · exact hx_2
            · exact hx_3
            · exact hx_4
          ·
            refine h3 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 0), (111, 1), (129, 1), (102, 0), (138, 1), (126, 1)], by decide, ?_⟩ hp hq hsym hr hb
            intro q hq'
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
            rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact hmem (116, 1) (by decide)
            · exact hmem (117, 1) (by decide)
            · exact hmem (118, 1) (by decide)
            · exact hmem (119, 1) (by decide)
            · exact hmem (114, 1) (by decide)
            · exact hmem (125, 0) (by decide)
            · exact hx_0
            · exact hx_1
            · exact hx_2
            · exact hx_3
            · exact hx_4
      ·
        rcases two (c 126) with hx_3 | hx_3
        ·
          rcases two (c 99) with hx_4 | hx_4
          ·
            refine h3 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 0), (111, 1), (129, 1), (102, 1), (126, 0), (99, 0)], by decide, ?_⟩ hp hq hsym hr hb
            intro q hq'
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
            rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact hmem (116, 1) (by decide)
            · exact hmem (117, 1) (by decide)
            · exact hmem (118, 1) (by decide)
            · exact hmem (119, 1) (by decide)
            · exact hmem (114, 1) (by decide)
            · exact hmem (125, 0) (by decide)
            · exact hx_0
            · exact hx_1
            · exact hx_2
            · exact hx_3
            · exact hx_4
          ·
            rcases two (c 87) with hx_5 | hx_5
            ·
              refine h3 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 0), (111, 1), (129, 1), (102, 1), (126, 0), (99, 1), (87, 0)], by decide, ?_⟩ hp hq hsym hr hb
              intro q hq'
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
              rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact hmem (116, 1) (by decide)
              · exact hmem (117, 1) (by decide)
              · exact hmem (118, 1) (by decide)
              · exact hmem (119, 1) (by decide)
              · exact hmem (114, 1) (by decide)
              · exact hmem (125, 0) (by decide)
              · exact hx_0
              · exact hx_1
              · exact hx_2
              · exact hx_3
              · exact hx_4
              · exact hx_5
            ·
              rcases two (c 81) with hx_6 | hx_6
              ·
                refine h3 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 0), (111, 1), (129, 1), (102, 1), (126, 0), (99, 1), (87, 1), (81, 0)], by decide, ?_⟩ hp hq hsym hr hb
                intro q hq'
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
                rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact hmem (116, 1) (by decide)
                · exact hmem (117, 1) (by decide)
                · exact hmem (118, 1) (by decide)
                · exact hmem (119, 1) (by decide)
                · exact hmem (114, 1) (by decide)
                · exact hmem (125, 0) (by decide)
                · exact hx_0
                · exact hx_1
                · exact hx_2
                · exact hx_3
                · exact hx_4
                · exact hx_5
                · exact hx_6
              ·
                refine h3 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 0), (111, 1), (129, 1), (102, 1), (126, 0), (99, 1), (87, 1), (81, 1)], by decide, ?_⟩ hp hq hsym hr hb
                intro q hq'
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
                rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact hmem (116, 1) (by decide)
                · exact hmem (117, 1) (by decide)
                · exact hmem (118, 1) (by decide)
                · exact hmem (119, 1) (by decide)
                · exact hmem (114, 1) (by decide)
                · exact hmem (125, 0) (by decide)
                · exact hx_0
                · exact hx_1
                · exact hx_2
                · exact hx_3
                · exact hx_4
                · exact hx_5
                · exact hx_6
        ·
          rcases two (c 108) with hx_4 | hx_4
          ·
            rcases two (c 138) with hx_5 | hx_5
            ·
              refine h4 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 0), (111, 1), (129, 1), (102, 1), (126, 1), (108, 0), (138, 0)], by decide, ?_⟩ hp hq hsym hr hb
              intro q hq'
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
              rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact hmem (116, 1) (by decide)
              · exact hmem (117, 1) (by decide)
              · exact hmem (118, 1) (by decide)
              · exact hmem (119, 1) (by decide)
              · exact hmem (114, 1) (by decide)
              · exact hmem (125, 0) (by decide)
              · exact hx_0
              · exact hx_1
              · exact hx_2
              · exact hx_3
              · exact hx_4
              · exact hx_5
            ·
              refine h4 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 0), (111, 1), (129, 1), (102, 1), (126, 1), (108, 0), (138, 1)], by decide, ?_⟩ hp hq hsym hr hb
              intro q hq'
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
              rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact hmem (116, 1) (by decide)
              · exact hmem (117, 1) (by decide)
              · exact hmem (118, 1) (by decide)
              · exact hmem (119, 1) (by decide)
              · exact hmem (114, 1) (by decide)
              · exact hmem (125, 0) (by decide)
              · exact hx_0
              · exact hx_1
              · exact hx_2
              · exact hx_3
              · exact hx_4
              · exact hx_5
          ·
            rcases two (c 132) with hx_5 | hx_5
            ·
              refine h4 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 0), (111, 1), (129, 1), (102, 1), (126, 1), (108, 1), (132, 0)], by decide, ?_⟩ hp hq hsym hr hb
              intro q hq'
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
              rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact hmem (116, 1) (by decide)
              · exact hmem (117, 1) (by decide)
              · exact hmem (118, 1) (by decide)
              · exact hmem (119, 1) (by decide)
              · exact hmem (114, 1) (by decide)
              · exact hmem (125, 0) (by decide)
              · exact hx_0
              · exact hx_1
              · exact hx_2
              · exact hx_3
              · exact hx_4
              · exact hx_5
            ·
              refine h4 c p hlo hhi ⟨[(116, 1), (117, 1), (118, 1), (119, 1), (114, 1), (125, 0), (111, 1), (129, 1), (102, 1), (126, 1), (108, 1), (132, 1)], by decide, ?_⟩ hp hq hsym hr hb
              intro q hq'
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
              rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact hmem (116, 1) (by decide)
              · exact hmem (117, 1) (by decide)
              · exact hmem (118, 1) (by decide)
              · exact hmem (119, 1) (by decide)
              · exact hmem (114, 1) (by decide)
              · exact hmem (125, 0) (by decide)
              · exact hx_0
              · exact hx_1
              · exact hx_2
              · exact hx_3
              · exact hx_4
              · exact hx_5

end OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1
