import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1
import Mathlib

/-! Balanced split of `Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H2.R1.H3` into 4 CI-safe subsets for W(3, 17). -/

namespace OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R2

/-- Subset 1 of partial colourings for W(3, 17). -/
def H1 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(100,false),(128,true),(136,false),(137,false),(138,true),(139,false),(140,true),(141,false),(150,true),(178,false),(278,false),(124,false),(154,true),(121,true)],
      [(100,false),(128,true),(136,false),(137,false),(138,true),(139,false),(140,true),(141,false),(150,true),(178,false),(278,false),(124,false),(154,false),(112,false),(166,true)]] : List (List (ℕ × Bool))),
      ∀ q ∈ F, c q.1 = q.2) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Subset 2 of partial colourings for W(3, 17). -/
def H2 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(100,false),(128,true),(136,false),(137,false),(138,true),(139,false),(140,true),(141,false),(150,true),(178,false),(278,false),(124,true),(166,true)],
      [(100,false),(128,true),(136,false),(137,false),(138,true),(139,false),(140,true),(141,false),(150,true),(178,false),(278,false),(124,true),(166,false)]] : List (List (ℕ × Bool))),
      ∀ q ∈ F, c q.1 = q.2) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Subset 3 of partial colourings for W(3, 17). -/
def H3 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(100,false),(128,true),(136,false),(137,false),(138,true),(139,false),(140,true),(141,false),(150,true),(178,false),(278,false),(124,false),(154,false),(112,true),(151,true)],
      [(100,false),(128,true),(136,false),(137,false),(138,true),(139,false),(140,true),(141,false),(150,true),(178,false),(278,false),(124,false),(154,false),(112,false),(166,false)]] : List (List (ℕ × Bool))),
      ∀ q ∈ F, c q.1 = q.2) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- Subset 4 of partial colourings for W(3, 17). -/
def H4 : Prop :=
  ∀ c : ℕ → Bool, (∃ F ∈ ([
      [(100,false),(128,true),(136,false),(137,false),(138,true),(139,false),(140,true),(141,false),(150,true),(178,false),(278,false),(124,false),(154,true),(121,false)],
      [(100,false),(128,true),(136,false),(137,false),(138,true),(139,false),(140,true),(141,false),(150,true),(178,false),(278,false),(124,false),(154,false),(112,true),(151,false)]] : List (List (ℕ × Bool))),
      ∀ q ∈ F, c q.1 = q.2) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4 c h137 h178 h100 hIn hC h278 havoid
  have h128 : c 128 = true := hIn.1
  have h150 : c 150 = true := hIn.2.1
  have h136 : c 136 = false := by
    cases h : c 136
    · rfl
    · exfalso; have := hC.2.2.1 h; omega
  have h141 : c 141 = false := hC.1.symm.trans h136
  have h140 : c 140 = true := by
    have hne : c 137 ≠ c 140 := hC.2.1 1 (by omega)
    cases h : c 140
    · exfalso; exact hne (h137.trans h.symm)
    · rfl
  have h139 : c 139 = false := by
    cases h : c 139
    · rfl
    · exfalso
      refine havoid true 128 11 (by omega) (by decide) ?_
      intro t ht
      have : t = 0 ∨ t = 1 ∨ t = 2 := by simp at ht; omega
      rcases this with rfl | rfl | rfl
      · simpa using h128
      · simpa using h
      · simpa using h150
  have h138 : c 138 = true := by
    have hne : c 138 ≠ c 139 := hC.2.1 0 (by omega)
    cases h : c 138
    · exfalso; exact hne (h.trans h139.symm)
    · rfl
  cases hx_0 : c 124 with
  | true =>
    cases hx_1 : c 166 with
    | true =>
      refine h2 c ⟨[(100,false),(128,true),(136,false),(137,false),(138,true),(139,false),(140,true),(141,false),(150,true),(178,false),(278,false),(124,true),(166,true)], by decide, ?_⟩ havoid
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h100
      · exact h128
      · exact h136
      · exact h137
      · exact h138
      · exact h139
      · exact h140
      · exact h141
      · exact h150
      · exact h178
      · exact h278
      · exact hx_0
      · exact hx_1
    | false =>
      refine h2 c ⟨[(100,false),(128,true),(136,false),(137,false),(138,true),(139,false),(140,true),(141,false),(150,true),(178,false),(278,false),(124,true),(166,false)], by decide, ?_⟩ havoid
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h100
      · exact h128
      · exact h136
      · exact h137
      · exact h138
      · exact h139
      · exact h140
      · exact h141
      · exact h150
      · exact h178
      · exact h278
      · exact hx_0
      · exact hx_1
  | false =>
    cases hx_1 : c 154 with
    | true =>
      cases hx_2 : c 121 with
      | true =>
        refine h1 c ⟨[(100,false),(128,true),(136,false),(137,false),(138,true),(139,false),(140,true),(141,false),(150,true),(178,false),(278,false),(124,false),(154,true),(121,true)], by decide, ?_⟩ havoid
        intro q hq'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
        rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact h100
        · exact h128
        · exact h136
        · exact h137
        · exact h138
        · exact h139
        · exact h140
        · exact h141
        · exact h150
        · exact h178
        · exact h278
        · exact hx_0
        · exact hx_1
        · exact hx_2
      | false =>
        refine h4 c ⟨[(100,false),(128,true),(136,false),(137,false),(138,true),(139,false),(140,true),(141,false),(150,true),(178,false),(278,false),(124,false),(154,true),(121,false)], by decide, ?_⟩ havoid
        intro q hq'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
        rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact h100
        · exact h128
        · exact h136
        · exact h137
        · exact h138
        · exact h139
        · exact h140
        · exact h141
        · exact h150
        · exact h178
        · exact h278
        · exact hx_0
        · exact hx_1
        · exact hx_2
    | false =>
      cases hx_2 : c 112 with
      | true =>
        cases hx_3 : c 151 with
        | true =>
          refine h3 c ⟨[(100,false),(128,true),(136,false),(137,false),(138,true),(139,false),(140,true),(141,false),(150,true),(178,false),(278,false),(124,false),(154,false),(112,true),(151,true)], by decide, ?_⟩ havoid
          intro q hq'
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
          rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact h100
          · exact h128
          · exact h136
          · exact h137
          · exact h138
          · exact h139
          · exact h140
          · exact h141
          · exact h150
          · exact h178
          · exact h278
          · exact hx_0
          · exact hx_1
          · exact hx_2
          · exact hx_3
        | false =>
          refine h4 c ⟨[(100,false),(128,true),(136,false),(137,false),(138,true),(139,false),(140,true),(141,false),(150,true),(178,false),(278,false),(124,false),(154,false),(112,true),(151,false)], by decide, ?_⟩ havoid
          intro q hq'
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
          rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact h100
          · exact h128
          · exact h136
          · exact h137
          · exact h138
          · exact h139
          · exact h140
          · exact h141
          · exact h150
          · exact h178
          · exact h278
          · exact hx_0
          · exact hx_1
          · exact hx_2
          · exact hx_3
      | false =>
        cases hx_3 : c 166 with
        | true =>
          refine h1 c ⟨[(100,false),(128,true),(136,false),(137,false),(138,true),(139,false),(140,true),(141,false),(150,true),(178,false),(278,false),(124,false),(154,false),(112,false),(166,true)], by decide, ?_⟩ havoid
          intro q hq'
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
          rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact h100
          · exact h128
          · exact h136
          · exact h137
          · exact h138
          · exact h139
          · exact h140
          · exact h141
          · exact h150
          · exact h178
          · exact h278
          · exact hx_0
          · exact hx_1
          · exact hx_2
          · exact hx_3
        | false =>
          refine h3 c ⟨[(100,false),(128,true),(136,false),(137,false),(138,true),(139,false),(140,true),(141,false),(150,true),(178,false),(278,false),(124,false),(154,false),(112,false),(166,false)], by decide, ?_⟩ havoid
          intro q hq'
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
          rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact h100
          · exact h128
          · exact h136
          · exact h137
          · exact h138
          · exact h139
          · exact h140
          · exact h141
          · exact h150
          · exact h178
          · exact h278
          · exact hx_0
          · exact hx_1
          · exact hx_2
          · exact hx_3

end OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R2
