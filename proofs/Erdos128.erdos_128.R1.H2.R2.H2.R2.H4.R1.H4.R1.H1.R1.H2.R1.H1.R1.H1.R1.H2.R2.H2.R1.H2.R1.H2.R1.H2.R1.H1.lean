-- Credit: @bigdegenenergy, https://erdosproblems.com/128
-- Arithmetic proof adapted from Gemini Neon.
import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1
private theorem small282 :
    ∀ (a b : ℕ) (s : Fin 7 → ℕ),
      a + b = 12 → a ≤ b → 5 ≤ a → b ≤ 7 →
      (∀ i, 0 < s i) → (∑ i, s i) = 11 →
      2 ≤ s 0 → 2 ≤ s 1 →
      (∀ i, b + s (i - 1) + s (i + 1) + (if s i = 1 then 1 else 0) ≤ 11) →
      let d (i : Fin 7) := s (i - 1) + s (i + 1)
      (a = 5 ∧ 16 ≤ d 0 + d 1 + d 2 + d 4 + d 5) ∨
      (a = 6 ∧ (12 ≤ d 0 + d 2 + d 3 + d 5 ∨ 14 ≤ d 1 + d 2 + d 4 + d 6)) := by
  intro a b s hab hle ha hb hpos hsum hs0 hs1 hcond
  rw [Fin.sum_univ_seven] at hsum
  have h0 := hpos 0
  have h1 := hpos 1
  have h2 := hpos 2
  have h3 := hpos 3
  have h4 := hpos 4
  have h5 := hpos 5
  have h6 := hpos 6
  have hc3 : b + s 2 + s 4 + (if s 3 = 1 then 1 else 0) ≤ 11 := hcond 3
  have hc6 : b + s 5 + s 0 + (if s 6 = 1 then 1 else 0) ≤ 11 := hcond 6
  change (a = 5 ∧ 16 ≤ (s 6 + s 1) + (s 0 + s 2) + (s 1 + s 3) + (s 3 + s 5) + (s 4 + s 6)) ∨
    (a = 6 ∧ (12 ≤ (s 6 + s 1) + (s 1 + s 3) + (s 2 + s 4) + (s 4 + s 6) ∨
              14 ≤ (s 0 + s 2) + (s 1 + s 3) + (s 3 + s 5) + (s 5 + s 0)))
  split_ifs at hc3 hc6 <;> omega

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.H1 := small282
