import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1

/-!
Split H1 on c 1000.
-/

namespace OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1

def H1 : Prop :=
  ∀ c : ℕ → Bool, c 1000 = true → (∃ F ∈ ([
      [(128, false), (129, true), (138, false), (139, false), (149, true), (150, true), (278, false), (143, false), (135, false), (133, false), (145, false), (118, false), (123, false), (113, false), (153, true), (98, false), (103, true), (131, false), (163, false)],
      [(128, false), (129, true), (138, false), (139, false), (149, true), (150, true), (278, false), (143, false), (135, false), (133, false), (145, false), (118, false), (123, false), (113, false), (153, true), (98, false), (103, false)],
      [(128, false), (129, true), (138, false), (139, false), (149, true), (150, true), (278, false), (143, false), (135, false), (133, false), (145, false), (118, false), (123, false), (113, false), (153, false), (158, true)],
      [(128, false), (129, true), (138, false), (139, false), (149, true), (150, true), (278, false), (143, false), (135, false), (133, false), (145, false), (118, false), (123, false), (113, false), (153, false), (158, false), (163, true), (98, true)],
      [(128, false), (129, true), (138, false), (139, false), (149, true), (150, true), (278, false), (143, false), (135, false), (133, false), (145, false), (118, false), (123, false), (113, false), (153, false), (158, false), (163, true), (98, false), (103, true), (141, true)],
      [(128, false), (129, true), (138, false), (139, false), (149, true), (150, true), (278, false), (143, false), (135, false), (133, false), (145, false), (118, false), (123, false), (113, false), (153, false), (158, false), (163, true), (98, false), (103, true), (141, false), (144, true)]] : List (List (ℕ × Bool))),
      ∀ q ∈ F, c q.1 = q.2) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

def H2 : Prop :=
  ∀ c : ℕ → Bool, c 1000 = false → (∃ F ∈ ([
      [(128, false), (129, true), (138, false), (139, false), (149, true), (150, true), (278, false), (143, false), (135, false), (133, false), (145, false), (118, false), (123, false), (113, false), (153, true), (98, false), (103, true), (131, false), (163, false)],
      [(128, false), (129, true), (138, false), (139, false), (149, true), (150, true), (278, false), (143, false), (135, false), (133, false), (145, false), (118, false), (123, false), (113, false), (153, true), (98, false), (103, false)],
      [(128, false), (129, true), (138, false), (139, false), (149, true), (150, true), (278, false), (143, false), (135, false), (133, false), (145, false), (118, false), (123, false), (113, false), (153, false), (158, true)],
      [(128, false), (129, true), (138, false), (139, false), (149, true), (150, true), (278, false), (143, false), (135, false), (133, false), (145, false), (118, false), (123, false), (113, false), (153, false), (158, false), (163, true), (98, true)],
      [(128, false), (129, true), (138, false), (139, false), (149, true), (150, true), (278, false), (143, false), (135, false), (133, false), (145, false), (118, false), (123, false), (113, false), (153, false), (158, false), (163, true), (98, false), (103, true), (141, true)],
      [(128, false), (129, true), (138, false), (139, false), (149, true), (150, true), (278, false), (143, false), (135, false), (133, false), (145, false), (118, false), (123, false), (113, false), (153, false), (158, false), (163, true), (98, false), (103, true), (141, false), (144, true)]] : List (List (ℕ × Bool))),
      ∀ q ∈ F, c q.1 = q.2) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

theorem main : H1 → H2 → OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro h1 h2 c
  cases h : c 1000
  · exact h2 c h
  · exact h1 c h

end OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1
