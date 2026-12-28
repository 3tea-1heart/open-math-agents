import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1

/-!
Split H2 on c 1000.
-/

namespace OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1

def H1 : Prop :=
  ∀ c : ℕ → Bool, c 1000 = true → (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    (∀ q ∈ ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] : List (ℕ × Bool)), c q.1 = q.2) →
    (∃ F ∈ ([
      [(120,false),(122,false),(114,false),(124,true),(108,true),(130,true),(91,true)],
      [(120,false),(122,false),(114,false),(124,true),(108,true),(130,true),(91,false),(101,true)],
      [(120,false),(122,false),(114,false),(124,true),(108,true),(130,false),(134,false),(98,false),(132,true),(146,true)],
      [(120,false),(122,false),(114,false),(124,true),(108,false),(129,false),(123,true),(132,true)],
      [(120,false),(122,false),(114,false),(124,true),(108,false),(129,false),(123,true),(132,false),(102,true)],
      [(120,false),(122,false),(114,false),(124,true),(108,false),(129,false),(123,true),(132,false),(102,false),(144,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

def H2 : Prop :=
  ∀ c : ℕ → Bool, c 1000 = false → (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    (∀ q ∈ ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] : List (ℕ × Bool)), c q.1 = q.2) →
    (∃ F ∈ ([
      [(120,false),(122,false),(114,false),(124,true),(108,true),(130,true),(91,true)],
      [(120,false),(122,false),(114,false),(124,true),(108,true),(130,true),(91,false),(101,true)],
      [(120,false),(122,false),(114,false),(124,true),(108,true),(130,false),(134,false),(98,false),(132,true),(146,true)],
      [(120,false),(122,false),(114,false),(124,true),(108,false),(129,false),(123,true),(132,true)],
      [(120,false),(122,false),(114,false),(124,true),(108,false),(129,false),(123,true),(132,false),(102,true)],
      [(120,false),(122,false),(114,false),(124,true),(108,false),(129,false),(123,true),(132,false),(102,false),(144,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

theorem main : H1 → H2 → OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1.H2 := by
  intro h1 h2 c
  cases h : c 1000
  · exact h2 c h
  · exact h1 c h

end OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1
