import OMAReductions.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1

/-!
Split H4 on c 1000.
-/

namespace OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1

def H1 : Prop :=
  ∀ c : ℕ → Bool, c 1000 = true → (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    c 110 = true → c 127 = false → c 112 = false → c 125 = false → c 126 = !(c 111) →
    (∃ F ∈ ([
      [(111,true),(120,false),(117,false),(121,false),(122,false),(128,false),(124,false),(123,false),(119,true),(130,true),(93,true)],
      [(111,true),(120,false),(117,false),(121,false),(122,false),(128,false),(124,false),(123,false),(119,false),(118,true)],
      [(111,false),(120,false),(116,false),(124,false),(130,false),(106,false),(136,true),(100,true),(132,true),(119,true),(137,true)],
      [(111,false),(120,false),(116,false),(124,false),(130,false),(106,false),(136,true),(100,true),(132,false),(137,true)],
      [(111,false),(120,false),(116,false),(124,false),(130,false),(106,false),(136,true),(100,true),(132,false),(137,false),(117,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

def H2 : Prop :=
  ∀ c : ℕ → Bool, c 1000 = false → (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    c 110 = true → c 127 = false → c 112 = false → c 125 = false → c 126 = !(c 111) →
    (∃ F ∈ ([
      [(111,true),(120,false),(117,false),(121,false),(122,false),(128,false),(124,false),(123,false),(119,true),(130,true),(93,true)],
      [(111,true),(120,false),(117,false),(121,false),(122,false),(128,false),(124,false),(123,false),(119,false),(118,true)],
      [(111,false),(120,false),(116,false),(124,false),(130,false),(106,false),(136,true),(100,true),(132,true),(119,true),(137,true)],
      [(111,false),(120,false),(116,false),(124,false),(130,false),(106,false),(136,true),(100,true),(132,false),(137,true)],
      [(111,false),(120,false),(116,false),(124,false),(130,false),(106,false),(136,true),(100,true),(132,false),(137,false),(117,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

theorem main : H1 → H2 → OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H4 := by
  intro h1 h2 c
  cases h : c 1000
  · exact h2 c h
  · exact h1 c h

end OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1
