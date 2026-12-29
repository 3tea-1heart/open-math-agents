import OMAReductions.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1

/-!
Split H4 on c 1000.
-/

namespace OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1

def H1 : Prop :=
  ∀ c : ℕ → Bool, c 1000 = true → (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    c 110 = true → c 127 = false → c 112 = false → c 125 = false → c 126 = !(c 111) →
    (∃ F ∈ ([
      [(111,false),(120,false),(116,false),(124,true),(102,false),(104,false),(136,false),(152,true),(108,false),(92,false),(88,false),(84,false),(80,false),(76,false),(72,true),(90,false),(82,true),(97,false),(101,false)],
      [(111,false),(120,false),(116,false),(124,false),(130,false),(106,false),(136,false),(100,false),(148,false),(88,false),(154,false),(82,true),(166,true),(121,false),(115,true),(108,false),(128,false),(132,true)],
      [(111,false),(120,false),(116,false),(124,false),(130,false),(106,false),(136,false),(100,false),(148,false),(88,false),(154,false),(82,true),(166,true),(121,false),(115,true),(108,false),(128,false),(132,false),(140,true)],
      [(111,false),(120,false),(116,false),(124,false),(130,false),(106,false),(136,false),(100,false),(148,false),(88,false),(154,false),(82,false),(160,true),(76,true),(121,true)],
      [(111,false),(120,false),(116,false),(124,false),(130,false),(106,false),(136,false),(100,false),(148,false),(88,false),(154,false),(82,false),(160,true),(76,true),(121,false),(115,true)],
      [(111,false),(120,false),(116,false),(124,false),(130,false),(106,false),(136,false),(100,false),(148,false),(88,false),(154,false),(82,false),(160,true),(76,true),(121,false),(115,false),(109,true)],
      [(111,false),(120,false),(116,false),(124,false),(130,false),(106,false),(136,false),(100,false),(148,false),(88,false),(154,false),(82,false),(160,true),(76,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

def H2 : Prop :=
  ∀ c : ℕ → Bool, c 1000 = false → (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    c 110 = true → c 127 = false → c 112 = false → c 125 = false → c 126 = !(c 111) →
    (∃ F ∈ ([
      [(111,false),(120,false),(116,false),(124,true),(102,false),(104,false),(136,false),(152,true),(108,false),(92,false),(88,false),(84,false),(80,false),(76,false),(72,true),(90,false),(82,true),(97,false),(101,false)],
      [(111,false),(120,false),(116,false),(124,false),(130,false),(106,false),(136,false),(100,false),(148,false),(88,false),(154,false),(82,true),(166,true),(121,false),(115,true),(108,false),(128,false),(132,true)],
      [(111,false),(120,false),(116,false),(124,false),(130,false),(106,false),(136,false),(100,false),(148,false),(88,false),(154,false),(82,true),(166,true),(121,false),(115,true),(108,false),(128,false),(132,false),(140,true)],
      [(111,false),(120,false),(116,false),(124,false),(130,false),(106,false),(136,false),(100,false),(148,false),(88,false),(154,false),(82,false),(160,true),(76,true),(121,true)],
      [(111,false),(120,false),(116,false),(124,false),(130,false),(106,false),(136,false),(100,false),(148,false),(88,false),(154,false),(82,false),(160,true),(76,true),(121,false),(115,true)],
      [(111,false),(120,false),(116,false),(124,false),(130,false),(106,false),(136,false),(100,false),(148,false),(88,false),(154,false),(82,false),(160,true),(76,true),(121,false),(115,false),(109,true)],
      [(111,false),(120,false),(116,false),(124,false),(130,false),(106,false),(136,false),(100,false),(148,false),(88,false),(154,false),(82,false),(160,true),(76,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False

theorem main : H1 → H2 → OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1.H4 := by
  intro h1 h2 c
  cases h : c 1000
  · exact h2 c h
  · exact h1 c h

end OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1
