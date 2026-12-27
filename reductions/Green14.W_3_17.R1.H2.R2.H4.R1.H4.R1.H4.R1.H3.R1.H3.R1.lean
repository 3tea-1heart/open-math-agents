import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H3_R1

/-!
Split H3 on c 1000.
-/

namespace OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1

def H1 : Prop :=
  ∀ c : ℕ → Bool, c 1000 = true → c (128 + 2) = true →
    c (150 - 2) = true →
    c 128 = true →
    (∃ F ∈ ([
      [(129,true)],
      [(129,false),(120,true)],
      [(129,false),(120,false),(144,true),(162,true),(105,false)],
      [(129,false),(120,false),(144,true),(162,false)],
      [(129,false),(120,false),(144,false),(135,false),(141,false),(123,true),(156,true),(145,true)],
      [(129,false),(120,false),(144,false),(135,false),(141,false),(123,true),(156,true),(145,false),(134,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 2 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

def H2 : Prop :=
  ∀ c : ℕ → Bool, c 1000 = false → c (128 + 2) = true →
    c (150 - 2) = true →
    c 128 = true →
    (∃ F ∈ ([
      [(129,true)],
      [(129,false),(120,true)],
      [(129,false),(120,false),(144,true),(162,true),(105,false)],
      [(129,false),(120,false),(144,true),(162,false)],
      [(129,false),(120,false),(144,false),(135,false),(141,false),(123,true),(156,true),(145,true)],
      [(129,false),(120,false),(144,false),(135,false),(141,false),(123,true),(156,true),(145,false),(134,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) →
    (∀ j : ℕ, j < 2 → c (128 + j) ≠ c (150 - j)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

theorem main : H1 → H2 → OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H3_R1.H3 := by
  intro h1 h2 c
  cases h : c 1000
  · exact h2 c h
  · exact h1 c h

end OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H3_R1_H3_R1
