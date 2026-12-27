import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1

/-!
Split H2 by w 0 ≤ 1/2 vs 1/2 < w 0.
-/

namespace OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ (w : Fin 11 → ℝ), w 0 ≤ 1/2 → (∀ u, 0 ≤ w u) → (∑ u, w u) = 1 →
    w 0 + w 1 + w 2 ≤ 1 / 3 →
    w 7 + w 8 + w 9 + w 10 ≤ w 3 + w 4 + w 5 + w 6 →
    w 3 + w 4 + w 5 + w 6 < 2 / 5 → w 7 + w 8 + w 9 + w 10 < 2 / 5 →
    w 0 + w 4 + w 5 + w 6 < 2 / 5 → w 1 + w 3 + w 5 + w 6 < 2 / 5 → w 2 + w 3 + w 4 + w 6 < 2 / 5 →
    w 0 + w 8 + w 9 + w 10 < 2 / 5 → w 1 + w 7 + w 9 + w 10 < 2 / 5 → w 2 + w 7 + w 8 + w 10 < 2 / 5 →
    w 1 + w 3 + w 7 < 2 / 5 → w 2 + w 3 + w 7 < 2 / 5 →
    w 0 + w 4 + w 8 < 2 / 5 → w 2 + w 4 + w 8 < 2 / 5 →
    w 0 + w 5 + w 9 < 2 / 5 → w 1 + w 5 + w 9 < 2 / 5 →
    (1/52 ≤ w 0+w 1 ∧ 1/52 ≤ w 1+w 2 ∧ 1/52 ≤ w 2+w 0) →
    ∀ (A B C : ℕ), (A,B,C) ∈ ([(235,1000,1000), (1000,235,1000), (1000,1000,235)] : List (ℕ × ℕ × ℕ)) →
    ∃ s : Fin 11 → ℝ, (∀ u, 0 ≤ s u ∧ s u ≤ w u) ∧ (∑ u, s u) = 1 / 2 ∧
      50 * ((A:ℝ)/1000 * s 0 * s 1 + (B:ℝ)/1000 * s 1 * s 2 + (C:ℝ)/1000 * s 2 * s 0 - (235/1000)*min (s 0*s 1) (min (s 1*s 2) (s 2*s 0)) +
        s 0 * (s 3 + s 7) + s 1 * (s 4 + s 8) + s 2 * (s 5 + s 9) +
        (s 3 + s 4 + s 5 + s 6) * (s 7 + s 8 + s 9 + s 10) -
        (s 3 * s 7 + s 4 * s 8 + s 5 * s 9)) ≤ 1

def H2 : Prop :=
  ∀ (w : Fin 11 → ℝ), 1/2 < w 0 → (∀ u, 0 ≤ w u) → (∑ u, w u) = 1 →
    w 0 + w 1 + w 2 ≤ 1 / 3 →
    w 7 + w 8 + w 9 + w 10 ≤ w 3 + w 4 + w 5 + w 6 →
    w 3 + w 4 + w 5 + w 6 < 2 / 5 → w 7 + w 8 + w 9 + w 10 < 2 / 5 →
    w 0 + w 4 + w 5 + w 6 < 2 / 5 → w 1 + w 3 + w 5 + w 6 < 2 / 5 → w 2 + w 3 + w 4 + w 6 < 2 / 5 →
    w 0 + w 8 + w 9 + w 10 < 2 / 5 → w 1 + w 7 + w 9 + w 10 < 2 / 5 → w 2 + w 7 + w 8 + w 10 < 2 / 5 →
    w 1 + w 3 + w 7 < 2 / 5 → w 2 + w 3 + w 7 < 2 / 5 →
    w 0 + w 4 + w 8 < 2 / 5 → w 2 + w 4 + w 8 < 2 / 5 →
    w 0 + w 5 + w 9 < 2 / 5 → w 1 + w 5 + w 9 < 2 / 5 →
    (1/52 ≤ w 0+w 1 ∧ 1/52 ≤ w 1+w 2 ∧ 1/52 ≤ w 2+w 0) →
    ∀ (A B C : ℕ), (A,B,C) ∈ ([(235,1000,1000), (1000,235,1000), (1000,1000,235)] : List (ℕ × ℕ × ℕ)) →
    ∃ s : Fin 11 → ℝ, (∀ u, 0 ≤ s u ∧ s u ≤ w u) ∧ (∑ u, s u) = 1 / 2 ∧
      50 * ((A:ℝ)/1000 * s 0 * s 1 + (B:ℝ)/1000 * s 1 * s 2 + (C:ℝ)/1000 * s 2 * s 0 - (235/1000)*min (s 0*s 1) (min (s 1*s 2) (s 2*s 0)) +
        s 0 * (s 3 + s 7) + s 1 * (s 4 + s 8) + s 2 * (s 5 + s 9) +
        (s 3 + s 4 + s 5 + s 6) * (s 7 + s 8 + s 9 + s 10) -
        (s 3 * s 7 + s 4 * s 8 + s 5 * s 9)) ≤ 1

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 w
  by_cases h : w 0 ≤ 1/2
  · exact h1 w h
  · exact h2 w (lt_of_not_ge h)

end OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
