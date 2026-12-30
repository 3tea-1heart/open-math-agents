import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @ordinarybob
-- Credit: @GuillaumeBAUD-coder
/-! Split `Erdos1182.erdos_1182.variants.small_values.R2.H2.R2.H4.R1.H4.R1.H2.R1.H1.R1.H3.R1.H4.R1.H2.R1.H2.R1.H1` (C_341_23 a = 0) into 4 balanced subcases. -/

open SimpleGraph
open scoped Classical

namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1

/-- C_341_23 a = 0, c3 = 0 -/
def H1 : Prop :=
  ∀ C : SimpleGraph (Fin 23), C.CliqueFree 3 →
    (∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w) →
    (∀ J : Finset (Fin 23), C.IsIndepSet (J : Set (Fin 23)) → J.card ≤ 9) →
    ¬ (∃ (I U : Finset (Fin 23)), I.card = 9 ∧ C.IsIndepSet (I : Set (Fin 23)) ∧ U.card = 1 ∧ ∀ u ∈ U, ∀ v ∈ I, C.Adj u v) →
    (∀ (J V : Finset (Fin 23)) (u v : Fin 23),
      J.card = 9 → C.IsIndepSet (J : Set (Fin 23)) →
      V.card = 0 → (∀ w ∈ V, ∀ z ∈ J, C.Adj w z) →
      u ∉ J → v ∉ J → u ≠ v → ¬ C.Adj u v →
      (J.filter (C.Adj u)).card ≤ 4 → (J.filter (C.Adj v)).card ≤ 4 →
      7 ≤ (J.filter (C.Adj u)).card + (J.filter (C.Adj v)).card ∧ ((J.filter (C.Adj u)).card + (J.filter (C.Adj v)).card = 7 → (J.filter (C.Adj u) ∩ J.filter (C.Adj v)).card = 1)) →
    ∀ (f3 : Fin 23 ≃ Fin 23) (a b c3 d6 : ℕ),
      a ≤ 1 → b ≤ 1 → c3 ≤ 2 → d6 ≤ 3 →
      (∀ i j : Fin 23, i < j → j.val < 14 → (C.Adj (f3 i) (f3 j) ↔
        (j.val = 9 ∧ i.val < 3) ∨
        (j.val = 10 ∧ (i.val < 1 ∨ (3 ≤ i.val ∧ i.val < 6))) ∨
        (j.val = 11 ∧ (i.val = 9 ∨ (3 ≤ i.val ∧ i.val < 9))) ∨
        (j.val = 12 ∧ (i.val = 10 ∨ i.val = 1 ∨ i.val = 2 ∨ (6 ≤ i.val ∧ i.val < 9))) ∨
        (j.val = 13 ∧ (i.val = 2 ∨ i.val = 5 ∨ (a = 1 ∧ i.val = 0) ∨ (b = 1 ∧ i.val = 1) ∨
          (3 ≤ i.val ∧ i.val < 3 + c3) ∨ (6 ≤ i.val ∧ i.val < 6 + d6))))) →
      a = 0 ∧ c3 = 0 →
    ∃ f : Fin 12 ↪ Fin 23, ∀ i j, i < j →
      (40564825856395375891792278241302 : ℕ).testBit (i.val * 12 + j.val) = false → ¬ C.Adj (f i) (f j)

/-- C_341_23 a = 0, c3 = 1, b = 0 -/
def H2 : Prop :=
  ∀ C : SimpleGraph (Fin 23), C.CliqueFree 3 →
    (∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w) →
    (∀ J : Finset (Fin 23), C.IsIndepSet (J : Set (Fin 23)) → J.card ≤ 9) →
    ¬ (∃ (I U : Finset (Fin 23)), I.card = 9 ∧ C.IsIndepSet (I : Set (Fin 23)) ∧ U.card = 1 ∧ ∀ u ∈ U, ∀ v ∈ I, C.Adj u v) →
    (∀ (J V : Finset (Fin 23)) (u v : Fin 23),
      J.card = 9 → C.IsIndepSet (J : Set (Fin 23)) →
      V.card = 0 → (∀ w ∈ V, ∀ z ∈ J, C.Adj w z) →
      u ∉ J → v ∉ J → u ≠ v → ¬ C.Adj u v →
      (J.filter (C.Adj u)).card ≤ 4 → (J.filter (C.Adj v)).card ≤ 4 →
      7 ≤ (J.filter (C.Adj u)).card + (J.filter (C.Adj v)).card ∧ ((J.filter (C.Adj u)).card + (J.filter (C.Adj v)).card = 7 → (J.filter (C.Adj u) ∩ J.filter (C.Adj v)).card = 1)) →
    ∀ (f3 : Fin 23 ≃ Fin 23) (a b c3 d6 : ℕ),
      a ≤ 1 → b ≤ 1 → c3 ≤ 2 → d6 ≤ 3 →
      (∀ i j : Fin 23, i < j → j.val < 14 → (C.Adj (f3 i) (f3 j) ↔
        (j.val = 9 ∧ i.val < 3) ∨
        (j.val = 10 ∧ (i.val < 1 ∨ (3 ≤ i.val ∧ i.val < 6))) ∨
        (j.val = 11 ∧ (i.val = 9 ∨ (3 ≤ i.val ∧ i.val < 9))) ∨
        (j.val = 12 ∧ (i.val = 10 ∨ i.val = 1 ∨ i.val = 2 ∨ (6 ≤ i.val ∧ i.val < 9))) ∨
        (j.val = 13 ∧ (i.val = 2 ∨ i.val = 5 ∨ (a = 1 ∧ i.val = 0) ∨ (b = 1 ∧ i.val = 1) ∨
          (3 ≤ i.val ∧ i.val < 3 + c3) ∨ (6 ≤ i.val ∧ i.val < 6 + d6))))) →
      a = 0 ∧ c3 = 1 ∧ b = 0 →
    ∃ f : Fin 12 ↪ Fin 23, ∀ i j, i < j →
      (40564825856395375891792278241302 : ℕ).testBit (i.val * 12 + j.val) = false → ¬ C.Adj (f i) (f j)

/-- C_341_23 a = 0, c3 = 1, b = 1 -/
def H3 : Prop :=
  ∀ C : SimpleGraph (Fin 23), C.CliqueFree 3 →
    (∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w) →
    (∀ J : Finset (Fin 23), C.IsIndepSet (J : Set (Fin 23)) → J.card ≤ 9) →
    ¬ (∃ (I U : Finset (Fin 23)), I.card = 9 ∧ C.IsIndepSet (I : Set (Fin 23)) ∧ U.card = 1 ∧ ∀ u ∈ U, ∀ v ∈ I, C.Adj u v) →
    (∀ (J V : Finset (Fin 23)) (u v : Fin 23),
      J.card = 9 → C.IsIndepSet (J : Set (Fin 23)) →
      V.card = 0 → (∀ w ∈ V, ∀ z ∈ J, C.Adj w z) →
      u ∉ J → v ∉ J → u ≠ v → ¬ C.Adj u v →
      (J.filter (C.Adj u)).card ≤ 4 → (J.filter (C.Adj v)).card ≤ 4 →
      7 ≤ (J.filter (C.Adj u)).card + (J.filter (C.Adj v)).card ∧ ((J.filter (C.Adj u)).card + (J.filter (C.Adj v)).card = 7 → (J.filter (C.Adj u) ∩ J.filter (C.Adj v)).card = 1)) →
    ∀ (f3 : Fin 23 ≃ Fin 23) (a b c3 d6 : ℕ),
      a ≤ 1 → b ≤ 1 → c3 ≤ 2 → d6 ≤ 3 →
      (∀ i j : Fin 23, i < j → j.val < 14 → (C.Adj (f3 i) (f3 j) ↔
        (j.val = 9 ∧ i.val < 3) ∨
        (j.val = 10 ∧ (i.val < 1 ∨ (3 ≤ i.val ∧ i.val < 6))) ∨
        (j.val = 11 ∧ (i.val = 9 ∨ (3 ≤ i.val ∧ i.val < 9))) ∨
        (j.val = 12 ∧ (i.val = 10 ∨ i.val = 1 ∨ i.val = 2 ∨ (6 ≤ i.val ∧ i.val < 9))) ∨
        (j.val = 13 ∧ (i.val = 2 ∨ i.val = 5 ∨ (a = 1 ∧ i.val = 0) ∨ (b = 1 ∧ i.val = 1) ∨
          (3 ≤ i.val ∧ i.val < 3 + c3) ∨ (6 ≤ i.val ∧ i.val < 6 + d6))))) →
      a = 0 ∧ c3 = 1 ∧ b = 1 →
    ∃ f : Fin 12 ↪ Fin 23, ∀ i j, i < j →
      (40564825856395375891792278241302 : ℕ).testBit (i.val * 12 + j.val) = false → ¬ C.Adj (f i) (f j)

/-- C_341_23 a = 0, c3 = 2 -/
def H4 : Prop :=
  ∀ C : SimpleGraph (Fin 23), C.CliqueFree 3 →
    (∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w) →
    (∀ J : Finset (Fin 23), C.IsIndepSet (J : Set (Fin 23)) → J.card ≤ 9) →
    ¬ (∃ (I U : Finset (Fin 23)), I.card = 9 ∧ C.IsIndepSet (I : Set (Fin 23)) ∧ U.card = 1 ∧ ∀ u ∈ U, ∀ v ∈ I, C.Adj u v) →
    (∀ (J V : Finset (Fin 23)) (u v : Fin 23),
      J.card = 9 → C.IsIndepSet (J : Set (Fin 23)) →
      V.card = 0 → (∀ w ∈ V, ∀ z ∈ J, C.Adj w z) →
      u ∉ J → v ∉ J → u ≠ v → ¬ C.Adj u v →
      (J.filter (C.Adj u)).card ≤ 4 → (J.filter (C.Adj v)).card ≤ 4 →
      7 ≤ (J.filter (C.Adj u)).card + (J.filter (C.Adj v)).card ∧ ((J.filter (C.Adj u)).card + (J.filter (C.Adj v)).card = 7 → (J.filter (C.Adj u) ∩ J.filter (C.Adj v)).card = 1)) →
    ∀ (f3 : Fin 23 ≃ Fin 23) (a b c3 d6 : ℕ),
      a ≤ 1 → b ≤ 1 → c3 ≤ 2 → d6 ≤ 3 →
      (∀ i j : Fin 23, i < j → j.val < 14 → (C.Adj (f3 i) (f3 j) ↔
        (j.val = 9 ∧ i.val < 3) ∨
        (j.val = 10 ∧ (i.val < 1 ∨ (3 ≤ i.val ∧ i.val < 6))) ∨
        (j.val = 11 ∧ (i.val = 9 ∨ (3 ≤ i.val ∧ i.val < 9))) ∨
        (j.val = 12 ∧ (i.val = 10 ∨ i.val = 1 ∨ i.val = 2 ∨ (6 ≤ i.val ∧ i.val < 9))) ∨
        (j.val = 13 ∧ (i.val = 2 ∨ i.val = 5 ∨ (a = 1 ∧ i.val = 0) ∨ (b = 1 ∧ i.val = 1) ∨
          (3 ≤ i.val ∧ i.val < 3 + c3) ∨ (6 ≤ i.val ∧ i.val < 6 + d6))))) →
      a = 0 ∧ c3 = 2 →
    ∃ f : Fin 12 ↪ Fin 23, ∀ i j, i < j →
      (40564825856395375891792278241302 : ℕ).testBit (i.val * 12 + j.val) = false → ¬ C.Adj (f i) (f j)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4 C hC hM hmax hno hmin_s f3 a b c3 d6 ha hb hc3 hd6 hf3 ha0
  by_cases hc0 : c3 = 0
  · exact h1 C hC hM hmax hno hmin_s f3 a b c3 d6 ha hb hc3 hd6 hf3 ⟨ha0, hc0⟩
  · by_cases hc1 : c3 = 1
    · by_cases hb0 : b = 0
      · exact h2 C hC hM hmax hno hmin_s f3 a b c3 d6 ha hb hc3 hd6 hf3 ⟨ha0, hc1, hb0⟩
      · exact h3 C hC hM hmax hno hmin_s f3 a b c3 d6 ha hb hc3 hd6 hf3 ⟨ha0, hc1, by omega⟩
    · exact h4 C hC hM hmax hno hmin_s f3 a b c3 d6 ha hb hc3 hd6 hf3 ⟨ha0, by omega⟩

end OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1
