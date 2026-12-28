import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @ordinarybob
-- Credit: @GuillaumeBAUD-coder
/-! Split `Erdos1182.erdos_1182.variants.small_values.R2.H2.R2.H4.R1.H4.R1.H2.R1.H1.R1.H3.R1.H4` (t = 0, (3,4,1) k=(1,2) or k=(2,3)) into 2 subcases. -/

open SimpleGraph
open scoped Classical

namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1

/-- t=0 (3,4,1) L1 cube k=(1,2) -/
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
    ∀ (f1 : Fin 23 ≃ Fin 23) (k1 k2 : ℕ), k1 ≤ 2 → k2 ≤ 3 →
      (∀ i j : Fin 23, i < j → j.val < 11 → (C.Adj (f1 i) (f1 j) ↔
        (j.val = 9 ∧ i.val < 3) ∨
        (j.val = 10 ∧ (i.val < 1 ∨ (3 ≤ i.val ∧ i.val < 6))) ∨
        (11 ≤ j.val ∧ i.val < 9))) →
      (∀ i : Fin 23, i.val < 11 → (C.Adj (f1 i) (f1 ⟨11, by omega⟩) ↔
        i.val = 9 ∨ i.val = 3 ∨ (4 ≤ i.val ∧ i.val < 4 + k1) ∨
        (6 ≤ i.val ∧ i.val < 6 + k2))) →
      k1 = 1 ∧ k2 = 2 →
    ∃ f : Fin 12 ↪ Fin 23, ∀ i j, i < j →
      (40564825856395375891792278241302 : ℕ).testBit (i.val * 12 + j.val) = false → ¬ C.Adj (f i) (f j)

/-- t=0 (3,4,1) L1 cube k=(2,3) -/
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
    ∀ (f1 : Fin 23 ≃ Fin 23) (k1 k2 : ℕ), k1 ≤ 2 → k2 ≤ 3 →
      (∀ i j : Fin 23, i < j → j.val < 11 → (C.Adj (f1 i) (f1 j) ↔
        (j.val = 9 ∧ i.val < 3) ∨
        (j.val = 10 ∧ (i.val < 1 ∨ (3 ≤ i.val ∧ i.val < 6))) ∨
        (11 ≤ j.val ∧ i.val < 9))) →
      (∀ i : Fin 23, i.val < 11 → (C.Adj (f1 i) (f1 ⟨11, by omega⟩) ↔
        i.val = 9 ∨ i.val = 3 ∨ (4 ≤ i.val ∧ i.val < 4 + k1) ∨
        (6 ≤ i.val ∧ i.val < 6 + k2))) →
      k1 = 2 ∧ k2 = 3 →
    ∃ f : Fin 12 ↪ Fin 23, ∀ i j, i < j →
      (40564825856395375891792278241302 : ℕ).testBit (i.val * 12 + j.val) = false → ¬ C.Adj (f i) (f j)

theorem main : H1 → H2 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1.H4 := by
  intro h1 h2 C hC hM hmax hno hmin_s f1 k1 k2 hk1 hk2 hf1 hw1 hdisj
  rcases hdisj with ha | hb
  · exact h1 C hC hM hmax hno hmin_s f1 k1 k2 hk1 hk2 hf1 hw1 ha
  · exact h2 C hC hM hmax hno hmin_s f1 k1 k2 hk1 hk2 hf1 hw1 hb

end OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1
