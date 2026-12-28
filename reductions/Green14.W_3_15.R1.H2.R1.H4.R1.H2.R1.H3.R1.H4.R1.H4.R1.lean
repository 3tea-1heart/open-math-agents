import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1

/-!
Split H4 by r (Fin.ofNat 217 1) = true vs r (Fin.ofNat 217 1) = false.
-/

namespace OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1

def H1 : Prop :=
  ∀ (r : Fin 217 → Bool), r (Fin.ofNat 217 1) = true → r 108 = false → r (Fin.ofNat 217 115) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 115 → r i = false) →
    r (Fin.ofNat 217 102) = false →
    r (Fin.ofNat 217 104) = false →
    r (Fin.ofNat 217 106) = false →
    r (Fin.ofNat 217 100) = false →
    r (Fin.ofNat 217 105) = false →
    r (Fin.ofNat 217 107) = false →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 16, 0 < d.val ∧ ∀ t : Fin 14,
      r (Fin.ofNat 217 (217 - (14 - t.val) * d.val)) = false

def H2 : Prop :=
  ∀ (r : Fin 217 → Bool), r (Fin.ofNat 217 1) = false → r 108 = false → r (Fin.ofNat 217 115) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 115 → r i = false) →
    r (Fin.ofNat 217 102) = false →
    r (Fin.ofNat 217 104) = false →
    r (Fin.ofNat 217 106) = false →
    r (Fin.ofNat 217 100) = false →
    r (Fin.ofNat 217 105) = false →
    r (Fin.ofNat 217 107) = false →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 16, 0 < d.val ∧ ∀ t : Fin 14,
      r (Fin.ofNat 217 (217 - (14 - t.val) * d.val)) = false

theorem main : H1 → H2 → OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1.H4 := by
  intro h1 h2 r
  by_cases h : r (Fin.ofNat 217 1) = true
  · exact h1 r h
  · exact h2 r (Bool.eq_false_iff.mpr h)

end OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1
