import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1

/-!
Split H4 by r (Fin.ofNat 217 1) = true vs r (Fin.ofNat 217 1) = false.
-/

namespace OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1

def H1 : Prop :=
  ∀ (r : Fin 217 → Bool), r (Fin.ofNat 217 1) = true → r 108 = true → r (Fin.ofNat 217 111) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 111 → r i = false) →
    r (Fin.ofNat 217 134) = false →
    r (Fin.ofNat 217 104) = false →
    r (Fin.ofNat 217 124) = false →
    r (Fin.ofNat 217 145) = false →
    r (Fin.ofNat 217 149) = false →
    r (Fin.ofNat 217 139) = false →
    r (Fin.ofNat 217 119) = false →
    r (Fin.ofNat 217 129) = false →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

def H2 : Prop :=
  ∀ (r : Fin 217 → Bool), r (Fin.ofNat 217 1) = false → r 108 = true → r (Fin.ofNat 217 111) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < 111 → r i = false) →
    r (Fin.ofNat 217 134) = false →
    r (Fin.ofNat 217 104) = false →
    r (Fin.ofNat 217 124) = false →
    r (Fin.ofNat 217 145) = false →
    r (Fin.ofNat 217 149) = false →
    r (Fin.ofNat 217 139) = false →
    r (Fin.ofNat 217 119) = false →
    r (Fin.ofNat 217 129) = false →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

theorem main : H1 → H2 → OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H4 := by
  intro h1 h2 r
  by_cases h : r (Fin.ofNat 217 1) = true
  · exact h1 r h
  · exact h2 r (Bool.eq_false_iff.mpr h)

end OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1
