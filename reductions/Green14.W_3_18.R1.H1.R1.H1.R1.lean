import OMAReductions.R_Green14_W_3_18_R1_H1_R1

/-!
Split H1 by r (Fin.ofNat 279 1) = true vs r (Fin.ofNat 279 1) = false.
-/

namespace OMA.R_Green14_W_3_18_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ (r : Fin 279 → Bool), r (Fin.ofNat 279 1) = true → (∀ a d : Fin 279, 0 < d.val → a.val + 2 * d.val < 279 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 279 (a.val + t.val * d.val)) = true) →
    ∃ a d : ℕ, 0 < d ∧ a + 16 * d < 279 ∧
      ∀ t : Fin 17, r (Fin.ofNat 279 (a + t.val * d)) = false

def H2 : Prop :=
  ∀ (r : Fin 279 → Bool), r (Fin.ofNat 279 1) = false → (∀ a d : Fin 279, 0 < d.val → a.val + 2 * d.val < 279 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 279 (a.val + t.val * d.val)) = true) →
    ∃ a d : ℕ, 0 < d ∧ a + 16 * d < 279 ∧
      ∀ t : Fin 17, r (Fin.ofNat 279 (a + t.val * d)) = false

theorem main : H1 → H2 → OMA.R_Green14_W_3_18_R1_H1_R1.H1 := by
  intro h1 h2 r
  by_cases h : r (Fin.ofNat 279 1) = true
  · exact h1 r h
  · exact h2 r (Bool.eq_false_iff.mpr h)

end OMA.R_Green14_W_3_18_R1_H1_R1_H1_R1
