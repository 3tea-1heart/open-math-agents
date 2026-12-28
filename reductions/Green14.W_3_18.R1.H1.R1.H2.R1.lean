import OMAReductions.R_Green14_W_3_18_R1_H1_R1

/-!
Split H2 by r (Fin.ofNat 312 1) = true vs r (Fin.ofNat 312 1) = false.
-/

namespace OMA.R_Green14_W_3_18_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ (r : Fin 312 → Bool), r (Fin.ofNat 312 1) = true → r (Fin.ofNat 312 311) = true →
    (∀ a d : Fin 312, 0 < d.val → a.val + 2 * d.val < 312 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 312 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 312, 0 < d.val → a.val + 17 * d.val < 312 →
      ¬ ∀ t : Fin 18, r (Fin.ofNat 312 (a.val + t.val * d.val)) = false) →
    ∀ a d : ℕ, 16 ≤ a → 0 < d → a + 16 * d ≤ 294 →
      (∀ t : Fin 17, r (Fin.ofNat 312 (a + t.val * d)) = false) →
      r (Fin.ofNat 312 (a + 17 * d)) = true →
      (d ≤ a → r (Fin.ofNat 312 (a - d)) = true) → False

def H2 : Prop :=
  ∀ (r : Fin 312 → Bool), r (Fin.ofNat 312 1) = false → r (Fin.ofNat 312 311) = true →
    (∀ a d : Fin 312, 0 < d.val → a.val + 2 * d.val < 312 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 312 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 312, 0 < d.val → a.val + 17 * d.val < 312 →
      ¬ ∀ t : Fin 18, r (Fin.ofNat 312 (a.val + t.val * d.val)) = false) →
    ∀ a d : ℕ, 16 ≤ a → 0 < d → a + 16 * d ≤ 294 →
      (∀ t : Fin 17, r (Fin.ofNat 312 (a + t.val * d)) = false) →
      r (Fin.ofNat 312 (a + 17 * d)) = true →
      (d ≤ a → r (Fin.ofNat 312 (a - d)) = true) → False

theorem main : H1 → H2 → OMA.R_Green14_W_3_18_R1_H1_R1.H2 := by
  intro h1 h2 r
  by_cases h : r (Fin.ofNat 312 1) = true
  · exact h1 r h
  · exact h2 r (Bool.eq_false_iff.mpr h)

end OMA.R_Green14_W_3_18_R1_H1_R1_H2_R1
