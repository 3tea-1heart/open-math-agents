import OMAReductions.R_Green14_W_3_17_R1_H1_R1_H1_R1

/-!
Split H2 by r (Fin.ofNat 278 1) = true vs r (Fin.ofNat 278 1) = false.
-/

namespace OMA.R_Green14_W_3_17_R1_H1_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ (r : Fin 278 → Bool), r (Fin.ofNat 278 1) = true → (∀ a d : Fin 278, 0 < d.val → a.val + 2 * d.val < 278 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 278 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 278, 0 < d.val → a.val + 16 * d.val < 278 →
      ¬ ∀ t : Fin 17, r (Fin.ofNat 278 (a.val + t.val * d.val)) = false) →
    16 ≤ ((Finset.univ : Finset (Fin 278)).filter (fun i => r i = true)).card →
    ((Finset.univ : Finset (Fin 278)).filter (fun i => r i = true)).card ≤ 140 →
    r (Fin.ofNat 278 277) = true →
    r (Fin.ofNat 278 276) = false →
    r (Fin.ofNat 278 275) = true →
    r (Fin.ofNat 278 272) = false →
    r (Fin.ofNat 278 273) = false →
    r (Fin.ofNat 278 274) = true →
    r (Fin.ofNat 278 271) = false →
    r (Fin.ofNat 278 270) = false →
    ∃ d : Fin 140, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 278 (278 - (2 - t.val) * d.val)) = true

def H2 : Prop :=
  ∀ (r : Fin 278 → Bool), r (Fin.ofNat 278 1) = false → (∀ a d : Fin 278, 0 < d.val → a.val + 2 * d.val < 278 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 278 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 278, 0 < d.val → a.val + 16 * d.val < 278 →
      ¬ ∀ t : Fin 17, r (Fin.ofNat 278 (a.val + t.val * d.val)) = false) →
    16 ≤ ((Finset.univ : Finset (Fin 278)).filter (fun i => r i = true)).card →
    ((Finset.univ : Finset (Fin 278)).filter (fun i => r i = true)).card ≤ 140 →
    r (Fin.ofNat 278 277) = true →
    r (Fin.ofNat 278 276) = false →
    r (Fin.ofNat 278 275) = true →
    r (Fin.ofNat 278 272) = false →
    r (Fin.ofNat 278 273) = false →
    r (Fin.ofNat 278 274) = true →
    r (Fin.ofNat 278 271) = false →
    r (Fin.ofNat 278 270) = false →
    ∃ d : Fin 140, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 278 (278 - (2 - t.val) * d.val)) = true

theorem main : H1 → H2 → OMA.R_Green14_W_3_17_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 r
  by_cases h : r (Fin.ofNat 278 1) = true
  · exact h1 r h
  · exact h2 r (Bool.eq_false_iff.mpr h)

end OMA.R_Green14_W_3_17_R1_H1_R1_H1_R1_H2_R1
