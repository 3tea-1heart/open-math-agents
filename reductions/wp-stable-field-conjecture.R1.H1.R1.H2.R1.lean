import OMAReductions.R_wp_stable_field_conjecture_R1_H1_R1

/-!
Split H2 by Finite K vs ¬ Finite K.
-/

namespace OMA.R_wp_stable_field_conjecture_R1_H1_R1_H2_R1

open FirstOrder FirstOrder.Language OMA.S_wp_stable_field_conjecture

def H1 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K], Finite K → IsStableField K →
    ¬ FiniteDimensional K (AlgebraicClosure K) →
    ¬ IsFormallyReal K →
    (∃ z : Fin 8 → K, ∑ i : Fin 8, (z i) ^ 2 = -1) →
    (∀ (m : ℕ) (φ : FirstOrder.Language.ring.Formula (Fin 1 ⊕ Fin m)) (p : Fin m → K)
        (H : AddSubgroup K),
        Finite (K ⧸ H) →
        (letI := FirstOrder.Ring.compatibleRingOfRing K
         ∀ x : K, x ∈ H ↔ φ.Realize (Sum.elim (fun _ => x) p)) →
        H = ⊤) →
    IsAlgClosed K

def H2 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K], ¬ Finite K → IsStableField K →
    ¬ FiniteDimensional K (AlgebraicClosure K) →
    ¬ IsFormallyReal K →
    (∃ z : Fin 8 → K, ∑ i : Fin 8, (z i) ^ 2 = -1) →
    (∀ (m : ℕ) (φ : FirstOrder.Language.ring.Formula (Fin 1 ⊕ Fin m)) (p : Fin m → K)
        (H : AddSubgroup K),
        Finite (K ⧸ H) →
        (letI := FirstOrder.Ring.compatibleRingOfRing K
         ∀ x : K, x ∈ H ↔ φ.Realize (Sum.elim (fun _ => x) p)) →
        H = ⊤) →
    IsAlgClosed K

theorem main : H1 → H2 → OMA.R_wp_stable_field_conjecture_R1_H1_R1.H2 := by
  intro h1 h2 K _ _
  by_cases h : Finite K
  · exact h1 K h
  · exact h2 K (h)

end OMA.R_wp_stable_field_conjecture_R1_H1_R1_H2_R1
