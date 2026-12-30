import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H2_R3_H1_R2

/-!
Split H3 at Module.finrank ℚ K = 2.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H2_R3_H1_R2_H3_R1

open ContinuousCohomology WeierstrassCurve WeierstrassCurve.Affine CategoryTheory TopRep ContRepresentation
open OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H2_R3
open scoped Classical
open Polynomial in

def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic], Module.finrank ℚ K ≤ 2 → (∃ i : K, i ^ 2 = -1) →
    (∃ a b d : K, ∀ t : K,
      4 * t ^ 3 + E.b₂ * t ^ 2 + 2 * E.b₄ * t + E.b₆ = 4 * (t - a) * (t - b) * (t - d)) →
    ∀ U : Field.absoluteGaloisGroup K → Prop,
      IsOpen {s | U s} → (∀ s t, U (s * t) ↔ (U s ↔ U t)) →
      ∀ t, ¬ U t → ∀ P : E.galoisRepresentation,
        (∀ s, U s → E.galoisRepresentation.ρ s P = P) →
        E.galoisRepresentation.ρ t P = -P →
        (¬ ∃ Q : E.galoisRepresentation, (∀ s, U s → E.galoisRepresentation.ρ s Q = Q) ∧
          E.galoisRepresentation.ρ t Q - Q = P) →
        ∃ n : ℕ, ∀ z : cocycles E.galoisRepresentation 1,
          π E.galoisRepresentation 1 z ∈ E.tateShafarevich →
          ¬ ∃ B : E.galoisRepresentation, ∀ s,
            (2 ^ n : ℕ) • ((homogeneousCochains E.galoisRepresentation).iCycles 1 z).1 1 s =
              E.galoisRepresentation.ρ s B - B + (if U s then 0 else P)

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic], 2 < Module.finrank ℚ K → (∃ i : K, i ^ 2 = -1) →
    (∃ a b d : K, ∀ t : K,
      4 * t ^ 3 + E.b₂ * t ^ 2 + 2 * E.b₄ * t + E.b₆ = 4 * (t - a) * (t - b) * (t - d)) →
    ∀ U : Field.absoluteGaloisGroup K → Prop,
      IsOpen {s | U s} → (∀ s t, U (s * t) ↔ (U s ↔ U t)) →
      ∀ t, ¬ U t → ∀ P : E.galoisRepresentation,
        (∀ s, U s → E.galoisRepresentation.ρ s P = P) →
        E.galoisRepresentation.ρ t P = -P →
        (¬ ∃ Q : E.galoisRepresentation, (∀ s, U s → E.galoisRepresentation.ρ s Q = Q) ∧
          E.galoisRepresentation.ρ t Q - Q = P) →
        ∃ n : ℕ, ∀ z : cocycles E.galoisRepresentation 1,
          π E.galoisRepresentation 1 z ∈ E.tateShafarevich →
          ¬ ∃ B : E.galoisRepresentation, ∀ s,
            (2 ^ n : ℕ) • ((homogeneousCochains E.galoisRepresentation).iCycles 1 z).1 1 s =
              E.galoisRepresentation.ρ s B - B + (if U s then 0 else P)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H2_R3_H1_R2.H3 := by
  intro h1 h2 K _ _ _ E _
  by_cases h : Module.finrank ℚ K ≤ 2
  · exact h1 K E h
  · exact h2 K E (Nat.lt_of_not_ge h)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R1_H2_R3_H1_R2_H3_R1
