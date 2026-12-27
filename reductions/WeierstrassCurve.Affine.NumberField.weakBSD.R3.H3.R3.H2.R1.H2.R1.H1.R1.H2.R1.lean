import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H2_R1_H2_R1_H1_R1

/-!
Split H2 at Module.finrank ℚ K = 2.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H2_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (D : AddSubgroup E.tateShafarevich), Module.finrank ℚ K ≤ 2 → (∀ n : ℕ, 0 < n → Function.Surjective (fun x : D => n • x)) →
    (∀ B : AddSubgroup E.tateShafarevich,
      (∀ n : ℕ, 0 < n → Function.Surjective (fun x : B => n • x)) → B ≤ D) →
    Finite {x : E.tateShafarevich ⧸ D // (3 : ℕ) • x = 0} →
    ∃ (T : AddSubgroup (E.tateShafarevich ⧸ D)),
      (∀ x, x ∈ T ↔ ∃ k : ℕ, (3 ^ k : ℕ) • x = 0) ∧
      Finite T ∧
      ∃ e : T →+ T →+ (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)),
        (∀ x, e x x = 0) ∧ (∀ x, (∀ y, e x y = 0) → x = 0)

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (D : AddSubgroup E.tateShafarevich), 2 < Module.finrank ℚ K → (∀ n : ℕ, 0 < n → Function.Surjective (fun x : D => n • x)) →
    (∀ B : AddSubgroup E.tateShafarevich,
      (∀ n : ℕ, 0 < n → Function.Surjective (fun x : B => n • x)) → B ≤ D) →
    Finite {x : E.tateShafarevich ⧸ D // (3 : ℕ) • x = 0} →
    ∃ (T : AddSubgroup (E.tateShafarevich ⧸ D)),
      (∀ x, x ∈ T ↔ ∃ k : ℕ, (3 ^ k : ℕ) • x = 0) ∧
      Finite T ∧
      ∃ e : T →+ T →+ (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)),
        (∀ x, e x x = 0) ∧ (∀ x, (∀ y, e x y = 0) → x = 0)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 K _ _ _ E _ D
  by_cases h : Module.finrank ℚ K ≤ 2
  · exact h1 K E D h
  · exact h2 K E D (Nat.lt_of_not_ge h)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H2_R1_H2_R1_H1_R1_H2_R1
