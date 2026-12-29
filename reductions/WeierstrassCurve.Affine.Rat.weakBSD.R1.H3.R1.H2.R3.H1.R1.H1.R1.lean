import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H1_R1

/-!
Split H1 by 0 < E.Δ vs E.Δ ≤ 0.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H1_R1_H1_R1

def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], 0 < E.Δ → (¬∃ H : AddSubgroup E.galoisRepresentation.V, Nat.card H = 3 ∧
      ∀ σ : Field.absoluteGaloisGroup ℚ, ∀ x ∈ H, E.galoisRepresentation.ρ σ x ∈ H) →
    ∃ N : ℕ, 0 < N ∧
    ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
    ∃ P : Ideal (integralClosure ℤ ℂ), P.IsPrime ∧ (3 : integralClosure ℤ ℂ) ∈ P ∧
    ∃ M : ℕ, 0 < M ∧ ∃ a : ℕ → integralClosure ℤ ℂ,
      (∀ n : ℕ, 0 < n → n.Coprime M →
        (a n : ℂ) = (UpperHalfPlane.qExpansion 1 f).coeff n) ∧
      a 1 = 1 ∧
      (∀ u v : ℕ, 0 < u → 0 < v → u.Coprime v → u.Coprime M → v.Coprime M →
        a (u * v) = a u * a v) ∧
      (∀ p : ℕ, p.Prime → p.Coprime M → ∀ k : ℕ,
        a (p ^ (k + 2)) = a p * a (p ^ (k + 1)) - p * a (p ^ k)) ∧
      ∀ p : ℕ, p.Prime → p.Coprime M → a p - (E.LFunction p : integralClosure ℤ ℂ) ∈ P

def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], E.Δ ≤ 0 → (¬∃ H : AddSubgroup E.galoisRepresentation.V, Nat.card H = 3 ∧
      ∀ σ : Field.absoluteGaloisGroup ℚ, ∀ x ∈ H, E.galoisRepresentation.ρ σ x ∈ H) →
    ∃ N : ℕ, 0 < N ∧
    ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
    ∃ P : Ideal (integralClosure ℤ ℂ), P.IsPrime ∧ (3 : integralClosure ℤ ℂ) ∈ P ∧
    ∃ M : ℕ, 0 < M ∧ ∃ a : ℕ → integralClosure ℤ ℂ,
      (∀ n : ℕ, 0 < n → n.Coprime M →
        (a n : ℂ) = (UpperHalfPlane.qExpansion 1 f).coeff n) ∧
      a 1 = 1 ∧
      (∀ u v : ℕ, 0 < u → 0 < v → u.Coprime v → u.Coprime M → v.Coprime M →
        a (u * v) = a u * a v) ∧
      (∀ p : ℕ, p.Prime → p.Coprime M → ∀ k : ℕ,
        a (p ^ (k + 2)) = a p * a (p ^ (k + 1)) - p * a (p ^ k)) ∧
      ∀ p : ℕ, p.Prime → p.Coprime M → a p - (E.LFunction p : integralClosure ℤ ℂ) ∈ P

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H1_R1.H1 := by
  intro h1 h2 E _
  by_cases h : 0 < E.Δ
  · exact h1 E h
  · exact h2 E (not_lt.mp h)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H1_R1_H1_R1
