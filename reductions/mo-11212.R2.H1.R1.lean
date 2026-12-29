import OMAReductions.R_mo_11212_R2

namespace OMA.R_mo_11212_R2_H1_R1

open NumberField Module
open scoped Classical

/-- Bombieri–Vaaler 引理的矩阵形式。 -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (I : Type) [Fintype I] [LinearOrder I]
    (m : ℕ) (A : Matrix (Fin m) I K), A.rank < Fintype.card I →
    ∃ x : I → K, x ≠ 0 ∧ A.mulVec x = 0 ∧ (∀ j, IsIntegral ℤ (x j)) ∧
      Height.mulHeight x ^ (finrank ℚ K : ℝ)⁻¹ ≤
        |(NumberField.discr K : ℝ)| ^ (2 * finrank ℚ K : ℝ)⁻¹ *
        (Real.sqrt (Fintype.card I) * (Height.mulHeight fun q : Fin m × I ↦ A q.1 q.2) ^
          (finrank ℚ K : ℝ)⁻¹) ^ ((A.rank : ℝ) / (Fintype.card I - A.rank))

/-- Roth 引理给出平移后多项式的加权消失阶上界。 -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (m : ℕ) (d : Fin (m+1) → ℕ), (∀ j, 1 ≤ d j) →
    ∀ σ : ℝ, 0 < σ → σ ≤ 1/2 → (∀ j : Fin m, (d j.succ : ℝ) ≤ σ * d j.castSucc) →
    ∀ P : MvPolynomial (Fin (m+1)) K, P ≠ 0 → (∀ j, P.degreeOf j ≤ d j) →
    ∀ ξ : Fin (m+1) → K, (∀ j, Finsupp.logHeight (AddMonoidAlgebra.coeff P) + 4*(m+1)*d 0*Height.totalWeight K
      ≤ σ * (d j * Height.logHeight₁ (ξ j))) →
    (⨅ (μ : Fin (m+1) →₀ ℕ) (_ : (MvPolynomial.aeval
      (fun j ↦ MvPolynomial.X j + MvPolynomial.C (ξ j)) P).coeff μ ≠ 0),
      ENNReal.ofReal (μ.sum fun j k ↦ (k:ℝ) / d j)) ≤
    ENNReal.ofReal (2*((m:ℝ)+1)*σ ^ ((1/2:ℝ)^m))

/-- 由辅助多项式和 Roth 引理推出余维一情形。 -/
def H3 : Prop :=
  (∀ (K : Type) [Field K] [NumberField K] (I : Type) [Fintype I] [LinearOrder I]
    (m : ℕ) (A : Matrix (Fin m) I K), A.rank < Fintype.card I →
    ∃ x : I → K, x ≠ 0 ∧ A.mulVec x = 0 ∧ (∀ j, IsIntegral ℤ (x j)) ∧
      Height.mulHeight x ^ (finrank ℚ K : ℝ)⁻¹ ≤
        |(NumberField.discr K : ℝ)| ^ (2 * finrank ℚ K : ℝ)⁻¹ *
        (Real.sqrt (Fintype.card I) * (Height.mulHeight fun q : Fin m × I ↦ A q.1 q.2) ^
          (finrank ℚ K : ℝ)⁻¹) ^ ((A.rank : ℝ) / (Fintype.card I - A.rank))) →
  (∀ (K : Type) [Field K] [NumberField K] (m : ℕ) (d : Fin (m+1) → ℕ), (∀ j, 1 ≤ d j) →
    ∀ σ : ℝ, 0 < σ → σ ≤ 1/2 → (∀ j : Fin m, (d j.succ : ℝ) ≤ σ * d j.castSucc) →
    ∀ P : MvPolynomial (Fin (m+1)) K, P ≠ 0 → (∀ j, P.degreeOf j ≤ d j) →
    ∀ ξ : Fin (m+1) → K, (∀ j, Finsupp.logHeight (AddMonoidAlgebra.coeff P) + 4*(m+1)*d 0*Height.totalWeight K
      ≤ σ * (d j * Height.logHeight₁ (ξ j))) →
    (⨅ (μ : Fin (m+1) →₀ ℕ) (_ : (MvPolynomial.aeval
      (fun j ↦ MvPolynomial.X j + MvPolynomial.C (ξ j)) P).coeff μ ≠ 0),
      ENNReal.ofReal (μ.sum fun j k ↦ (k:ℝ) / d j)) ≤
    ENNReal.ofReal (2*((m:ℝ)+1)*σ ^ ((1/2:ℝ)^m))) →
  (∀ (K : Type) [Field K] [NumberField K] (I : Type) [Fintype I] (n : ℕ), 1 ≤ n → Fintype.card I = n+1 →
    ∀ (S : Finset (FinitePlace K)) (L : AbsoluteValue K ℝ → I → Dual K (I → K))
    (c : AbsoluteValue K ℝ → I → ℝ),
    (∀ v : InfinitePlace K, LinearIndependent K (L v.1)) →
    (∀ v ∈ S, LinearIndependent K (L v.1)) →
    (∑ v : InfinitePlace K, v.mult * ∑ i, c v.1 i) + ∑ v ∈ S, ∑ i, c v.1 i < 0 →
    let D := fun Q : ℝ ↦ {x : I → K | (∀ (v : InfinitePlace K) i, v (L v.1 i x) ≤ Q ^ c v.1 i) ∧
      (∀ v ∈ S, ∀ i, v (L v.1 i x) ≤ Q ^ c v.1 i) ∧
      ∀ v : FinitePlace K, v ∉ S → ∀ i, v (x i) ≤ 1}
    {V : Submodule K (I → K) | ∃ Q : ℝ, 1 ≤ Q ∧
      finrank K (Submodule.span K (D Q)) = n ∧ V = Submodule.span K (D Q)}.Finite)

theorem main : H1 → H2 → H3 → OMA.R_mo_11212_R2.H1 :=
  fun a b c ↦ c a b

end OMA.R_mo_11212_R2_H1_R1
