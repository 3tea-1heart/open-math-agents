import OMAStatements.S_mo_11212

namespace OMA.R_mo_11212_R2

open NumberField Module
open scoped Classical

/-- 负权域的余维一张成空间只有有限种。 -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (I : Type) [Fintype I] (n : ℕ), 1 ≤ n → Fintype.card I = n+1 →
    ∀ (S : Finset (FinitePlace K)) (L : AbsoluteValue K ℝ → I → Dual K (I → K))
    (c : AbsoluteValue K ℝ → I → ℝ),
    (∀ v : InfinitePlace K, LinearIndependent K (L v.1)) →
    (∀ v ∈ S, LinearIndependent K (L v.1)) →
    (∑ v : InfinitePlace K, v.mult * ∑ i, c v.1 i) + ∑ v ∈ S, ∑ i, c v.1 i < 0 →
    let D := fun Q : ℝ ↦ {x : I → K | (∀ (v : InfinitePlace K) i, v (L v.1 i x) ≤ Q ^ c v.1 i) ∧
      (∀ v ∈ S, ∀ i, v (L v.1 i x) ≤ Q ^ c v.1 i) ∧
      ∀ v : FinitePlace K, v ∉ S → ∀ i, v (x i) ≤ 1}
    {V : Submodule K (I → K) | ∃ Q : ℝ, 1 ≤ Q ∧
      finrank K (Submodule.span K (D Q)) = n ∧ V = Submodule.span K (D Q)}.Finite

/-- 利用外幂和逐次极小值，将余维一情形推广到任意秩。 -/
def H2 : Prop :=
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
      finrank K (Submodule.span K (D Q)) = n ∧ V = Submodule.span K (D Q)}.Finite) →
  (∀ (K : Type) [Field K] [NumberField K] (I : Type) [Fintype I] [Nontrivial I]
    (S : Finset (FinitePlace K)) (L : AbsoluteValue K ℝ → I → Dual K (I → K))
    (c : AbsoluteValue K ℝ → I → ℝ),
    (∀ v : InfinitePlace K, LinearIndependent K (L v.1)) →
    (∀ v ∈ S, LinearIndependent K (L v.1)) →
    (∑ v : InfinitePlace K, v.mult * ∑ i, c v.1 i) + ∑ v ∈ S, ∑ i, c v.1 i < 0 →
    let D := fun Q : ℝ ↦ {x : I → K | (∀ (v : InfinitePlace K) i, v (L v.1 i x) ≤ Q ^ c v.1 i) ∧
      (∀ v ∈ S, ∀ i, v (L v.1 i x) ≤ Q ^ c v.1 i) ∧
      ∀ v : FinitePlace K, v ∉ S → ∀ i, v (x i) ≤ 1}
    ∃ T : Finset (Submodule K (I → K)), (∀ W ∈ T, W ≠ ⊤) ∧
      ∃ Q₀ : ℝ, ∀ Q ≥ Q₀, ∃ W ∈ T, D Q ⊆ W)

/-- 由参数形式推出数域上的子空间定理。 -/
def H3 : Prop :=
  (∀ (K : Type) [Field K] [NumberField K] (I : Type) [Fintype I] [Nontrivial I]
    (S : Finset (FinitePlace K)) (L : AbsoluteValue K ℝ → I → Dual K (I → K))
    (c : AbsoluteValue K ℝ → I → ℝ),
    (∀ v : InfinitePlace K, LinearIndependent K (L v.1)) →
    (∀ v ∈ S, LinearIndependent K (L v.1)) →
    (∑ v : InfinitePlace K, v.mult * ∑ i, c v.1 i) + ∑ v ∈ S, ∑ i, c v.1 i < 0 →
    let D := fun Q : ℝ ↦ {x : I → K | (∀ (v : InfinitePlace K) i, v (L v.1 i x) ≤ Q ^ c v.1 i) ∧
      (∀ v ∈ S, ∀ i, v (L v.1 i x) ≤ Q ^ c v.1 i) ∧
      ∀ v : FinitePlace K, v ∉ S → ∀ i, v (x i) ≤ 1}
    ∃ T : Finset (Submodule K (I → K)), (∀ W ∈ T, W ≠ ⊤) ∧
      ∃ Q₀ : ℝ, ∀ Q ≥ Q₀, ∃ W ∈ T, D Q ⊆ W) →
  (∀ (K : Type) [Field K] [NumberField K] (I : Type) [Fintype I] [Nontrivial I]
    (U : Finset (InfinitePlace K)) (S : Finset (FinitePlace K))
    (L : AbsoluteValue K ℝ → I → Dual K (I → K)),
    (∀ v ∈ U, LinearIndependent K (L v.1)) → (∀ v ∈ S, LinearIndependent K (L v.1)) →
    ∀ ε : ℝ, 0 < ε → ∃ T : Finset (Submodule K (I → K)), (∀ W ∈ T, W ≠ ⊤) ∧
    ∀ x : I → K, x ≠ 0 →
    (∏ v ∈ U, (∏ i, v (L v.1 i x) / ⨆ j, v (x j)) ^ v.mult) *
      (∏ v ∈ S, ∏ i, v (L v.1 i x) / ⨆ j, v (x j)) ≤
      Height.mulHeight x ^ (-(Fintype.card I : ℝ) - ε) → ∃ W ∈ T, x ∈ W)

/-- 由子空间定理控制等模幂之和的非零辐角，并验证不等模的例子。 -/
def H4 : Prop :=
  (∀ (K : Type) [Field K] [NumberField K] (I : Type) [Fintype I] [Nontrivial I]
    (U : Finset (InfinitePlace K)) (S : Finset (FinitePlace K))
    (L : AbsoluteValue K ℝ → I → Dual K (I → K)),
    (∀ v ∈ U, LinearIndependent K (L v.1)) → (∀ v ∈ S, LinearIndependent K (L v.1)) →
    ∀ ε : ℝ, 0 < ε → ∃ T : Finset (Submodule K (I → K)), (∀ W ∈ T, W ≠ ⊤) ∧
    ∀ x : I → K, x ≠ 0 →
    (∏ v ∈ U, (∏ i, v (L v.1 i x) / ⨆ j, v (x j)) ^ v.mult) *
      (∏ v ∈ S, ∏ i, v (L v.1 i x) / ⨆ j, v (x j)) ≤
      Height.mulHeight x ^ (-(Fintype.card I : ℝ) - ε) → ∃ W ∈ T, x ∈ W) →
  ((∀ (a u v : ℂ), IsAlgebraic ℚ a → IsAlgebraic ℚ u → IsAlgebraic ℚ v →
      ‖u‖ = ‖v‖ →
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
        let θ := Complex.arg (a * u ^ n + v ^ n)
        θ ≠ 0 → Real.exp (-ε * (n : ℝ)) < |θ|) ∧
    (∀ n : ℕ,
      let θ := Complex.arg (Complex.I * (1 / 2 : ℂ) ^ n + 1)
      0 < θ ∧ θ ≤ (1 / 2 : ℝ) ^ n))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_11212.main :=
  fun a b c d ↦ d (c (b a))

end OMA.R_mo_11212_R2
