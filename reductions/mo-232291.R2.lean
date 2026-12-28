import OMAStatements.S_mo_232291
import Mathlib

/-!
# 对实、复标量统一构造所有自算子均取到范数的空间

沿用 Yongxi Lin、Yuhao Lei、Jiayuan Sheng 的构造与重赋范定理
https://github.com/CoolRmal/norm-attainment （Apache-2.0）。
接口改编自 open-math-agents 的 mo-232291.R1.H1.R1，版本 f1ec9e5904ed。
这里仅抽取一次 Walsh 数据，并在一般的 RCLike 标量域上完成全部泛函分析步骤。
-/

namespace OMA.R_mo_232291_R2

open Filter Topology

/-- 选出一组 Walsh 矩阵，使各层的列正交，且从某一层起具有所需的行相关界。 -/
def H1 : Prop :=
  ∃ t₀ : ℕ, 4 ≤ t₀ ∧
    ∃ (p : ∀ t, Fin (8*4^t) → Fin (4^t) → ℝ) (q : ∀ t, Fin (8*4^t) → Fin (4^(t+1)) → ℝ),
    (∀ t i c, p t i c^2 = 1/4^t) ∧ (∀ t i c, q t i c^2 = 1/4^(t+1)) ∧
    (∀ t c c', ∑ i, p t i c * p t i c' = if c = c' then 8 else 0) ∧
    (∀ t c c', ∑ i, q t i c * q t i c' = if c = c' then 2 else 0) ∧
    (∀ t c c', ∑ i, p t i c * q t i c' = 0) ∧
    (∀ t ≥ t₀, ∀ i i', i ≠ i' → |∑ c, p t i c * p t i' c| ≤ ((4:ℝ)^t)^(-(1/4:ℝ))) ∧
    (∀ t ≥ t₀, ∀ i i', i ≠ i' → |∑ c, q t i c * q t i' c| ≤ ((4:ℝ)^(t+1))^(-(1/4:ℝ))) ∧
    (∀ t ≥ t₀, ∀ i i', |∑ c, p (t+1) i c * q t i' c| ≤ ((4:ℝ)^(t+1))^(-(1/4:ℝ)))

/-- 若可数赋范集中的每个序列都有弱收敛子列，则空间自反。 -/
def H2 : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] (X : Type) [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X] (V : Set (StrongDual 𝕜 X)),
    V.Countable → (∀ v ∈ V, ‖v‖ ≤ 1) → (∀ x ε, 0 < ε → ∃ v ∈ V, ‖x‖ - ε ≤ ‖v x‖) →
    (∀ u : ℕ → StrongDual 𝕜 X, (∀ n, u n ∈ V) →
      ∃ (φ : ℕ → ℕ) (f : StrongDual 𝕜 X), StrictMono φ ∧
      ∀ Φ : StrongDual 𝕜 (StrongDual 𝕜 X), Tendsto (fun n => Φ (u (φ n))) atTop (𝓝 (Φ f))) →
    Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 X)

/-- 利用矩阵与自反性判据，构造算子均为标量加紧算子的空间，同时给出标量迹和两种等价范数。 -/
def H3 : Prop :=
  ∀ (𝕜:Type) [RCLike 𝕜],
  (∃ t₀:ℕ, 4≤t₀ ∧ ∃ (p:∀ t, Fin (8*4^t)→Fin (4^t)→ℝ) (q:∀ t, Fin (8*4^t)→Fin (4^(t+1))→ℝ),
   (∀t i c, p t i c^2=1/4^t) ∧ (∀t i c, q t i c^2=1/4^(t+1)) ∧
   (∀t c c', ∑ i, p t i c*p t i c'=if c=c' then 8 else 0) ∧
   (∀t c c', ∑ i, q t i c*q t i c'=if c=c' then 2 else 0) ∧
   (∀t c c', ∑ i, p t i c*q t i c'=0) ∧
   (∀t≥t₀, ∀i i', i≠i'→|∑ c, p t i c*p t i' c|≤((4:ℝ)^t)^(-(1/4:ℝ))) ∧
   (∀t≥t₀, ∀i i', i≠i'→|∑ c, q t i c*q t i' c|≤((4:ℝ)^(t+1))^(-(1/4:ℝ))) ∧
   (∀t≥t₀, ∀i i', |∑ c, p (t+1) i c*q t i' c|≤((4:ℝ)^(t+1))^(-(1/4:ℝ)))) →
  (∀ (X:Type) [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
   [TopologicalSpace.SeparableSpace X] (V:Set (StrongDual 𝕜 X)),
   V.Countable → (∀ v∈V, ‖v‖≤1) → (∀ x ε, 0<ε→∃ v∈V, ‖x‖-ε≤‖v x‖) →
   (∀ u:ℕ→StrongDual 𝕜 X, (∀ n, u n∈V)→∃ (φ:ℕ→ℕ) (f:StrongDual 𝕜 X), StrictMono φ ∧
     ∀ Φ:StrongDual 𝕜 (StrongDual 𝕜 X), Tendsto (fun n=>Φ (u (φ n))) atTop (𝓝 (Φ f))) →
   Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 X)) →
  ∃ (X:Type) (_:NormedAddCommGroup X) (_:NormedSpace 𝕜 X),
   CompleteSpace X ∧ TopologicalSpace.SeparableSpace X ∧ ¬FiniteDimensional 𝕜 X ∧
   Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 X) ∧
   (∀ T:X→L[𝕜] X, ∃ (c:𝕜) (K:X→L[𝕜] X), IsCompactOperator K ∧ T=c•ContinuousLinearMap.id 𝕜 X+K) ∧
   (∃z∈(Submodule.span 𝕜 (Set.range fun p:X×StrongDual 𝕜 X=>
       p.2.comp (ContinuousLinearMap.apply 𝕜 X p.1))).topologicalClosure,
     z (ContinuousLinearMap.id 𝕜 X)=1 ∧ ∀ K:X→L[𝕜] X, IsCompactOperator K→z K=0) ∧
   (∃ ν:Seminorm 𝕜 X, (∃ C:ℝ, ∀ x, ‖x‖≤ν x∧ν x≤C*‖x‖) ∧
     ∀ s>0, ∃ ρ>0, ∀ (u:ℕ→X) u₀, (∀ f:StrongDual 𝕜 X, Tendsto (fun n=>f (u n)) atTop (𝓝 (f u₀)))→
       (∀ n, ν (u n)≤1)→(∀ n, s≤ν (u n-u₀))→ν u₀≤1-ρ) ∧
   (∃ ν:Seminorm 𝕜 (StrongDual 𝕜 X), (∃ C:ℝ, ∀ x, ‖x‖≤ν x∧ν x≤C*‖x‖) ∧
     ∀ s>0, ∃ ρ>0, ∀ (u:ℕ→StrongDual 𝕜 X) u₀, (∀ x:X, Tendsto (fun n=>u n x) atTop (𝓝 (u₀ x)))→
       (∀ n, ν (u n)≤1)→(∀ n, s≤ν (u n-u₀))→ν u₀≤1-ρ)

/-- 在原空间与对偶空间上使用一致 Kadec–Klee 估计，获得所需的等价范数。 -/
def H4 : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] (X : Type) [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X],
    ¬ FiniteDimensional 𝕜 X →
    Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 X) →
    (∀ T : X →L[𝕜] X, ∃ (c : 𝕜) (K : X →L[𝕜] X),
      IsCompactOperator K ∧ T = c • ContinuousLinearMap.id 𝕜 X + K) →
    (∃ z ∈ (Submodule.span 𝕜 (Set.range fun p : X × StrongDual 𝕜 X =>
        p.2.comp (ContinuousLinearMap.apply 𝕜 X p.1))).topologicalClosure,
      z (ContinuousLinearMap.id 𝕜 X) = 1 ∧ ∀ K : X →L[𝕜] X, IsCompactOperator K → z K = 0) →
    (∃ ν : Seminorm 𝕜 X, (∃ C : ℝ, ∀ x, ‖x‖ ≤ ν x ∧ ν x ≤ C * ‖x‖) ∧
      ∀ s > 0, ∃ ρ > 0, ∀ (u : ℕ → X) u₀,
        (∀ f : StrongDual 𝕜 X, Tendsto (fun n => f (u n)) atTop (𝓝 (f u₀))) →
        (∀ n, ν (u n) ≤ 1) → (∀ n, s ≤ ν (u n - u₀)) → ν u₀ ≤ 1 - ρ) →
    (∃ ν : Seminorm 𝕜 (StrongDual 𝕜 X), (∃ C : ℝ, ∀ x, ‖x‖ ≤ ν x ∧ ν x ≤ C * ‖x‖) ∧
      ∀ s > 0, ∃ ρ > 0, ∀ (u : ℕ → StrongDual 𝕜 X) u₀,
        (∀ x : X, Tendsto (fun n => u n x) atTop (𝓝 (u₀ x))) →
        (∀ n, ν (u n) ≤ 1) → (∀ n, s ≤ ν (u n - u₀)) → ν u₀ ≤ 1 - ρ) →
    ∃ (Y : Type) (_ : NormedAddCommGroup Y) (_ : NormedSpace 𝕜 Y) (_ : X ≃L[𝕜] Y),
      ∀ T : Y →L[𝕜] Y, ∃ y : Y, ‖y‖ = 1 ∧ ‖T y‖ = ‖T‖

/-- 连续线性同构保持完备性和无限维性。 -/
theorem exists_over (w : H1) (r : H2) (build : H3) (renorm : H4)
    (𝕜 : Type) [RCLike 𝕜] : OMA.S_mo_232291.ExistsSpaceWithNormAttainment 𝕜 := by
  obtain ⟨X, nX, sX, completeX, sepX, infX, reflX, scalar, trace, primal, dual⟩ :=
    build 𝕜 w (r 𝕜)
  letI : NormedAddCommGroup X := nX
  letI : NormedSpace 𝕜 X := sX
  letI : CompleteSpace X := completeX
  letI : TopologicalSpace.SeparableSpace X := sepX
  obtain ⟨Y, nY, sY, e, attains⟩ := renorm 𝕜 X infX reflX scalar trace primal dual
  letI : NormedAddCommGroup Y := nY
  letI : NormedSpace 𝕜 Y := sY
  let u : X ≃ᵤ Y :=
    ⟨e.toLinearEquiv.toEquiv, e.lipschitz.uniformContinuous, e.symm.lipschitz.uniformContinuous⟩
  refine ⟨Y, nY, sY, u.completeSpace_iff.mp completeX, ?_, attains⟩
  intro h
  exact infX e.symm.toLinearEquiv.finiteDimensional

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_232291.main := by
  intro w r build renorm
  exact Or.inr (exists_over w r build renorm ℂ)

end OMA.R_mo_232291_R2
