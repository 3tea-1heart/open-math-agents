import Mathlib

namespace OMA.S_mo_470365

open Filter
open scoped Topology unitInterval

/-- 一维重构：固定原点的原函数，其区间增量以高于一阶的精度逼近局部模型。 -/
def Reconstructs (γ K : ℝ) (A : I → I → ℝ) (F : I → ℝ) : Prop :=
  F 0 = 0 ∧ ∀ s t : I, s ≤ t →
    |F t - F s - A s t| ≤
      K / (1 - (1 / 2 : ℝ) ^ γ) * ((t : ℝ) - s) * ((t : ℝ) - s) ^ γ

/-- 对具有一致拼接误差界的局部增量，减去线性反项后的逐区间收敛
    推出重构原函数减去同一反项后的逐点收敛。系数 c 无须有界。 -/
theorem main :
    ∀ (γ K : ℝ), 0 < γ → 0 ≤ K →
    ∀ (A : ℕ → I → I → ℝ) (c : ℕ → ℝ) (B : I → I → ℝ),
    (∀ (n : ℕ) (s u t : I), s ≤ u → u ≤ t →
      |A n s t - A n s u - A n u t| ≤
        K * ((t : ℝ) - s) * ((t : ℝ) - s) ^ γ) →
    (∀ s t : I, s ≤ t →
      Tendsto (fun n => A n s t - c n * ((t : ℝ) - s)) atTop (𝓝 (B s t))) →
    (∀ n, ∃! F, Reconstructs γ K (A n) F) ∧
    (∃! G, Reconstructs γ K B G) ∧
    ∀ (F : ℕ → I → ℝ) (G : I → ℝ),
      (∀ n, Reconstructs γ K (A n) (F n)) → Reconstructs γ K B G →
      ∀ t : I, Tendsto (fun n => F n t - c n * (t : ℝ)) atTop (𝓝 (G t)) := by sorry

end OMA.S_mo_470365
