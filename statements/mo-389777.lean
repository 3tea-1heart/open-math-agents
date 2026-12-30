import Mathlib

namespace OMA.S_mo_389777

open MeasureTheory Filter
open scoped Topology

/-- 长度单位球的实值测度。 -/
noncomputable def ballMass {L : Type} [MeasurableSpace L] (μ : Measure L)
    (length : L → ℝ) : ℝ :=
  (μ {x | length x ≤ 1}).toReal

/-- 归一化的短曲线因子。在截断长度 ε 处取值 1，更长的曲线不贡献因子。 -/
noncomputable def weight (ε x : ℝ) : ℝ :=
  Real.negMulLog (min x ε) / Real.negMulLog ε

/-- 有限覆盖下 Thurston 单位球体积比的短曲线判据。

M 参数化基面度量，S 和 Y 分别表示两层的 measured laminations 空间，L 和 Lp 是相应的长度函数。
C 参数化基面简单闭曲线。曲线 i 的原像有 r i 个分支，分支覆盖度 k i j 之和为 d。
假设两层分别满足 Arana-Herrera–Athreya 定理 1.5 型估计（arXiv:1907.06287）。
这里把截断处的归一化常数吸收到 a、b 中，覆盖层的短曲线按基面曲线和分支编号。

则体积比与各短曲线因子的 r i - 1 次幂之积可比，且有统一上界。
存在统一正下界当且仅当所有原像不连通的曲线都有统一正长度下界。
沿任何压缩这类曲线的序列，比值趋于零，因而不可能恒定。 -/
theorem main :
    ∀ (M C S Y : Type) [MeasurableSpace S] [MeasurableSpace Y]
      (μ : Measure S) (ν : Measure Y) (L : M → S → ℝ) (Lp : M → Y → ℝ)
      (d N : ℕ) (r : C → ℕ) (k : ∀ i, Fin (r i) → ℕ)
      (ℓ : M → C → ℝ) (short : M → Finset C) (ε a b : ℝ),
    0 < d → (∀ i j, 0 < k i j) → (∀ i, ∑ j, k i j = d) →
    0 < ε → ε ≤ Real.exp (-1) → 0 < a → a ≤ b →
    (∀ X i, 0 < ℓ X i) → (∀ X i, i ∈ short X ↔ ℓ X i ≤ ε) →
    (∀ X, (short X).card ≤ N) →
    (∀ X, ballMass μ (L X) * (∏ i ∈ short X, weight ε (ℓ X i)) ∈ Set.Icc a b) →
    (∀ X, ballMass ν (Lp X) *
        (∏ i ∈ short X, ∏ j : Fin (r i), weight ε (k i j * ℓ X i)) ∈ Set.Icc a b) →
    let R := fun X => ballMass μ (L X) / ballMass ν (Lp X)
    let P := fun X => ∏ i ∈ short X, weight ε (ℓ X i) ^ (r i - 1)
    let K := b / a * (2 : ℝ) ^ ((d - 1) * N)
    (∀ X, 0 < R X ∧ a / b * P X ≤ R X ∧ R X ≤ K * P X ∧ R X ≤ K) ∧
    ((∃ c : ℝ, 0 < c ∧ ∀ X, c ≤ R X) ↔
      ∃ δ : ℝ, 0 < δ ∧ ∀ X i, 2 ≤ r i → δ ≤ ℓ X i) ∧
    (∀ (X : ℕ → M) (i : ℕ → C), (∀ n, 2 ≤ r (i n)) →
      Tendsto (fun n => ℓ (X n) (i n)) atTop (𝓝 0) →
      Tendsto (fun n => R (X n)) atTop (𝓝 0) ∧ ¬ ∃ c : ℝ, ∀ Z, R Z = c) := by sorry

end OMA.S_mo_389777
