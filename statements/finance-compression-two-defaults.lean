import Mathlib

/-!
来源 https://lefttosolve.com/p/finance-compression-two-defaults

至多两家银行违约的清算问题。以下给出可行性判据，允许任意优先级分组。
固定违约银行和分界组后，只有含多个债权人的分界组可能需要比例参数。
-/

namespace OMA.S_finance_compression_two_defaults

/-- 优先级编号越小越先获偿。零负债对应的编号无关紧要。 -/
structure Market (n : ℕ) where
  L : Fin n → Fin n → ℚ
  e : Fin n → ℚ
  α : Fin n → ℚ
  β : Fin n → ℚ
  rank : Fin n → Fin n → Fin n
  nonneg : ∀ i j, 0 ≤ L i j
  diagonal : ∀ i, L i i = 0
  endowed : ∀ i, 0 ≤ e i
  alpha_mem : ∀ i, α i ∈ Set.Icc (0 : ℚ) 1
  beta_mem : ∀ i, β i ∈ Set.Icc (0 : ℚ) 1

abbrev Amounts (n : ℕ) := Fin n → Fin n → ℝ

noncomputable def Market.face {n : ℕ} (M : Market n) : Amounts n := fun i j => M.L i j

noncomputable def outflow {n : ℕ} (A : Amounts n) (i : Fin n) := ∑ j, A i j

noncomputable def inflow {n : ℕ} (A : Amounts n) (i : Fin n) := ∑ j, A j i

/-- R 是剩余负债，P 是实际付款，D 恰为违约银行集合。
违约行须付完可用预算。低优先级获付正数时，高优先级须已付清。
同级债权按比例支付，用交叉相乘处理已压缩至零的债权。 -/
def Clears {n : ℕ} (M : Market n) (D : Finset (Fin n)) (R P : Amounts n) : Prop :=
  (∀ i j, 0 ≤ P i j ∧ P i j ≤ R i j) ∧
  (∀ i ∉ D, outflow R i ≤ (M.e i : ℝ) + inflow P i ∧ ∀ j, P i j = R i j) ∧
  (∀ i ∈ D, (M.e i : ℝ) + inflow P i < outflow R i ∧
    outflow P i = (M.α i : ℝ) * M.e i + (M.β i : ℝ) * inflow P i ∧
    (∀ j k, M.rank i j < M.rank i k → P i j = R i j ∨ P i k = 0) ∧
    (∀ j k, M.rank i j = M.rank i k → P i j * R i k = P i k * R i j))

/-- 原始净负债减去禀赋，再计入其他银行未付给 i 的金额。 -/
noncomputable def gap {n : ℕ} (M : Market n) (Y : Amounts n) (i : Fin n) : ℝ :=
  outflow M.face i - inflow M.face i - M.e i + inflow Y i

def Tied {n : ℕ} (M : Market n) (i c : Fin n) : Prop :=
  ∃ j k, j ≠ k ∧ 0 < M.face i j ∧ 0 < M.face i k ∧ M.rank i j = c ∧ M.rank i k = c

/-- 左侧允许任意实数压缩与清算。右侧枚举至多两家违约银行及其分界组。
给定这些选择和至多两个未付比例后，关于剩余负债 R 和未付金额 Y 的条件均为线性。
若各行债权人优先级互异，比例函数的定义域为空。 -/
theorem main :
    ∀ (n : ℕ) (M : Market n),
      (∃ D : Finset (Fin n), D.card ≤ 2 ∧ ∃ C P : Amounts n,
        (∀ i j, 0 ≤ C i j ∧ C i j ≤ M.face i j) ∧
        (∀ i, outflow C i = inflow C i) ∧ Clears M D (M.face - C) P) ↔
      ∃ D : Finset (Fin n), D.card ≤ 2 ∧
        ∃ (cut : D → Fin n)
          (rate : {i : D // Tied M i.val (cut i)} → Set.Icc (0 : ℝ) 1)
          (R Y : Amounts n),
        (∀ i j, 0 ≤ Y i j ∧ Y i j ≤ R i j ∧ R i j ≤ M.face i j) ∧
        (∀ i, outflow R i - inflow R i = outflow M.face i - inflow M.face i) ∧
        (∀ i ∉ D, gap M Y i ≤ 0 ∧ ∀ j, Y i j = 0) ∧
        (∀ i : D, 0 < gap M Y i.val ∧
          outflow Y i.val = (1 - (M.β i.val : ℝ)) * outflow R i.val +
            (M.β i.val : ℝ) * gap M Y i.val +
            ((M.β i.val : ℝ) - M.α i.val) * M.e i.val ∧
          (∀ j, M.rank i.val j < cut i → Y i.val j = 0) ∧
          (∀ j, cut i < M.rank i.val j → Y i.val j = R i.val j)) ∧
        (∀ i : {i : D // Tied M i.val (cut i)}, ∀ j,
          M.rank i.val.val j = cut i.val →
            Y i.val.val j = (rate i).val * R i.val.val j) := by sorry

end OMA.S_finance_compression_two_defaults
