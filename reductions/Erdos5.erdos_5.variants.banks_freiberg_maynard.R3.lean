import FormalConjectures.ErdosProblems.«5»
import Mathlib

/- 分别使用 Bombieri–Vinogradov、低标记质量的对称函数族、带权分块筛和极限论证。
前两项同已合并的 Erdos5.erdos_5.variants.hildebrand_maier.R2（OpenAI, Apache 2.0）。 -/
open scoped ContDiff
namespace OMA.R_Erdos5_erdos_5_variants_banks_freiberg_maynard_R3

def H1 : Prop :=
  ∀ A : ℝ, 0 < A → ∃ b : ℝ, 0 < b ∧ ∃ M : ℝ, 0 < M ∧ ∃ x₀ : ℝ, 1 < x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
      (∑ q ∈ Finset.Icc 1 ⌊x ^ (1 / 2 : ℝ) * Real.log x ^ (-b)⌋₊,
        (((Finset.range q).sup fun c => if Nat.Coprime c q then
          NNReal.mk |(∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => n % q = c),
            ArithmeticFunction.vonMangoldt n) - x / q.totient| (abs_nonneg _) else 0 : NNReal) : ℝ))
        ≤ M * x * Real.log x ^ (-A)

def H2 : Prop :=
  ∀ l τ e : ℝ, 0 < l → 0 < τ → 0 < e → ∃ k : ℕ, ∃ f : (j : ℕ) → (Fin j → ℝ) → ℝ,
      (0 < k ∧ (∀ j, j ≤ k → ContDiff ℝ ∞ (f j) ∧ HasCompactSupport (f j) ∧
        tsupport (f j) ⊆ {t | (∀ i, 0 < t i) ∧ ∑ i, t i < τ} ∧
        ∀ (σ : Equiv.Perm (Fin j)) (t : Fin j → ℝ), f j (t ∘ σ) = f j t) ∧ (∀ j, k < j → f j = 0)) ∧
      f 0 = 0 ∧ 0 < ∑ j ∈ Finset.range (k + 1), l ^ j / j.factorial * ∫ t, f j t ^ 2 ∧
      (l * ∑ j ∈ Finset.range (k + 1), l ^ j / j.factorial *
          ∫ t, (f j t + ∫ u : ℝ, f (j + 1) (Fin.snoc t u)) ^ 2) /
        (∑ j ∈ Finset.range (k + 1), l ^ j / j.factorial * ∫ t, f j t ^ 2) ≤ e

def H3 : Prop :=
  (∀ A : ℝ, 0 < A → ∃ b : ℝ, 0 < b ∧ ∃ M : ℝ, 0 < M ∧ ∃ x₀ : ℝ, 1 < x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
      (∑ q ∈ Finset.Icc 1 ⌊x ^ (1 / 2 : ℝ) * Real.log x ^ (-b)⌋₊,
        (((Finset.range q).sup fun c => if Nat.Coprime c q then
          NNReal.mk |(∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => n % q = c),
            ArithmeticFunction.vonMangoldt n) - x / q.totient| (abs_nonneg _) else 0 : NNReal) : ℝ))
        ≤ M * x * Real.log x ^ (-A)) →
    (∀ l τ e : ℝ, 0 < l → 0 < τ → 0 < e → ∃ k : ℕ, ∃ f : (j : ℕ) → (Fin j → ℝ) → ℝ,
      (0 < k ∧ (∀ j, j ≤ k → ContDiff ℝ ∞ (f j) ∧ HasCompactSupport (f j) ∧
        tsupport (f j) ⊆ {t | (∀ i, 0 < t i) ∧ ∑ i, t i < τ} ∧
        ∀ (σ : Equiv.Perm (Fin j)) (t : Fin j → ℝ), f j (t ∘ σ) = f j t) ∧ (∀ j, k < j → f j = 0)) ∧
      f 0 = 0 ∧ 0 < ∑ j ∈ Finset.range (k + 1), l ^ j / j.factorial * ∫ t, f j t ^ 2 ∧
      (l * ∑ j ∈ Finset.range (k + 1), l ^ j / j.factorial *
          ∫ t, (f j t + ∫ u : ℝ, f (j + 1) (Fin.snoc t u)) ^ 2) /
        (∑ j ∈ Finset.range (k + 1), l ^ j / j.factorial * ∫ t, f j t ^ 2) ≤ e) →
    ∀ (B : ℝ), 2 ≤ B → ∀ (J : ℕ) (T : Finset (Fin J)), T.card = 9 →
    ∀ᶠ X : ℕ in Filter.atTop,
      let h := ⌊100 / B ^ 2 * Real.log X⌋₊
      ∃ m ∈ Finset.Ioc X (2 * X),
        (∀ b : Fin J, ∀ u : Fin h, Nat.Prime (m + (b.val * h + u.val)) → b ∈ T) ∧
        ∃ b c : Fin J, b ≠ c ∧ (∃ u : Fin h, Nat.Prime (m + (b.val * h + u.val))) ∧
          ∃ v : Fin h, Nat.Prime (m + (c.val * h + v.val))

def H4 : Prop :=
  (∀ (B : ℝ), 2 ≤ B → ∀ (J : ℕ) (T : Finset (Fin J)), T.card = 9 →
    ∀ᶠ X : ℕ in Filter.atTop,
      let h := ⌊100 / B ^ 2 * Real.log X⌋₊
      ∃ m ∈ Finset.Ioc X (2 * X),
        (∀ b : Fin J, ∀ u : Fin h, Nat.Prime (m + (b.val * h + u.val)) → b ∈ T) ∧
        ∃ b c : Fin J, b ≠ c ∧ (∃ u : Fin h, Nat.Prime (m + (b.val * h + u.val))) ∧
          ∃ v : Fin h, Nat.Prime (m + (c.val * h + v.val))) →
    ∀ β : Fin 9 → ℝ, (∀ i, 0 ≤ β i) → Monotone β →
    ∃ i j, i < j ∧ β j - β i ∈ Erdos5.limitPointSet

theorem main : H1 → H2 → H3 → H4 → type_of% @Erdos5.erdos_5.variants.banks_freiberg_maynard := by
  intro bv low grid limit
  exact limit (grid bv low)

end OMA.R_Erdos5_erdos_5_variants_banks_freiberg_maynard_R3
