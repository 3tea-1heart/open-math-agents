import Mathlib

namespace OMA.S_mo_315131

open Cardinal Order

/-- 取 θ = j(κ)，J 和 B 分别表示 j 在一元、二元函数上的作用。
这里只用初等性的两个推论，即尾段上的严格不等式和有界全称式在 κ 处的传递。
δ 是题中上确界定义的 κ₁。共尾度在外部计算。若 c 是长度 μ < δ 的共尾映射
（特别是传递模型 M 中的奇异性见证），则 μ 至少是外部的 κ⁺，且对每个 F，
c 的某一项严格超过 j(F)(κ) 在 μ 以下的所有值。 -/
theorem main :
    ∀ (κ : Cardinal.{0}), κ.IsRegular →
    let K := κ.ord.ToType
    ∀ (θ : Ordinal.{0}) (hθ : κ.ord < θ)
      (J : (K → K) → Set.Iio θ → Set.Iio θ)
      (B : (K → K → K) → Set.Iio θ → Set.Iio θ → Set.Iio θ),
    let p : Set.Iio θ := ⟨κ.ord, hθ⟩
    (∀ (f g : K → K) (a : K), (∀ x, a < x → f x < g x) → J f p < J g p) →
    (∀ (F : K → K → K) (f g : K → K),
      (∀ x y, y < f x → F x y < g x) → ∀ y, y < J f p → B F p y < J g p) →
    let δ := ⨆ f, (J f p).1
    δ ≤ θ ∧ κ < δ.cof ∧ δ.cof ≤ 2 ^ κ ∧
      ∀ (μ : Ordinal.{0}), μ < δ → ∀ (c : μ.ToType → δ.ToType),
        IsCofinal (Set.range c) →
        (succ κ).ord ≤ μ ∧
        ∀ F, ∃ i, ∀ y : Set.Iio θ, y.1 < μ → (B F p y).1 < (c i).toOrd.1 := by sorry

end OMA.S_mo_315131
