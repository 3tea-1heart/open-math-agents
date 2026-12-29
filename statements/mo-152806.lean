import Mathlib

namespace OMA.S_mo_152806

open NumberField
open scoped ComplexConjugate

/-- 数域可嵌入 CM 数域，当且仅当所有复嵌入下的复共轭来自同一个自同构。
这恰好刻画了全实数域和 CM 数域。 -/
theorem main :
    ∀ (K : Type) [Field K] [NumberField K],
      List.TFAE [
        IsTotallyReal K ∨ IsCMField K,
        ∃ (L : Type) (_ : Field L) (_ : NumberField L), IsCMField L ∧ Nonempty (K →+* L),
        ∃! σ : K ≃ₐ[ℚ] K, ∀ (φ : K →+* ℂ) (x : K), φ (σ x) = conj (φ x)
      ] := by sorry

end OMA.S_mo_152806
