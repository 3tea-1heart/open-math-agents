import Mathlib

namespace OMA.S_mo_492762

open MvPolynomial

/-- 两组变量的标准双分次。 -/
def biWeight {σ τ : Type} : σ ⊕ τ → ℕ × ℕ
  | .inl _ => (1, 0)
  | .inr _ => (0, 1)

/-- 由双次数恰为 c 的单项式生成的理想。c = (1,1) 时是无关理想。 -/
noncomputable def truncation (K σ τ : Type) [CommRing K] (c : ℕ × ℕ) :
    Ideal (MvPolynomial (σ ⊕ τ) K) :=
  Ideal.span ((fun d => monomial d (1 : K)) '' {d | Finsupp.weight biWeight d = c})

/-- 对每个双齐次理想，充分高的矩形截断与其饱和理想的截断相同，
由矩形左下角的单个双次数分量生成，并通过一次理想商恢复饱和理想。 -/
theorem main :
    ∀ (K σ τ : Type) [CommRing K] [IsNoetherianRing K] [Finite σ] [Finite τ]
      (I : Ideal (MvPolynomial (σ ⊕ τ) K)),
      (∀ p ∈ I, ∀ c : ℕ × ℕ, weightedHomogeneousComponent biWeight c p ∈ I) →
      let B := truncation K σ τ (1, 1)
      let S := ⨆ k : ℕ, I.colon (↑(B ^ k) : Set _)
      ∃ N : ℕ, ∀ a b : ℕ, N ≤ a → N ≤ b →
        let T := truncation K σ τ (a, b)
        let J := Ideal.span {p | p ∈ I ∧ IsWeightedHomogeneous biWeight p (a, b)}
        I ⊓ T = J ∧ S ⊓ T = J ∧ J.colon (T : Set _) = S := by sorry

end OMA.S_mo_492762
