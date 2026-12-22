import OMAReductions.R_arxiv_2308_04204_R1

/-!
# Section Injectivity, Projection Surjectivity & Nonemptiness for arxiv-2308.04204.R1.H1

From `Function.RightInverse s p` (`∀ x, p (s x) = x`) and `[ConnectedSpace Base]`, `[ConnectedSpace L]`,
both spaces are nonempty, `p` is surjective, and `s` is injective.
-/

namespace OMA.R_arxiv_2308_04204_R1_H1_R1

open Set OMA.S_arxiv_2308_04204
open scoped BigOperators ContDiff Manifold

/-- Connected spaces are nonempty, and `RightInverse s p` forces `Surjective p` and `Injective s`. -/
def H1 : Prop :=
  ∀ (Base L : Type) [TopologicalSpace Base] [ConnectedSpace Base]
    [TopologicalSpace L] [ConnectedSpace L] (p : L → Base) (s : Base → L),
    Function.RightInverse s p →
    Nonempty Base ∧ Nonempty L ∧ Function.Surjective p ∧ Function.Injective s

/-- Toledo–Milnor–Wood upper bound equipped with nonemptiness, surjectivity of `p`, and injectivity of `s`. -/
def H2 : Prop :=
  ∀ (Base : Type) [TopologicalSpace Base] [T2Space Base] [SecondCountableTopology Base]
    [CompactSpace Base] [ConnectedSpace Base] [ChartedSpace ℂ Base]
    [IsManifold (𝓘(ℂ, ℂ)) ω Base]
    (L : Type) [TopologicalSpace L] [T2Space L] [SecondCountableTopology L]
    [ConnectedSpace L] [ChartedSpace C₂ L] [IsManifold (𝓘(ℂ, C₂)) ω L],
    Nonempty Base → Nonempty L →
    ComplexBallQuotient L → ∀ (p : L → Base), Continuous p → Function.Surjective p →
    SmoothDiscBundle p →
    ∀ (s : Base → L), ContMDiff (𝓘(ℝ, ℂ)) (𝓘(ℝ, C₂)) ∞ s →
      Function.Injective s → Function.RightInverse s p → ∀ (χ e c : ℤ),
      EulerCharacteristic (S := Base) χ → χ < 0 → EulerNumber p s e →
      DeterminantChernNumber s c → |c| ≤ -(e + χ)

theorem main : H1 → H2 → OMA.R_arxiv_2308_04204_R1.H1 := by
  intro h1 h2 Base _ _ _ _ _ _ _ L _ _ _ _ _ _ hq p hp hd s hs hri χ e c hχ hneg he hc
  obtain ⟨hB, hL, hsurj, hinj⟩ := h1 Base L p s hri
  exact h2 Base L hB hL hq p hp hsurj hd s hs hinj hri χ e c hχ hneg he hc

end OMA.R_arxiv_2308_04204_R1_H1_R1
