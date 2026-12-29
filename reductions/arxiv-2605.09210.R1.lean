import OMAStatements.S_arxiv_2605_09210

-- Reduction arxiv-2605.09210.R1 of Generic vector fields on isolated complex hypersurface germs
-- Credit: @adavidzh

namespace OMA.R_arxiv_2605_09210_R1
open OMA.S_arxiv_2605_09210

/-- Even residues. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 0 < n → ∀ (f : Ambient n → ℂ) (hf : AnalyticAt ℂ f 0),
    f 0 = 0 → fderiv ℂ f 0 = 0 →
    let equation := toGerm f hf
    let jacobian := Ideal.span (Set.range (partialGerm f hf))
    IsReduced (LocalRingAtZero n ⧸ Ideal.span {equation}) →
    Module.Finite ℂ (LocalRingAtZero n ⧸ jacobian) →
    equation ∉ jacobian →
    ∀ (v : Fin (n + 1) → Ambient n → ℂ) (hv : ∀ i, AnalyticAt ℂ (v i) 0),
      (∀ i, v i 0 = 0) →
      ∀ k : LocalRingAtZero n,
        let component := fun i => toGerm (v i) (hv i)
        let I := Ideal.span (Set.range component)
        Module.Finite ℂ (LocalRingAtZero n ⧸ I) →
        (∑ i, component i * partialGerm f hf i) = k * equation →
        if Even n then colength (I ⊔ Ideal.span {k}) + 3 ≤ colength I
        else 3 ≤ colength (I ⊔ Ideal.span {equation})

/-- Odd residues. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 0 < n → ∀ (f : Ambient n → ℂ) (hf : AnalyticAt ℂ f 0),
    f 0 = 0 → fderiv ℂ f 0 = 0 →
    let equation := toGerm f hf
    let jacobian := Ideal.span (Set.range (partialGerm f hf))
    IsReduced (LocalRingAtZero n ⧸ Ideal.span {equation}) →
    Module.Finite ℂ (LocalRingAtZero n ⧸ jacobian) →
    equation ∉ jacobian →
    ∀ (v : Fin (n + 1) → Ambient n → ℂ) (hv : ∀ i, AnalyticAt ℂ (v i) 0),
      (∀ i, v i 0 = 0) →
      ∀ k : LocalRingAtZero n,
        let component := fun i => toGerm (v i) (hv i)
        let I := Ideal.span (Set.range component)
        Module.Finite ℂ (LocalRingAtZero n ⧸ I) →
        (∑ i, component i * partialGerm f hf i) = k * equation →
        if Even n then colength (I ⊔ Ideal.span {k}) + 3 ≤ colength I
        else 3 ≤ colength (I ⊔ Ideal.span {equation})

theorem main : H1 → H2 →
    type_of% @OMA.S_arxiv_2605_09210.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_arxiv_2605_09210_R1
