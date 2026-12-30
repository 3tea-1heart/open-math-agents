import OMAStatements.S_arxiv_1911_04777

-- Reduction arxiv-1911.04777.R1 of On Class Numbers of Pure Quartic fields
-- Credit: @adavidzh

namespace OMA.R_arxiv_1911_04777_R1
open OMA.S_arxiv_1911_04777

/-- Even residues. -/
def H1 : Prop :=
  ∀ (p : ℕ) (hp : p.Prime) (K : Type) [Field K] [NumberField K] (hK : Module.finrank ℚ K = 4) (a : K) (ha : a ^ 4 = (p : K)) (F : Type) [Field F] [NumberField F] (hF : Module.finrank ℚ F = 2) (b : F) (hb : b ^ 2 = -(2 * (p : F))), p % 2 = 0 → (p % 32 = 15 →
      (ExactlyDivides 4 (NumberField.classNumber K) ↔ 16 ∣ NumberField.classNumber F)) ∧
    (p % 32 = 31 →
      (ExactlyDivides 4 (NumberField.classNumber K) ↔
        ExactlyDivides 8 (NumberField.classNumber F)))

/-- Odd residues. -/
def H2 : Prop :=
  ∀ (p : ℕ) (hp : p.Prime) (K : Type) [Field K] [NumberField K] (hK : Module.finrank ℚ K = 4) (a : K) (ha : a ^ 4 = (p : K)) (F : Type) [Field F] [NumberField F] (hF : Module.finrank ℚ F = 2) (b : F) (hb : b ^ 2 = -(2 * (p : F))), p % 2 ≠ 0 → (p % 32 = 15 →
      (ExactlyDivides 4 (NumberField.classNumber K) ↔ 16 ∣ NumberField.classNumber F)) ∧
    (p % 32 = 31 →
      (ExactlyDivides 4 (NumberField.classNumber K) ↔
        ExactlyDivides 8 (NumberField.classNumber F)))

theorem main : H1 → H2 →
    type_of% @OMA.S_arxiv_1911_04777.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro p hp K _inst3 _inst4 hK a ha F _inst9 _inst10 hF b hb
  by_cases hc : p % 2 = 0
  · exact @h1 p hp K _inst3 _inst4 hK a ha F _inst9 _inst10 hF b hb hc
  · exact @h2 p hp K _inst3 _inst4 hK a ha F _inst9 _inst10 hF b hb hc

end OMA.R_arxiv_1911_04777_R1
