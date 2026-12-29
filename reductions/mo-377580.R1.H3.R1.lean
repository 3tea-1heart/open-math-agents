import OMAReductions.R_mo_377580_R1
open MeasureTheory Filter Metric Set OMA.S_mo_377580
open scoped Topology CompactlySupported ENNReal MeasureTheory
namespace OMA.R_mo_377580_R1_H3_R1

def H1 : Prop :=
  ∀ n m : ℕ, 0 < m → m ≤ n →
    let X := E n
    let P := {V : Submodule ℝ X // Module.finrank ℝ V = m}
    let F := fun ν : Measure X => ∃ V : P, ∃ c : ℝ≥0∞, 0 < c ∧ c < ⊤ ∧ ν = c • μH[(m:ℝ)].restrict (V.1 : Set X)
    let W := fun (u : ℕ → Measure X) (ν : Measure X) =>
      ∀ f : C_c(X, ℝ), Tendsto (fun i => ∫ x, f x ∂u i) atTop (𝓝 (∫ x, f x ∂ν))
    let Z := fun (μ : Measure X) (r : ℝ) => (ENNReal.ofReal (r^m))⁻¹ • μ.map (fun x => r⁻¹ • (x-0))
    let U := fun μ : Measure X => μ.Regular ∧ (0:X) ∈ μ.support ∧
      ∀ y ∈ μ.support, ∀ r : ℝ, 0 < r → μ (closedBall y r) = ENNReal.ofReal (r^m)
    let C := fun μ => ∀ r : ℝ, 0 < r → Z μ r = μ
    ∀ μ ν : Measure X, U μ → (ν.Regular ∧ ν ≠ 0 ∧ ∃ r : ℕ → ℝ, (∀ i, 0 < r i) ∧
      Tendsto r atTop atTop ∧ W (fun i => Z μ (r i)) ν) → C ν ∧ (F ν → F μ)

def H2 : Prop :=
  ∀ n m : ℕ, 0 < m → m ≤ n →
    let X := E n
    let P := {V : Submodule ℝ X // Module.finrank ℝ V = m}
    let F := fun ν : Measure X => ∃ V : P, ∃ c : ℝ≥0∞, 0 < c ∧ c < ⊤ ∧ ν = c • μH[(m:ℝ)].restrict (V.1 : Set X)
    let Z := fun (μ : Measure X) (r : ℝ) => (ENNReal.ofReal (r^m))⁻¹ • μ.map (fun x => r⁻¹ • (x-0))
    let U := fun μ : Measure X => μ.Regular ∧ (0:X) ∈ μ.support ∧
      ∀ y ∈ μ.support, ∀ r : ℝ, 0 < r → μ (closedBall y r) = ENNReal.ofReal (r^m)
    let C := fun μ => ∀ r : ℝ, 0 < r → Z μ r = μ
    ∃ ε : ℝ, 0 < ε ∧ ∀ ν : Measure X, U ν → C ν →
      (∃ V : P, (∫ z in ball 0 1, (infDist z (V.1 : Set X))^2 ∂ν) ≤ ε) → F ν

def H3 : Prop :=
  ∀ n m : ℕ, 0 < m → m ≤ n →
    let X := E n
    let P := {V : Submodule ℝ X // Module.finrank ℝ V = m}
    let F := fun ν : Measure X => ∃ V : P, ∃ c : ℝ≥0∞, 0 < c ∧ c < ⊤ ∧ ν = c • μH[(m:ℝ)].restrict (V.1 : Set X)
    let W := fun (u : ℕ → Measure X) (ν : Measure X) =>
      ∀ f : C_c(X, ℝ), Tendsto (fun i => ∫ x, f x ∂u i) atTop (𝓝 (∫ x, f x ∂ν))
    let Z := fun (μ : Measure X) (r : ℝ) => (ENNReal.ofReal (r^m))⁻¹ • μ.map (fun x => r⁻¹ • (x-0))
    let U := fun μ : Measure X => μ.Regular ∧ (0:X) ∈ μ.support ∧
      ∀ y ∈ μ.support, ∀ r : ℝ, 0 < r → μ (closedBall y r) = ENNReal.ofReal (r^m)
    let C := fun μ => ∀ r : ℝ, 0 < r → Z μ r = μ
    (∀ μ ν : Measure X, U μ → (ν.Regular ∧ ν ≠ 0 ∧ ∃ r : ℕ → ℝ, (∀ i, 0 < r i) ∧
      Tendsto r atTop atTop ∧ W (fun i => Z μ (r i)) ν) → C ν ∧ (F ν → F μ)) →
    (∃ ε : ℝ, 0 < ε ∧ ∀ ν : Measure X, U ν → C ν →
      (∃ V : P, (∫ z in ball 0 1, (infDist z (V.1 : Set X))^2 ∂ν) ≤ ε) → F ν) →
    let T := fun (μ ν : Measure X) (x : X) => ν.Regular ∧ ν ≠ 0 ∧ ∃ (r : ℕ → ℝ) (c : ℕ → ℝ≥0∞),
      (∀ i, 0 < r i) ∧ (∀ i, 0 < c i) ∧ (∀ i, c i ≠ ⊤) ∧ Tendsto r atTop (𝓝 0) ∧
      W (fun i => c i • μ.map (fun y => (r i)⁻¹ • (y-x))) ν
    let D := fun (μ : Measure X) (x : X) (r : ℝ) =>
      μ (closedEBall x (ENNReal.ofReal r)) / ENNReal.ofReal ((2*r)^(m:ℝ))
    let L := fun μ x => liminf (D μ x) (𝓝[>] 0)
    let B := fun μ x => limsup (D μ x) (𝓝[>] 0)
    ∀ μ : Measure X, IsFiniteMeasure μ → (∀ᵐ x ∂μ, ∃ A : X ≃L[ℝ] X, let ρ := μ.map A
        (0 < L ρ (A x) ∧ L ρ (A x) = B ρ (A x) ∧ B ρ (A x) < ⊤) ∧
        ∀ ν, T ρ ν (A x) → 0 < (m:ℝ) ∧ ν.Regular ∧ ν ≠ 0 ∧ ∃ c : ℝ, 0 < c ∧
          ∀ y ∈ ν.support, ∀ r : ℝ, 0 < r → ν (closedBall y r) = ENNReal.ofReal (c * r^(m:ℝ))) →
      ∀ᵐ x ∂μ, ∀ ν, T μ ν x → F ν

theorem main : H1 → H2 → H3 → OMA.R_mo_377580_R1.H3 := by
  intro hrig hgap hcross n m hm hmn
  exact hcross n m hm hmn (hrig n m hm hmn) (hgap n m hm hmn)
end OMA.R_mo_377580_R1_H3_R1
