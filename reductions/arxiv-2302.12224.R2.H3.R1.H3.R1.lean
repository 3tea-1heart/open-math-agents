import OMAReductions.R_arxiv_2302_12224_R2_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_arxiv_2302_12224_R2_H3_R1_H3_R1

open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2302_12224
open scoped ENNReal
open Set

private def lateMeeting {V : Type} (n : ℕ) : Set ((ℕ → V) × (ℕ → V)) :=
  {w | ∃ i j : ℕ, n ≤ i ∧ n ≤ j ∧ w.1 i = w.2 j}

private def infiniteSite {V : Type} (G : SimpleGraph V) (x : V) : Prop :=
  (G.connectedComponentMk x).supp.Infinite
private def traceForest {d : ℕ} (ω : Configuration d) :=
  edgeGraph fun e => ω e = true

private noncomputable def step {d : ℕ} (ω : Configuration d)
    (x z : Vertex ℤ d) : Vertex ℤ d := by
  classical
  exact if infiniteSite (traceForest ω) z then z else x

private noncomputable def prob {d : ℕ} (ω : Configuration d)
    (x y : Vertex ℤ d) : ℝ :=
  (∑ i : Fin d, ((if step ω x (x + Pi.single i 1) = y then 1 else 0) +
    (if step ω x (x - Pi.single i 1) = y then 1 else 0))) / (2*d : ℝ)

private def pathLaw {d : ℕ} (ω : Configuration d) (x : Vertex ℤ d)
    (ρ : Measure (ℕ → Vertex ℤ d)) : Prop :=
  IsProbabilityMeasure ρ ∧ ∀ (u : ℕ → Vertex ℤ d) (n : ℕ),
    ρ.real {w | ∀ i ≤ n, w i = u i} =
      if u 0 = x then ∏ i ∈ Finset.range n, prob ω (u i) (u (i+1)) else 0

private def reachEvent {d : ℕ} (n : ℕ) : Set (Configuration d ×
    ((ℕ → Vertex ℤ d) × (ℕ → Vertex ℤ d))) :=
  {q | (traceForest q.1).Reachable (q.2.1 n) (q.2.2 n)}

private def PreservesSites {d : ℕ} (ω : Configuration d) (σ : Measure (Configuration d)) : Prop :=
  ∀ᵐ ω' ∂σ, ∀ x, infiniteSite (traceForest ω) x → infiniteSite (traceForest ω') x

private def PairBound {d : ℕ} (ω : Configuration d) (σ : Measure (Configuration d)) : Prop :=
  ∀ (x y : Vertex ℤ d) (ρ τ : Measure (ℕ → Vertex ℤ d)),
    infiniteSite (traceForest ω) x → infiniteSite (traceForest ω) y →
    pathLaw ω x ρ → pathLaw ω y τ →
    σ {ω' | (traceForest ω').Reachable x y} ≤ (ρ.prod τ) (lateMeeting 0)

/-- The remaining model-specific step uses the resampling statement in
Halberstam and Hutchcroft, Theorem 1.3, and Wilson's bound for two fixed sites.
Theorem 1.3 replaces the infinite trees by a wired uniform spanning forest
on the graph induced by their vertices. This gives site preservation and
null transfer. The fixed-site probability bound uses only whether the
two walk ranges intersect. Holding at a site leaves its range unchanged.
This form has no time index, conditioning on path prefixes, or estimates
for late meeting probabilities. -/
def H1 : Prop :=
  ∀ (d : ℕ) (β : ℝ), 0 < β →
    ∀ (μ : Measure (Configuration d)) [IsProbabilityMeasure μ], IsTorusLimit β μ →
    ∃ K : Configuration d → Measure (Configuration d),
      (∀ s : Set (Configuration d), MeasurableSet s →
        (∀ᵐ ω ∂μ, K ω s = 0) → μ s = 0) ∧
      ∀ᵐ ω ∂μ, IsProbabilityMeasure (K ω) ∧ PreservesSites ω (K ω) ∧ PairBound ω (K ω)

/-- For a fixed starting site, condition the two paths on their finite initial segments. -/
def H2 : Prop :=
  ∀ {d : ℕ} {ω : Configuration d} {x : Vertex ℤ d}
    (σ : Measure (Configuration d)) [IsProbabilityMeasure σ]
    (ρ : Measure (ℕ → Vertex ℤ d)),
    infiniteSite (traceForest ω) x → pathLaw ω x ρ → PreservesSites ω σ → PairBound ω σ →
    (∀ n, ∀ᵐ q ∂σ.prod ρ, infiniteSite (traceForest q.1) (q.2 n)) ∧
    (∀ n, (σ.prod (ρ.prod ρ)) (reachEvent n) ≤ (ρ.prod ρ) (lateMeeting n))

theorem main : H1 → H2 → OMA.R_arxiv_2302_12224_R2_H3_R1.H3 := by
  intro hfixed havg d β hβ μ hμ hlim
  obtain ⟨K, hnull, hK⟩ := hfixed d β hβ μ hlim
  refine ⟨K, hnull, ?_⟩
  filter_upwards [hK] with ω hω
  letI : IsProbabilityMeasure (K ω) := hω.1
  exact ⟨hω.1, fun _ ρ hx hρ => havg (K ω) ρ hx hρ hω.2.1 hω.2.2⟩

end OMA.R_arxiv_2302_12224_R2_H3_R1_H3_R1
