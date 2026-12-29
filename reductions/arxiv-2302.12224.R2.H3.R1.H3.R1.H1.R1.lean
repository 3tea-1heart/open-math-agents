import OMAReductions.R_arxiv_2302_12224_R2_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_arxiv_2302_12224_R2_H3_R1_H3_R1_H1_R1

open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2302_12224
open scoped BigOperators ENNReal Topology Classical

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

private def PreservesSites {d : ℕ} (ω : Configuration d) (σ : Measure (Configuration d)) : Prop :=
  ∀ᵐ ω' ∂σ, ∀ x, infiniteSite (traceForest ω) x → infiniteSite (traceForest ω') x

private def PairBound {d : ℕ} (ω : Configuration d) (σ : Measure (Configuration d)) : Prop :=
  ∀ (x y : Vertex ℤ d) (ρ τ : Measure (ℕ → Vertex ℤ d)),
    infiniteSite (traceForest ω) x → infiniteSite (traceForest ω) y →
    pathLaw ω x ρ → pathLaw ω y τ →
    σ {ω' | (traceForest ω').Reachable x y} ≤ (ρ.prod τ) (lateMeeting 0)

private noncomputable def box (d n : ℕ) : Finset (Vertex ℤ d) :=
  Fintype.piFinset fun _ : Fin d => Finset.Icc (-(n : ℤ)) (n : ℤ)

private noncomputable def boxSites {d : ℕ} (ω : Configuration d) (n : ℕ) : Finset (Vertex ℤ d) :=
  (box d n).filter fun x => infiniteSite (traceForest ω) x

private def move {d : ℕ} (x : Vertex ℤ d) (dir : Fin d × Bool) : Vertex ℤ d :=
  if dir.2 then x + Pi.single dir.1 1 else x - Pi.single dir.1 1

private def dirEdge {d : ℕ} (x : Vertex ℤ d) (dir : Fin d × Bool) : Edge ℤ d :=
  if dir.2 then (x, dir.1) else (x - Pi.single dir.1 1, dir.1)

private noncomputable def arbStep {d : ℕ} (ω : Configuration d) (n : ℕ)
    (f : boxSites ω n → Fin d × Bool) : Option (boxSites ω n) → Option (boxSites ω n)
  | none => none
  | some x =>
    let z := move x.1 (f x)
    if h : z ∈ boxSites ω n then some ⟨z, h⟩
    else if infiniteSite (traceForest ω) z then none
    else some x

private def IsWiredArb {d : ℕ} (ω : Configuration d) (n : ℕ)
    (f : boxSites ω n → Fin d × Bool) : Prop :=
  ∀ x : boxSites ω n, ∃ k : ℕ, (arbStep ω n f)^[k] (some x) = none

private noncomputable def wiredArbs {d : ℕ} (ω : Configuration d) (n : ℕ) :
    Finset (boxSites ω n → Fin d × Bool) :=
  Finset.univ.filter fun f => IsWiredArb ω n f

private noncomputable def arbEdges {d : ℕ} {ω : Configuration d} {n : ℕ}
    (f : boxSites ω n → Fin d × Bool) : Finset (Edge ℤ d) :=
  Finset.univ.image fun x : boxSites ω n => dirEdge x.1 (f x)

private noncomputable def arbConfig {d : ℕ} (ω : Configuration d) (n : ℕ)
    (f : boxSites ω n → Fin d × Bool) (e : Edge ℤ d) : Bool :=
  if infiniteSite (traceForest ω) e.1 ∨ infiniteSite (traceForest ω) (e.1 + Pi.single e.2 1)
  then if e ∈ arbEdges f then true else false
  else ω e

private def IsWiredUSFLimit {d : ℕ} (ω : Configuration d) (σ : Measure (Configuration d)) : Prop :=
  IsProbabilityMeasure σ ∧
  ∃ ns : ℕ → ℕ, StrictMono ns ∧
    ∀ (E : Finset (Edge ℤ d)) (c : Edge ℤ d → Bool),
      Tendsto (fun k =>
        (((wiredArbs ω (ns k)).filter fun f => ∀ e ∈ E, arbConfig ω (ns k) f e = c e).card : ℝ) /
        ((wiredArbs ω (ns k)).card : ℝ))
        atTop (𝓝 (σ {ω' | ∀ e ∈ E, ω' e = c e}).toReal)

/-- For dimension `2 ≤ d` and any torus limit `μ` of the arboreal gas at `β > 0`,
Halberstam and Hutchcroft (Theorem 1.3) gives a Markov kernel `K` that transfers
null sets and almost surely resamples the infinite-tree trace by a wired uniform
spanning forest limit `IsWiredUSFLimit ω (K ω)`. Compared to the parent target,
this drops the degenerate dimensions `d ≤ 1` and eliminates all random-walk laws,
meeting probabilities, site-preservation arguments, and Wilson-algorithm bounds. -/
def H1 : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (β : ℝ), 0 < β →
    ∀ (μ : Measure (Configuration d)) [IsProbabilityMeasure μ], IsTorusLimit β μ →
    ∃ K : Configuration d → Measure (Configuration d),
      (∀ s : Set (Configuration d), MeasurableSet s →
        (∀ᵐ ω ∂μ, K ω s = 0) → μ s = 0) ∧
      ∀ᵐ ω ∂μ, IsWiredUSFLimit ω (K ω)

/-- Any wired uniform spanning forest limit on the infinite sites of `ω`
almost surely preserves every infinite site of `ω`. -/
def H2 : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ (ω : Configuration d) (σ : Measure (Configuration d)),
    IsWiredUSFLimit ω σ → PreservesSites ω σ

/-- Any wired uniform spanning forest limit on the infinite sites of `ω`
satisfies Wilson's pairwise connectivity bound by the lazy random walk meeting
probability. -/
def H3 : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ (ω : Configuration d) (σ : Measure (Configuration d)),
    IsWiredUSFLimit ω σ → PairBound ω σ

/-- For `d ≤ 1`, a torus limit of the arboreal gas almost surely has no
infinite sites, so the parent target holds trivially with the identity kernel. -/
def H4 : Prop :=
  ∀ (d : ℕ), d ≤ 1 → ∀ (β : ℝ), 0 < β →
    ∀ (μ : Measure (Configuration d)) [IsProbabilityMeasure μ], IsTorusLimit β μ →
    ∃ K : Configuration d → Measure (Configuration d),
      (∀ s : Set (Configuration d), MeasurableSet s →
        (∀ᵐ ω ∂μ, K ω s = 0) → μ s = 0) ∧
      ∀ᵐ ω ∂μ, IsProbabilityMeasure (K ω) ∧ PreservesSites ω (K ω) ∧ PairBound ω (K ω)

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2302_12224_R2_H3_R1_H3_R1.H1 := by
  intro h1 h2 h3 h4 d β hβ μ hμ hlim
  by_cases hd : 2 ≤ d
  · obtain ⟨K, hnull, hK⟩ := h1 d hd β hβ μ hlim
    refine ⟨K, hnull, ?_⟩
    filter_upwards [hK] with ω hω
    have hd1 : 1 ≤ d := by omega
    exact ⟨hω.1, h2 d hd1 ω (K ω) hω, h3 d hd1 ω (K ω) hω⟩
  · exact h4 d (by omega) β hβ μ hlim

end OMA.R_arxiv_2302_12224_R2_H3_R1_H3_R1_H1_R1
