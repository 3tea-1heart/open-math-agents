import OMAReductions.R_burdzy_brownian_trace_arcs_finite_intersection_R1

/-!
# Reduction of `burdzy-brownian-trace-arcs-finite-intersection.R1.H2` Discharging `q = r` and Splitting Horizontal vs General Pairs

Discharges the diagonal case `q = r` unconditionally via `Relation.ReflTransGen.refl`, and
splits distinct rational pairs `q ≠ r` into vertically aligned pairs (`q.1 = r.1`, `q.2 ≠ r.2`)
and horizontally separated pairs (`q.1 ≠ r.1`).
-/

open OMA.S_burdzy_brownian_trace_arcs_finite_intersection
open Set MeasureTheory ProbabilityTheory
open scoped NNReal

namespace OMA.R_burdzy_brownian_trace_arcs_finite_intersection_R1_H2_R2

/-- Crossing-equivalence for distinct vertically aligned rational pairs (`q.1 = r.1`, `q.2 ≠ r.2`). -/
def H1 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℝ≥0 → Ω → ℝ), IsBrownianReal X P → IsBrownianReal Y P →
    IndepFun (fun ω t => X t ω) (fun ω t => Y t ω) P →
    ∀ q r : ℚ × ℚ, q.1 = r.1 → q.2 ≠ r.2 → ∀ᵐ ω ∂P,
      ∀ (hq : (Prod.map (↑) (↑) q : Plane) ∉ Trace X Y ω)
        (hr : (Prod.map (↑) (↑) r : Plane) ∉ Trace X Y ω),
        Relation.ReflTransGen
          (fun a b : {x : Plane // x ∉ Trace X Y ω} =>
            (closure (pathComponentIn (Trace X Y ω)ᶜ a.1) ∩
             closure (pathComponentIn (Trace X Y ω)ᶜ b.1)).Nonempty) ⟨_, hq⟩ ⟨_, hr⟩

/-- Crossing-equivalence for horizontally separated rational pairs (`q.1 ≠ r.1`). -/
def H2 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℝ≥0 → Ω → ℝ), IsBrownianReal X P → IsBrownianReal Y P →
    IndepFun (fun ω t => X t ω) (fun ω t => Y t ω) P →
    ∀ q r : ℚ × ℚ, q.1 ≠ r.1 → ∀ᵐ ω ∂P,
      ∀ (hq : (Prod.map (↑) (↑) q : Plane) ∉ Trace X Y ω)
        (hr : (Prod.map (↑) (↑) r : Plane) ∉ Trace X Y ω),
        Relation.ReflTransGen
          (fun a b : {x : Plane // x ∉ Trace X Y ω} =>
            (closure (pathComponentIn (Trace X Y ω)ᶜ a.1) ∩
             closure (pathComponentIn (Trace X Y ω)ᶜ b.1)).Nonempty) ⟨_, hq⟩ ⟨_, hr⟩

theorem main : H1 → H2 → OMA.R_burdzy_brownian_trace_arcs_finite_intersection_R1.H2 := by
  intro h1 h2 Ω _ P _ X Y hX hY hind q r
  by_cases h1eq : q.1 = r.1
  · by_cases h2eq : q.2 = r.2
    · have hqr : q = r := Prod.ext h1eq h2eq
      subst hqr
      exact Filter.Eventually.of_forall fun ω hq hr => Relation.ReflTransGen.refl
    · exact h1 Ω P X Y hX hY hind q r h1eq h2eq
  · exact h2 Ω P X Y hX hY hind q r h1eq

end OMA.R_burdzy_brownian_trace_arcs_finite_intersection_R1_H2_R2
