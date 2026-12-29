-- corrects: mo-146209
import Mathlib

/-! Source: https://mathoverflow.net/questions/146209
The map from embeddings of the open unit ball to their frame at 0 is a homotopy equivalence. -/
namespace OMA.S_mo_146209_c2

open scoped Manifold ContDiff

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable def ball (n : ℕ) : TopologicalSpace.Opens (E n) :=
  ⟨Metric.ball 0 1, Metric.isOpen_ball⟩

noncomputable def origin (n : ℕ) : ball n :=
  ⟨0, Metric.mem_ball_self zero_lt_one⟩

theorem main :
    ∀ (n : ℕ) (M : Type*) [TopologicalSpace M] [T2Space M]
      [SecondCountableTopology M] [ChartedSpace (E n) M]
      [IsManifold 𝓘(ℝ, E n) ∞ M]
      (b : Module.Basis (Fin n) ℝ (TangentSpace 𝓘(ℝ, E n) (origin n))),
    let Emb := {f : ball n → M // Manifold.IsSmoothEmbedding 𝓘(ℝ, E n) 𝓘(ℝ, E n) ∞ f}
    -- Weak smooth topology. On a compact set lying in a chart, test each
    -- derivative order, including zero. Extensions outside the ball are immaterial.
    letI : TopologicalSpace Emb := TopologicalSpace.generateFrom
      {S | ∃ (c : OpenPartialHomeomorph M (E n)), c ∈ atlas (E n) M ∧
        ∃ (K : Set (E n)), IsCompact K ∧ K ⊆ Metric.ball 0 1 ∧
        ∃ (k : ℕ) (U : Set (ContinuousMultilinearMap ℝ (fun _ : Fin k => E n) (E n))),
          IsOpen U ∧ S = {f : Emb |
            (∀ x : ball n, x.val ∈ K → f.val x ∈ c.source) ∧
            ∃ g : E n → E n, (∀ x : ball n, g x.val = c (f.val x)) ∧
              Set.MapsTo (iteratedFDeriv ℝ k g) K U}}
    let FM := {q : M × (Fin n → TangentBundle 𝓘(ℝ, E n) M) //
      ∃ a : Module.Basis (Fin n) ℝ (TangentSpace 𝓘(ℝ, E n) q.1),
        ∀ j, q.2 j = ⟨q.1, a j⟩}
    ∃ ψ : ContinuousMap.HomotopyEquiv Emb FM, ∀ f : Emb,
      (ψ f).val = (f.val (origin n), fun j =>
        tangentMap 𝓘(ℝ, E n) 𝓘(ℝ, E n) f.val ⟨origin n, b j⟩) := by
  sorry

end OMA.S_mo_146209_c2
