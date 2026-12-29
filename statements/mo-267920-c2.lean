-- corrects: mo-267920
import Mathlib

/-!
# Local coordinates by finitely many evaluations

Source: https://mathoverflow.net/questions/267920
Credit: @vince-gonzalez

Question 1 in the continuous case takes the dual with its norm topology.
The connected finite dimensional topological manifold is Hausdorff and
second countable, without boundary. The given map is a homeomorphism
onto its image. We ask whether near every point this remains true after
retaining just finitely many evaluations by elements of the Banach space.
The weak, smooth and holomorphic variants and the lifting question
are separate from this assertion.
-/

namespace OMA.S_mo_267920_c2

def localEvaluations {𝕜 X F : Type} [RCLike 𝕜] [TopologicalSpace X]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (i : X → F →L[𝕜] 𝕜) : Prop :=
  ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
    ∃ n : ℕ, ∃ f : Fin n → F,
      Topology.IsEmbedding (fun y : U => fun j => i y.val (f j))

theorem main :
  ∀ (𝕜 : Type) [RCLike 𝕜] (d : ℕ) (X : Type)
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ConnectedSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin d)) X]
    (F : Type) [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    (i : X → F →L[𝕜] 𝕜), Topology.IsEmbedding i → localEvaluations i := by
  sorry

end OMA.S_mo_267920_c2
