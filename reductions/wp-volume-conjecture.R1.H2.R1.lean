import OMAReductions.R_wp_volume_conjecture_R1

/-!
Split H2 at strands = 300.
-/

namespace OMA.R_wp_volume_conjecture_R1_H2_R1

open CategoryTheory Filter Set OMA.S_wp_volume_conjecture
open scoped BigOperators Topology

def H1 : Prop :=
  ∀ (strands : ℕ), strands ≤ 300 → ∀ (word : Word), 3 ≤ strands →
    (∀ crossing ∈ word, crossing.1 + 1 < strands) →
    ∀ tube : TubeDomain → Sphere, Topology.IsOpenEmbedding tube →
      coreImage tube = braidClosure strands word →
    ∀ z : SingularChains ℤ (TopCat.of (Exterior tube)) 3,
      IsFundamental (exteriorBoundary tube) z →
      0 ≤ simplicialVolume (exteriorBoundary tube) z →
      simplicialVolume (exteriorBoundary tube) z ≤
        (z.mapRange (fun a : ℤ => (a : ℝ)) (by simp)).sum (fun _ a => |a|) →
      (SupportedIn (exteriorBoundary tube) z → simplicialVolume (exteriorBoundary tube) z = 0) →
    ∃ J : ℕ → Laurent,
      (∀ n, IsReducedJones strands word (n + 2) (J n)) ∧
      Tendsto (fun n => jonesGrowth (J n) (n + 2)) atTop
        (𝓝 (Real.exp (regularIdealTetrahedronVolume *
          simplicialVolume (exteriorBoundary tube) z / (2 * Real.pi))))

def H2 : Prop :=
  ∀ (strands : ℕ), 300 < strands → ∀ (word : Word), 3 ≤ strands →
    (∀ crossing ∈ word, crossing.1 + 1 < strands) →
    ∀ tube : TubeDomain → Sphere, Topology.IsOpenEmbedding tube →
      coreImage tube = braidClosure strands word →
    ∀ z : SingularChains ℤ (TopCat.of (Exterior tube)) 3,
      IsFundamental (exteriorBoundary tube) z →
      0 ≤ simplicialVolume (exteriorBoundary tube) z →
      simplicialVolume (exteriorBoundary tube) z ≤
        (z.mapRange (fun a : ℤ => (a : ℝ)) (by simp)).sum (fun _ a => |a|) →
      (SupportedIn (exteriorBoundary tube) z → simplicialVolume (exteriorBoundary tube) z = 0) →
    ∃ J : ℕ → Laurent,
      (∀ n, IsReducedJones strands word (n + 2) (J n)) ∧
      Tendsto (fun n => jonesGrowth (J n) (n + 2)) atTop
        (𝓝 (Real.exp (regularIdealTetrahedronVolume *
          simplicialVolume (exteriorBoundary tube) z / (2 * Real.pi))))

theorem main : H1 → H2 → OMA.R_wp_volume_conjecture_R1.H2 := by
  intro h1 h2 strands
  by_cases h : strands ≤ 300
  · exact h1 strands h
  · exact h2 strands (Nat.lt_of_not_ge h)

end OMA.R_wp_volume_conjecture_R1_H2_R1
