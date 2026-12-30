import OMAReductions.R_wp_volume_conjecture_R2

/-!
Split H1 at strands = 300.
-/

namespace OMA.R_wp_volume_conjecture_R2_H1_R1

open OMA.S_wp_volume_conjecture CategoryTheory Filter Set
open scoped Topology

def H1 : Prop :=
  ∀ (strands : ℕ), strands ≤ 300 → ∀ (word : Word), 0 < strands →
    (∀ crossing ∈ word, crossing.1 + 1 < strands) →
    ∀ tube : TubeDomain → Sphere, Topology.IsOpenEmbedding tube →
      coreImage tube = braidClosure strands word →
    ∀ n : ℕ, decoratedBracket 1 [] (n + 2) ∣ decoratedBracket strands word (n + 2)

def H2 : Prop :=
  ∀ (strands : ℕ), 300 < strands → ∀ (word : Word), 0 < strands →
    (∀ crossing ∈ word, crossing.1 + 1 < strands) →
    ∀ tube : TubeDomain → Sphere, Topology.IsOpenEmbedding tube →
      coreImage tube = braidClosure strands word →
    ∀ n : ℕ, decoratedBracket 1 [] (n + 2) ∣ decoratedBracket strands word (n + 2)

theorem main : H1 → H2 → OMA.R_wp_volume_conjecture_R2.H1 := by
  intro h1 h2 strands
  by_cases h : strands ≤ 300
  · exact h1 strands h
  · exact h2 strands (Nat.lt_of_not_ge h)

end OMA.R_wp_volume_conjecture_R2_H1_R1
