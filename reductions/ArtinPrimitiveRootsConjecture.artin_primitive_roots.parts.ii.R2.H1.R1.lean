import OMAReductions.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_parts_ii_R2

/-!
Split H1 at Module.finrank ℚ K = 2.
-/

namespace OMA.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_parts_ii_R2_H1_R1

open ERH ArtinPrimitiveRootsConjecture

def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K ≤ 2 → ExtendedRiemannHypothesis K

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], 2 < Module.finrank ℚ K → ExtendedRiemannHypothesis K

theorem main : H1 → H2 → OMA.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_parts_ii_R2.H1 := by
  intro h1 h2 K _ _
  by_cases h : Module.finrank ℚ K ≤ 2
  · exact h1 K h
  · exact h2 K (Nat.lt_of_not_ge h)

end OMA.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_parts_ii_R2_H1_R1
