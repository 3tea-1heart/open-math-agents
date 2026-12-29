import OMAReductions.R_wp_monomial_conjecture_on_noetherian_local_rings_R3

/-!
Split H2 by Finite R vs ¬ Finite R.
-/

namespace OMA.R_wp_monomial_conjecture_on_noetherian_local_rings_R3_H2_R1

open IsLocalRing

def H1 : Prop :=
  ∀ (R : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsLocalRing R] (d : ℕ), Finite R → ringKrullDim R = d →
    ∀ x : Fin d → R, (Ideal.span (Set.range x)).radical = maximalIdeal R →
    ∀ N : ℕ, ∃ t ≥ N,
      (∏ i, x i) ^ t ∉ Ideal.span (Set.range fun i => x i ^ (t + 1))

def H2 : Prop :=
  ∀ (R : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsLocalRing R] (d : ℕ), ¬ Finite R → ringKrullDim R = d →
    ∀ x : Fin d → R, (Ideal.span (Set.range x)).radical = maximalIdeal R →
    ∀ N : ℕ, ∃ t ≥ N,
      (∏ i, x i) ^ t ∉ Ideal.span (Set.range fun i => x i ^ (t + 1))

theorem main : H1 → H2 → OMA.R_wp_monomial_conjecture_on_noetherian_local_rings_R3.H2 := by
  intro h1 h2 R _ _ _ _ d
  by_cases h : Finite R
  · exact h1 R d h
  · exact h2 R d (h)

end OMA.R_wp_monomial_conjecture_on_noetherian_local_rings_R3_H2_R1
