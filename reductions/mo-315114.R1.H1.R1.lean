import OMAReductions.R_mo_315114_R1

/-!
# Monotonicity Reduction of `Tendsto (countSemiprimes G) atTop atTop` in mo-315114.R1.H1

Because `countSemiprimes G` is monotone in `N`, `Tendsto (countSemiprimes G) atTop atTop` is
equivalent to the pure unboundedness statement `∀ M : ℕ, ∃ N : ℕ, M ≤ countSemiprimes G N`.
-/

namespace OMA.R_mo_315114_R1_H1_R1

open OMA.S_mo_315114 Filter

/-- Monotonicity of `countSemiprimes G` and deduction of `Tendsto _ atTop atTop` from unboundedness. -/
def H1 : Prop :=
  ∀ G : Polynomial ℤ,
    Monotone (countSemiprimes G) ∧
    ((∀ M : ℕ, ∃ N : ℕ, M ≤ countSemiprimes G N) →
      Tendsto (countSemiprimes G) atTop atTop)

/-- Filter-free unboundedness of semiprime values `G(n) = p * q` (`p < q` primes) for admissible quadratics. -/
def H2 : Prop :=
  ∀ G : Polynomial ℤ, G.natDegree = 2 → Irreducible G → 0 < G.leadingCoeff →
    (∃ n : ℤ, ¬ (2 : ℤ) ∣ G.eval n) →
    ∀ M : ℕ, ∃ N : ℕ, M ≤ countSemiprimes G N

theorem main : H1 → H2 → OMA.R_mo_315114_R1.H1 := by
  intro h1 h2 G hdeg hirr hpos hodd
  exact (h1 G).2 (h2 G hdeg hirr hpos hodd)

end OMA.R_mo_315114_R1_H1_R1
