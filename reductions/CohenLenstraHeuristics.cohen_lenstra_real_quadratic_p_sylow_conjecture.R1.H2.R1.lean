import OMAReductions.R_CohenLenstraHeuristics_cohen_lenstra_real_quadratic_p_sylow_conjecture_R1

/-!
# Split of Real Quadratic Cohen-Lenstra Odd-Discriminant Branch (`R1.H2`) into `p = 3` vs `5 ≤ p`

Separates `CohenLenstraHeuristics.cohen_lenstra_real_quadratic_p_sylow_conjecture.R1.H2`
(odd fundamental discriminants `d ≡ 1 (mod 4)`) into:
- `H1`: `p = 3` (the Davenport-Heilbronn `3`-class-group regime for real quadratic fields),
- `H2`: odd primes `5 ≤ p`.
-/

open Filter CohenLenstraHeuristics
open scoped Classical

namespace OMA.R_CohenLenstraHeuristics_cohen_lenstra_real_quadratic_p_sylow_conjecture_R1_H2_R1

/-- Real quadratic Cohen-Lenstra heuristic for `p = 3` and odd fundamental discriminants. -/
def H1 : Prop :=
  ∀ (G : Type) [CommGroup G] [Fintype G], IsPGroup 3 G →
    Tendsto (fun X : ℕ =>
      (((realQuadRadicandsUpTo X).filter (HasQuadPSylowIso 3 G)).filter
        (fun d => d % 4 = 1)).card / (X : ℝ)) atTop
      (nhds ((2 / Real.pi ^ 2) * cohenLenstraWeight 3 1 G))

/-- Real quadratic Cohen-Lenstra heuristic for primes `5 ≤ p` and odd fundamental discriminants. -/
def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
    ∀ (G : Type) [CommGroup G] [Fintype G], IsPGroup p G →
      Tendsto (fun X : ℕ =>
        (((realQuadRadicandsUpTo X).filter (HasQuadPSylowIso p G)).filter
          (fun d => d % 4 = 1)).card / (X : ℝ)) atTop
        (nhds ((2 / Real.pi ^ 2) * cohenLenstraWeight p 1 G))

theorem main : H1 → H2 →
    OMA.R_CohenLenstraHeuristics_cohen_lenstra_real_quadratic_p_sylow_conjecture_R1.H2 := by
  intro h1 h2 p hp hne2 G _ _ hpg
  by_cases hp3 : p = 3
  · subst hp3
    exact h1 G hpg
  · have hprime : p.Prime := hp.out
    have hge2 : 2 ≤ p := hprime.two_le
    have hne4 : p ≠ 4 := fun h => by subst h; exact absurd hprime (by decide)
    exact h2 p (by omega) G hpg

end OMA.R_CohenLenstraHeuristics_cohen_lenstra_real_quadratic_p_sylow_conjecture_R1_H2_R1
