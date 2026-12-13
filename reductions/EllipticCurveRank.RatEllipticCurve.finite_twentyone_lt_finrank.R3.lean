import FormalConjectures.Wikipedia.EllipticCurveRank

/-!
# Rank-Band Split (`22 ≤ rank ≤ 28` vs. `29 ≤ rank`) for `EllipticCurveRank.RatEllipticCurve.finite_twentyone_lt_finrank.R3`

Splits `{E : RatEllipticCurve | 21 < E.rank}.Finite` into:
- `H1`: finiteness of rational elliptic curves with `21 < E.rank ∧ E.rank ≤ 28` (up to the Elkies record),
- `H2`: finiteness of rational elliptic curves with `28 < E.rank`,
recombining via `Set.Finite.union`.
-/

open EllipticCurveRank

namespace OMA.R_EllipticCurveRank_RatEllipticCurve_finite_twentyone_lt_finrank_R3

/-- Finiteness of rational elliptic curves of rank in `[22, 28]`. -/
def H1 : Prop :=
  {E : RatEllipticCurve | 21 < E.rank ∧ E.rank ≤ 28}.Finite

/-- Finiteness of rational elliptic curves of rank at least `29`. -/
def H2 : Prop :=
  {E : RatEllipticCurve | 28 < E.rank}.Finite

theorem main : H1 → H2 →
    type_of% @EllipticCurveRank.RatEllipticCurve.finite_twentyone_lt_finrank := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  refine (h1.union h2).subset ?_
  intro E hE
  by_cases hle : E.rank ≤ 28
  · exact Or.inl ⟨hE, hle⟩
  · exact Or.inr (Nat.lt_of_not_ge hle)

end OMA.R_EllipticCurveRank_RatEllipticCurve_finite_twentyone_lt_finrank_R3
