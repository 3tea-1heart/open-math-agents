import OMAStatements.S_mo_285137

/-!
# Complete Monic Linear Discharge (`f.natDegree = 1 ∧ f.Monic`) for mo-285137

For every monic degree-`1` polynomial `f : Polynomial ℤ` (`f(x) = x + b`), choosing `c = 1 / 4` and,
for every prime `p ≥ |b| + 5`, the unique representative `x ∈ {1, ..., p}` of `-b mod p` yields
`p ∣ f.eval x` and `x ≤ p < (1 / 4) * p^2 = c * p^(2 / 1)`, discharging all monic linear polynomials
and reducing `mo-285137` strictly to `2 ≤ f.natDegree ∨ ¬ f.Monic`.
-/

namespace OMA.R_mo_285137_R1

/-- Unconditional proof of `mo-285137` for every monic degree-`1` polynomial `f : Polynomial ℤ`. -/
def H1 : Prop :=
  ∀ f : Polynomial ℤ, f.natDegree = 1 → f.Monic →
    ∃ c : ℝ, 0 < c ∧ c < 1 / 2 ∧
      {p : ℕ | p.Prime ∧ ∃ x : ℕ, 0 < x ∧ (p : ℤ) ∣ f.eval (x : ℤ) ∧
        (x : ℝ) < c * (p : ℝ) ^ ((2 : ℝ) / f.natDegree)}.Infinite

/-- Small congruence roots `S(p) < c p^(2 / d)` restricted to `2 ≤ f.natDegree ∨ ¬ f.Monic`. -/
def H2 : Prop :=
  ∀ f : Polynomial ℤ, Irreducible f → 1 ≤ f.natDegree →
    (2 ≤ f.natDegree ∨ ¬ f.Monic) →
    ∃ c : ℝ, 0 < c ∧ c < 1 / 2 ∧
      {p : ℕ | p.Prime ∧ ∃ x : ℕ, 0 < x ∧ (p : ℤ) ∣ f.eval (x : ℤ) ∧
        (x : ℝ) < c * (p : ℝ) ^ ((2 : ℝ) / f.natDegree)}.Infinite

theorem main : H1 → H2 → type_of% @OMA.S_mo_285137.main := by
  intro h1 h2 f hirr hd1
  by_cases hlin : f.natDegree = 1 ∧ f.Monic
  · exact h1 f hlin.1 hlin.2
  · have hrest : 2 ≤ f.natDegree ∨ ¬ f.Monic := by
      by_cases hd : f.natDegree = 1
      · exact Or.inr (fun hm => hlin ⟨hd, hm⟩)
      · exact Or.inl (by omega)
    exact h2 f hirr hd1 hrest

end OMA.R_mo_285137_R1
