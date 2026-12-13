import OMAReductions.R_Transcendental_exp_exp_transcendental_R1

/-!
# Constant-Term Nonvanishing, Monic-Linear Discharge, and Irrationality (`deg = 1`) vs. Nonlinear Transcendence (`deg ≥ 2`) Split for `e ^ e` (`R1.H2`)

Unconditionally establishes two algebraic simplifications for
`Transcendental.exp_exp_transcendental.R1.H2`:
1. Every integer polynomial `P` with no integer roots (`∀ m : ℤ, P.eval m ≠ 0`) has nonzero
   constant term `P.coeff 0 ≠ 0`.
2. No monic linear integer polynomial (`P.natDegree = 1` and `P.leadingCoeff = 1`) can avoid
   integer roots, since `P.eval (-P.coeff 0) = 0`; hence every linear candidate satisfies
   `2 ≤ P.leadingCoeff`.

Splits the problem into:
- `H1`: irrationality of `e ^ e` (`P.natDegree = 1`, `2 ≤ P.leadingCoeff`, `P.coeff 0 ≠ 0`);
- `H2`: nonlinear algebraic independence (`2 ≤ P.natDegree`, `P.coeff 0 ≠ 0`).
-/

namespace OMA.R_Transcendental_exp_exp_transcendental_R1_H2_R1

private lemma not_monic_linear_of_no_int_roots {P : Polynomial ℤ}
    (hdeg : P.natDegree = 1) (hlc : P.leadingCoeff = 1)
    (hnoroot : ∀ m : ℤ, P.eval m ≠ 0) : False := by
  have hlin : P = Polynomial.C (P.coeff 1) * Polynomial.X + Polynomial.C (P.coeff 0) :=
    Polynomial.eq_X_add_C_of_degree_le_one (Polynomial.degree_le_of_natDegree_le hdeg.le)
  have hc1 : P.coeff 1 = 1 := by
    rw [← hdeg]
    exact hlc
  have heval : P.eval (-P.coeff 0) = 0 := by
    conv_lhs => rw [hlin]
    simp [hc1]
  exact hnoroot (-P.coeff 0) heval

/-- Linear case (irrationality of `e ^ e`): irreducible linear `P ∈ ℤ[X]` with `2 ≤ leadingCoeff`
and `P.coeff 0 ≠ 0`. -/
def H1 : Prop :=
  ∀ P : Polynomial ℤ, Irreducible P → P.natDegree = 1 → 2 ≤ P.leadingCoeff →
    P.coeff 0 ≠ 0 → (∀ m : ℤ, P.eval m ≠ 0) →
    Polynomial.aeval (Real.exp (Real.exp 1)) P ≠ 0

/-- Nonlinear case (`2 ≤ P.natDegree`): irreducible `P ∈ ℤ[X]` with `0 < leadingCoeff` and
`P.coeff 0 ≠ 0`. -/
def H2 : Prop :=
  ∀ P : Polynomial ℤ, Irreducible P → 2 ≤ P.natDegree → 0 < P.leadingCoeff →
    P.coeff 0 ≠ 0 → (∀ m : ℤ, P.eval m ≠ 0) →
    Polynomial.aeval (Real.exp (Real.exp 1)) P ≠ 0

theorem main :
    H1 → H2 → OMA.R_Transcendental_exp_exp_transcendental_R1.H2 := by
  intro h1 h2 P hirr hdeg hlc hnoroot
  have hc0 : P.coeff 0 ≠ 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    exact hnoroot 0
  by_cases hd1 : P.natDegree = 1
  · have hlc2 : 2 ≤ P.leadingCoeff := by
      by_contra hlt
      have hlc1 : P.leadingCoeff = 1 := by omega
      exact not_monic_linear_of_no_int_roots hd1 hlc1 hnoroot
    exact h1 P hirr hd1 hlc2 hc0 hnoroot
  · exact h2 P hirr (by omega) hlc hc0 hnoroot

end OMA.R_Transcendental_exp_exp_transcendental_R1_H2_R1
