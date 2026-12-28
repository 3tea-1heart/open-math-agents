import OMAReductions.R_Transcendental_exp_add_pi_transcendental_R1

/-!
# Polynomial Shear Reduction (`![e + π, π] ≃ ![e, π]`) and Lindemann Split for `e + π` (`R1.H1`)

Unconditionally proves that the invertible polynomial shear `(X 0, X 1) ↦ (X 0 + X 1, X 1)` on
`MvPolynomial (Fin 2) ℚ` transfers `AlgebraicIndependent ℚ ![Real.exp 1, Real.pi]` to
`AlgebraicIndependent ℚ ![Real.exp 1 + Real.pi, Real.pi]`, reducing
`Transcendental.exp_add_pi_transcendental.R1.H1` to:
- `H1`: Lindemann's theorem (`Transcendental ℚ Real.pi`);
- `H2`: conditional algebraic independence of `e` and `π` given `Transcendental ℚ Real.pi`.
-/

namespace OMA.R_Transcendental_exp_add_pi_transcendental_R1_H1_R1

open Real

private lemma algIndep_add_of_algIndep {x y : ℝ}
    (h : AlgebraicIndependent ℚ ![x, y]) : AlgebraicIndependent ℚ ![x + y, y] := by
  rw [algebraicIndependent_iff] at h ⊢
  intro p hp
  let shear : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] MvPolynomial (Fin 2) ℚ :=
    MvPolynomial.aeval ![MvPolynomial.X 0 + MvPolynomial.X 1, MvPolynomial.X 1]
  let invShear : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] MvPolynomial (Fin 2) ℚ :=
    MvPolynomial.aeval ![MvPolynomial.X 0 - MvPolynomial.X 1, MvPolynomial.X 1]
  have heval : ∀ f : MvPolynomial (Fin 2) ℚ,
      MvPolynomial.aeval ![x, y] (shear f) = MvPolynomial.aeval ![x + y, y] f := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C a => simp [shear]
    | add f g hf hg => simp [map_add, hf, hg]
    | mul_X f i hf =>
      rw [map_mul, map_mul, hf]
      fin_cases i <;> simp [shear]
  have hleft : ∀ f : MvPolynomial (Fin 2) ℚ, invShear (shear f) = f := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C a => simp [shear, invShear]
    | add f g hf hg => simp [map_add, hf, hg]
    | mul_X f i hf =>
      rw [map_mul, map_mul, hf]
      fin_cases i <;> simp [shear, invShear]
  have hq0 : shear p = 0 := h (shear p) (by rw [heval, hp])
  rw [← hleft p, hq0, map_zero]

/-- Lindemann's theorem: `π` is transcendental over `ℚ`. -/
def H1 : Prop := Transcendental ℚ Real.pi

/-- Algebraic independence of `e` and `π` over `ℚ`, given transcendence of `π`. -/
def H2 : Prop := Transcendental ℚ Real.pi → AlgebraicIndependent ℚ ![Real.exp 1, Real.pi]

theorem main :
    H1 → H2 → OMA.R_Transcendental_exp_add_pi_transcendental_R1.H1 := by
  intro hpi hind
  exact algIndep_add_of_algIndep (hind hpi)

end OMA.R_Transcendental_exp_add_pi_transcendental_R1_H1_R1
