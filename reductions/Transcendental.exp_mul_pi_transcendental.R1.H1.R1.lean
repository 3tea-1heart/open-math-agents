import OMAReductions.R_Transcendental_exp_mul_pi_transcendental_R1

/-!
# Monomial-Shift Reduction (`![e * π, π] ← ![e, π]`) and Lindemann Split for `e * π` (`R1.H1`)

Unconditionally proves that the polynomial endomorphism `(X 0, X 1) ↦ (X 0 * X 1, X 1)` on
`MvPolynomial (Fin 2) ℚ` is injective (mapping each exponent vector `(a, b)` injectively to
`(a, a + b)`), transferring `AlgebraicIndependent ℚ ![Real.exp 1, Real.pi]` to
`AlgebraicIndependent ℚ ![Real.exp 1 * Real.pi, Real.pi]`.

Reduces `Transcendental.exp_mul_pi_transcendental.R1.H1` to:
- `H1`: Lindemann's theorem (`Transcendental ℚ Real.pi`);
- `H2`: conditional algebraic independence of `e` and `π` given `Transcendental ℚ Real.pi`.
-/

namespace OMA.R_Transcendental_exp_mul_pi_transcendental_R1_H1_R1

private noncomputable def expShift (d : Fin 2 →₀ ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single (0 : Fin 2) (d 0) + Finsupp.single (1 : Fin 2) (d 0 + d 1)

private lemma expShift_injective : Function.Injective expShift := by
  intro d₁ d₂ h
  have h0 : expShift d₁ 0 = expShift d₂ 0 := congrArg (fun f => f 0) h
  have h1 : expShift d₁ 1 = expShift d₂ 1 := congrArg (fun f => f 1) h
  simp only [expShift, Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
    Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero, zero_add] at h0 h1
  ext i
  fin_cases i
  · exact h0
  · change d₁ 1 = d₂ 1
    omega

private lemma algIndep_mul_of_algIndep {x y : ℝ}
    (h : AlgebraicIndependent ℚ ![x, y]) : AlgebraicIndependent ℚ ![x * y, y] := by
  rw [algebraicIndependent_iff] at h ⊢
  intro p hp
  let mulSub : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] MvPolynomial (Fin 2) ℚ :=
    MvPolynomial.aeval ![MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1]
  have heval : ∀ f : MvPolynomial (Fin 2) ℚ,
      MvPolynomial.aeval ![x, y] (mulSub f) = MvPolynomial.aeval ![x * y, y] f := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C a => simp [mulSub]
    | add f g hf hg => simp [map_add, hf, hg]
    | mul_X f i hf =>
      rw [map_mul, map_mul, hf]
      fin_cases i <;> simp [mulSub]
  have hmon : ∀ (d : Fin 2 →₀ ℕ) (c : ℚ),
      mulSub (MvPolynomial.monomial d c) = MvPolynomial.monomial (expShift d) c := by
    intro d c
    have hd : d = Finsupp.single (0 : Fin 2) (d 0) + Finsupp.single (1 : Fin 2) (d 1) := by
      ext i
      fin_cases i <;> simp
    have hpow : MvPolynomial.monomial d c =
        MvPolynomial.C c * (MvPolynomial.X 0) ^ (d 0) * (MvPolynomial.X 1) ^ (d 1) := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.monomial_mul, mul_one, ← hd]
    rw [hpow]
    simp only [map_mul, map_pow, mulSub, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow]
    change MvPolynomial.C c * ((MvPolynomial.X 0) ^ (d 0) * (MvPolynomial.X 1) ^ (d 0)) *
        (MvPolynomial.X 1) ^ (d 1) = MvPolynomial.monomial (expShift d) c
    calc MvPolynomial.C c * ((MvPolynomial.X 0) ^ (d 0) * (MvPolynomial.X 1) ^ (d 0)) *
          (MvPolynomial.X 1) ^ (d 1)
        = MvPolynomial.C c * ((MvPolynomial.X 0) ^ (d 0) * (MvPolynomial.X 1) ^ (d 0 + d 1)) := by
          rw [pow_add]; ring
      _ = MvPolynomial.monomial (expShift d) c := by
          rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
            MvPolynomial.monomial_mul, one_mul, MvPolynomial.C_mul_monomial, mul_one]
          rfl
  have hq0 : mulSub p = 0 := h (mulSub p) (by rw [heval, hp])
  ext d
  rw [MvPolynomial.coeff_zero]
  have hcoeff : (mulSub p).coeff (expShift d) = 0 := by rw [hq0, MvPolynomial.coeff_zero]
  conv_lhs at hcoeff => rw [p.as_sum, map_sum]
  rw [MvPolynomial.coeff_sum] at hcoeff
  have hterm : ∀ e ∈ p.support,
      (mulSub (MvPolynomial.monomial e (p.coeff e))).coeff (expShift d) =
      if e = d then p.coeff d else 0 := by
    intro e _
    rw [hmon e (p.coeff e), MvPolynomial.coeff_monomial]
    by_cases hed : e = d
    · subst hed; simp
    · have hne : expShift e ≠ expShift d := fun heq => hed (expShift_injective heq)
      simp [hed, hne]
  rw [Finset.sum_congr rfl hterm] at hcoeff
  by_cases hd_mem : d ∈ p.support
  · simpa [hd_mem] using hcoeff
  · exact MvPolynomial.notMem_support_iff.mp hd_mem

/-- Lindemann's theorem: `π` is transcendental over `ℚ`. -/
def H1 : Prop := Transcendental ℚ Real.pi

/-- Algebraic independence of `e` and `π` over `ℚ`, given transcendence of `π`. -/
def H2 : Prop := Transcendental ℚ Real.pi → AlgebraicIndependent ℚ ![Real.exp 1, Real.pi]

theorem main :
    H1 → H2 → OMA.R_Transcendental_exp_mul_pi_transcendental_R1.H1 := by
  intro hpi hind
  exact algIndep_mul_of_algIndep (hind hpi)

end OMA.R_Transcendental_exp_mul_pi_transcendental_R1_H1_R1
