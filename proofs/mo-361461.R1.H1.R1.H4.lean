import OMAReductions.R_mo_361461_R1_H1_R1

/-!
Deduces the Four Exponentials Conjecture (`OMA.R_mo_361461_R1.H1`) from
`OAI.NumberTheory.Transcendence.Exponential.LogAI.{0}` (Schanuel's conjecture
for logarithms of algebraic numbers).
-/

theorem OMA.solution : OMA.R_mo_361461_R1_H1_R1.H4 := by
  intro hL x y hx hy
  by_contra hall
  push_neg at hall
  let qbar := OAI.NumberTheory.Transcendence.qbar
  have hexp : ∀ i j : Fin 2, Complex.exp (x i * y j) ∈ qbar := fun i j => by
    have h := hall i j
    unfold Transcendental at h
    exact (not_not.mp h).isIntegral
  have hx0 : x 0 ≠ 0 := hx.ne_zero 0
  have hx1 : x 1 ≠ 0 := hx.ne_zero 1
  have hy0 : y 0 ≠ 0 := hy.ne_zero 0
  have hy1 : y 1 ≠ 0 := hy.ne_zero 1
  let ℓ : Fin 4 → ℂ := ![x 0 * y 0, x 0 * y 1, x 1 * y 0, x 1 * y 1]
  have hℓe : ∀ k : Fin 4, Complex.exp (ℓ k) ∈ qbar := by
    intro k; fin_cases k <;> simp [ℓ, hexp]
  by_cases hli4 : LinearIndependent ℚ ℓ
  · have ha := hL (Fin 4) ℓ hℓe hli4
    let P : MvPolynomial (Fin 4) qbar :=
      MvPolynomial.X 0 * MvPolynomial.X 3 - MvPolynomial.X 1 * MvPolynomial.X 2
    have hP0 : P ≠ 0 := by
      intro h0
      have hc1 : MvPolynomial.coeff (Finsupp.single (0 : Fin 4) 1 + Finsupp.single 3 1)
          (MvPolynomial.X 0 * MvPolynomial.X 3 : MvPolynomial (Fin 4) qbar) = 1 := by
        rw [show (MvPolynomial.X 0 * MvPolynomial.X 3 : MvPolynomial (Fin 4) qbar) =
          MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 3 1) 1 by
            rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, mul_one],
          MvPolynomial.coeff_monomial, if_pos rfl]
      have hc2 : MvPolynomial.coeff (Finsupp.single (0 : Fin 4) 1 + Finsupp.single 3 1)
          (MvPolynomial.X 1 * MvPolynomial.X 2 : MvPolynomial (Fin 4) qbar) = 0 := by
        rw [show (MvPolynomial.X 1 * MvPolynomial.X 2 : MvPolynomial (Fin 4) qbar) =
          MvPolynomial.monomial (Finsupp.single 1 1 + Finsupp.single 2 1) 1 by
            rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, mul_one],
          MvPolynomial.coeff_monomial, if_neg (fun h => by have := congrArg (fun f => f 0) h; simp at this)]
      have hsub := congrArg (MvPolynomial.coeff (Finsupp.single (0 : Fin 4) 1 + Finsupp.single 3 1)) h0
      rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_zero, hc1, hc2, sub_zero] at hsub
      exact one_ne_zero hsub
    exact hP0 (ha (by simp [P, ℓ]; ring))
  · rw [Fintype.not_linearIndependent_iff] at hli4
    obtain ⟨c, hc0, hne⟩ := hli4
    have hrel : (c 0 : ℂ) * (x 0 * y 0) + (c 1 : ℂ) * (x 0 * y 1) +
        (c 2 : ℂ) * (x 1 * y 0) + (c 3 : ℂ) * (x 1 * y 1) = 0 := by
      simp only [Fin.sum_univ_four, ℓ, Rat.smul_def, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons] at hc0
      exact hc0
    have hcase : ∀ (u v : Fin 2 → ℂ) (a : Fin 4 → ℚ),
        LinearIndependent ℚ u → LinearIndependent ℚ v → u 0 ≠ 0 → v 1 ≠ 0 →
        (∀ i j : Fin 2, Complex.exp (u i * v j) ∈ qbar) →
        a 3 ≠ 0 →
        (a 0 : ℂ) * (u 0 * v 0) + (a 1 : ℂ) * (u 0 * v 1) +
          (a 2 : ℂ) * (u 1 * v 0) + (a 3 : ℂ) * (u 1 * v 1) = 0 → False := by
      intro u v a hu hv hu0 hv1 hmem ha3 hsum
      let ℓ3 : Fin 3 → ℂ := ![u 0 * v 0, u 0 * v 1, u 1 * v 0]
      have hℓ3e : ∀ k : Fin 3, Complex.exp (ℓ3 k) ∈ qbar := by
        intro k; fin_cases k <;> simp [ℓ3, hmem]
      by_cases hli3 : LinearIndependent ℚ ℓ3
      · have ha := hL (Fin 3) ℓ3 hℓ3e hli3
        let P : MvPolynomial (Fin 3) qbar :=
          MvPolynomial.C (algebraMap ℚ qbar (a 0)) * (MvPolynomial.X 0 * MvPolynomial.X 0) +
          MvPolynomial.C (algebraMap ℚ qbar (a 1)) * (MvPolynomial.X 0 * MvPolynomial.X 1) +
          MvPolynomial.C (algebraMap ℚ qbar (a 2)) * (MvPolynomial.X 0 * MvPolynomial.X 2) +
          MvPolynomial.C (algebraMap ℚ qbar (a 3)) * (MvPolynomial.X 1 * MvPolynomial.X 2)
        have hP0 : P ≠ 0 := by
          intro h0
          let m := Finsupp.single (1 : Fin 3) 1 + Finsupp.single 2 1
          have hcm : ∀ i j : Fin 3, MvPolynomial.coeff m
              (MvPolynomial.X i * MvPolynomial.X j : MvPolynomial (Fin 3) qbar) =
              if Finsupp.single i 1 + Finsupp.single j 1 = m then 1 else 0 := fun i j => by
            rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, mul_one,
              MvPolynomial.coeff_monomial]
          have hc := congrArg (MvPolynomial.coeff m) h0
          simp only [P, MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_zero, hcm] at hc
          have h00 : Finsupp.single (0 : Fin 3) 1 + Finsupp.single 0 1 ≠ m := fun h => by
            have := congrArg (fun f => f 0) h; simp [m] at this
          have h01 : Finsupp.single (0 : Fin 3) 1 + Finsupp.single 1 1 ≠ m := fun h => by
            have := congrArg (fun f => f 0) h; simp [m] at this
          have h02 : Finsupp.single (0 : Fin 3) 1 + Finsupp.single 2 1 ≠ m := fun h => by
            have := congrArg (fun f => f 0) h; simp [m] at this
          have h12 : Finsupp.single (1 : Fin 3) 1 + Finsupp.single 2 1 = m := rfl
          simp only [if_neg h00, if_neg h01, if_neg h02, if_pos h12, mul_zero, zero_add, mul_one] at hc
          exact ha3 ((algebraMap ℚ qbar).injective (hc.trans (map_zero _).symm))
        have hEv : MvPolynomial.aeval ℓ3 P = 0 := by
          simp only [P, map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
            ℓ3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
          change (a 0 : ℂ) * (u 0 * v 0 * (u 0 * v 0)) + (a 1 : ℂ) * (u 0 * v 0 * (u 0 * v 1)) +
            (a 2 : ℂ) * (u 0 * v 0 * (u 1 * v 0)) + (a 3 : ℂ) * (u 0 * v 1 * (u 1 * v 0)) = 0
          linear_combination (u 0 * v 0) * hsum
        exact hP0 (ha hEv)
      · rw [Fintype.not_linearIndependent_iff] at hli3
        obtain ⟨d, hd0, hdn⟩ := hli3
        have hdsum : (d 0 : ℂ) * (u 0 * v 0) + (d 1 : ℂ) * (u 0 * v 1) + (d 2 : ℂ) * (u 1 * v 0) = 0 := by
          simp only [Fin.sum_univ_three, ℓ3, Rat.smul_def, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons] at hd0
          exact hd0
        have hd2 : d 2 ≠ 0 := by
          intro hd20
          have hpair := (linearIndependent_fin2.mp hv).2
          have hvdep : (d 0 : ℂ) * v 0 + (d 1 : ℂ) * v 1 = 0 := by
            have : u 0 * ((d 0 : ℂ) * v 0 + (d 1 : ℂ) * v 1) = 0 := by
              rw [hd20] at hdsum; push_cast at hdsum; linear_combination hdsum
            exact (mul_eq_zero.mp this).resolve_left hu0
          by_cases hd00 : d 0 = 0
          · have hd10 : d 1 = 0 := by
              rw [hd00] at hvdep; simp only [Rat.cast_zero, zero_mul, zero_add] at hvdep
              have := (mul_eq_zero.mp hvdep).resolve_right hv1
              exact_mod_cast this
            obtain ⟨k, hk⟩ := hdn
            fin_cases k <;> simp [hd00, hd10, hd20] at hk
          · exact hpair (-(d 1 / d 0)) (by
              have hd0c : (d 0 : ℂ) ≠ 0 := by exact_mod_cast hd00
              change (-(d 1 / d 0) : ℚ) • v 1 = v 0
              rw [Rat.smul_def]; push_cast; field_simp; linear_combination -hvdep)
        let t : ℂ := v 0 / v 1
        let α : ℚ := -d 0 / d 2
        let β : ℚ := -d 1 / d 2
        let γ : ℚ := -(d 2 * a 0 - a 2 * d 0) / (d 2 * a 3)
        let δ : ℚ := -(d 2 * a 1 - a 2 * d 1) / (d 2 * a 3)
        have hd2c : (d 2 : ℂ) ≠ 0 := by exact_mod_cast hd2
        have ha3c : (a 3 : ℂ) ≠ 0 := by exact_mod_cast ha3
        have hq1 : u 1 * v 0 = (α : ℂ) * (u 0 * v 0) + (β : ℂ) * (u 0 * v 1) := by
          simp only [α, β]; push_cast; field_simp; linear_combination hdsum
        have hq2 : u 1 * v 1 = (γ : ℂ) * (u 0 * v 0) + (δ : ℂ) * (u 0 * v 1) := by
          simp only [γ, δ]; push_cast; field_simp; linear_combination (d 2 : ℂ) * hsum - (a 2 : ℂ) * hdsum
        have hquad : (γ : ℂ) * t ^ 2 + ((δ - α : ℚ) : ℂ) * t + (-β : ℚ) = 0 := by
          have : u 0 * v 1 * ((γ : ℂ) * (v 0 / v 1) ^ 2 + ((δ - α : ℚ) : ℂ) * (v 0 / v 1) + (-β : ℚ)) = 0 := by
            push_cast; field_simp
            linear_combination -(v 0 * hq2 - v 1 * hq1)
          exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero hu0 hv1)
        have ht_alg : t ∈ qbar := by
          let Q : Polynomial ℚ := Polynomial.C γ * Polynomial.X ^ 2 + Polynomial.C (δ - α) * Polynomial.X + Polynomial.C (-β)
          have hQ0 : Q ≠ 0 := by
            intro hQ0
            have hγα : δ = α := by
              have := congrArg (fun p => p.coeff 1) hQ0
              simp [Q] at this; exact sub_eq_zero.mp this
            have hγ0 : γ = 0 := by
              have := congrArg (fun p => p.coeff 2) hQ0
              simp [Q] at this; exact this
            have hrel_u : u 1 = (α : ℂ) * u 0 := by
              rw [hγ0, hγα] at hq2; push_cast at hq2
              have : v 1 * (u 1 - (α : ℂ) * u 0) = 0 := by linear_combination hq2
              exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hv1)
            by_cases hα0 : α = 0
            · exact hu.ne_zero 1 (by simpa [hα0] using hrel_u)
            · exact (linearIndependent_fin2.mp hu).2 α⁻¹ (by
                change α⁻¹ • u 1 = u 0
                rw [Rat.smul_def, hrel_u]
                have hαc : (α : ℂ) ≠ 0 := by exact_mod_cast hα0
                push_cast; field_simp)
          have halg : IsAlgebraic ℚ t := ⟨Q, hQ0, by simpa [Q, Polynomial.aeval_def] using hquad⟩
          exact halg.isIntegral
        let ℓ2 : Fin 2 → ℂ := ![u 0 * v 0, u 0 * v 1]
        have hli2 : LinearIndependent ℚ ℓ2 := by
          rw [linearIndependent_fin2]
          refine ⟨mul_ne_zero hu0 hv1, fun q hq => (linearIndependent_fin2.mp hv).2 q ?_⟩
          change q • (u 0 * v 1) = u 0 * v 0 at hq
          change q • v 1 = v 0
          rw [Rat.smul_def] at hq ⊢
          exact mul_left_cancel₀ hu0 (by linear_combination hq)
        have ha2 := hL (Fin 2) ℓ2 (fun k => by fin_cases k; exact hmem 0 0; exact hmem 0 1) hli2
        let P2 : MvPolynomial (Fin 2) qbar :=
          MvPolynomial.C ⟨t, ht_alg⟩ * MvPolynomial.X 1 - MvPolynomial.X 0
        have hP20 : P2 ≠ 0 := by
          intro h0
          have hc := congrArg (MvPolynomial.coeff (Finsupp.single 0 1)) h0
          have hne : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single 0 1 := fun h => by
            have := congrArg (fun f => f 0) h; simp at this
          simp [P2, MvPolynomial.coeff_X, MvPolynomial.coeff_C_mul, hne] at hc
        have hEv2 : MvPolynomial.aeval ℓ2 P2 = 0 := by
          simp only [P2, map_sub, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, ℓ2, t,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
          change (v 0 / v 1) * (u 0 * v 1) - u 0 * v 0 = 0
          field_simp; ring
        exact hP20 (ha2 hEv2)
    have hswap : ∀ z : Fin 2 → ℂ, z ∘ ⇑(Equiv.swap (0 : Fin 2) 1) = ![z 1, z 0] :=
      fun z => funext fun i => by fin_cases i <;> rfl
    obtain ⟨k, hk⟩ := hne
    fin_cases k
    · exact hcase ![x 1, x 0] ![y 1, y 0] ![c 3, c 2, c 1, c 0]
        (by rw [← hswap x]; exact hx.comp (Equiv.swap 0 1) (Equiv.injective _))
        (by rw [← hswap y]; exact hy.comp (Equiv.swap 0 1) (Equiv.injective _))
        hx1 hy0 (fun i j => by fin_cases i <;> fin_cases j <;> simp [hexp]) hk
        (by simp; linear_combination hrel)
    · exact hcase ![x 1, x 0] y ![c 2, c 3, c 0, c 1]
        (by rw [← hswap x]; exact hx.comp (Equiv.swap 0 1) (Equiv.injective _))
        hy hx1 hy1 (fun i j => by fin_cases i <;> fin_cases j <;> simp [hexp]) hk
        (by simp; linear_combination hrel)
    · exact hcase x ![y 1, y 0] ![c 1, c 0, c 3, c 2]
        hx (by rw [← hswap y]; exact hy.comp (Equiv.swap 0 1) (Equiv.injective _))
        hx0 hy0 (fun i j => by fin_cases i <;> fin_cases j <;> simp [hexp]) hk
        (by simp; linear_combination hrel)
    · exact hcase x y c hx hy hx0 hy1 hexp hk hrel
