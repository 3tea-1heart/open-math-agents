import OMAReductions.R_wp_monomial_conjecture_on_noetherian_local_rings_R2_H2_R1

-- Credit: @qixingyiguan
/-!
Equal characteristic via power series. The two inputs are parameter normalization
(in the completion) and the direct summand property. The transfer below needs
no faithful flatness of the completion, nor multiplicativity of the retraction.
-/
namespace OMA.R_wp_monomial_conjecture_on_noetherian_local_rings_R2_H2_R1_H1_R1

open IsLocalRing RingTheory.Sequence MvPowerSeries

/-- Parameter normalization. One can take B to be the completion and K a
coefficient field. No choice of a coefficient field in R itself is required. -/
def H1 : Prop :=
  ∀ (R : Type) [CommRing R] [IsNoetherianRing R] [IsLocalRing R] (d : ℕ), 2 ≤ d →
    ringKrullDim R = d →
    ∀ x : Fin d → R, (Ideal.span (Set.range x)).radical = maximalIdeal R →
    ringChar R = ringChar (ResidueField R) →
    ∃ (K : Type) (_ : Field K) (B : Type) (_ : CommRing B)
      (_ : Algebra (MvPowerSeries (Fin d) K) B) (f : R →+* B),
      Module.Finite (MvPowerSeries (Fin d) K) B ∧
      Function.Injective (algebraMap (MvPowerSeries (Fin d) K) B) ∧
      ∀ i, f (x i) = algebraMap (MvPowerSeries (Fin d) K) B (X i)

/-- Direct summand property just for finite extensions of power series rings. -/
def H2 : Prop :=
  ∀ (d : ℕ) (K : Type) [Field K] (B : Type) [CommRing B]
    [Algebra (MvPowerSeries (Fin d) K) B],
    Module.Finite (MvPowerSeries (Fin d) K) B →
    Function.Injective (algebraMap (MvPowerSeries (Fin d) K) B) →
    ∃ π : B →ₗ[MvPowerSeries (Fin d) K] MvPowerSeries (Fin d) K, π 1 = 1

lemma diagonal {d : ℕ} {K : Type} [Field K] (t : ℕ)
    (c : Fin d → MvPowerSeries (Fin d) K) :
    ∑ i, c i * X i ^ (t + 1) ≠ (∏ i : Fin d, (X i : MvPowerSeries (Fin d) K)) ^ t := by
  let m : Fin d →₀ ℕ := ∑ i : Fin d, Finsupp.single i t
  have hm (i : Fin d) : m i = t := by
    simp [m, Finsupp.finsetSum_apply, Finsupp.single_apply]
  have hl : coeff m (∑ i, c i * X i ^ (t + 1)) = 0 := by
    rw [map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    exact X_pow_dvd_iff.mp (dvd_mul_left _ _) m (by rw [hm]; exact Nat.lt_succ_self _)
  have hr : coeff m ((∏ i : Fin d, (X i : MvPowerSeries (Fin d) K)) ^ t) = 1 := by
    rw [← Finset.prod_pow]
    simp only [X_pow_eq]
    rw [prod_monomial, Finset.prod_const_one]
    exact coeff_monomial_same _ _
  intro e
  rw [e, hr] at hl
  exact one_ne_zero hl

theorem main : H1 → H2 → OMA.R_wp_monomial_conjecture_on_noetherian_local_rings_R2_H2_R1.H1 := by
  intro normal split R _ _ _ d hd dim x hx _ hc t he
  obtain ⟨K, kf, B, br, alg, f, fin, inj, hf⟩ := normal R d hd dim x hx hc
  obtain ⟨π, hπ⟩ := split d K B fin inj
  obtain ⟨c, ec⟩ := Ideal.mem_span_range_iff_exists_fun.mp he
  have retract (a : MvPowerSeries (Fin d) K) (b : B) :
      π (algebraMap (MvPowerSeries (Fin d) K) B a * b) = a * π b := by
    rw [← Algebra.smul_def, map_smul, smul_eq_mul]
  have fix (a : MvPowerSeries (Fin d) K) :
      π (algebraMap (MvPowerSeries (Fin d) K) B a) = a := by
    simpa [hπ] using retract a 1
  apply diagonal t (fun i => π (f (c i)))
  have e := congrArg (fun z => π (f z)) ec
  simp only [map_sum, map_mul, map_pow, map_prod, hf] at e
  rw [← map_prod, ← map_pow, fix] at e
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) e
  rw [mul_comm (f (c i)), ← map_pow, retract, mul_comm]

end OMA.R_wp_monomial_conjecture_on_noetherian_local_rings_R2_H2_R1_H1_R1
