import OMAReductions.R_mo_76372_R2
import Mathlib

/-!
# Direct Bridge Proof `mo-76372.R2.H2`

-/

private lemma _linearIndependent_prime_logs_fin {ι : Type} [DecidableEq ι] (p : ι → ℕ)
    (hinj : Function.Injective p) (hprime : ∀ j, (p j).Prime) :
    LinearIndependent ℚ (fun j : ι => (Real.log (p j : ℝ) : ℂ)) := by
  rw [← LinearIndependent.iff_fractionRing ℤ ℚ]
  rw [linearIndependent_iff']
  intro s g hg i hi
  have hreal : ∑ j ∈ s, (g j : ℝ) * Real.log (p j : ℝ) = 0 := by
    have hre := congrArg Complex.re hg
    rw [Complex.re_sum] at hre
    simp only [zsmul_eq_mul, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.zero_re] at hre
    exact hre
  have hexp : ∏ j ∈ s, ((p j : ℝ) ^ (g j)) = 1 := by
    have h1 : Real.exp (∑ j ∈ s, (g j : ℝ) * Real.log (p j : ℝ)) = 1 := by
      rw [hreal, Real.exp_zero]
    rw [Real.exp_sum] at h1
    refine Eq.trans ?_ h1
    refine Finset.prod_congr rfl fun j _ => ?_
    have hp_pos : (0 : ℝ) < (p j : ℝ) := by exact_mod_cast (hprime j).pos
    rw [← Real.rpow_intCast, Real.rpow_def_of_pos hp_pos, mul_comm]
  let sPos := s.filter (fun j => 0 < g j)
  let sNeg := s.filter (fun j => g j < 0)
  have hprod_eq : (∏ j ∈ sPos, (p j) ^ (g j).toNat : ℕ) =
      (∏ j ∈ sNeg, (p j) ^ (-g j).toNat : ℕ) := by
    have hreal_eq : (∏ j ∈ sPos, ((p j : ℝ) ^ (g j).toNat)) =
        (∏ j ∈ sNeg, ((p j : ℝ) ^ (-g j).toNat)) := by
      have hpos_mul : (∏ j ∈ sPos, ((p j : ℝ) ^ (g j))) *
          (∏ j ∈ sNeg, ((p j : ℝ) ^ (g j))) = 1 := by
        have hunion : sPos ∪ sNeg = s.filter (fun j => g j ≠ 0) := by
          ext j
          simp only [sPos, sNeg, Finset.mem_union, Finset.mem_filter]
          by_cases hjs : j ∈ s
          · simp only [hjs, true_and]; constructor <;> [rintro (h | h); intro h] <;> omega
          · simp [hjs]
        have hdisj : Disjoint sPos sNeg := by
          rw [Finset.disjoint_filter]; intro j _ h1 h2; omega
        rw [← Finset.prod_union hdisj, hunion, ← hexp]
        refine Finset.prod_subset (Finset.filter_subset _ s) ?_
        intro j hj hnot
        have h0 : g j = 0 := by
          by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨hj, hne⟩)
        rw [h0, zpow_zero]
      have hneg_inv : ∏ j ∈ sNeg, ((p j : ℝ) ^ (g j)) =
          (∏ j ∈ sNeg, ((p j : ℝ) ^ (-g j).toNat))⁻¹ := by
        rw [← Finset.prod_inv_distrib]
        refine Finset.prod_congr rfl fun j hj => ?_
        have hlt : g j < 0 := (Finset.mem_filter.mp hj).2
        have hnat : ((-g j).toNat : ℤ) = -g j := Int.toNat_of_nonneg (by omega)
        rw [← zpow_natCast, hnat, zpow_neg, inv_inv]
      have hpos_eq : ∏ j ∈ sPos, ((p j : ℝ) ^ (g j)) =
          ∏ j ∈ sPos, ((p j : ℝ) ^ (g j).toNat) := by
        refine Finset.prod_congr rfl fun j hj => ?_
        have hgt : 0 < g j := (Finset.mem_filter.mp hj).2
        have hnat : ((g j).toNat : ℤ) = g j := Int.toNat_of_nonneg (by omega)
        rw [← zpow_natCast, hnat]
      rw [hpos_eq, hneg_inv] at hpos_mul
      have hne0 : (∏ j ∈ sNeg, ((p j : ℝ) ^ (-g j).toNat)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (by exact_mod_cast (hprime j).ne_zero)
      exact (mul_inv_eq_one₀ hne0).mp hpos_mul
    exact_mod_cast hreal_eq
  by_contra hgi
  have hpi : (p i).Prime := hprime i
  rcases lt_or_gt_of_ne hgi with hlt | hgt
  · have hmem : i ∈ sNeg := Finset.mem_filter.mpr ⟨hi, hlt⟩
    have hdvd_rhs : p i ∣ ∏ j ∈ sNeg, (p j) ^ (-g j).toNat := by
      have hpos : 0 < (-g i).toNat := by omega
      exact dvd_trans (dvd_pow_self (p i) hpos.ne') (Finset.dvd_prod_of_mem _ hmem)
    rw [← hprod_eq] at hdvd_rhs
    obtain ⟨j, hj, hdiv⟩ := (hpi.prime.dvd_finsetProd_iff _).mp hdvd_rhs
    have hpj_eq : p i = p j := (Nat.prime_dvd_prime_iff_eq hpi (hprime j)).mp
      (hpi.prime.dvd_of_dvd_pow hdiv)
    have hij : i = j := hinj hpj_eq
    have hj_pos : 0 < g j := (Finset.mem_filter.mp hj).2
    subst hij; omega
  · have hmem : i ∈ sPos := Finset.mem_filter.mpr ⟨hi, hgt⟩
    have hdvd_lhs : p i ∣ ∏ j ∈ sPos, (p j) ^ (g j).toNat := by
      have hpos : 0 < (g i).toNat := by omega
      exact dvd_trans (dvd_pow_self (p i) hpos.ne') (Finset.dvd_prod_of_mem _ hmem)
    rw [hprod_eq] at hdvd_lhs
    obtain ⟨j, hj, hdiv⟩ := (hpi.prime.dvd_finsetProd_iff _).mp hdvd_lhs
    have hpj_eq : p i = p j := (Nat.prime_dvd_prime_iff_eq hpi (hprime j)).mp
      (hpi.prime.dvd_of_dvd_pow hdiv)
    have hij : i = j := hinj hpj_eq
    have hj_neg : g j < 0 := (Finset.mem_filter.mp hj).2
    subst hij; omega

private theorem _bridge_target
    (hLogAI : ∀ (ι : Type) (ℓ : ι → ℂ), (∀ i, Complex.exp (ℓ i) ∈ algebraicClosure ℚ ℂ) →
      LinearIndependent ℚ ℓ → AlgebraicIndependent (algebraicClosure ℚ ℂ) ℓ) :
    (∀ (m : ℕ) (p : Fin (m + 1) → ℕ), Function.Injective p → (∀ j, (p j).Prime) →
      LinearIndependent ℚ (fun j : Fin (m + 1) => Real.log (p 0) / Real.log (p j))) := by
  intro m p hinj hprime
  have hli := _linearIndependent_prime_logs_fin p hinj hprime
  have hexp : ∀ j : Fin (m + 1), Complex.exp (Real.log (p j : ℝ) : ℂ) ∈ algebraicClosure ℚ ℂ := by
    intro j
    rw [← Complex.ofReal_exp, Real.exp_log (by exact_mod_cast (hprime j).pos)]
    exact Subalgebra.natCast_mem _ (p j)
  have haiC := hLogAI (Fin (m + 1)) (fun j => (Real.log (p j : ℝ) : ℂ)) hexp hli
  have haiQ := haiC.restrictScalars (algebraMap ℚ (algebraicClosure ℚ ℂ)).injective
  have haiR : AlgebraicIndependent ℚ (fun j : Fin (m + 1) => Real.log (p j : ℝ)) :=
    AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom ℚ ℝ ℂ) haiQ
  have hlog_pos : ∀ j : Fin (m + 1), 0 < Real.log (p j : ℝ) := fun j =>
    Real.log_pos (by exact_mod_cast (hprime j).one_lt)
  rw [linearIndependent_iff']
  intro s c hc i hi
  let mon : Fin (m + 1) → (Fin (m + 1) →₀ ℕ) := fun j =>
    Finsupp.single 0 1 + ∑ k ∈ Finset.univ.erase j, Finsupp.single k 1
  have hmon_apply : ∀ j t : Fin (m + 1),
      mon j t = (if 0 = t then 1 else 0) + (if t ≠ j then 1 else 0) := by
    intro j t
    simp only [mon, Finsupp.add_apply, Finsupp.single_apply, Finsupp.finsetSum_apply]
    congr 1
    by_cases htj : t = j
    · subst htj
      rw [if_neg (not_not.mpr rfl)]
      refine Finset.sum_eq_zero fun k hk => ?_
      have hne : k ≠ t := (Finset.mem_erase.mp hk).1
      simp [hne]
    · rw [if_pos htj]
      rw [Finset.sum_eq_single t]
      · simp
      · intro k _ hkt; simp [hkt]
      · intro hnot; exact absurd (Finset.mem_erase.mpr ⟨htj, Finset.mem_univ t⟩) hnot
  have hmon_inj : Function.Injective mon := by
    intro j₁ j₂ heq
    by_contra hne
    have h1 := congrArg (fun f : Fin (m + 1) →₀ ℕ => f j₁) heq
    have h0 := congrArg (fun f : Fin (m + 1) →₀ ℕ => f 0) heq
    rw [hmon_apply, hmon_apply] at h1 h0
    by_cases hj1 : j₁ = 0
    · subst hj1
      have hj2 : (0 : Fin (m + 1)) ≠ j₂ := hne
      simp [hj2] at h0
    · have hj1' : (0 : Fin (m + 1)) ≠ j₁ := Ne.symm hj1
      simp [hj1', hne] at h1
  let P : MvPolynomial (Fin (m + 1)) ℚ :=
    ∑ j ∈ s, MvPolynomial.monomial (mon j) (c j)
  have hP_eval : MvPolynomial.aeval (fun j : Fin (m + 1) => Real.log (p j : ℝ)) P = 0 := by
    have hprod_eq : ∀ j : Fin (m + 1),
        (∏ k ∈ Finset.univ.erase j, Real.log (p k : ℝ)) =
          (∏ k : Fin (m + 1), Real.log (p k : ℝ)) / Real.log (p j : ℝ) := by
      intro j
      have h1 : Real.log (p j : ℝ) * ∏ k ∈ Finset.univ.erase j, Real.log (p k : ℝ) =
          ∏ k : Fin (m + 1), Real.log (p k : ℝ) :=
        Finset.mul_prod_erase Finset.univ (fun k => Real.log (p k : ℝ)) (Finset.mem_univ j)
      have hne : Real.log (p j : ℝ) ≠ 0 := (hlog_pos j).ne'
      field_simp [hne]
      linarith
    have hmon_eval : ∀ j : Fin (m + 1),
        MvPolynomial.aeval (fun k : Fin (m + 1) => Real.log (p k : ℝ))
          (MvPolynomial.monomial (mon j) (c j)) =
          (∏ k : Fin (m + 1), Real.log (p k : ℝ)) *
            ((c j : ℝ) * (Real.log (p 0 : ℝ) / Real.log (p j : ℝ))) := by
      intro j
      rw [MvPolynomial.aeval_monomial]
      simp only [mon, Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _), eq_ratCast]
      have hsingle : ∀ a : Fin (m + 1),
          (Finsupp.single a (1 : ℕ)).prod (fun x b => Real.log (p x : ℝ) ^ b) = Real.log (p a : ℝ) := fun a => by
        rw [Finsupp.prod_single_index (h := fun x b => Real.log (p x : ℝ) ^ b) (pow_zero _), pow_one]
      have h0_prod := hsingle 0
      have hsum_prod : ∀ t : Finset (Fin (m + 1)),
          (∑ k ∈ t, Finsupp.single k (1 : ℕ)).prod (fun a b => Real.log (p a : ℝ) ^ b) =
          ∏ k ∈ t, Real.log (p k : ℝ) := by
        intro t
        induction t using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.prod_insert ha,
            Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
            hsingle a, ih]
      rw [h0_prod, hsum_prod (Finset.univ.erase j), hprod_eq j]
      ring
    simp only [P, map_sum, hmon_eval, ← Finset.mul_sum]
    have hc' : ∑ j ∈ s, (c j : ℝ) * (Real.log (p 0 : ℝ) / Real.log (p j : ℝ)) = 0 := by
      simpa [Rat.smul_def] using hc
    rw [hc', mul_zero]
  have hP_zero : P = 0 := algebraicIndependent_iff.mp haiR P hP_eval
  have hcoeff := congrArg (MvPolynomial.coeff (mon i)) hP_zero
  rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_sum] at hcoeff
  simp only [MvPolynomial.coeff_monomial] at hcoeff
  rw [Finset.sum_eq_single i] at hcoeff
  · simpa using hcoeff
  · intro j _ hji
    rw [if_neg (fun heq => hji (hmon_inj heq))]
  · intro hnot; exact absurd hi hnot

theorem OMA.solution : OMA.R_mo_76372_R2.H2 :=
  fun h => _bridge_target h

