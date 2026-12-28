import OMAReductions.R_mo_409244_R3
import Mathlib

/-!
# Direct Bridge Proof `mo-409244.R3.H2`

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

private lemma _log_nat_eq_sum_factorization {n : ℕ} (hpos : 0 < n) {S : Finset ℕ}
    (hS : n.primeFactors ⊆ S) :
    Real.log (n : ℝ) = ∑ p ∈ S, (n.factorization p : ℝ) * Real.log (p : ℝ) := by
  have hprod : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) ^ (n.factorization p) := by
    have hnat : n = ∏ p ∈ n.primeFactors, p ^ (n.factorization p) := by
      simpa [Finsupp.prod] using (Nat.prod_factorization_pow_eq_self hpos.ne').symm
    exact_mod_cast hnat
  have h1 : Real.log (n : ℝ) = ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log (p : ℝ) := by
    rw [hprod, Real.log_prod]
    · refine Finset.sum_congr rfl fun p _ => ?_; rw [Real.log_pow]
    · intro p hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
      exact (pow_pos hp_pos _).ne'
  rw [h1]
  refine Finset.sum_subset hS fun p _ hnot => ?_
  have h0 : n.factorization p = 0 := by
    by_contra hne
    exact hnot (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hne |> fun h => by
      rwa [Nat.support_factorization] at h), Nat.dvd_of_factorization_pos hne, hpos.ne'⟩)
  simp [h0]

private theorem _bridge_target
    (hLogAI : ∀ (ι : Type) (ℓ : ι → ℂ), (∀ i, Complex.exp (ℓ i) ∈ algebraicClosure ℚ ℂ) →
      LinearIndependent ℚ ℓ → AlgebraicIndependent (algebraicClosure ℚ ℂ) ℓ) :
    (¬ ∃ n k : ℕ, 1 < n ∧ 0 < k ∧
    Real.log n = 2 * (k : ℝ) ^ 2 * Real.log k ^ 2) := by
  rintro ⟨n, k, hn1, hk0, heq⟩
  let S : Finset ℕ := n.primeFactors ∪ k.primeFactors
  have hS_prime : ∀ p : S, p.1.Prime := by
    intro ⟨p, hp⟩
    simp only [S, Finset.mem_union] at hp
    rcases hp with hp | hp <;> exact Nat.prime_of_mem_primeFactors hp
  have hSn : n.primeFactors ⊆ S := Finset.subset_union_left
  have hSk : k.primeFactors ⊆ S := Finset.subset_union_right
  have hli := _linearIndependent_prime_logs_fin (fun p : S => p.1) Subtype.val_injective hS_prime
  have hexp : ∀ p : S, Complex.exp (Real.log (p.1 : ℝ) : ℂ) ∈ algebraicClosure ℚ ℂ := by
    intro p
    rw [← Complex.ofReal_exp, Real.exp_log (by exact_mod_cast (hS_prime p).pos)]
    exact Subalgebra.natCast_mem _ p.1
  have haiC := hLogAI S (fun p : S => (Real.log (p.1 : ℝ) : ℂ)) hexp hli
  have haiQ := haiC.restrictScalars (algebraMap ℚ (algebraicClosure ℚ ℂ)).injective
  have haiR : AlgebraicIndependent ℚ (fun p : S => Real.log (p.1 : ℝ)) :=
    AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom ℚ ℝ ℂ) haiQ
  let L : ℕ → MvPolynomial S ℚ := fun m =>
    ∑ p : S, MvPolynomial.C (m.factorization p.1 : ℚ) * MvPolynomial.X p
  have hL_eval : ∀ m : ℕ, 0 < m → m.primeFactors ⊆ S →
      MvPolynomial.aeval (fun p : S => Real.log (p.1 : ℝ)) (L m) = Real.log (m : ℝ) := by
    intro m hm hSm
    rw [_log_nat_eq_sum_factorization hm hSm]
    simp only [L, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, eq_ratCast,
      Rat.cast_natCast]
    exact Finset.sum_attach S (fun p => (m.factorization p : ℝ) * Real.log (p : ℝ))
  let P : MvPolynomial S ℚ := L n - MvPolynomial.C (2 * (k : ℚ) ^ 2) * (L k * L k)
  have hP_eval : MvPolynomial.aeval (fun p : S => Real.log (p.1 : ℝ)) P = 0 := by
    simp only [P, map_sub, map_mul, MvPolynomial.aeval_C, eq_ratCast,
      hL_eval n (by omega) hSn, hL_eval k hk0 hSk]
    push_cast
    linarith [sq (Real.log (k : ℝ))]
  have hP_zero : P = 0 := algebraicIndependent_iff.mp haiR P hP_eval
  obtain ⟨p0, hp0_prime, hp0_dvd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
  have hp0_mem : p0 ∈ S := hSn (Nat.mem_primeFactors.mpr ⟨hp0_prime, hp0_dvd, by omega⟩)
  let q0 : S := ⟨p0, hp0_mem⟩
  have hcoeff := congrArg (MvPolynomial.coeff (Finsupp.single q0 1)) hP_zero
  rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul] at hcoeff
  have hLn : MvPolynomial.coeff (Finsupp.single q0 1) (L n) = (n.factorization p0 : ℚ) := by
    simp only [L, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.X,
      MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single q0]
    · simp [q0]
    · intro p _ hpq
      have hne : Finsupp.single p 1 ≠ Finsupp.single q0 1 := by
        intro h; have := congrArg (fun f : S →₀ ℕ => f p) h; simp [hpq] at this
      simp [hne]
    · intro hnot; exact absurd (Finset.mem_univ q0) hnot
  have hLk2 : MvPolynomial.coeff (Finsupp.single q0 1) (L k * L k) = 0 := by
    have hmul : L k * L k = ∑ p : S, ∑ q : S,
        MvPolynomial.monomial (Finsupp.single p 1 + Finsupp.single q 1)
          ((k.factorization p.1 : ℚ) * (k.factorization q.1 : ℚ)) := by
      simp only [L, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.C_mul_monomial, MvPolynomial.C_mul_monomial,
        MvPolynomial.monomial_mul, mul_one, mul_one, add_comm, mul_comm]
    rw [hmul, MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [MvPolynomial.coeff_monomial]
    rw [if_neg]
    intro heq
    have hsum := congrArg (fun f : S →₀ ℕ => f.sum (fun _ e => e)) heq
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)] at hsum
    simp only [Finsupp.sum_single_index] at hsum
    omega
  rw [hLn, hLk2, mul_zero, sub_zero] at hcoeff
  have hpos : 0 < n.factorization p0 := Nat.Prime.factorization_pos_of_dvd hp0_prime (by omega) hp0_dvd
  have hne0 : (n.factorization p0 : ℚ) ≠ 0 := by exact_mod_cast hpos.ne'
  exact hne0 hcoeff

theorem OMA.solution : OMA.R_mo_409244_R3.H2 :=
  fun h => _bridge_target h

