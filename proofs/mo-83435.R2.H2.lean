import OMAReductions.R_mo_83435_R2
import Mathlib

/-!
# Direct Bridge Proof `mo-83435.R2.H2`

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
    (∀ q : ℕ, 1 ≤ q →
      LinearIndependent ℚ (fun k : ℕ => (Real.log (Nat.nth Nat.Prime k : ℝ)) ^ q)) := by
  intro q hq
  rw [linearIndependent_iff']
  intro s c hc i hi
  obtain ⟨m', hm'⟩ : ∃ m', s.card = m' + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr ⟨i, hi⟩)
  let e : Fin (m' + 1) ≃ s := (Fintype.equivFinOfCardEq (by simp [hm'])).symm
  let p : Fin (m' + 1) → ℕ := fun j => Nat.nth Nat.Prime (e j).1
  have hinj : Function.Injective p :=
    (Nat.nth_strictMono Nat.infinite_setOf_prime).injective.comp
      (Subtype.val_injective.comp e.injective)
  have hprime : ∀ j, (p j).Prime := fun j => Nat.prime_nth_prime (e j).1
  have hli := _linearIndependent_prime_logs_fin p hinj hprime
  have hexp : ∀ j : Fin (m' + 1), Complex.exp (Real.log (p j : ℝ) : ℂ) ∈ algebraicClosure ℚ ℂ := by
    intro j
    rw [← Complex.ofReal_exp, Real.exp_log (by exact_mod_cast (hprime j).pos)]
    exact Subalgebra.natCast_mem _ (p j)
  have haiC := hLogAI (Fin (m' + 1)) (fun j => (Real.log (p j : ℝ) : ℂ)) hexp hli
  have haiQ := haiC.restrictScalars (algebraMap ℚ (algebraicClosure ℚ ℂ)).injective
  have haiR : AlgebraicIndependent ℚ (fun j : Fin (m' + 1) => Real.log (p j : ℝ)) :=
    AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom ℚ ℝ ℂ) haiQ
  let P : MvPolynomial (Fin (m' + 1)) ℚ :=
    ∑ j : Fin (m' + 1), MvPolynomial.monomial (Finsupp.single j q) (c (e j).1)
  have hP_eval : MvPolynomial.aeval (fun j : Fin (m' + 1) => Real.log (p j : ℝ)) P = 0 := by
    simp only [P, map_sum, MvPolynomial.aeval_monomial, eq_ratCast]
    have hterm : ∀ j : Fin (m' + 1),
        (c (e j).1 : ℝ) * (Finsupp.single j q).prod (fun x b => Real.log (p x : ℝ) ^ b) =
        c (e j).1 • (Real.log (Nat.nth Nat.Prime (e j).1 : ℝ)) ^ q := by
      intro j
      rw [Finsupp.prod_single_index (h := fun x b => Real.log (p x : ℝ) ^ b) (pow_zero _),
        Rat.smul_def]
    simp_rw [hterm]
    rw [Fintype.sum_equiv e (fun j => c (e j).1 • (Real.log (Nat.nth Nat.Prime (e j).1 : ℝ)) ^ q)
      (fun x : s => c x.1 • (Real.log (Nat.nth Nat.Prime x.1 : ℝ)) ^ q) (fun _ => rfl)]
    rw [Finset.univ_eq_attach,
      Finset.sum_attach s (fun k => c k • (Real.log (Nat.nth Nat.Prime k : ℝ)) ^ q)]
    exact hc
  have hP_zero : P = 0 := algebraicIndependent_iff.mp haiR P hP_eval
  let j₀ : Fin (m' + 1) := e.symm ⟨i, hi⟩
  have hcoeff := congrArg (MvPolynomial.coeff (Finsupp.single j₀ q)) hP_zero
  rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_sum] at hcoeff
  simp only [MvPolynomial.coeff_monomial] at hcoeff
  rw [Finset.sum_eq_single j₀] at hcoeff
  · simp [j₀] at hcoeff; exact hcoeff
  · intro j _ hjj₀
    rw [if_neg]
    intro heq
    have hval := congrArg (fun f : Fin (m' + 1) →₀ ℕ => f j) heq
    simp [Finsupp.single_apply, hjj₀] at hval
    omega
  · intro hnot; exact absurd (Finset.mem_univ j₀) hnot

theorem OMA.solution : OMA.R_mo_83435_R2.H2 :=
  fun h => _bridge_target h

