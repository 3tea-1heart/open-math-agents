import OMAReductions.R_mse_1088563_R2
import Mathlib

/-!
# Direct Bridge Proof `mse-1088563.R2.H2`

-/

section
open Real

private lemma log_nat_eq_sum_factorization {S : Finset ℕ} {a : ℕ} (ha : a ≠ 0)
    (hsub : a.primeFactors ⊆ S) :
    Real.log (a : ℝ) = ∑ r : ↥S, ((a.factorization r.1 : ℕ) : ℝ) * Real.log (r.1 : ℝ) := by
  have hprod : ∏ r ∈ S, r ^ (a.factorization r) = a := by
    rw [← Finset.prod_subset hsub (fun r _ hr => by
      have : a.factorization r = 0 := Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hr)
      simp [this])]
    exact Nat.prod_factorization_pow_eq_self ha
  have hprodR : (a : ℝ) = ∏ r ∈ S, ((r : ℝ) ^ (a.factorization r)) := by
    exact_mod_cast hprod.symm
  rw [hprodR, Real.log_prod]
  · simp_rw [Real.log_pow]
    rw [Finset.univ_eq_attach, ← Finset.sum_attach S (fun r => (a.factorization r : ℝ) * Real.log (r : ℝ))]
  · intro r hr
    by_cases h0 : a.factorization r = 0
    · simp [h0]
    · have hp : r.Prime := Nat.prime_of_mem_primeFactors (by
        rw [← Nat.support_factorization]
        exact Finsupp.mem_support_iff.mpr h0)
      exact pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero)

private lemma linearIndependent_prime_logs_subtype (S : Finset ℕ)
    (hS : ∀ r ∈ S, r.Prime) :
    LinearIndependent ℚ (fun r : ↥S => (Real.log (r.1 : ℝ) : ℂ)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  -- Extract real part of linear relation
  have hcR : ∑ r : ↥S, (c r : ℝ) * Real.log (r.1 : ℝ) = 0 := by
    have hre := congrArg Complex.re hc
    rw [Complex.re_sum, Complex.zero_re] at hre
    rw [← hre]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [Rat.smul_def, Complex.mul_re, Complex.ratCast_re, Complex.ratCast_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  -- Clear denominators
  let D : ℕ := ∏ r : ↥S, (c r).den
  have hDpos : 0 < D := Finset.prod_pos (fun r _ => (c r).pos)
  let z : ↥S → ℤ := fun r => (c r).num * ((D / (c r).den : ℕ) : ℤ)
  have hz_eq : ∀ r : ↥S, (z r : ℝ) = (D : ℝ) * (c r : ℝ) := by
    intro r
    have hdvd : (c r).den ∣ D := Finset.dvd_prod_of_mem (fun s : ↥S => (c s).den) (Finset.mem_univ r)
    have hden_ne : ((c r).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (c r).pos.ne'
    have hmul : ((D / (c r).den : ℕ) : ℝ) * ((c r).den : ℝ) = (D : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    simp only [z, Int.cast_mul, Int.cast_natCast, Rat.cast_def]
    field_simp [hden_ne]
    rw [mul_assoc, hmul]
  have hz_sum : ∑ r : ↥S, (z r : ℝ) * Real.log (r.1 : ℝ) = 0 := by
    have : ∑ r : ↥S, (z r : ℝ) * Real.log (r.1 : ℝ) =
        (D : ℝ) * ∑ r : ↥S, (c r : ℝ) * Real.log (r.1 : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [hz_eq r, mul_assoc]
    rw [this, hcR, mul_zero]
  -- Split into positive and negative exponents
  let A : ℕ := ∏ r : ↥S, r.1 ^ (z r).toNat
  let B : ℕ := ∏ r : ↥S, r.1 ^ (-z r).toNat
  have hApos : 0 < A := Finset.prod_pos (fun r _ => pow_pos (hS r.1 r.2).pos _)
  have hBpos : 0 < B := Finset.prod_pos (fun r _ => pow_pos (hS r.1 r.2).pos _)
  have hlogA : Real.log (A : ℝ) = ∑ r : ↥S, ((z r).toNat : ℝ) * Real.log (r.1 : ℝ) := by
    have hAR : (A : ℝ) = ∏ r : ↥S, ((r.1 : ℝ) ^ (z r).toNat) := by push_cast [A]; rfl
    rw [hAR, Real.log_prod]
    · simp_rw [Real.log_pow]
    · intro r _; exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (hS r.1 r.2).ne_zero)
  have hlogB : Real.log (B : ℝ) = ∑ r : ↥S, ((-z r).toNat : ℝ) * Real.log (r.1 : ℝ) := by
    have hBR : (B : ℝ) = ∏ r : ↥S, ((r.1 : ℝ) ^ (-z r).toNat) := by push_cast [B]; rfl
    rw [hBR, Real.log_prod]
    · simp_rw [Real.log_pow]
    · intro r _; exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (hS r.1 r.2).ne_zero)
  have hlog_eq : Real.log (A : ℝ) = Real.log (B : ℝ) := by
    have hsub : Real.log (A : ℝ) - Real.log (B : ℝ) = ∑ r : ↥S, (z r : ℝ) * Real.log (r.1 : ℝ) := by
      rw [hlogA, hlogB, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [← sub_mul]
      congr 1
      have hcast : ((z r).toNat : ℤ) - ((-z r).toNat : ℤ) = z r := by omega
      exact_mod_cast hcast
    linarith [hsub, hz_sum]
  have hAB : A = B := by
    have hAB_R : (A : ℝ) = (B : ℝ) :=
      Real.log_injOn_pos (Set.mem_Ioi.mpr (Nat.cast_pos.mpr hApos))
        (Set.mem_Ioi.mpr (Nat.cast_pos.mpr hBpos)) hlog_eq
    exact_mod_cast hAB_R
  -- Compare prime factorizations at each r ∈ S
  intro r₀
  have hfac := congrArg (fun n : ℕ => n.factorization r₀.1) hAB
  have hfac_prod : ∀ f : ↥S → ℕ, (∏ r : ↥S, r.1 ^ f r).factorization r₀.1 = f r₀ := by
    intro f
    rw [Nat.factorization_prod (fun r _ => pow_ne_zero _ (hS r.1 r.2).ne_zero)]
    simp only [Finsupp.finsetSum_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single r₀]
    · rw [(hS r₀.1 r₀.2).factorization_self, mul_one]
    · intro r _ hrr₀
      have hne : r.1 ≠ r₀.1 := fun h => hrr₀ (Subtype.ext h)
      have hndvd : ¬ r₀.1 ∣ r.1 := fun hd =>
        hne ((Nat.prime_dvd_prime_iff_eq (hS r₀.1 r₀.2) (hS r.1 r.2)).mp hd).symm
      rw [Nat.factorization_eq_zero_of_not_dvd hndvd, mul_zero]
    · intro h; exact absurd (Finset.mem_univ r₀) h
  rw [hfac_prod, hfac_prod] at hfac
  have hz0 : z r₀ = 0 := by omega
  have hDc : (D : ℝ) * (c r₀ : ℝ) = 0 := by rw [← hz_eq r₀, hz0]; simp
  have hcr0 : (c r₀ : ℝ) = 0 := (mul_eq_zero.mp hDc).resolve_left (Nat.cast_ne_zero.mpr hDpos.ne')
  exact_mod_cast hcr0

private theorem _bridge_target
    (hLogAI : ∀ (ι : Type) (ℓ : ι → ℂ),
      (∀ i, Complex.exp (ℓ i) ∈ algebraicClosure ℚ ℂ) →
      LinearIndependent ℚ ℓ →
      AlgebraicIndependent (algebraicClosure ℚ ℂ) ℓ) :
    (∀ p q n : ℕ, p.Prime → q.Prime → p ≠ q → 1 < n → Irrational (Real.logb q n) →
      ¬ ∃ m : ℤ, (p : ℝ) ^ Real.logb q n = m) := by
  intro p q n hp hq hpq hn hirr ⟨m, hm⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq.pos
  have hq_gt1 : (1 : ℝ) < (q : ℝ) := Nat.one_lt_cast.mpr hq.one_lt
  have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos hq_gt1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by rw [← hm]; exact Real.rpow_pos_of_pos hp_pos _
  have hm_int_pos : 0 < m := by exact_mod_cast hm_pos
  let k : ℕ := m.toNat
  have hk_cast : (k : ℝ) = (m : ℝ) := by
    have : (k : ℤ) = m := Int.toNat_of_nonneg hm_int_pos.le
    exact_mod_cast this
  have hk_ne : k ≠ 0 := by omega
  have hn_ne : n ≠ 0 := by omega
  have hrel : Real.log (p : ℝ) * Real.log (n : ℝ) = Real.log (q : ℝ) * Real.log (k : ℝ) := by
    have hlog := congrArg Real.log hm
    rw [Real.log_rpow hp_pos, ← hk_cast, Real.logb] at hlog
    have := congrArg (· * Real.log (q : ℝ)) hlog
    have hne : Real.log (q : ℝ) ≠ 0 := hlogq_pos.ne'
    field_simp [hne] at this
    linarith
  let M : ℕ := p * q * n * k
  have hM_ne : M ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hp.ne_zero hq.ne_zero) hn_ne) hk_ne
  let S : Finset ℕ := M.primeFactors
  have hS_prime : ∀ r ∈ S, r.Prime := fun r hr => Nat.prime_of_mem_primeFactors hr
  have hpS : p ∈ S := Nat.mem_primeFactors.mpr ⟨hp, by
    refine dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right p q) n) k, hM_ne⟩
  have hqS : q ∈ S := Nat.mem_primeFactors.mpr ⟨hq, by
    refine dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left q p) n) k, hM_ne⟩
  have hn_sub : n.primeFactors ⊆ S := Nat.primeFactors_mono (by
    exact dvd_mul_of_dvd_left (dvd_mul_left n (p * q)) k) hM_ne
  have hk_sub : k.primeFactors ⊆ S := Nat.primeFactors_mono (dvd_mul_left k (p * q * n)) hM_ne
  have hli := linearIndependent_prime_logs_subtype S hS_prime
  have hexp : ∀ r : ↥S, Complex.exp (Real.log (r.1 : ℝ) : ℂ) ∈ algebraicClosure ℚ ℂ := by
    intro r
    rw [← Complex.ofReal_exp, Real.exp_log (Nat.cast_pos.mpr (hS_prime r.1 r.2).pos)]
    exact Subalgebra.natCast_mem _ r.1
  have haiC := hLogAI ↥S (fun r => (Real.log (r.1 : ℝ) : ℂ)) hexp hli
  have haiQ := haiC.restrictScalars (algebraMap ℚ (algebraicClosure ℚ ℂ)).injective
  have haiR : AlgebraicIndependent ℚ (fun r : ↥S => Real.log (r.1 : ℝ)) :=
    AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom ℚ ℝ ℂ) haiQ
  let ip : ↥S := ⟨p, hpS⟩
  let iq : ↥S := ⟨q, hqS⟩
  have hipq : ip ≠ iq := fun h => hpq (congrArg Subtype.val h)
  let P : MvPolynomial ↥S ℚ :=
    MvPolynomial.X ip * (∑ r : ↥S, MvPolynomial.C (n.factorization r.1 : ℚ) * MvPolynomial.X r) -
    MvPolynomial.X iq * (∑ r : ↥S, MvPolynomial.C (k.factorization r.1 : ℚ) * MvPolynomial.X r)
  have hP_eval : MvPolynomial.aeval (fun r : ↥S => Real.log (r.1 : ℝ)) P = 0 := by
    simp only [P, map_sub, map_mul, map_sum, MvPolynomial.aeval_X, MvPolynomial.aeval_C, eq_ratCast]
    simp only [Rat.cast_natCast]
    rw [← log_nat_eq_sum_factorization hn_ne hn_sub, ← log_nat_eq_sum_factorization hk_ne hk_sub]
    exact sub_eq_zero.mpr hrel
  have hP_zero : P = 0 := algebraicIndependent_iff.mp haiR P hP_eval
  -- Show n.factorization r = 0 for every r ∈ S with r ≠ q
  have hfac_zero : ∀ r : ↥S, r ≠ iq → n.factorization r.1 = 0 := by
    intro ir hir
    let m₀ : ↥S →₀ ℕ := Finsupp.single ip 1 + Finsupp.single ir 1
    have hcoeff := congrArg (MvPolynomial.coeff m₀) hP_zero
    rw [MvPolynomial.coeff_zero] at hcoeff
    have h1 : MvPolynomial.coeff m₀
        (MvPolynomial.X ip * ∑ r : ↥S, MvPolynomial.C (n.factorization r.1 : ℚ) * MvPolynomial.X r) =
        (n.factorization ir.1 : ℚ) := by
      rw [Finset.mul_sum, MvPolynomial.coeff_sum]
      rw [Finset.sum_eq_single ir]
      · rw [mul_left_comm, MvPolynomial.coeff_C_mul]
        have hXX : (MvPolynomial.X ip : MvPolynomial ↥S ℚ) * MvPolynomial.X ir =
            MvPolynomial.monomial m₀ 1 := by
          simp [m₀, MvPolynomial.X, MvPolynomial.monomial_mul]
        rw [hXX, MvPolynomial.coeff_monomial, if_pos rfl, mul_one]
      · intro r _ hrir
        rw [mul_left_comm, MvPolynomial.coeff_C_mul]
        have hXX : (MvPolynomial.X ip : MvPolynomial ↥S ℚ) * MvPolynomial.X r =
            MvPolynomial.monomial (Finsupp.single ip 1 + Finsupp.single r 1) 1 := by
          simp [MvPolynomial.X, MvPolynomial.monomial_mul]
        rw [hXX, MvPolynomial.coeff_monomial, if_neg]
        · ring
        · intro heq
          have : Finsupp.single r 1 = Finsupp.single ir 1 := add_left_cancel heq
          have hval := congrArg (fun f : ↥S →₀ ℕ => f r) this
          simp [hrir] at hval
      · intro h; exact absurd (Finset.mem_univ ir) h
    have h2 : MvPolynomial.coeff m₀
        (MvPolynomial.X iq * ∑ r : ↥S, MvPolynomial.C (k.factorization r.1 : ℚ) * MvPolynomial.X r) = 0 := by
      rw [Finset.mul_sum, MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero (fun r _ => ?_)
      rw [mul_left_comm, MvPolynomial.coeff_C_mul]
      have hXX : (MvPolynomial.X iq : MvPolynomial ↥S ℚ) * MvPolynomial.X r =
          MvPolynomial.monomial (Finsupp.single iq 1 + Finsupp.single r 1) 1 := by
        simp [MvPolynomial.X, MvPolynomial.monomial_mul]
      rw [hXX, MvPolynomial.coeff_monomial, if_neg]
      · ring
      · intro heq
        have hval := congrArg (fun f : ↥S →₀ ℕ => f iq) heq
        simp [m₀, Finsupp.add_apply, Finsupp.single_apply, hipq.symm, hir.symm] at hval
    rw [MvPolynomial.coeff_sub, h1, h2, sub_zero] at hcoeff
    exact_mod_cast hcoeff
  -- Hence n = q ^ (n.factorization q)
  have hn_pow : n = q ^ (n.factorization q) := by
    have hsub_q : n.primeFactors ⊆ {q} := by
      intro r hr
      have hrS : r ∈ S := hn_sub hr
      by_contra hrq
      have hne : (⟨r, hrS⟩ : ↥S) ≠ iq := fun h => hrq (Finset.mem_singleton.mpr (congrArg Subtype.val h))
      have hz := hfac_zero ⟨r, hrS⟩ hne
      have hpos : n.factorization r ≠ 0 := Finsupp.mem_support_iff.mp (by simpa [Nat.support_factorization] using hr)
      exact hpos hz
    have hprod : ∏ r ∈ n.primeFactors, r ^ (n.factorization r) = n :=
      Nat.prod_factorization_pow_eq_self hn_ne
    rw [Finset.prod_subset hsub_q (fun r _ hr => by
      have : n.factorization r = 0 := Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hr)
      simp [this]), Finset.prod_singleton] at hprod
    exact hprod.symm
  -- Contradicts Irrational (logb q n)
  have hrat : Real.logb q n = ((n.factorization q : ℚ) : ℝ) := by
    conv_lhs => rw [hn_pow]
    rw [Nat.cast_pow, Real.logb_pow, Real.logb_self_eq_one hq_gt1, mul_one, Rat.cast_natCast]
  exact hirr ⟨(n.factorization q : ℚ), hrat.symm⟩
end

theorem OMA.solution : OMA.R_mse_1088563_R2.H2 :=
  fun h => _bridge_target h

